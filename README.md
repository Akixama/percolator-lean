# `percolator-lean` — Formally Verified Cross-Margin Perpetuals DEX on Solana

> **Educational & Research Software — Not Audited for Production Use**
>
> Provided strictly for educational and research purposes under the [Apache License 2.0](LICENSE), **"AS IS"** without warranty of any kind. Do not deploy with real user funds without an independent security audit.

`percolator-lean` is a zero-operator-key, cross-margin perpetual futures **margin, risk-isolation, and settlement engine** written in Lean 4 and compiled to zero-heap sBPF v3 bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm). Up to 8 market positions share free collateral in one account, while each market's open interest, mark price, funding, payout pot, bad-debt buffer, insurance fund, and ADL are isolated.

- **Technical reference** (account layouts, opcodes, companion programs, build & test commands): [`ARCHITECTURE.md`](ARCHITECTURE.md)
- **Verification & TCB reference** (proof module map, audited theorem counts, TCB, verified binary hashes): [`PROOFS.md`](PROOFS.md)
- **Full invariant & threat-model catalog**: [`INVARIANTS.md`](INVARIANTS.md)

---

## What is not promised

- **That the oracle is honest.** Only its speed is limited. On a market whose creator runs the oracle, the price can go anywhere at that speed.
- **That anything above maintenance margin is ring-fenced.** The rest of the account backs every position. Use a separate account for a market you do not trust.
- **That someone will take the other side** when you want to close on a live market.
- **Transaction ordering.** A block producer can put another transaction ahead of yours.
- **A good price from a market maker you opted into as a liquidity provider.**
- **That a market's fee recipient is fair.** Check it before trading.

---

## What the exchange relies on: a keeper.

Someone has to settle losing positions in each market and take over the ones that fall below maintenance margin. Anyone can do it and it needs no permission. How long a position can go between visits is set by the market's maintenance margin and speed limit, and is never less than five maximum-size price moves. If nobody settles a losing position for longer than that while the price runs against it, its owner can walk away from the loss and the market's buffer pays.

---

## How a bankruptcy is handled (the waterfall)

When a losing position settles a loss on a market, cash is taken strictly in this order:

1. **That position's own unpaid profit** on the same market.
2. **The trader's shared free collateral** (anything in their account above locked maintenance margins).
3. **That position's own locked maintenance margin.** Maintenance margin locked on your other markets is never touched. Free collateral is shared, and another market can take it first, so each market relies on a keeper to settle losing positions in time.
4. **If the trader still cannot cover the loss (bankruptcy):**
   - **Per-market buffer absorbs bad debt first:** The market's separate bad-debt buffer pays up to the shortfall (`min(shortfall, buffer)`). That payment repays any fronted insurance first before a single dollar enters the payout pot, and while buffer cash remains the market stays live and keeps trading (closing the bankrupt position via ADL at the mark price).
   - **Buffer empty turns the market off for good:** If a bad-debt charge empties the buffer (including on a market with no buffer), that same transaction immediately switches the market into permanent wind-down and closes the bankrupt leg cleanly without ADL. Only a bad-debt charge on that market's own leg or a signed withdrawal by its creation-time buffer authority can ever reduce the buffer.
   - **Insurance is fronting-only:** The market's insurance fund fronts winners for timing (up to its creation-time cap) and is always repaid first by losing traders or buffer charges before the payout pot refills. It is **never** directly drained to pay bad debt; its worst-case loss is any unpaid front left over if the market closes in deficit.
   - **Pro-rata cut only after wind-down:** Your profit is never haircut while a market is live. Only after the market enters wind-down and all open positions are closed do remaining unpaid winners share the market's payout pot **pro-rata** (everyone takes the exact same percentage cut).

**Formal waterfall & module-linkage proofs (all sequences, plus Mainnet & frozen-bytecode lifts in [`Composition.lean`](Percolator/Verify/Composition.lean)):**
- [`buffer_law_only_auth_or_own_market_shortfall`](Percolator/Verify/Promises.lean#L3518) — a market's buffer falls only on a signed withdrawal by its buffer authority, an orphan sweep at resolution when no authority was set, or a bad-debt charge `min(shortfall, buffer)` on that market's own leg (emptying the buffer flips permanent wind-down); every other market's buffer is untouched.
- [`front_counter_exact_until_resolution_trace`](Percolator/Verify/Promises.lean#L3564) — exact wrapping-counter conservation (`insFronted + cumRepaid = cumFronted`) on every live or winding-down market across all transaction sequences.
- [`bankruptcy_waterfall_end_to_end_promise`](Percolator/Verify/Promises.lean#L3610) — unified waterfall theorem combining 5-bucket vault conservation, the per-market buffer law, `PotMutex` (insurance repaid before the payout pot refills), fronting-only insurance cap, exact wrapping front counters, and pro-rata settlement.
- [`proofD_calleeLinked_core_and_insurance_unconditional_cash_floor`](Percolator/Verify/ProofD_CalleeLinkedModules.lean#L2299) — end-to-end callee-linked joint Core + `InsuranceModule` trace proof via `LeanSVM.Verify.CalleeLink`, discharging `CoreInsDepositCpiContract` & `CoreInsWithdrawCpiContract` directly from compiled `Percolator.Program.dispatch` Ops `8`/`9` (zero assumed CPI contracts).

---

## What a trader gets

### 1. Your money is where the exchange says it is.
- **Promise:** Every dollar on the books (collateral, insurance, payout pots, rewards, and market buffers) sits in one token vault that no key controls.
- **Example:** You deposit $10,000 and do nothing; whatever anyone else does, your balance never goes down.
- **Catch:** Unsolicited token transfers sent straight to the vault outside an exchange deposit can leave extra uncounted tokens there, never a shortage.
- **Theorem & status:** [`deposit_credited_and_vault_solvent`](Percolator/Verify/Promises.lean#L2212) — **All sequences** (proven from a valid initialized exchange state, assuming SHA-256 second-preimage resistance for the vault address).

### 2. Only you can move your money or trade for you.
- **Promise:** Nobody else can withdraw from your account, trade from it, close it, or change who owns it. Without your signature, exactly six things can happen to it:
  - someone deposits into it;
  - your profit or loss is settled at the current mark price;
  - a position is liquidated because it fell below maintenance margin;
  - a position is reduced by ADL because a trader on the other side went bankrupt, and removed if ADL took all of it;
  - a position is closed after the market's oracle has died or its buffer emptied and the exit window has passed;
  - you are paid out when a closed market is settled.
  If you have opted in to a market-maker program as a liquidity provider, it can also fill you, within the cost limits in item 4.
- **Example:** You hold $5,000 in an account with no market-maker opt-in and sign nothing; no counterparty or operator can pull funds out or open a trade on your account.
- **Catch:** Once you opt in to a market-maker program, it can fill your account up to the exchange's fee, spread, and margin limits without another signature from you.
- **Theorem & status:** [`only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean#L2339), [`account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean#L3097) — **All sequences**.

### 3. You open a long against a market maker.
- **Promise:** The market maker is only the other side of the trade. After the fill they cannot close your long, shrink it, change its entry price, raise your fee or margin, or stop you withdrawing collateral above your initial margin.
- **Example:** You buy 1 BTC at $60,000 with $6,000 of collateral. The market maker would like you out. Their only tool is the one everyone has: the price has to move against you until you are below maintenance margin.
- **Catch:** If the market maker also runs that market's oracle, they can move the price, at most by the speed limit each slot.
- **Theorem & status:** [`only_you_or_your_opted_in_matcher_can_trade`](Percolator/Verify/Promises.lean#L2339), [`market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean#L3043), [`withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean#L2265) — **All sequences** for counterparty isolation and frozen market rules; **one transaction** for withdrawal (assuming block inclusion and fresh account preconditions).

### 4. What a trade can cost you.
- **Promise:** The fee, at the rate set when the market was created and never changed, and the gap between your fill price and the mark price. When you open, the fill must be within the opening spread band of the mark (`min(8 × maxMoveBps, imBps - mmBps)`, so slow-oracle markets still leave room for market-maker spreads). This limits how far an opening fill can deviate from the mark; it does not constrain transaction ordering. Any loss you already carry on that position is settled at the same time. Nothing else leaves your account.
- **Example:** Fee 0.05%, you buy $60,000 of BTC at a fill $30 above mark: you pay $30 fee and $30 spread.
- **Catch:** On a fill through a market-maker program you opted into, the all-sequences trace statement bounds fees, spreads, and margin checks, while exact user-signed instruction-data `limitPrice` enforcement (`buy: exec ≤ limit`, `sell: limit ≤ exec`) is proven directly on compiled `Op 11` & `Op 23`.
- **Theorem & status:** Signed-trade and matcher-trade clauses of [`BoundedEventValid`](Percolator/Verify/Spec.lean#L1739) (via [`account_balance_ledger_exact_and_bounded`](Percolator/Verify/Promises.lean#L3097)) — **All sequences**; [`proofA_op11_op23_user_limit_price_exact`](Percolator/Verify/ProofA_ExactRules.lean#L409) & [`T7T8.issue20_openSpreadCapBps_bounds`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean#L347) — **Compiled `Op 11`/`Op 23` exact user limit price & opening spread band** (exercised by [`boring_53_issue20_k200_spread_decoupling`](svm-runner/src/boring_tests.rs#L10348)).

### 5. What holding a position can cost you.
- **Promise:** Only the price moving against you, and funding. The mark price can move at most the speed limit per slot, and half that on back-to-back slots. Funding is capped at a rate set when the market was created and never changed. Fees, margins, the speed limit, and the oracle key can never be changed.
- **Example:** Speed limit 0.75%. On a $60,000 long, the most you can lose to a mark move in one slot is $450.
- **Catch:** The speed limit caps how fast the mark price moves per slot, not whether the oracle reports true external spot; an empty market with zero open interest snaps directly to a new price; and on a reduced side (`oi < rawBasis`) after a covered bankruptcy, per-tick integer rounding dust is at most `1 / (POS_SCALE * K_SCALE)` (`10,000×` smaller via `K_SCALE = 10_000`).
- **Theorem & status:** [`price_speed_limit_and_survival`](Percolator/Verify/Promises.lean#L2471), [`trade_fee_and_funding_bounded`](Percolator/Verify/Promises.lean#L2395), [`market_rules_frozen_no_admin`](Percolator/Verify/Promises.lean#L3043) — **All sequences**; [`proofA_op4_oracle_direction_chain_exact`](Percolator/Verify/ProofA_ExactRules.lean#L609) (exact chain-level direction & built-in funding linkage via [`T5.op4_updateOracle_exact_k_direction_and_funding`](Percolator/Verify/T5OracleAuth.lean#L3353)), [`proofA_op2_createMarket_exports_margin_rules`](Percolator/Verify/ProofA_ExactRules.lean#L775) + [`proofA_creation_rules_imply_five_move_keeper_window`](Percolator/Verify/ProofA_ExactRules.lean#L906), and `K = 72/90/145/200`-slot censorship survival ([`T7BlackoutAndT8AmmEdge.lean`](Percolator/Verify/T7BlackoutAndT8AmmEdge.lean#L303)).

### 6. Liquidation.
- **Promise:** A position can be liquidated only when it is below maintenance margin. The fee is capped at the rate set when the market was created and never changed. Your other positions are not touched.
- **Example:** Your BTC long requires $3,000 of maintenance margin and your account holds $3,200 backing it; nobody can liquidate it, and if a move pushes you below $3,000, the liquidation fee stays within the market's cap while your other positions remain untouched.
- **Catch:** Collateral above maintenance margin backs all your positions, so a loss on one can leave another with no cushion.
- **Theorem & status:** [`liquidation_only_below_mm_with_capped_fee`](Percolator/Verify/Promises.lean#L2630) (**All sequences** for other positions untouched and bounded collateral impact) + [`proofA_op12_healthy_cannot_liquidate`](Percolator/Verify/ProofA_ExactRules.lean#L373) & [`proofA_op12_liquidation_fee_exact`](Percolator/Verify/ProofA_ExactRules.lean#L165) (**Compiled `Op 12`** tying the exact `avail < mmReq` / shortfall trigger and gradual fee formula directly to settled leg/portfolio/market bytes).

### 7. You open a position in a hostile market.
- **Promise:** Say the market's creator runs its oracle and walks the price against you. The worst case is that you lose everything in that account except the maintenance margin locked on your other positions. Maintenance margin locked on your other markets is never touched. Free collateral is shared, and another market can take it first, so each market relies on a keeper to settle losing positions in time.
- **Example:** One account holds $10,000. A BTC long has $2,000 of maintenance margin locked, a NEWCOIN position has $1,000 locked, and $7,000 is free collateral. NEWCOIN is walked against you. You can lose the $1,000 and the $7,000. The $2,000 on BTC stays.
- **Catch:** The BTC long is then sitting exactly at maintenance margin, so the next move against it makes it liquidatable. If nobody refreshes a losing BTC position before its unsettled loss exceeds its locked maintenance margin, a trader can strip their shared free collateral through NEWCOIN first and default on BTC, charging BTC's buffer. To cap the damage at what you put into NEWCOIN, trade NEWCOIN from its own account.
- **Theorem & status:** [`two_market_isolation_E_vs_G_trace`](Percolator/Verify/ProofB_MarketIsolation.lean#L322), [`keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace`](Percolator/Verify/ProofB_MarketIsolation.lean#L629) (plus Mainnet & W4 frozen-bytecode lifts [`mainnet_keeper_hypothesis_isolation_E_vs_G_trace`](Percolator/Verify/ProofB_MarketIsolation.lean#L698), [`mainnet_frozen_loaderLinked_keeper_hypothesis_isolation_E_vs_G_trace`](Percolator/Verify/ProofB_MarketIsolation.lean#L713)), refresh and liquidation clauses of [`BoundedEventValid`](Percolator/Verify/Spec.lean#L1739), and [`cross_market_rug_isolation`](Percolator/Verify/Promises.lean#L2555) — **All sequences** (explicit two-market `mktE ≠ mktG` isolation; under the pure `mktG`-only keeper hypothesis `loss ≤ posPnl + lockedMm` on every `mktG` settlement, `mktG` has `0` shortfall, `0` buffer charges & non-decreasing buffer, `0` ADL dilution, and never enters wind-down by a bad-debt buffer charge). Exercised by [`boring_50_change4_cross_market_default_blocked_by_keeper_refresh`](svm-runner/src/boring_tests.rs#L10345) and [`boring_51_change4_keeper_refresh_window_4_5_vs_6_7_moves`](svm-runner/src/boring_tests.rs#L10346).

### 8. Getting paid when you win.
- **Promise:** Your profit is never haircut while your market is live. It is paid from what that market's losers pay in (or from its bad-debt buffer), and if losers have not settled yet you wait or the market's insurance fund fronts you early up to its creation-time cap — with fronted insurance always repaid first before a single dollar enters the payout pot. Only if a bad-debt charge empties the market's buffer is the market turned off for good, and only then can unpaid profit be cut, pro-rata.
- **Example:** You win $500 while the market's payout pot holds $200 and insurance fronting is off; you wait for $300 of losing positions to settle. If a loser goes bankrupt owing $300 and the market's buffer holds $1,000, the buffer pays the $300 and you stay paid in full while the market keeps trading. If a larger bankruptcy empties the buffer leaving $400 total for $500 of winner claims, the market turns off for good and every unpaid winner takes the same 20% cut ($0.80 on the dollar).
- **Catch:** Insurance fronting stops once a market enters wind-down; after `ResolveMarket`, `ClaimResolved` pays everyone at the exact frozen ratio `resolvedNum / resolvedDen`, while flat-market wind-down `RefreshLeg` uses a running floor ratio that leaves sub-cent integer dust in favor of later claimants.
- **Theorem & status:** [`winnings_paid_prorata_no_queue_jumping`](Percolator/Verify/Promises.lean#L2825), [`pot_mutex_insurance_waits_for_losers_trace`](Percolator/Verify/Promises.lean#L3477), [`buffer_law_only_auth_or_own_market_shortfall`](Percolator/Verify/Promises.lean#L3518), [`front_counter_exact_until_resolution_trace`](Percolator/Verify/Promises.lean#L3564), [`bankruptcy_waterfall_end_to_end_promise`](Percolator/Verify/Promises.lean#L3610) — **All sequences**; [`proofA_settle_exact_gain_credited_k_scale`](Percolator/Verify/ProofA_ExactRules.lean#L478) & [`proofA_healthy_market_full_pot_pays_exact_claim`](Percolator/Verify/ProofA_ExactRules.lean#L735) — **Exact gain credited, full payout when pot covers claims, and exact senior repayment** (`T10.compiled_writeOffShortfall_buffer_charge_exact` for `min(sf, buffer)`); [`proofD_calleeLinked_core_and_insurance_unconditional_cash_floor`](Percolator/Verify/ProofD_CalleeLinkedModules.lean#L2299) — **Callee-linked Core + `InsuranceModule` joint trace**.

### 9. ADL.
- **Promise:** Your position can be reduced without your consent only when a trader on the other side of the same market goes bankrupt while the market remains live. It is reduced at the mark price, by the same proportion as everyone else on your side.
- **Example:** A long in your market goes bankrupt owing $1,000 more than their collateral and locked margin while the market's buffer covers it and stays live; your winning short is scaled down proportionally at the mark price alongside all other shorts in that market, while positions in other markets are untouched.
- **Catch:** Integer scaling rounds down to whole units relative to ideal pro-rata scaling; on a reduced side (`oi < rawBasis`), `K_SCALE = 10_000` extra decimals in `kLong`/`kShort` keep per-oracle-update rounding dust to at most `1 / (POS_SCALE * K_SCALE)` (`10,000×` smaller, while unreduced sides remain bit-for-bit exact).
- **Theorem & status:** [`adl_only_on_own_market_bankruptcy_and_value_bounded`](Percolator/Verify/Promises.lean#L2704), [`no_non_bankruptcy_adl_dilution_trace`](Percolator/Verify/Promises.lean#L2780) — **All sequences**; [`T10.change3_k_scale_unreduced_exact`](Percolator/Verify/T10Rounding.lean#L636) & [`T10.change3_k_scale_asymmetric_zero_sum`](Percolator/Verify/T10Rounding.lean#L688) (exercised by [`boring_52_change3_k_scale_eliminates_reduced_side_bleed`](svm-runner/src/boring_tests.rs#L10347)).

### 10. If the oracle dies (or the buffer empties).
- **Promise:** Anyone can start a wind-down once the oracle passes its staleness limit set at market creation, and a bad-debt charge that empties the market's buffer enters wind-down automatically in the same transaction. After the exit window, anyone can close open positions one leg at a time at the last mark, settle the market, and let you withdraw. A dead market never blocks your other markets.
- **Example:** Your market's oracle stops updating past its staleness limit (or a bankruptcy empties its buffer) while you hold $10,000 of collateral — even after a 3:1 non-exact ADL leaves a tiny dust position on one side. Once in wind-down and past the exit window, anyone closes every open leg one by one without needing any counterparty or owner signature, resolves the market, and lets you withdraw while your other markets keep operating normally.
- **Catch:** On a live market with a fresh oracle and non-empty buffer, closing an open position still requires a counterparty; exiting a dead market assumes transactions are included in blocks.
- **Theorem & status:** [`proofC_winddown_joined_progress_and_termination`](Percolator/Verify/ProofC_WindDownLiveness.lean#L1033) & [`mainnet_proofC_winddown_joined_progress_and_termination`](Percolator/Verify/ProofC_WindDownLiveness.lean#L1072) (chain-level `ChainMktSideRawSumInv` preserved across compiled permissionless `Op 13 ClearDeadLeg` via [`sideRawSumInv_preserved_by_clearDeadLeg`](Percolator/Verify/ProofC_WindDownLiveness.lean#L828), discharging `rawB ≤ rSide` automatically, terminating in `≤ activeLegs₀` txs into permissionless `Op 16 ResolveMarket` → `STATUS_RESOLVED` and constructive pro-rata `Op 17 ClaimResolved`), plus [`change1_winddown_bounded_termination_promise`](Percolator/Verify/Promises.lean#L3752), [`outage_exit_bounded_slots_and_txs`](Percolator/Verify/Promises.lean#L2885), and [`Liveness.p8_all_outage_exit_ops_constructive`](Percolator/Verify/Liveness.lean#L5446). Exercised by [`boring_45_s10_winddown_nonexact_adl_terminates`](svm-runner/src/boring_tests.rs#L10340)–[`boring_49_change2_buffer_charge_repays_front_and_orphan_sweep`](svm-runner/src/boring_tests.rs#L10344).

### 11. Withdrawing.
- **Promise:** If you are above initial margin after the withdrawal, one transaction signed by you gets the money out. A stalled oracle does not block it.
- **Example:** Your portfolio holds $8,000 of collateral against $5,000 of initial margin; a single transaction signed by you withdraws $3,000 directly to your token account even if one market's oracle is stalled.
- **Catch:** Your withdrawal transaction must refresh any active non-bankrupt positions in the same slot and be included in a block.
- **Theorem & status:** [`withdraw_above_im_in_one_tx`](Percolator/Verify/Promises.lean#L2265) — **One transaction**, given block inclusion and the [`ChainWithdrawReady`](Percolator/Verify/Liveness.lean#L2102) preconditions (active legs refreshed in `c.slot` with `bankruptMark = 0`, valid quote mint/vault/destination token accounts, and sufficient vault/capital balances).

---

## What each sentence rests on

"All sequences" means the theorem covers every sequence of transactions by anyone. "One instruction" means it is proven for that instruction, but the all-sequences promise does not say it yet. Theorems are in [`Percolator/Verify/Promises.lean`](Percolator/Verify/Promises.lean) unless noted.

| # | Sentence | Theorem | Status |
|---|---|---|---|
| 1 | Books are backed (5 buckets); idle balance never falls | `deposit_credited_and_vault_solvent` | All sequences |
| 2 | No unsigned withdrawal, trade or close; the six events | `only_you_or_your_opted_in_matcher_can_trade`, `account_balance_ledger_exact_and_bounded` | All sequences |
| 3 | Counterparty cannot alter your position or terms, or block a withdrawal | the two above, `market_rules_frozen_no_admin`, `withdraw_above_im_in_one_tx` | All sequences, except the withdrawal, which is proven for one transaction |
| 4 | A trade costs fee plus spread, within `openCapBps = min(8 × maxMoveBps, imBps - mmBps)` and your signed `limitPrice` | `BoundedEventValid` (`Spec.lean`), `proofA_op11_op23_user_limit_price_exact` (`ProofA_ExactRules.lean`), `T7T8.issue20_openSpreadCapBps_bounds` | All sequences for fee, opening spread band & margin checks; compiled `Op 11`/`Op 23` exact user `limitPrice` enforcement (`boring_53`) |
| 5 | Speed limit, funding cap, frozen rules, creation-rule 5-move keeper window, `K=72/90/145/200` survival | `price_speed_limit_and_survival`, `trade_fee_and_funding_bounded`, `market_rules_frozen_no_admin`, `proofA_op4_oracle_direction_chain_exact`, `proofA_op2_createMarket_exports_margin_rules`, `proofA_creation_rules_imply_five_move_keeper_window` (`ProofA_ExactRules.lean`), `T7T8.bounty5_k*` | All sequences for move magnitude & frozen rules; compiled chain-level direction, funding linkage, creation-rule 5-move keeper window & `K=72/90/145/200` survival |
| 6 | Liquidated only below maintenance; exact gradual fee cap; other positions untouched | `liquidation_only_below_mm_with_capped_fee`, `proofA_op12_healthy_cannot_liquidate`, `proofA_op12_liquidation_fee_exact` (`ProofA_ExactRules.lean`) | All sequences for other positions untouched & bounded impact; compiled `Op 12` exact byte-linked below-MM trigger & gradual fee formula |
| 7 | Other positions keep their locked maintenance margin; under each market's keeper hypothesis (`loss ≤ posPnl + lockedMm`), 0 bad debt, 0 buffer charges, 0 ADL, and no bad-debt buffer-charge wind-down | `two_market_isolation_E_vs_G_trace`, `keeper_hypothesis_zero_bad_debt_zero_buffer_charge_zero_adl_trace` (`ProofB_MarketIsolation.lean`), refresh and liquidation clauses of `BoundedEventValid`, `cross_market_rug_isolation` | All sequences (explicit `mktE ≠ mktG` isolation + pure `mktG`-only keeper-hypothesis corollary, plus Mainnet & W4 frozen-bytecode lifts; regression probes `boring_50`–`boring_51`) |
| 8 | Never haircut while live; exact `K_SCALE=10_000` gain credited & full payout when pot covers claims; buffer pays bad debt first & empties into wind-down; callee-linked `InsuranceModule` cash floor | `bankruptcy_waterfall_end_to_end_promise`, `buffer_law_only_auth_or_own_market_shortfall`, `front_counter_exact_until_resolution_trace`, `winnings_paid_prorata_no_queue_jumping`, `pot_mutex_insurance_waits_for_losers_trace`, `proofA_settle_exact_gain_credited_k_scale`, `proofA_healthy_market_full_pot_pays_exact_claim` (`ProofA_ExactRules.lean`), `proofD_calleeLinked_core_and_insurance_unconditional_cash_floor` (`ProofD_CalleeLinkedModules.lean`) | All sequences for 5-bucket conservation, buffer isolation & death on zero, exact front counters, `PotMutex`, pro-rata ceiling & callee-linked Core + `InsuranceModule` joint trace (0 assumed `CoreIns*CpiContract`); compiled exact gain, full-pot payout, senior repayment & `min(sf, buffer)` charge |
| 9 | ADL only on a bankruptcy in your market, pro-rata; `K_SCALE = 10_000` eliminates reduced-side rounding bleed | `adl_only_on_own_market_bankruptcy_and_value_bounded`, `no_non_bankruptcy_adl_dilution_trace`, `T10.change3_k_scale_unreduced_exact`, `T10.change3_k_scale_asymmetric_zero_sum` | All sequences + compiled `K_SCALE = 10_000` unreduced exactness & asymmetric zero-sum (`boring_52`) |
| 10 | Exit after oracle death or buffer depletion finishes in `≤ activeLegs₀` permissionless `Op 13` steps into `Op 16`/`Op 17` | `proofC_winddown_joined_progress_and_termination`, `mainnet_proofC_winddown_joined_progress_and_termination`, `sideRawSumInv_preserved_by_clearDeadLeg` (`ProofC_WindDownLiveness.lean`), `change1_winddown_bounded_termination_promise`, `outage_exit_bounded_slots_and_txs` | **Joined whole-trace proof (including Mainnet + W4 frozen `ProgramLoaderLinkedTrace`).** `ChainMktSideRawSumInv` automatically discharges `rawB ≤ rSide` across every permissionless `Op 13 ClearDeadLeg` tx until `activeLegs = rawBasis = oi = 0`, enabling `Op 16 ResolveMarket` & `Op 17 ClaimResolved` (`boring_45`–`boring_49`) |
| 11 | One-transaction withdrawal | `withdraw_above_im_in_one_tx` | One transaction, given block inclusion and `ChainWithdrawReady` (same-slot leg freshness with `bankruptMark = 0`, valid mint/vault/destination token accounts, and post-withdrawal collateral `≥ totalIm`) |
