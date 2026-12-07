# Robust Restaking Networks (`arXiv:2407.21785`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Naveen Durvasula and Tim Roughgarden, *Robust Restaking Networks* (`arXiv:2407.21785`), covering all 18 formal claims, lemmas, corollaries, and theorems from Sections 2–8 and Appendix A under standard Lean axioms.

## Source & Attribution

- **Title**: *Robust Restaking Networks*
- **Author(s)**: Naveen Durvasula, Tim Roughgarden
- **Copyright**: Copyright © 2024 Naveen Durvasula, Tim Roughgarden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21785 (`arXiv:2407.21785v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2407_21785` and are re-exported by [Papers/arxiv_2407_21785.lean](Papers/arxiv_2407_21785/):

- [Defs.lean](Papers/arxiv_2407_21785/Defs.lean) — `RestakingGraph`, stake/profit totals, service and validator neighborhoods, validator deletion `G ↘ D`, profit scaling, attacking coalitions, valid attacks, security, `γ`-slack security, global EigenLayer conditions, valid cascades, global worst-case stake loss (`worstCaseLoss` and `literalWorstCaseLoss`), and cascade reference depth (`HasReferenceDepth`).
- [LocalDefs.lean](Papers/arxiv_2407_21785/LocalDefs.lean) — exclusive validators `Γ(C)`, local shock sets `𝔻_ψ(C, G)`, `C`-local variants, local security conditions, stable attacks and stable cascades, local worst-case stake loss (both valid-cascade and stable-cascade versions), `C`-attack headers and literal `Γ(X)` attack headers, effective thresholds `α'_s`, and the local EigenLayer condition.
- [GlobalSecurity.lean](Papers/arxiv_2407_21785/GlobalSecurity.lean) — Claim `claim:EL`, Lemma `lem:acombine`, Corollary `cor:combine`, Theorem `thm:slack`, Corollary `cor:ELslack`, Theorem `thm:gn`, and Theorem `thm:noslack`.
- [LocalImpossibility.lean](Papers/arxiv_2407_21785/LocalImpossibility.lean) — Theorem `thm:localimpossible` and the non-closure claim for stable attack cascades.
- [LocalSecurity.lean](Papers/arxiv_2407_21785/LocalSecurity.lean) — Claims `claim:stubalance` and `claim:istub`, Theorem `thm:local`, Corollary `cor:local`, Corollary `cor:localtight`, and Theorem `thm:globalinsufficient`.
- [LongCascades.lean](Papers/arxiv_2407_21785/LongCascades.lean) — Theorem `thm:length` (cascade length upper bound in terms of reference depth and multiplicative slack).
- [BoundedRatioLowerBound.lean](Papers/arxiv_2407_21785/BoundedRatioLowerBound.lean) — explicit connected cyclic construction `boundedRatioGraph`, Claim `clm:proper`, Theorem `thm:localtight2`, and unconditional non-degenerate joint-hypothesis witnesses (`nonvacuity_global_and_local_robust_security`, `nonvacuity_cascade_length`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_21785` |
| :--- | :--- |
| Claim `claim:EL` (`main.tex:608-616`) | `eigenLayer_secure` (with counterexample `eigenLayer_not_secure_of_zero_serviceStake`) |
| Lemma `lem:acombine` (`main.tex:638-653`) | `isAttackingCoalition_union_of_deleteValidators` |
| Corollary `cor:combine` (`main.tex:654-663`) | `isValidAttack_of_isValidCascade`, `isAttackingCoalition_of_isValidCascade` |
| Theorem `thm:slack` (`main.tex:671-694`) | `literalWorstCaseLoss_lt_of_isGammaSlackSecure`, `worstCaseLoss_lt_of_isGammaSlackSecure` |
| Corollary `cor:ELslack` (`main.tex:697-706`) | `literalWorstCaseLoss_lt_of_satisfiesEigenLayerSlack`, `worstCaseLoss_lt_of_satisfiesEigenLayerSlack` |
| Theorem `thm:gn` (`main.tex:713-723`) | `exists_eigenLayer_worstCaseLoss_eq_one` (with `not_exists_literalWorstCaseLoss_eq_one_for_ge`, `exists_eigenLayer_literalWorstCaseLoss_gt_one`) |
| Theorem `thm:noslack` (`main.tex:727-779`) | `exists_eigenLayerSlack_worstCaseLoss_ge` |
| Theorem `thm:localimpossible` (`main.tex:819-829`) | `exists_localVariant_localWorstCaseLoss_eq_one` |
| Claim (`main.tex:843-849`) | `exists_stableCascade_union_not_stable` |
| Theorem `thm:local` (`main.tex:861-926`) | `literalStableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack`, `stableLocalWorstCaseLoss_lt_of_cAttackHeaderSlack`, `cAttackHeaderSlack_isLocalSecurityCondition`, `literalStableLocalWorstCaseLoss_lt_of_literalAttackHeaderSlack` |
| Claim `claim:stubalance` (`main.tex:880-893`) | `stableCascade_exclusiveStake_lt_residualProfit` (with `stableCascade_exclusiveStake_not_lt_when_empty`) |
| Claim `claim:istub` (`main.tex:895-914`) | `stableCascade_residual_isCAttackHeader` |
| Corollary `cor:local` (`main.tex:932-944`) | `literalStableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer`, `stableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer` (with `satisfiesLocalEigenLayer_not_robust_of_nonpos_effectiveAlpha`) |
| Corollary `cor:localtight` (`main.tex:950-959`) | `exists_localEigenLayer_stableLocalWorstCaseLoss_ge` |
| Theorem `thm:globalinsufficient` (`main.tex:961-980`) | `exists_eigenLayerSlack_stableLocalWorstCaseLoss_zero_eq_one` |
| Theorem `thm:length` (`main.tex:992-1040`) | `cascade_length_lt_of_isGammaSlackSecure`, `cascade_length_lt_of_last_nonempty`, `cascade_length_lt_of_forall_nonempty` (with `cascade_length_bound_false_of_empty_final_validators`) |
| Theorem `thm:localtight2` (`main.tex:1064-1111`) | `exists_boundedRatio_eigenLayer_worstCaseLoss_eq_one` |
| Claim `clm:proper` (`main.tex:1077-1094`) | `boundedRatioGraph_proper_coalition_stake_ge` (with `boundedRatioGraph_empty_coalition_violates_margin`) |

## Formalization Notes

Every discrepancy noted below refers to the compiled text of `arXiv:2407.21785` (`main.tex`) and is accompanied by both a compiling counterexample theorem under standard Lean axioms and the sharp repaired statement (with all downstream results proved in full).

1. **Worst-case stake loss formula (`eq:multiplier` at `main.tex:629`, local analogs at `main.tex:801,839`, and `main.tex:632,714,717,1069`)**:
   - The literal displayed formula `R_ψ^{lit}(G) = ψ + max_{D ∈ 𝔻_ψ(G)} max_{c ∈ 𝒞(G ↘ D)} σ_{⋃ B_t} / σ_V` adds the shock budget `ψ` rather than the actual initial shock fraction `σ_D / σ_V` (without capping at `1`). Because `max_{D, c} σ_{⋃ B_t} / σ_V` is nondecreasing in `ψ`, `R_ψ^{lit}(G)` is strictly increasing in `ψ ≥ 0` and can exceed `1`; consequently, no finite restaking graph satisfies `R_ψ^{lit}(G) = 1` for all `ψ ≥ ε` (`not_exists_literalWorstCaseLoss_eq_one_for_ge`), and the two-validator graph in `thm:gn` satisfies `R_ψ^{lit}(G) > 1` for every `ψ > ε` (`exists_eigenLayer_literalWorstCaseLoss_gt_one`).
   - Using the actual total lost-stake fraction `worstCaseLoss G ψ = max_{D ∈ 𝔻_ψ(G)} max_{c ∈ 𝒞(G ↘ D)} (σ_D + σ_{⋃ B_t}) / σ_V` (which matches `main.tex:632,717,722,776,1096` and satisfies `worstCaseLoss G ψ ≤ min 1 (literalWorstCaseLoss G ψ) ≤ literalWorstCaseLoss G ψ`), all upper bounds (`thm:slack`, `cor:ELslack`, `thm:local`, `cor:local`) are proved for the stronger `literal*WorstCaseLoss` (hence also `worstCaseLoss`), while all lower bounds (`thm:gn`, `thm:noslack`, `thm:localimpossible`, `cor:localtight`, `thm:globalinsufficient`, `thm:localtight2`) are proved for `worstCaseLoss` (and `min 1 (literal*WorstCaseLoss) = 1` in `thm:gn` and `thm:localtight2`).

2. **Positive restaked stake per service in EigenLayer conditions (`claim:EL` at `main.tex:608-613`, `cor:ELslack` at `main.tex:697-701`)**:
   - If a service `s` has no supporting validators (`N_G({s}) = ∅`) and `π_s > 0`, then `s` never appears in any sum `∑_{s ∈ N_G({v})}` in `eq:EL` (so `eq:EL` holds vacuously without division by zero), yet `({s}, ∅)` is a valid attack (`eigenLayer_not_secure_of_zero_serviceStake`).
   - Adding the natural well-posedness hypothesis `∀ s ∈ G.services, 0 < G.serviceStake s` makes `eigenLayer_secure` and `cor:ELslack` hold cleanly.

3. **Non-emptiness condition in Claim `claim:stubalance` (`main.tex:880-893`)**:
   - In the proof of `thm:local`, `eq:876` omits `∩ N_G({s})` on the left-hand side while the text immediately below (`main.tex:878`) clarifies that `A'_t` is the maximal subset of `A_t` such that `(A'_t, B_t \ L_t)` is an attacking coalition on `G ↘ (⋃_{i < t} B_i ∪ D)`.
   - If a stable cascade on `G ↘ D` uses no validators in `Γ(C)` (i.e. `⋃_t B_t ∩ Γ(C) = ∅`), then `A_t \ A'_t = ∅` and both sides of `claim:stubalance` vanish, so strict `<` fails (`stableCascade_exclusiveStake_not_lt_when_empty`). Requiring `(cascadeValidators c ∩ G.exclusiveValidators C).Nonempty` yields the sharp strict inequality (`stableCascade_exclusiveStake_lt_residualProfit`), and `thm:local` itself holds unconditionally without extra assumptions (since the empty case has zero cascade stake loss in `Γ(C)`).

4. **Coalition parameter `Γ(C)` vs. `Γ(X)` in attack headers (`main.tex:855-859` vs. `main.tex:489-492,504,896,907-913,925,939,943`)**:
   - The standalone definition at `main.tex:855-859` writes `Y ⊆ Γ(X)` and `B ∩ Γ(X) = ∅`, whereas the introduction (`main.tex:489-492,504`), `claim:istub` (`main.tex:896-913`), the locality argument (`main.tex:925`), and `cor:local` (`main.tex:939,943`) all use `C`-attack headers (`Y ⊆ Γ(C)`, `B ∩ Γ(C) = ∅`). As witnessed by `localEigenLayer_not_implies_literalAttackHeaderSlack`, `cor:local` with `C = S` implies the `C`-attack-header slack condition (`IsCAttackHeaderSlack`) but not the stricter `Γ(X)` condition.
   - We prove `claim:istub`, `thm:local`, and `cor:local` using `IsCAttackHeader` (which also specializes to global `γ`-slack at `C = S`), and deduce the literal `Γ(X)` version of `thm:local` as an immediate corollary (`literalStableLocalWorstCaseLoss_lt_of_literalAttackHeaderSlack`).

5. **Positivity of effective threshold `α'_s > 0` in Corollary `cor:local` (`main.tex:932-944`)**:
   - When `α'_s = α_s - σ_{N_G({s}) \ Γ(C)} / σ_{N_G({s})} < 0`, every denominator in `eq:ELlocal` is nonzero and `eq:ELlocal` holds because the left-hand side is negative, yet a shock removing shared validators outside `Γ(C)` leaves a stable attack destroying all stake in `Γ(C)` (`satisfiesLocalEigenLayer_not_robust_of_nonpos_effectiveAlpha`).
   - Adding `∀ s ∈ C, 0 < G.effectiveAlpha C s` (alongside `∀ s ∈ C, 0 < G.serviceStake s`) repairs Corollary `cor:local` completely (`literalStableLocalWorstCaseLoss_lt_of_satisfiesLocalEigenLayer`).

6. **Nonempty final validator block in Theorem `thm:length` (`main.tex:992-1040`) and nonempty coalition in Claim `clm:proper` (`main.tex:1077-1094`)**:
   - In `thm:length`, if the final attack block `B'_{\lceil T/k \rceil}` has empty validator set (e.g. `B_T = ∅` after an initial shock removes all validators of `A_T`), the base case `σ_{B'_{\lceil T/k \rceil}} ≥ ε` fails and the bound `T < k (1 + log_{1 + γ}(ψ σ_V / (ε γ)))` fails (`cascade_length_bound_false_of_empty_final_validators`, giving `1 < 1`). Requiring that the final `k`-block (or the last step `B_T`, or every step `B_t`) be nonempty yields the exact bound (`cascade_length_lt_of_isGammaSlackSecure`, `cascade_length_lt_of_last_nonempty`, `cascade_length_lt_of_forall_nonempty`).
   - In `clm:proper`, the empty attacking coalition `(∅, ∅)` satisfies `(∅, ∅) ≠ (S, V)` yet has `σ_∅ = 0 < 1 = π_∅ + 1` (`boundedRatioGraph_empty_coalition_violates_margin`). Excluding `(A, B) = (∅, ∅)` yields `boundedRatioGraph_proper_coalition_stake_ge`, which suffices for `thm:localtight2` because `clm:proper` is applied to `(A', B' ∪ {v})` where `v ∈ B' ∪ {v}`.
