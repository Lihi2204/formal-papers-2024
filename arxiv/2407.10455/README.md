# Formalization of `arXiv:2407.10455v1`: *On collectively L-weakly compact sets of operators*

Lean 4 formalization of Eduard Emelyanov's paper *On collectively L-weakly compact sets of operators* (`arXiv:2407.10455v1`), placed inside `namespace Papers.arxiv_2407_10455` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

**Scope summary (with Case-1 repairs and Case-2 refutations)**: All definitions, sound lemmas, propositions, examples, and theorems of `arXiv:2407.10455v1` are formalized faithfully, including sharp Case-1 repairs for `Example \ref{dual-in-example}` and `Proposition \ref{collective domination}`. Four key claims in Section 2 (`Corollary \ref{CLW-MW-are-CWC}` for collectively Mwc sets, `Proposition \ref{|sigma|-totally bounded}`, `Theorem \ref{AB-S3}`, and `Theorem \ref{DF-Domi}`) do not hold as stated under all standing hypotheses and are formally refuted under standard Lean axioms (see `## Refuted Key Results` below and `## Formalization Notes`).

## Formalization Notes

All citations refer to the compiled LaTeX source `main.tex` of Eduard Emelyanov, *On collectively L-weakly compact sets of operators* (`arXiv:2407.10455v1`). Every counterexample and refutation theorem below holds strictly inside `namespace Papers.arxiv_2407_10455` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine canonical Banach-lattice carriers satisfying all standing hypotheses.

### Part I: Statement Discrepancies Amended in the Formalization

1. **`Example \ref{dual-in-example}` — norm of `T_n - T_m` (`main.tex:288`, `arXiv:2407.10455v1`)**
   - *Source text*: Claims `\|T_n - T_m\| = 2` for `n ≠ m`, where `T_n x = x_n e_1` on `ℓ¹`.
   - *Mathematical analysis*: For `n ≠ m` and `x ∈ ℓ¹`,
     $$\|(T_n - T_m) x\|_1 = \|(x_n - x_m) e_1\|_1 = |x_n - x_m| \le |x_n| + |x_m| \le \|x\|_1,$$
     and evaluating at `e_n` gives `\|(T_n - T_m) e_n\|_1 = 1`, so `\|T_n - T_m\| = 1 ≠ 2`. The non-total-boundedness of `\{T_n\}_{n=1}^\infty` still follows unchanged.
   - *Formalization*: `Papers.arxiv_2407_10455.norm_dualExampleL1Op_sub` (`= 1`), `Papers.arxiv_2407_10455.norm_dualExampleL1Op_sub_ne_two` (`≠ 2`), and `Papers.arxiv_2407_10455.not_totallyBounded_range_dualExampleL1Op` in `Papers/arxiv_2407_10455/Examples.lean`.

2. **`Example \ref{dual-in-example}` — proof of collective weak compactness of `\{T'_n\}` (`main.tex:306-309`, `arXiv:2407.10455v1`)**
   - *Source text*: Deduces collective weak compactness of `\{T'_n\}` on `ℓ^∞` from collective M-weak compactness via `Corollary \ref{CLW-MW-are-CWC}`.
   - *Mathematical analysis*: Because the general collectively Mwc implication of `Corollary \ref{CLW-MW-are-CWC}` does not hold (see Part II item 1), the statement that `\{T'_n\}` is collectively weakly compact on `ℓ^∞` is proved directly via the Eberlein–Šmulian criterion (`TauCeti.isCompact_closure_toWeakSpace_iff`) by passing to convergent coordinate subsequences or weakly null subsequences via `c₀` duality.
   - *Formalization*: `Papers.arxiv_2407_10455.isCollectivelyWeaklyCompact_range_dualExampleLInftyOp` and `Papers.arxiv_2407_10455.isCollectivelyWeaklyCompact_range_dualExampleL1Op_precomp` in `Papers/arxiv_2407_10455/Examples.lean`.

3. **`Proposition \ref{collective domination}` — omitted `A ⊆ E_+` positivity hypothesis (`main.tex:478-488`, `arXiv:2407.10455v1`)**
   - *Source text*: States that if `𝒮 ⊂ L_+(E, F)` is dominated by `\{T\}` and `T(A)` is norm totally bounded, then for each `ε > 0` there exists `u ∈ F_+` with `sup_{S ∈ 𝒮} \|(S x - u)^+\| ≤ ε` for all `x ∈ A` (citing `[AB2006, Lemma 5.12]`, which requires `A ⊆ E_+`).
   - *Counterexample to unrestricted statement*: Take `E = ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ)`, `F = ℓ²(ℕ, ℝ)`, `S(a, b) = a`, `T(a, b) = a + b`, and `A = \{(e_n, -e_n) : n ∈ ℕ\}`. Then `0 ≤ S ≤ T` in `L_+(E, F)`, `A` is norm-bounded, and `T(A) = \{0\}` is norm totally bounded, yet for every `u ∈ F_+` and `ε = 1/4` there exists `x ∈ A` with `‖(S x - u)^+‖ > 1/4`.
   - *Adjusted formulation and formalization*: Adding `A ⊆ E_+` (or total boundedness of `T(|A|)`) restores the conclusion cleanly. Formalized via counterexample `Papers.arxiv_2407_10455.collectiveDomination_lp_two_counterexample` and `Papers.arxiv_2407_10455.not_collectiveDomination_unrestricted`, and adjusted formulations `Papers.arxiv_2407_10455.isBounded_posPart_sub_of_dominated_singleton_of_nonneg`, `Papers.arxiv_2407_10455.sSup_posPart_sub_le_of_dominated_singleton_of_nonneg`, and `Papers.arxiv_2407_10455.isBounded_posPart_sub_of_dominated_singleton_abs` in `Papers/arxiv_2407_10455/DualityAndALim.lean`.

### Part II: Refuted Claims Under All Standing Hypotheses

The four claims below fail on canonical real Banach lattices under all standing hypotheses of `arXiv:2407.10455v1` (`main.tex:64-66`) and cannot be salvaged by a routine local hypothesis adjustment without changing the collective setting.

1. **`Corollary \ref{CLW-MW-are-CWC}` (collectively Mwc part, `main.tex:390-395`, `arXiv:2407.10455v1`)**
   - *Source text*: Claims that every collectively Mwc set of operators is collectively weakly compact. (The collectively Lwc statement is valid and formalized in `Papers.arxiv_2407_10455.IsCollectivelyLwc.isCollectivelyWeaklyCompact`.)
   - *Counterexample*: Set `E = Y = ℓ¹(ℕ, ℝ)` and `T_n x = x_0 e_n` (`rankOneL1Seq n`). Any disjoint sequence `(x_k)` in `ℓ¹` satisfies `x_k(0) = 0` for all but at most one index `k`, so `\{T_n\}` is collectively M-weakly compact (`Papers.arxiv_2407_10455.isCollectivelyMwc_range_rankOneL1Seq`). However, `⋃_n T_n(B_{ℓ¹})` contains the standard basis `\{e_n\}`, which is not relatively weakly compact in `ℓ¹` (`Papers.arxiv_2407_10455.not_isCollectivelyWeaklyCompact_range_rankOneL1Seq`). (In duality terms, Theorem `CLW-MW-duality` only makes `\{T'_n\}` collectively Lwc in `E'`, giving weak compactness in `E'`, whereas `{e_n}` need not lie in a weakly compact subset of `Y` when `Y` is non-reflexive; compare `Example \ref{dual-in-example}` for `{S'_n}` on `ℓ¹`.)
   - *Refutation and non-vacuity*: `Papers.arxiv_2407_10455.not_forall_isCollectivelyWeaklyCompact_of_isCollectivelyMwc` and `Papers.arxiv_2407_10455.nonvacuous_banachLattice_lp_one` in `Papers/arxiv_2407_10455/Counterexamples.lean`.

2. **`Proposition \ref{|sigma|-totally bounded}` (`main.tex:467-476`, `arXiv:2407.10455v1`)**
   - *Source text*: Claims that if `𝒮 ⊂ L_+(E, F)` is dominated by `\{T\}` and `T[0, x]` is `|σ|(F, F')`-totally bounded for all `x ∈ E_+`, then `⋃_{S ∈ 𝒮} S[0, x]` is `|σ|(F, F')`-totally bounded for all `x ∈ E_+`.
   - *Counterexample*: Take `E = ℝ`, `F = L²(DyadicGroup, haarMeasure)` (isometrically order-isomorphic to `L²([0, 1])`), `T(t) = t · 1`, and `S_k(t) = t · v_k` where `v_k = (1 + r_k) / 2` is the shifted Rademacher indicator. Then `0 ≤ S_k ≤ T` (`isDominatedBy_domCounterexample`), and `T[0, x] = \{t · 1 : 0 ≤ t ≤ x\}` is norm-compact (hence `|σ|(F, F')`-totally bounded, `isAbsWeakTotallyBounded_domCounterexampleDomOp_Icc`). However, `⋃_k S_k[0, 1]` contains `\{v_k : k ∈ ℕ\}`, and testing against the positive functional `f(g) = ∫ g dμ ∈ OrderedDual F` gives `f(|v_m - v_n|) = 1/2` for all `m ≠ n`, preventing `|σ|(F, F')`-total boundedness (`not_isAbsWeakTotallyBounded_domCounterexample_Icc_one`).
   - *Refutation and non-vacuity*: `Papers.arxiv_2407_10455.not_forall_isAbsWeakTotallyBounded_of_dominated_singleton` and `Papers.arxiv_2407_10455.nonvacuous_real_and_l2_haar_standing_hypotheses` in `Papers/arxiv_2407_10455/Counterexamples.lean`.

3. **`Theorem \ref{DF-Domi}` (`main.tex:515-521`, `arXiv:2407.10455v1`)**
   - *Source text*: Claims that if `E'` and `F` have order-continuous norms and `𝒮 ⊂ L_+(E, F)` is dominated by `\{T\}` for some `T ∈ K_+(E, F)`, then `𝒮` is collectively compact.
   - *Counterexample*: Using the same `E = ℝ`, `F = L²(DyadicGroup, haarMeasure)`, `T(t) = t · 1`, and `S_k(t) = t · v_k`, both `OrderedDual ℝ` (`hasOrderContinuousNorm_orderedDual_real`) and `L²(haarMeasure)` have order-continuous norms, and `T` is rank-one compact (`isCompactOperator_domCounterexampleDomOp`), yet `‖S_m(1) - S_n(1)‖_2 = ‖v_m - v_n‖_2 = √(1/2)` for `m ≠ n`, so `𝒮 = \{S_k\}` is not collectively compact (`not_isCollectivelyCompact_domCounterexample`).
   - *Refutation and non-vacuity*: `Papers.arxiv_2407_10455.not_forall_isCollectivelyCompact_of_dominated_compact_orderContinuous` and `Papers.arxiv_2407_10455.nonvacuous_real_and_l2_haar_standing_hypotheses` in `Papers/arxiv_2407_10455/Counterexamples.lean`.

4. **`Theorem \ref{AB-S3}` (`main.tex:503-509`, `arXiv:2407.10455v1`)**
   - *Source text*: Claims that if `𝒮 ⊂ L_+(E)` is dominated by `\{T\}` for some `T ∈ K_+(E)`, then `\{S^3 : S ∈ 𝒮\}` is collectively compact.
   - *Counterexample*: Take `E = L²(DyadicGroup, haarMeasure)`, `T(g) = (∫ g dμ) · 1`, and `S_k(g) = (∫ g dμ) · v_k`. Then `0 ≤ S_k ≤ T` (`isDominatedBy_cubeCounterexample`) and `T` is rank-one compact (`isCompactOperator_cubeCounterexampleDomOp`). Since `∫ 1 dμ = 1` and `∫ v_k dμ = 1/2`, we have `S_k^3(1) = (1/4) v_k` (`cubeCounterexampleFamilyOp_pow_three_haarOneLp`), whose pairwise `L²`-distances are `(1/4)√(1/2)` for `m ≠ n`, so `\{S_k^3 : k ∈ ℕ\}` is not collectively compact (`not_isCollectivelyCompact_cube_cubeCounterexample`).
   - *Refutation and non-vacuity*: `Papers.arxiv_2407_10455.not_forall_isCollectivelyCompact_cube_of_dominated_compact` and `Papers.arxiv_2407_10455.nonvacuous_real_and_l2_haar_standing_hypotheses` in `Papers/arxiv_2407_10455/Counterexamples.lean`.

## Source & Attribution

- **Title**: *On collectively L-weakly compact sets of operators*
- **Author(s)**: Eduard Emelyanov
- **Copyright**: Copyright © 2024 Eduard Emelyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10455 (`arXiv:2407.10455v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Four claims in Section 2 of `main.tex` (`arXiv:2407.10455v1`) do not hold under the paper's standing hypotheses and are refuted under standard Lean axioms in `Papers/arxiv_2407_10455/Counterexamples.lean` (logged in `## Formalization Notes`):

- Corollary 1 (main.tex:390) (`\label{CLW-MW-are-CWC}`, `main.tex:390-395`, `arXiv:2407.10455v1`, collectively Mwc part): refuted by `Papers.arxiv_2407_10455.not_forall_isCollectivelyWeaklyCompact_of_isCollectivelyMwc` (witnessed by `Papers.arxiv_2407_10455.isCollectivelyMwc_range_rankOneL1Seq` and `Papers.arxiv_2407_10455.not_isCollectivelyWeaklyCompact_range_rankOneL1Seq` on `ℓ¹(ℕ, ℝ)`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2407_10455.nonvacuous_banachLattice_lp_one`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted `Corollary \ref{CLW-MW-are-CWC}` Mwc part): None (`Example \ref{dual-in-example}` at `main.tex:306-309` is proved directly via Eberlein–Šmulian in `Papers.arxiv_2407_10455.isCollectivelyWeaklyCompact_range_dualExampleLInftyOp`; the collectively Lwc half holds and is proved in `Papers.arxiv_2407_10455.IsCollectivelyLwc.isCollectivelyWeaklyCompact`).

- Proposition 3 (main.tex:467) (`\label{|sigma|-totally bounded}`, `main.tex:467-476`, `arXiv:2407.10455v1`): refuted by `Papers.arxiv_2407_10455.not_forall_isAbsWeakTotallyBounded_of_dominated_singleton` (with `E = ℝ`, `F = L²(DyadicGroup, haarMeasure)`, `domCounterexampleFamilyOp`, `domCounterexampleDomOp`, `isDominatedBy_domCounterexample`, `isAbsWeakTotallyBounded_domCounterexampleDomOp_Icc`, `not_isAbsWeakTotallyBounded_domCounterexample_Icc_one`, and joint non-vacuity witness `Papers.arxiv_2407_10455.nonvacuous_real_and_l2_haar_standing_hypotheses`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted `Proposition \ref{|sigma|-totally bounded}`): `Theorem 4` (`\label{AB-S3}`, `main.tex:503-509`) and `Theorem 5` (`\label{DF-Domi}`, `main.tex:515-521`), both independently false and directly refuted below (`Theorem 6` `\label{LW-Domi}` is independent and proved in full).

- Theorem 4 (main.tex:503) (`\label{AB-S3}`, `main.tex:503-509`, `arXiv:2407.10455v1`): refuted by `Papers.arxiv_2407_10455.not_forall_isCollectivelyCompact_cube_of_dominated_compact` (with `E = L²(DyadicGroup, haarMeasure)`, `cubeCounterexampleFamilyOp`, `cubeCounterexampleDomOp`, `isDominatedBy_cubeCounterexample`, `isCompactOperator_cubeCounterexampleDomOp`, `cubeCounterexampleFamilyOp_pow_three_haarOneLp`, `not_isCollectivelyCompact_cube_cubeCounterexample`, and `Papers.arxiv_2407_10455.nonvacuous_real_and_l2_haar_standing_hypotheses`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted `Theorem \ref{AB-S3}`): None.

- Theorem 5 (main.tex:515) (`\label{DF-Domi}`, `main.tex:515-521`, `arXiv:2407.10455v1`): refuted by `Papers.arxiv_2407_10455.not_forall_isCollectivelyCompact_of_dominated_compact_orderContinuous` (with `E = ℝ`, `F = L²(DyadicGroup, haarMeasure)`, `hasOrderContinuousNorm_orderedDual_real`, `isCompactOperator_domCounterexampleDomOp`, `not_isCollectivelyCompact_domCounterexample`, and `Papers.arxiv_2407_10455.nonvacuous_real_and_l2_haar_standing_hypotheses`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted `Theorem \ref{DF-Domi}`): None.

## Module & Theorem Map

| File | Source Scope (`main.tex`) | Key Lean Declarations (`Papers.arxiv_2407_10455`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_10455.lean` | Root umbrella | Exports all five submodules |
| `Papers/arxiv_2407_10455/Defs.lean` | §1 (`64-125`), `\label{Mwc-sets}` (`340-347`), `\label{collective domination}` (`455-460`), `\label{\|sigma\|-totally bounded}` (`471`) | `pooledUnitBallImage`, `strongClosure`, `IsAlmostLimitedSet`, `IsLwcBoundedSet`, `IsRelWeaklyCompactSet`, `IsLimitedOp`, `IsAlmostLimitedOp`, `IsCollectivelyCP`, `IsCollectivelyLimited`, `IsCollectivelyAlmostLimited`, `IsCollectivelyWeaklyCompact`, `IsCollectivelyLwc`, `IsCollectivelyMwc`, `dualOpCodom`, `dualOpDom`, `IsOpLe`, `IsDominatedBy`, `IsAbsWeakTotallyBounded` |
| `Papers/arxiv_2407_10455/HullIntegralCompact.lean` | `\label{CL-prop}` (`136-152`), `\label{abs convex hull of LWS-sets}` (`158-180`), `\label{closure of LWS-sets}` (`182-208`), `\label{CLWC-prop}` (`214-226`), `\label{CLWC-int}` (`237-256`), `\label{CLWC-compact}` (`264-278`) | `IsCollectively{Limited,AlmostLimited,WeaklyCompact,Lwc}.strongClosure_absConvexHull`, `isLwcBoundedSet_iff_disjoint_closedBall_orderedDual`, `IsLwcBoundedSet.absConvexHull`, `isLwcBoundedSet_closure_iff`, `range_setIntegral_Icc_subset`, `isCollectively*_setIntegral_Icc`, `isCollectively*_intervalIntegral`, `isCollectively*_of_totallyBounded` |
| `Papers/arxiv_2407_10455/Examples.lean` | Remark (`259-261`), `\label{dual-in-example}` (`283-321`), `\label{example}` (`323-332`) | `rankOneL1Seq`, `normalizedRankOneL1Ops`, `individual_props_of_mem_normalizedRankOneL1Ops`, `not_isCollectively*`, `dualExampleL1Op`, `norm_dualExampleL1Op_sub` (`= 1`), `dualExampleLInftyOp`, `isCollectively{Limited,WeaklyCompact,Mwc}_range_dualExampleLInftyOp`, `not_isCollectivelyCompact_range_dualExampleLInftyOp`, `dualExampleC0Op`, `dualExampleC0DualOp`, `exists_pairwise_disjoint_unit_nonneg_of_hasOrderContinuousNorm_not_finite`, `example323Op`, `example323_counterexample_of_not_finite_orderContinuousPart`, `not_finite_orderContinuousPart_lp_two` |
| `Papers/arxiv_2407_10455/DualityAndALim.lean` | `\label{CLW-MW-duality}` (`353-385`), `\label{CLW-MW-are-CWC}` Lwc half (`390-401`), `\label{CCJ-collective}` (`406-449`), `\label{collective domination}` (`478-488`), `\label{LW-Domi}` (`536-562`) | `isCollectivelyLwc_iff_dualOpCodom_isCollectivelyMwc`, `isCollectivelyMwc_iff_dualOpDom_isCollectivelyLwc`, `IsCollectivelyLwc.isCollectivelyWeaklyCompact`, `IsCollectivelyLwc.isCollectivelyAlmostLimited`, `IsAlmostLimitedSet.isLwcSet_of_hasOrderContinuousNorm`, `ccj_collective_tfae`, `isBounded_posPart_sub_of_dominated_singleton_of_nonneg`, `sSup_posPart_sub_le_of_dominated_singleton_of_nonneg`, `isBounded_posPart_sub_of_dominated_singleton_abs`, `collectiveDomination_lp_two_counterexample`, `not_collectiveDomination_unrestricted`, `IsDominatedBy.{isBounded_of_isBounded,isCollectivelyLwc,isCollectivelyMwc}` |
| `Papers/arxiv_2407_10455/Counterexamples.lean` | Refutations of `\label{CLW-MW-are-CWC}` (Mwc), `\label{DF-Domi}` | `isCollectivelyMwc_range_rankOneL1Seq`, `not_forall_isCollectivelyWeaklyCompact_of_isCollectivelyMwc`, `nonvacuous_banachLattice_lp_one`, `not_forall_isAbsWeakTotallyBounded_of_dominated_singleton`, `not_forall_isCollectivelyCompact_of_dominated_compact_orderContinuous`, `not_forall_isCollectivelyCompact_cube_of_dominated_compact`, `nonvacuous_real_and_l2_haar_standing_hypotheses` |

## Upstream Carriers

- Canonical carriers reused from `Mathlib`, `TauCeti`, and `PaperLib`:
  - `PaperLib.Analysis.BanachLatticeOperators.{Lwc,BurkinshawDodds,LimitedSets,PhillipsLemma}` (`IsLwcSet`, `IsLwcOp`, `orderContinuousPart`, `burkinshaw_dodds`, `IsLimited`, `lp.phillips_lemma`)
  - `PaperLib.Analysis.Normed.BanachLattice.{OrderedCone,OrderedDual,OrderContinuity,OrderContinuityExamples,BandProjection,DisjointSequence,LpOrder}` (`IsPositiveLinearMap`, `OrderedDual`, `HasOrderContinuousNorm`)
  - `PaperLib.Analysis.NormedSpace.WeakCompactHull` (`isCompact_closure_toWeakSpace_absConvexHull`)
  - `PaperLib.Analysis.Spectral.CollectivelyCompact` (`ContinuousLinearMap.IsCollectivelyCompact`)
  - `PaperLib.Analysis.WalshFourier.Basis` (`DyadicGroup`, `haarMeasure`, `rademacher`, `walsh`)
  - `TauCeti.Analysis.Normed.Lp.Dual` (`lp.dualEquiv`), `TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual` (`ZeroAtInftyContinuousMap.dualEquiv`), `TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic`, `TauCeti.Analysis.Normed.Module.WeakSpace.*`, `TauCeti.MeasureTheory.Function.Lp.Order`

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_10455' \
  'Papers.arxiv_2407_10455.Defs' \
  'Papers.arxiv_2407_10455.HullIntegralCompact' \
  'Papers.arxiv_2407_10455.Examples' \
  'Papers.arxiv_2407_10455.DualityAndALim' \
  'Papers.arxiv_2407_10455.Counterexamples'
lake exe axioms --module 'Papers.arxiv_2407_10455'
```
