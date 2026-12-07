# `arxiv-2405.17574`: Gluing-Orbit Property, Local Stable/Unstable Sets, and Induced Dynamics on Hyperspace

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Mayara Antunes, Bernardo Carvalho, Welington Cordeiro, and José Cueto,
> *Gluing-orbit property, local stable/unstable sets, and induced dynamics on hyperspace*,
> `arXiv:2405.17574` (`subm_arxiv.tex`).

## Formalization Notes

Source file: `subm_arxiv.tex` (*Gluing-orbit property, local
stable/unstable sets, and induced dynamics on hyperspace* by Mayara Antunes, Bernardo Carvalho,
Welington Cordeiro, and José Cueto).

Every boundary hypothesis added beyond the literal sentence of a `.tex` statement is justified
below with a compiling Lean disproof in
`Papers/arxiv-2405.17574/LocalStablePerfect.lean`.

---

### 1. Empty-space boundary `[Nonempty X]` in Theorem 2.10

1. **Exact source location**: `subm_arxiv.tex`, lines 416–424 (Theorem 2.10).
2. **Mathematical counterexample**: In dynamical systems literature, compact metric phase spaces are
   tacitly assumed nonempty, whereas Lean's `CompactSpace X` and `MetricSpace X` admit `X = Empty`.
   On `Empty`, `id : Empty → Empty` is continuous and vacuously satisfies `HasGluingOrbit`,
   `IsMinimalMap`, `Equicontinuous`, and `IsUniformlyRigid`, whereas topological entropy of the
   empty set is `Dynamics.coverEntropy id Set.univ = ⊥` (`-∞` in `EReal`, since the minimal
   cardinality of an open subcover of `∅` is `0` and `log 0 = -∞`), which is nonzero (`⊥ ≠ 0`).
   Note that equivalences `(2) ↔ (3) ↔ (4)` (`isMinimalMap_iff_equicontinuous`,
   `isMinimalMap_iff_isUniformlyRigid`, `equicontinuous_iff_isUniformlyRigid`), Theorem 2.16
   (`isSensitive_of_pos_coverEntropy`), and Theorem 2.17
   (`minimal_and_equicontinuous_or_isSensitive`) hold unconditionally without `[Nonempty X]`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2405_17574.empty_counterexample_sun_zero_entropy_tfae` in
   `Papers/arxiv_2405_17574/LocalStablePerfect.lean`.
4. **Sharp amended theorem**: `Dynamics.HasGluingOrbit.zero_entropy_tfae` (and its `[Nonempty X]`
   zero-entropy `↔` corollaries) in `PaperLib/Dynamics/Topological/SunDichotomy.lean`.

---

### 2. Empty-space boundary `[Nonempty X]` in Corollary 2.18

1. **Exact source location**: `subm_arxiv.tex`, lines 554–556 (Corollary 2.18).
2. **Mathematical counterexample**: On `X = Empty`, `Homeomorph.refl Empty` is a homeomorphism of a
   compact metric space that vacuously satisfies `IsPositivelyCountablyExpansive` and
   `HasGluingOrbit`. However, consisting of a single periodic orbit (`IsSinglePeriodicOrbit`)
   requires a periodic point `x : X` with period `p ≥ 1` such that
   `Set.univ = {y : X | ∃ k < p, f^[k] x = y}`, which is impossible when `X` is empty. By contrast,
   finiteness and countability of `X` hold unconditionally without `[Nonempty X]`
   (`Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive.finite_of_hasGluingOrbit` and
   `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive.countable_of_hasGluingOrbit`).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2405_17574.empty_counterexample_isSinglePeriodicOrbit_of_hasGluingOrbit` in
   `Papers/arxiv_2405_17574/LocalStablePerfect.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive.isSinglePeriodicOrbit_of_hasGluingOrbit` in
   `Papers/arxiv_2405_17574/LocalStablePerfect.lean`.

---

### 3. Positive iterate step `1 ≤ m` (`ℕ` convention) in Lemma 2.14

1. **Exact source location**: `subm_arxiv.tex`, lines 459–460 (Lemma 2.14; compare Definition 2.7 at
   lines 366–375 where `Σ_M = {1, ..., M}^ℕ` and `s_1 = 0` use `ℕ = {1, 2, ...}`, whereas
   `l ∈ {0, 1, ..., m_j}` explicitly includes `0`).
2. **Mathematical counterexample**: Lean's `ℕ` starts at `0`, whereas Lemma 2.14 writes
   `for every m ∈ ℕ` intending positive integers `m ≥ 1` (as used in Proposition 2.15's
   proof at lines 474–475: `there is m > 0 such that y = f^m(x)`). At `m = 0`, `f^[0] p = p`, so
   `dist (f^[τ] p) (f^[τ] (f^[0] p)) = 0` for every `τ : ℕ`, violating `> γ` for every `γ > 0` on
   the bilateral shift `twoSidedShift Bool` on `ℤ → Bool`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2405_17574.zero_step_counterexample_sun_separation` in
   `Papers/arxiv_2405_17574/LocalStablePerfect.lean`.
4. **Sharp amended theorem**: `Dynamics.exists_pos_dist_iterate_gt_of_not_isUniformlyRigid`
   (`1 ≤ m`) in `PaperLib/Dynamics/Topological/SunDichotomy.lean`.

---

### 4. Continuity `(hf : Continuous f)` in Lemma 2.14, Proposition 2.15, Theorem 2.16, and Theorem 2.17

1. **Exact source location**: `subm_arxiv.tex`, lines 459–460 (Lemma 2.14), lines 467–468
   (Proposition 2.15), lines 487–490 (Theorem 2.16), and lines 498–500 (Theorem 2.17).
2. **Mathematical counterexample**: Section 2 sets the ambient assumption *"Let `f : X → X` be a
   homeomorphism defined on a compact metric space `(X, d)`"* (line 306), and Theorem 2.10
   (line 417) explicitly assumes *"a continuous system defined on a compact metric space `X`"*, which
   Theorems 2.16 and 2.17 directly invoke in lines 493 and 503.
   In the standalone statements of Lemma 2.14, Proposition 2.15, Theorem 2.16, and Theorem 2.17,
   "system `(X, f)`" / "map `f : X → X` of a compact metric space" leaves `Continuous f` implicit.
   If `Continuous f` is dropped, Proposition 2.15 (and thus the proof chain of Theorems 2.16 and
   2.17) is false: on the closed compact metric subspace
   `S = {(0, z₀)} ∪ ({1} × (ℤ → Bool)) ⊆ ZMod 2 × (ℤ → Bool)`, the discontinuous map sending the
   isolated point `a₀ = (0, z₀)` to `(1, p)`, shifting `(1, σ^[k] p) ↦ (1, σ^[k + 1] p)` along the
   forward orbit of a transitive point `p` of `σ = twoSidedShift Bool`, and collapsing all remaining
   points `(1, y)` back to `a₀` satisfies `IsTopologicallyTransitive f` and `¬ IsUniformlyRigid f`,
   yet fails `IsSensitive f` because `a₀` is isolated in `S`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2405_17574.discontinuous_counterexample_transitive_non_rigid_not_isSensitive` in
   `Papers/arxiv_2405_17574/LocalStablePerfect.lean`.
4. **Sharp amended theorems**: `Dynamics.exists_pos_dist_iterate_gt_of_not_isUniformlyRigid`,
   `Dynamics.IsTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid`,
   `Dynamics.HasGluingOrbit.isSensitive_of_pos_coverEntropy`, and
   `Dynamics.HasGluingOrbit.minimal_and_equicontinuous_or_isSensitive` in
   `PaperLib/Dynamics/Topological/SunDichotomy.lean`.

---

### Note on Commented Source Text (Line 779)

In the commented definition of the L-shadowing property at `subm_arxiv.tex` line 779, the shadowing
inequality is written `d(f^k(z), x_k) ≤ δ` (repeating `δ` in place of `ε`), whereas line 780
immediately names this condition *"`(ε, L)`-shadowed by `z`"* (matching Artigue, Carvalho,
Cordeiro, and Vieitez, *J. Differential Equations* 268 (2020), 3057–3080).
`Papers.arxiv_2405_17574.LShadows` in `Papers/arxiv_2405_17574/Defs.lean` uses the standard bound
`dist ((f ^ k) z) (ξ k) ≤ ε`.

## Source & Attribution

- **Title**: *Gluing-orbit property, local stable/unstable sets, and induced dynamics on hyperspace*
- **Author(s)**: Mayara Antunes, Bernardo Carvalho, Welington Cordeiro, José Cueto
- **Copyright**: Copyright © 2024 Mayara Antunes, Bernardo Carvalho, Welington Cordeiro, José Cueto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17574 (`arXiv:2405.17574v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

- **Open Question 1**: Question 1 (`subm_arxiv.tex` lines 294–296, asking whether topologically mixing homeomorphisms with the gluing-orbit property satisfy the specification property) is posed by the authors as an open question and is neither proved nor assumed anywhere in the paper or Lean formalization.

## Architecture

### Layer 3 — Reusable `PaperLib` Infrastructure (`PaperLib/Dynamics/Topological/`)
- `PaperLib/Dynamics/Topological/GluingOrbit.lean`: forward local stable plaques (`Dynamics.forwardLocalStableSet`), metric sensitivity (`Dynamics.IsSensitiveWith`, `Dynamics.IsSensitive`), uniform rigidity (`Dynamics.IsUniformlyRigid`), minimal maps (`Dynamics.IsMinimalMap`), the Bomfim–Varandas gluing-orbit property (`Dynamics.HasGluingOrbit`, `Dynamics.hasGluingOrbit_iff_finite`), inversion symmetry (`Dynamics.hasGluingOrbit_symm_iff`), isolated-point single-periodic-orbit dichotomy (`Dynamics.HasGluingOrbit.perfectSpace_or_isSinglePeriodicOrbit`), and the induced Vietoris/Hausdorff hyperspace homeomorphism (`Homeomorph.nonemptyCompactsMap`).
- `PaperLib/Dynamics/Topological/SunDichotomy.lean`: Sun's non-rigidity separation lemma (`Dynamics.exists_pos_dist_iterate_gt_of_not_isUniformlyRigid`), sensitivity of continuous transitive non-rigid maps (`Dynamics.IsTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid`), Sun's zero-entropy classification (`Dynamics.HasGluingOrbit.zero_entropy_tfae`), positive-entropy sensitivity (`Dynamics.HasGluingOrbit.isSensitive_of_pos_coverEntropy`), and the gluing-orbit Auslander–Yorke dichotomy (`Dynamics.HasGluingOrbit.minimal_and_equicontinuous_or_isSensitive`).

### Layer 4 — Paper Formalization (`Papers/arxiv_2405_17574.lean` and `Papers/arxiv_2405_17574/`)
- `Papers/arxiv_2405_17574/Defs.lean`: uncountability of nonempty perfect subsets in complete metric spaces (`Papers.arxiv_2405_17574.not_countable_of_perfect_nonempty`), positive countable expansivity (`Papers.arxiv_2405_17574.IsPositivelyCountablyExpansiveWith`, `Papers.arxiv_2405_17574.IsPositivelyCountablyExpansive`), and the L-shadowing property (`Papers.arxiv_2405_17574.IsLPseudoOrbit`, `Papers.arxiv_2405_17574.LShadows`, `Papers.arxiv_2405_17574.HasLShadowing`).
- `Papers/arxiv_2405_17574/LShadowing.lean`: chain recurrence (`Papers.arxiv_2405_17574.ChainRel`, `Papers.arxiv_2405_17574.ChainEquiv`, `Papers.arxiv_2405_17574.chainRecurrentSet`), equality `nonwanderingSet (⇑f) = chainRecurrentSet (⇑f)` under L-shadowing, finite spectral decomposition into gluing-orbit subsystems (`Papers.arxiv_2405_17574.HasLShadowing.exists_finset_subsystemSpace_nonwanderingSet`), global stable-set capture (`Papers.arxiv_2405_17574.exists_mem_nonwanderingSet_and_mem_stableSet_of_finite`), and concrete `HasLShadowing` witnesses on `ZMod 3` and `ℤ → Bool`.
- `Papers/arxiv_2405_17574/LocalStablePerfect.lean`: dyadic plaque-tree and equicontinuous ball-closure constructors, Theorem 2.4, Main Theorem A and its unconditional positive-scale and non-positively-countably-expansive corollaries, Corollary 2.18, Theorem 2.6 (parts (1), (2), and their disjunction), compiling formalization notes counterexamples, and joint intended-domain witnesses on `ℤ → Bool` and `ZMod 3`.
- `Papers/arxiv_2405_17574/HyperspaceGluing.lean`: thickening-infimum Hausdorff distance bridge (`Papers.arxiv_2405_17574.nonemptyCompacts_dist_eq_sInf_thickening`), Main Theorem B, Corollary 3.3, finite obstruction witness on `ZMod 3`, and infinite intended-domain witness on `ℤ → Bool` (`Papers.arxiv_2405_17574.hasGluingOrbit_and_isTopologicallyMixing_twoSidedShift_bool`).
- `Papers/arxiv_2405_17574/PathShiftExample.lean`: Example 3.4, constructing the bidirectional 4-vertex path matrix `Papers.arxiv_2405_17574.pathFourMatrix` on `Fin 4`, exact powers $M^2, M^3$, irreducibility, `ℕ∞`-valued state and matrix periods equal to `2` (`Papers.arxiv_2405_17574.matrixStatePeriod_pathFourMatrix`, `Papers.arxiv_2405_17574.matrixPeriod_pathFourMatrix`), and the two-sided Markov shift `Dynamics.twoSidedMarkovShift Papers.arxiv_2405_17574.PathFourRel` satisfying transitivity, two-sided shadowing, and gluing-orbit while failing topological mixing and hyperspace gluing-orbit (`Papers.arxiv_2405_17574.pathFourShift_summary`).

## Intended-Domain Non-Vacuity Witnesses

- **Infinite hyperbolic/symbolic domain (`ℤ → Bool` under `twoSidedShiftMetricSpace Bool`)**: `Papers.arxiv_2405_17574.localStable_and_unstable_perfect_twoSidedShift_bool`, `Papers.arxiv_2405_17574.hasGluingOrbit_and_isTopologicallyMixing_twoSidedShift_bool`, and `Papers.arxiv_2405_17574.hasLShadowing_twoSidedShift_bool` jointly certify `CompactSpace`, `Infinite`, `HasGluingOrbit` on both base and hyperspace `NonemptyCompacts (ℤ → Bool)`, `HasTwoSidedShadowing`, `HasLShadowing`, `IsTopologicallyMixing`, sensitivity of `f` and `f.symm`, failure of positive countable expansivity, and uncountable compact perfect subsets inside every positive-scale local stable and unstable plaque.
- **Infinite transitive non-mixing SFT (`TwoSidedMarkovSpace PathFourRel`)**: `Papers.arxiv_2405_17574.pathFourShift_summary` jointly certifies `Infinite`, `CompactSpace`, `IsTopologicallyTransitive`, `HasTwoSidedShadowing`, `HasGluingOrbit`, `¬ IsTopologicallyMixing`, and `¬ HasGluingOrbit` on `NonemptyCompacts`.
- **Nontrivial finite periodic/equicontinuous domain (`ZMod 3` under `zmodDiscreteMetricSpace 3`)**: `Papers.arxiv_2405_17574.positivelyCountablyExpansive_gluing_witness_zmod_three`, `Dynamics.zero_entropy_dichotomy_add_one_zmod_three`, and `Papers.arxiv_2405_17574.hasGluingOrbit_and_not_nonemptyCompactsMap_zmod_three` jointly certify the zero-entropy minimal equicontinuous branch of Sun's classification, Theorem 2.6(1)–(2), Corollary 2.18, and Corollary 3.3.
