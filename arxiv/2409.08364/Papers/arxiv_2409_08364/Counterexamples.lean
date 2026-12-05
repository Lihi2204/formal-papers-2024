module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Benvenuti, Brendan Bialy, Miriam
   Dennis, Matthew Hale, "Guaranteed Feasibility in Differentially Private Linearly Constrained
   Convex Optimization", arXiv:2409.08364 (v1), https://arxiv.org/abs/2409.08364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08364.AccuracyBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Counterexamples for Unamended Formulations on Intended-Domain Optimization Instances

Compiling counterexamples establishing the sharpness of the repaired hypotheses documented in
`README.md#formalization-notes` for Benvenuti, Bialy, Dennis, and Hale, *Guaranteed
Feasibility in Differentially Private Linearly Constrained Convex Optimization*
(`arXiv:2409.08364v1`). Every counterexample operates on concrete, non-degenerate constraint
families satisfying the standing assumptions of the paper.

## Main declarations

- `Papers.«arxiv-2409.08364».lem2_large_scale_not_dp`: counterexample to Lemma 2
  (`\label{lem:t_lap_mech}`) when `\sigma > k / \varepsilon` with `s` fixed at the
  `\sigma = k / \varepsilon` formula.
- `Papers.«arxiv-2409.08364».thm1_algorithm1_delta_zero_eq_zero`,
  `Papers.«arxiv-2409.08364».thm1_no_bounded_mechanism_delta_zero`,
  `Papers.«arxiv-2409.08364».thm1_without_sameZeroSupport_not_dp`: counterexamples to Theorem 1
  (`\label{thm:privacy}`) at `\delta = 0` and without shared zero support (`SameZeroSupport`).
- `Papers.«arxiv-2409.08364».appendixB_intersection_fails_without_nonneg`,
  `Papers.«arxiv-2409.08364».thm2_infeasible_without_nonneg`,
  `Papers.«arxiv-2409.08364».thm2_infeasible_without_closure`,
  `Papers.«arxiv-2409.08364».thm2_unoptimal_without_compactness`: counterexamples to Appendix § B
  and Theorem 2 (`\label{lem:feasible}`) under literal Assumption 3 (`HasCommonHalfspaceFeasible`
  without `x ≥ 0`), non-closedness `supremumMatrix 𝒜 ∉ closure 𝒜`, and unbounded feasible sets.
- `Papers.«arxiv-2409.08364».thm3_unrepaired_hoffman_bound_fails`,
  `Papers.«arxiv-2409.08364».appendixC_moment_strict_ineq`: counterexamples showing failure of
  unrepaired Theorem 3 (`\label{thm:lp_accuracy_e}`) using `H_{2,2}(A)` on `{x : A *ᵥ x ≤ b}`
  alone and strictness of the Appendix § C second-moment inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory LinearProgramming Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2409_08364

/-! ### Shared helpers for concrete counterexamples -/

section Helpers

private lemma noiseMatrixMeasure_map_entry_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ)
    {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    (noiseMatrixMeasure A k ε δ).map (fun Z ↦ Z i j) =
      truncatedLaplaceMeasure 0 (k / ε) (rowTruncationRadius k ε δ (rowNonzeroCount A i)) := by
  have hrowProb : ∀ r : Fin m, IsProbabilityMeasure (noiseRowMeasure A k ε δ r) :=
    fun r ↦ isProbabilityMeasure_noiseRowMeasure A hk hε hδ0 r
  have hcnt_ne : rowNonzeroCount A i ≠ 0 := Nat.ne_of_gt (one_le_rowNonzeroCount_of_ne_zero hij)
  have hs_pos : 0 < rowTruncationRadius k ε δ (rowNonzeroCount A i) :=
    rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero hij) hk hε hδ0
  have hcomp : ((fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z i j) ∘ Matrix.of) =
      (Function.eval j : (Fin n → ℝ) → ℝ) ∘ (Function.eval i : (Fin m → Fin n → ℝ) → _) := rfl
  rw [noiseMatrixMeasure_def,
    Measure.map_map Matrix.measurable_apply (Matrix.measurable_of _ _ _), hcomp,
    ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
    (measurePreserving_eval (fun r ↦ noiseRowMeasure A k ε δ r) i).map_eq,
    noiseRowMeasure_def, ite_eq_right hcnt_ne,
    truncatedLaplacePiMeasure_map_eval (fun _ ↦ div_pos hk hε) (fun _ ↦ hs_pos) j,
    Pi.zero_apply]

private lemma isOpen_strictMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsOpen {x : Fin n → ℝ | ∀ i : Fin m, (A *ᵥ x) i < b i} := by
  have heq : {x : Fin n → ℝ | ∀ i : Fin m, (A *ᵥ x) i < b i} =
      ⋂ i : Fin m, {x : Fin n → ℝ | (A *ᵥ x) i < b i} := by
    ext x; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
  change Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, A i j * x j
  fun_prop

private lemma nonemptyInterior_of_exists_strict {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} {b : Fin m → ℝ}
    (h : ∀ A ∈ 𝒜, ∃ x : Fin n → ℝ, ∀ i : Fin m, (A *ᵥ x) i < b i) :
    HasNonemptyInteriorFeasible 𝒜 b := by
  rw [hasNonemptyInteriorFeasible_def]
  intro A hA
  obtain ⟨x, hx⟩ := h A hA
  have hsub : {y : Fin n → ℝ | ∀ i : Fin m, (A *ᵥ y) i < b i} ⊆ A.halfspacePolyhedron b :=
    fun y hy ↦ Matrix.mem_halfspacePolyhedron_iff.mpr fun i ↦ (hy i).le
  exact ⟨x, interior_maximal hsub (isOpen_strictMulVec A b) hx⟩

end Helpers

/-! ### Discrepancy 1: Lemma 2 (`lem:t_lap_mech`) fails when `σ > k / ε` -/

section Erratum1

/-- **Counterexample to literal Lemma 2 (`ACC/LCSS/3-Private_Constraints.tex:38-49`).**
With `m = 1`, `k = 1`, `\varepsilon = 1`, `\delta = 1 / 10`, and
`s = \log (10 (e - 1) + 1)`, increasing the scale from `k / \varepsilon = 1` to `\sigma = 100`
breaks `(1, 1 / 10)`-differential privacy under `vecAdjacent 1`. -/
theorem lem2_large_scale_not_dp :
    let s : ℝ := Real.log (10 * (Real.exp 1 - 1) + 1)
    ¬ IsVecDP
        (fun v : Fin 1 → ℝ ↦ truncatedLaplacePiMeasure v (fun _ ↦ (100 : ℝ)) (fun _ ↦ s))
        1 1 (1 / 10) := by
  intro s hDP
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hs_pos : 0 < s := Real.log_pos (by linarith)
  have hadj : vecAdjacent 1 (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    refine ⟨0, fun i hi ↦ False.elim (hi (Subsingleton.elim i 0)), ?_⟩
    norm_num
  have h01 := (hDP _ _ hadj).map (measurable_pi_apply (0 : Fin 1))
  rw [truncatedLaplacePiMeasure_map_eval (fun _ ↦ by norm_num) (fun _ ↦ hs_pos) 0,
    truncatedLaplacePiMeasure_map_eval (fun _ ↦ by norm_num) (fun _ ↦ hs_pos) 0] at h01
  exact not_isApproxIndistinguishable_truncatedLaplaceMeasure_large_scale h01

end Erratum1

/-! ### Discrepancy 2: Theorem 1 (`thm:privacy`) at `δ = 0` and without shared zero support -/

section Erratum2

/-- At `\delta = 0`, Algorithm 1's literal formula `rowTruncationRadius k \varepsilon 0 n0`
evaluates to `0` (`r / 0 = 0`), collapsing both `privatizeMatrixRawMeasure` and
`privatizeMatrixMeasure` to the zero measure whenever `A` has a nonzero entry. -/
theorem thm1_algorithm1_delta_zero_eq_zero {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ)
    {i₀ : Fin m} {j₀ : Fin n} (hij : A i₀ j₀ ≠ 0) (k ε : ℝ) :
    privatizeMatrixRawMeasure A k ε 0 = 0 ∧
      privatizeMatrixMeasure A Abar k ε 0 = 0 := by
  have hs0 : rowTruncationRadius k ε 0 (rowNonzeroCount A i₀) = 0 := by
    simp [rowTruncationRadius_def]
  have hfin_coord : ∀ j : Fin n, IsFiniteMeasure
      (if A i₀ j = 0 then Measure.dirac (0 : ℝ)
       else truncatedLaplaceMeasure
         (A i₀ j + rowTruncationRadius k ε 0 (rowNonzeroCount A i₀))
         (k / ε) (rowTruncationRadius k ε 0 (rowNonzeroCount A i₀))) :=
    fun j ↦ by split_ifs <;> infer_instance
  have hfin_row : ∀ i : Fin m, IsFiniteMeasure (privatizeRowRawMeasure A k ε 0 i) := fun i ↦ by
    have : ∀ j : Fin n, IsFiniteMeasure
        (if A i j = 0 then Measure.dirac (0 : ℝ)
         else truncatedLaplaceMeasure
           (A i j + rowTruncationRadius k ε 0 (rowNonzeroCount A i))
           (k / ε) (rowTruncationRadius k ε 0 (rowNonzeroCount A i))) :=
      fun j ↦ by split_ifs <;> infer_instance
    rw [privatizeRowRawMeasure_def]
    infer_instance
  have hrow0 : privatizeRowRawMeasure A k ε 0 i₀ = 0 := by
    rw [privatizeRowRawMeasure_def, ← Measure.measure_univ_eq_zero, Measure.pi_univ]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    have ht0 : truncatedLaplaceMeasure
        (A i₀ j₀ + rowTruncationRadius k ε 0 (rowNonzeroCount A i₀))
        (k / ε) (rowTruncationRadius k ε 0 (rowNonzeroCount A i₀)) = 0 :=
      truncatedLaplaceMeasure_of_nonpos_radius hs0.le _ _
    simp [hij, ht0]
  have hraw0 : privatizeMatrixRawMeasure A k ε 0 = 0 := by
    rw [privatizeMatrixRawMeasure_def, ← Measure.measure_univ_eq_zero,
      Measure.map_apply (Matrix.measurable_of _ _ _) MeasurableSet.univ, Set.preimage_univ,
      Measure.pi_univ]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hrow0]
  refine ⟨hraw0, ?_⟩
  rw [privatizeMatrixMeasure_def, hraw0, Measure.map_zero]

/-- First `1 × 1` matrix for the `\delta = 0` bounded-mechanism counterexample. -/
def err2Mat0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Second `1 × 1` matrix for the `\delta = 0` bounded-mechanism counterexample. -/
def err2Mat1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2

/-- Two-matrix family for the `\delta = 0` counterexample. -/
def err2Fam : Set (Matrix (Fin 1) (Fin 1) ℝ) := {err2Mat0, err2Mat1}

/-- Right-hand side vector for the `\delta = 0` counterexample. -/
def err2Rhs : Fin 1 → ℝ := fun _ ↦ 4

/-- **Counterexample to literal Theorem 1 (`ACC/LCSS/3-Private_Constraints.tex:211-212`) at
`\delta = 0`.** On the valid optimization family `{[[1]], [[2]]}` with `b = [4]` (satisfying
Assumptions 1–3, `SameZeroSupport`, and `matrixAdjacent 1`), no clamped truncated-Laplace
mechanism with positive scale `\sigma > 0` and positive finite radius `s > 0` can satisfy
`(\varepsilon, 0)`-indistinguishability for any `\varepsilon > 0`. -/
theorem thm1_no_bounded_mechanism_delta_zero :
    IsBoundedMatrixFamily err2Fam ∧
      HasNonemptyInteriorFeasible err2Fam err2Rhs ∧
      HasCommonPrimalFeasible err2Fam err2Rhs ∧
      SameZeroSupport err2Mat0 err2Mat1 ∧
      matrixAdjacent 1 err2Mat0 err2Mat1 ∧
      supremumMatrix err2Fam ∈ err2Fam ∧
      ∀ {ε σ s : ℝ}, 0 < ε → 0 < σ → 0 < s →
        let mech := fun A : Matrix (Fin 1) (Fin 1) ℝ ↦
          (truncatedLaplaceMeasure (A 0 0 + s) σ s).map
            (fun x : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ min x (supremumMatrix err2Fam 0 0))
        ¬ IsApproxIndistinguishable ε 0 (mech err2Mat0) (mech err2Mat1) := by
  have hbdd : IsBoundedMatrixFamily err2Fam := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨2, fun A hA i j ↦ ?_⟩
    rcases hA with rfl | rfl <;> norm_num [err2Mat0, err2Mat1]
  have hint : HasNonemptyInteriorFeasible err2Fam err2Rhs := by
    refine nonemptyInterior_of_exists_strict fun A hA ↦ ⟨0, fun i ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rcases hA with rfl | rfl <;> norm_num [Matrix.mulVec, dotProduct, err2Rhs]
  have hfeas : HasCommonPrimalFeasible err2Fam err2Rhs := by
    rw [hasCommonPrimalFeasible_iff]
    refine ⟨0, fun A hA ↦ mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩⟩
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rcases hA with rfl | rfl <;> norm_num [Matrix.mulVec, dotProduct, err2Rhs]
  have hsupp : SameZeroSupport err2Mat0 err2Mat1 := by
    rw [sameZeroSupport_iff]
    intro i j
    simp [err2Mat0, err2Mat1]
  have hadj : matrixAdjacent 1 err2Mat0 err2Mat1 := by
    rw [matrixAdjacent_iff_entry]
    refine ⟨0, 0, fun i j hij ↦ ?_, by norm_num [err2Mat0, err2Mat1]⟩
    exact False.elim (hij (Prod.ext (Subsingleton.elim i 0) (Subsingleton.elim j 0)))
  have hsup : supremumMatrix err2Fam = err2Mat1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) '' err2Fam) = {1, 2} := by
      ext y; simp [err2Fam, err2Mat0, err2Mat1]
    rw [himg, csSup_pair]
    norm_num [err2Mat1]
  refine ⟨hbdd, hint, hfeas, hsupp, hadj, by rw [hsup]; exact Or.inr rfl, ?_⟩
  intro ε σ s hε hσ hs mech hInd
  let f : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x ↦ Matrix.of fun _ _ : Fin 1 ↦ min x (supremumMatrix err2Fam 0 0)
  have hf_meas : Measurable f :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_id.min measurable_const
  let E : Set (Matrix (Fin 1) (Fin 1) ℝ) := {M | M 0 0 < 2}
  have hEm : MeasurableSet E := measurableSet_lt Matrix.measurable_apply measurable_const
  have hprob0 : IsProbabilityMeasure (truncatedLaplaceMeasure (err2Mat0 0 0 + s) σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs _
  have hprob1 : IsProbabilityMeasure (truncatedLaplaceMeasure (err2Mat1 0 0 + s) σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs _
  have hQ0 : (mech err2Mat1).real E = 0 := by
    have hpre : f ⁻¹' E ⊆ (Set.Icc ((err2Mat1 0 0 + s) - s) ((err2Mat1 0 0 + s) + s))ᶜ := by
      intro x hx hmem
      have hx_lt : min x 2 < 2 := by
        change min x (supremumMatrix err2Fam 0 0) < 2 at hx
        rwa [hsup, err2Mat1, Matrix.of_apply] at hx
      have hge : 2 ≤ x := by
        have hmem1 := hmem.1
        dsimp [err2Mat1] at hmem1
        linarith
      rw [min_eq_right hge] at hx_lt
      exact lt_irrefl 2 hx_lt
    have hzero : (mech err2Mat1) E = 0 := by
      dsimp only [mech]
      rw [Measure.map_apply hf_meas hEm]
      exact measure_mono_null hpre (truncatedLaplaceMeasure_Icc_compl _ _ _)
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  let u : ℝ := min s (1 / 2)
  have hu_pos : 0 < u := lt_min hs (by norm_num)
  have hP_pos : 0 < (mech err2Mat0).real E := by
    have hsub : Set.Ico ((err2Mat0 0 0 + s) - s) ((err2Mat0 0 0 + s) - s + u) ⊆ f ⁻¹' E := by
      intro x hx
      have hx_lt : x < 1 + u := by
        have hx2 := hx.2
        dsimp [err2Mat0] at hx2
        linarith
      have hx_lt2 : x < 2 := lt_of_lt_of_le hx_lt (by linarith [min_le_right s (1 / 2 : ℝ)])
      change min x (supremumMatrix err2Fam 0 0) < 2
      rw [hsup]
      exact (min_le_left x 2).trans_lt hx_lt2
    have hmeas_strip :
        (truncatedLaplaceMeasure (err2Mat0 0 0 + s) σ s).real
            (Set.Ico ((err2Mat0 0 0 + s) - s) ((err2Mat0 0 0 + s) - s + u)) ≤
          (mech err2Mat0).real E := by
      have hmech0 : mech err2Mat0 = (truncatedLaplaceMeasure (err2Mat0 0 0 + s) σ s).map f := rfl
      rw [hmech0]
      simp only [measureReal_def, Measure.map_apply hf_meas hEm]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hexact := measureReal_Ico_left_truncatedLaplaceMeasure hσ hs hu_pos.le
      (min_le_left s (1 / 2)) (err2Mat0 0 0 + s)
    have hnum : 0 < Real.exp (u / σ) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hu_pos hσ))
    have hden : 0 < Real.exp (s / σ) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs hσ))
    have hfrac : 0 < (Real.exp (u / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) := by positivity
    linarith [hmeas_strip, hexact]
  have hbound := (hInd.approxIndistinguishableReal hEm).1
  rw [hQ0, mul_zero, add_zero] at hbound
  linarith

/-- Zero `1 × 1` matrix for the mixed-support privacy counterexample. -/
def err2Zero : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0

/-- Unit `1 × 1` matrix for the mixed-support privacy counterexample. -/
def err2One : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Two-matrix family violating `SameZeroSupport`. -/
def err2SuppFam : Set (Matrix (Fin 1) (Fin 1) ℝ) := {err2Zero, err2One}

/-- **Counterexample without shared zero support (`SameZeroSupport`).**
On `{[[0]], [[1]]}` with `b = [2]` (satisfying Assumptions 1–3 and `matrixAdjacent 1`),
`privatizeMatrixMeasure` leaves `0` entries deterministic and strictly lifts nonzero entries,
violating `(\varepsilon, \delta)`-differential privacy for every `k > 0`, `\varepsilon > 0`, and
`0 < \delta < 1 / 2`. -/
theorem thm1_without_sameZeroSupport_not_dp :
    IsBoundedMatrixFamily err2SuppFam ∧
      HasNonemptyInteriorFeasible err2SuppFam (fun _ ↦ (2 : ℝ)) ∧
      HasCommonPrimalFeasible err2SuppFam (fun _ ↦ (2 : ℝ)) ∧
      matrixAdjacent 1 err2Zero err2One ∧
      supremumMatrix err2SuppFam ∈ err2SuppFam ∧
      ∀ {k ε δ : ℝ}, 0 < k → 0 < ε → 0 < δ → δ < 1 / 2 →
        ¬ IsApproxIndistinguishable ε δ
          (privatizeMatrixMeasure err2Zero (supremumMatrix err2SuppFam) k ε δ)
          (privatizeMatrixMeasure err2One (supremumMatrix err2SuppFam) k ε δ) := by
  have hbdd : IsBoundedMatrixFamily err2SuppFam := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨1, fun A hA i j ↦ ?_⟩
    rcases hA with rfl | rfl <;> norm_num [err2Zero, err2One]
  have hint : HasNonemptyInteriorFeasible err2SuppFam (fun _ ↦ (2 : ℝ)) := by
    refine nonemptyInterior_of_exists_strict fun A hA ↦ ⟨0, fun i ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp [Matrix.mulVec]
  have hfeas : HasCommonPrimalFeasible err2SuppFam (fun _ ↦ (2 : ℝ)) := by
    rw [hasCommonPrimalFeasible_iff]
    exact ⟨0, fun A hA ↦ mem_primalFeasibleSet_iff.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩⟩
  have hadj : matrixAdjacent 1 err2Zero err2One := by
    rw [matrixAdjacent_iff_entry]
    refine ⟨0, 0, fun i j hij ↦ ?_, by norm_num [err2Zero, err2One]⟩
    exact False.elim (hij (Prod.ext (Subsingleton.elim i 0) (Subsingleton.elim j 0)))
  have hsup : supremumMatrix err2SuppFam = err2One := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) '' err2SuppFam) = {0, 1} := by
      ext y; simp [err2SuppFam, err2Zero, err2One]
    rw [himg, csSup_pair]
    norm_num [err2One]
  refine ⟨hbdd, hint, hfeas, hadj, by rw [hsup]; exact Or.inr rfl, ?_⟩
  intro k ε δ hk hε hδ0 hδ1 hInd
  let E : Set (Matrix (Fin 1) (Fin 1) ℝ) := {M | M 0 0 = 0}
  have hEm : MeasurableSet E := (measurableSet_singleton (0 : ℝ)).preimage Matrix.measurable_apply
  have hprob0 : IsProbabilityMeasure (noiseMatrixMeasure err2Zero k ε δ) :=
    isProbabilityMeasure_noiseMatrixMeasure err2Zero hk hε hδ0
  have hprob1 : IsProbabilityMeasure (noiseMatrixMeasure err2One k ε δ) :=
    isProbabilityMeasure_noiseMatrixMeasure err2One hk hε hδ0
  have hmeas0 : Measurable (perturbMatrix err2Zero (supremumMatrix err2SuppFam) k ε δ) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp [perturbMatrix_apply, err2Zero]
  have hmeas1 : Measurable (perturbMatrix err2One (supremumMatrix err2SuppFam) k ε δ) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    change Measurable fun Z : Matrix (Fin 1) (Fin 1) ℝ ↦
      if err2One i j = 0 then 0
      else min (err2One i j + rowTruncationRadius k ε δ (rowNonzeroCount err2One i) + Z i j)
        (supremumMatrix err2SuppFam i j)
    have hne : err2One i j ≠ 0 := by simp [err2One]
    simp only [hne, ↓reduceIte]
    exact (measurable_const.add Matrix.measurable_apply).min measurable_const
  have hP0 : (privatizeMatrixMeasure err2Zero (supremumMatrix err2SuppFam) k ε δ).real E = 1 := by
    rw [← noiseMatrixMeasure_map_perturbMatrix err2Zero _ hk hε hδ0, measureReal_def,
      Measure.map_apply hmeas0 hEm]
    have hpre : perturbMatrix err2Zero (supremumMatrix err2SuppFam) k ε δ ⁻¹' E = Set.univ := by
      ext Z; simp [E, perturbMatrix_apply, err2Zero]
    rw [hpre, measure_univ, ENNReal.toReal_one]
  have hP1 : (privatizeMatrixMeasure err2One (supremumMatrix err2SuppFam) k ε δ).real E = 0 := by
    rw [← noiseMatrixMeasure_map_perturbMatrix err2One _ hk hε hδ0, measureReal_def,
      Measure.map_apply hmeas1 hEm]
    have hsub : perturbMatrix err2One (supremumMatrix err2SuppFam) k ε δ ⁻¹' E ⊆
        (noiseSupportBox err2One k ε δ)ᶜ := by
      intro Z hZE hZ
      have hge := entry_le_perturbMatrix (entry_le_supremumMatrix hbdd (Or.inr rfl)) hZ 0 0
      have h0 : perturbMatrix err2One (supremumMatrix err2SuppFam) k ε δ Z 0 0 = 0 := hZE
      have h1 : err2One 0 0 = 1 := rfl
      linarith
    have hnull : (noiseMatrixMeasure err2One k ε δ) (noiseSupportBox err2One k ε δ)ᶜ = 0 :=
      ae_iff.mp (ae_mem_noiseSupportBox err2One hk hε hδ0)
    rw [measure_mono_null hsub hnull, ENNReal.toReal_zero]
  have hbound := (hInd.approxIndistinguishableReal hEm).1
  rw [hP0, hP1, mul_zero, zero_add] at hbound
  linarith

end Erratum2

/-! ### Discrepancy 3: Assumption 3 (`ass:feast`) & Theorem 2 (`lem:feasible`) -/

section Erratum3

/-- First `1 × 1` matrix for the Appendix § B half-space counterexample. -/
def appBMat0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1

/-- Second `1 × 1` matrix for the Appendix § B half-space counterexample. -/
def appBMat1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Two-matrix family for the Appendix § B half-space counterexample. -/
def appBFam : Set (Matrix (Fin 1) (Fin 1) ℝ) := {appBMat0, appBMat1}

/-- Right-hand side vector for the Appendix § B half-space counterexample. -/
def appBRhs : Fin 1 → ℝ := fun _ ↦ -1

/-- **Counterexample to the Appendix § B intersection identity (`5-Appendix.tex:40-49`) without
`x ≥ 0`.** For `\mathscr{A} = \{[[-1]], [[1]]\}` and `b = [-1]`,
`\bigcap_{A \in \mathscr{A}} \{x : A x \le b\} = \emptyset` whereas
`\{x : \bar{A} x \le b\} = (-\infty, -1]` is nonempty. -/
theorem appendixB_intersection_fails_without_nonneg :
    IsBoundedMatrixFamily appBFam ∧
      HasNonemptyInteriorFeasible appBFam appBRhs ∧
      supremumMatrix appBFam ∈ appBFam ∧
      (⋂ A ∈ appBFam, halfspaceRegion A appBRhs) = ∅ ∧
      (halfspaceRegion (supremumMatrix appBFam) appBRhs).Nonempty ∧
      (⋂ A ∈ appBFam, halfspaceRegion A appBRhs) ≠
        halfspaceRegion (supremumMatrix appBFam) appBRhs := by
  have hbdd : IsBoundedMatrixFamily appBFam := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨1, fun A hA i j ↦ ?_⟩
    rcases hA with rfl | rfl <;> norm_num [appBMat0, appBMat1]
  have hint : HasNonemptyInteriorFeasible appBFam appBRhs := by
    refine nonemptyInterior_of_exists_strict fun A hA ↦ ?_
    rcases hA with rfl | rfl
    · refine ⟨fun _ ↦ 2, fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      norm_num [Matrix.mulVec, dotProduct, appBMat0, appBRhs]
    · refine ⟨fun _ ↦ -2, fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      norm_num [Matrix.mulVec, dotProduct, appBMat1, appBRhs]
  have hsup : supremumMatrix appBFam = appBMat1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) '' appBFam) = {-1, 1} := by
      ext y; simp [appBFam, appBMat0, appBMat1]
    rw [himg, csSup_pair]
    norm_num [appBMat1]
  have hinter : (⋂ A ∈ appBFam, halfspaceRegion A appBRhs) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Set.mem_iInter, mem_halfspaceRegion_iff] at hx
    have h0 := hx appBMat0 (Or.inl rfl) 0
    have h1 := hx appBMat1 (Or.inr rfl) 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, appBMat0, appBMat1, Matrix.of_apply, appBRhs] at h0 h1
    linarith
  have hne : (halfspaceRegion (supremumMatrix appBFam) appBRhs).Nonempty := by
    rw [hsup]
    refine ⟨fun _ ↦ -1, mem_halfspaceRegion_iff.mpr fun i ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    norm_num [Matrix.mulVec, dotProduct, appBMat1, appBRhs]
  refine ⟨hbdd, hint, by rw [hsup]; exact Or.inr rfl, hinter, hne, ?_⟩
  rw [hinter]
  exact hne.ne_empty.symm

/-- Nominal constraint matrix for the Theorem 2 counterexample without `x ≥ 0`. -/
def err3Mat0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 1 => 0

/-- Supremum constraint matrix for the Theorem 2 counterexample without `x ≥ 0`. -/
def err3Mat1 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 1 => 0

/-- Two-matrix family for the Theorem 2 counterexample without `x ≥ 0`. -/
def err3Fam : Set (Matrix (Fin 3) (Fin 2) ℝ) := {err3Mat0, err3Mat1}

/-- Right-hand side vector for the Theorem 2 counterexample without `x ≥ 0`. -/
def err3Rhs : Fin 3 → ℝ :=
  fun i ↦ match i with | 0 => -1 | 1 => 1 | 2 => 4

/-- **Counterexample to Theorem 2 (`ACC/LCSS/3-Private_Constraints.tex:312-315`) under literal
Assumption 3 (`HasCommonHalfspaceFeasible` without `x ≥ 0`).**
All standing assumptions (Assumptions 1–2, literal Assumption 3 `HasCommonHalfspaceFeasible`,
`SameZeroSupport`, nonempty compact `primalFeasibleSet err3Mat0 err3Rhs`, and
`supremumMatrix err3Fam ∈ err3Fam`) hold, yet `perturbMatrix err3Mat0 (supremumMatrix err3Fam) 1 1
(1 / 4) 0 = err3Mat1` has empty nonnegative feasible set `primalFeasibleSet _ err3Rhs = ∅`. -/
theorem thm2_infeasible_without_nonneg :
    IsBoundedMatrixFamily err3Fam ∧
      HasNonemptyInteriorFeasible err3Fam err3Rhs ∧
      HasCommonHalfspaceFeasible err3Fam err3Rhs ∧
      SameZeroSupport err3Mat0 err3Mat1 ∧
      (primalFeasibleSet err3Mat0 err3Rhs).Nonempty ∧
      IsCompact (primalFeasibleSet err3Mat0 err3Rhs) ∧
      supremumMatrix err3Fam ∈ err3Fam ∧
      (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ noiseSupportBox err3Mat0 1 1 (1 / 4) ∧
      primalFeasibleSet
        (perturbMatrix err3Mat0 (supremumMatrix err3Fam) 1 1 (1 / 4) 0) err3Rhs = ∅ := by
  have hbdd : IsBoundedMatrixFamily err3Fam := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨2, fun A hA i j ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num [err3Mat0, err3Mat1]
  have hint : HasNonemptyInteriorFeasible err3Fam err3Rhs := by
    refine nonemptyInterior_of_exists_strict fun A hA ↦ ?_
    rcases hA with rfl | rfl
    · refine ⟨fun j ↦ if j = 0 then 2 else 0, fun i ↦ ?_⟩
      fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat0, err3Rhs]
    · refine ⟨fun j ↦ if j = 0 then -2 else 0, fun i ↦ ?_⟩
      fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat1, err3Rhs]
  have hhalf : HasCommonHalfspaceFeasible err3Fam err3Rhs := by
    refine ⟨fun j ↦ if j = 0 then 0 else -2, ?_⟩
    simp only [Set.mem_iInter, Matrix.mem_halfspacePolyhedron_iff]
    intro A hA i
    rcases hA with rfl | rfl <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat0, err3Mat1, err3Rhs]
  have hsupp : SameZeroSupport err3Mat0 err3Mat1 := by
    rw [sameZeroSupport_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [err3Mat0, err3Mat1]
  have hne0 : (primalFeasibleSet err3Mat0 err3Rhs).Nonempty := by
    refine ⟨fun j ↦ if j = 0 then 1 else 0, mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat0, err3Rhs]
    · fin_cases j <;> norm_num
  have hcomp0 : IsCompact (primalFeasibleSet err3Mat0 err3Rhs) := by
    have hsub : primalFeasibleSet err3Mat0 err3Rhs ⊆
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 4) := by
      intro x hx j _
      rw [mem_primalFeasibleSet_iff] at hx
      have h1 : x 1 ≤ 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat0, err3Rhs] using hx.1 1
      have h2 : x 0 ≤ 4 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat0, err3Rhs] using hx.1 2
      match j with
      | 0 => exact ⟨hx.2 0, h2⟩
      | 1 => exact ⟨hx.2 1, by linarith⟩
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      (isClosed_primalFeasibleSet err3Mat0 err3Rhs) hsub
  have hsup : supremumMatrix err3Fam = err3Mat1 := by
    ext i j
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 3) (Fin 2) ℝ ↦ A i j) '' err3Fam) =
        {err3Mat0 i j, err3Mat1 i j} := by
      ext y; simp [err3Fam]
    rw [himg, csSup_pair]
    fin_cases i <;> fin_cases j <;> norm_num [err3Mat0, err3Mat1]
  have hZ0 : (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ noiseSupportBox err3Mat0 1 1 (1 / 4) := by
    rw [mem_noiseSupportBox_iff]
    intro i _
    have hs := rowTruncationRadius_nonneg (k := 1) (ε := 1) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (rowNonzeroCount err3Mat0 i)
    exact ⟨neg_nonpos.mpr hs, hs⟩
  have hcnt0 : rowNonzeroCount err3Mat0 0 = 2 := by
    rw [rowNonzeroCount_def]
    have h00 : err3Mat0 0 0 ≠ 0 := by norm_num [err3Mat0]
    have h01 : err3Mat0 0 1 ≠ 0 := by norm_num [err3Mat0]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ err3Mat0 0 j ≠ 0) = Finset.univ := by
      ext j; fin_cases j <;> simp [h00, h01]
    rw [hfilt, Finset.card_fin]
  have hs0_gt : 2 < rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount err3Mat0 0) := by
    rw [rowTruncationRadius_def, hcnt0]
    have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hexp1' : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 2 < (2 : ℝ) * (Real.exp 1 - 1) / (1 / 4) + 1 := by
      rw [hexp2]; nlinarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hlt
  have hs1_pos : 0 < rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount err3Mat0 1) := by
    refine rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero (j := 1) ?_)
      one_pos one_pos (by norm_num)
    norm_num [err3Mat0]
  have hs2_pos : 0 < rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount err3Mat0 2) := by
    refine rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero (j := 0) ?_)
      one_pos one_pos (by norm_num)
    norm_num [err3Mat0]
  have hpert : perturbMatrix err3Mat0 (supremumMatrix err3Fam) 1 1 (1 / 4) 0 = err3Mat1 := by
    rw [hsup]
    ext i j
    rw [perturbMatrix_apply, Matrix.zero_apply, add_zero]
    match i, j with
    | 0, 0 =>
      have hne : err3Mat0 0 0 ≠ 0 := by norm_num [err3Mat0]
      have ha : err3Mat0 0 0 = -1 := rfl
      have hb : err3Mat1 0 0 = 1 := rfl
      rw [ite_eq_right hne, ha, hb]
      exact min_eq_right (by linarith)
    | 0, 1 =>
      have hne : err3Mat0 0 1 ≠ 0 := by norm_num [err3Mat0]
      have ha : err3Mat0 0 1 = 1 := rfl
      have hb : err3Mat1 0 1 = 2 := rfl
      rw [ite_eq_right hne, ha, hb]
      exact min_eq_right (by linarith)
    | 1, 0 =>
      have hz : err3Mat0 1 0 = 0 := rfl
      have hb : err3Mat1 1 0 = 0 := rfl
      rw [ite_eq_left hz, hb]
    | 1, 1 =>
      have hne : err3Mat0 1 1 ≠ 0 := by norm_num [err3Mat0]
      have ha : err3Mat0 1 1 = 1 := rfl
      have hb : err3Mat1 1 1 = 1 := rfl
      rw [ite_eq_right hne, ha, hb]
      exact min_eq_right (by linarith)
    | 2, 0 =>
      have hne : err3Mat0 2 0 ≠ 0 := by norm_num [err3Mat0]
      have ha : err3Mat0 2 0 = 1 := rfl
      have hb : err3Mat1 2 0 = 1 := rfl
      rw [ite_eq_right hne, ha, hb]
      exact min_eq_right (by linarith)
    | 2, 1 =>
      have hz : err3Mat0 2 1 = 0 := rfl
      have hb : err3Mat1 2 1 = 0 := rfl
      rw [ite_eq_left hz, hb]
  have hempty : primalFeasibleSet err3Mat1 err3Rhs = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_primalFeasibleSet_iff] at hx
    have h0 : x 0 + 2 * x 1 ≤ -1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Mat1, err3Rhs] using hx.1 0
    linarith [hx.2 0, hx.2 1]
  refine ⟨hbdd, hint, hhalf, hsupp, hne0, hcomp0, by rw [hsup]; exact Or.inr rfl, hZ0, ?_⟩
  rw [hpert]
  exact hempty

/-- First matrix in the two-point family showing closure is required in Theorem 2. -/
def err3Closed0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => 0
    | 1, 0 => 1
    | 1, 1 => 0
    | 2, 0 => 0
    | 2, 1 => 1

/-- Second matrix in the two-point family showing closure is required in Theorem 2. -/
def err3Closed1 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0
    | 2, 0 => 0
    | 2, 1 => 1

/-- Finite family whose entrywise supremum does not belong to its topological closure. -/
def err3ClosedFam : Set (Matrix (Fin 3) (Fin 2) ℝ) := {err3Closed0, err3Closed1}

/-- Right-hand side vector for the closure counterexample. -/
def err3ClosedRhs : Fin 3 → ℝ :=
  fun i ↦ match i with | 0 => -1 | 1 => 4 | 2 => 4

/-- **Counterexample without closure (`supremumMatrix 𝒜 ∈ closure 𝒜`).**
On `{err3Closed0, err3Closed1}` with `b = (-1, 4, 4)`, Assumptions 1–2, repaired Assumption 3
`HasCommonPrimalFeasible` (at `(2, 2)`), and compact nonempty `primalFeasibleSet err3Closed0 b`
all hold, yet `supremumMatrix 𝒜 ∉ closure 𝒜` and `perturbMatrix err3Closed0 (supremumMatrix 𝒜)
1 1 (1 / 4) 0` has empty feasible set. -/
theorem thm2_infeasible_without_closure :
    IsBoundedMatrixFamily err3ClosedFam ∧
      HasNonemptyInteriorFeasible err3ClosedFam err3ClosedRhs ∧
      HasCommonPrimalFeasible err3ClosedFam err3ClosedRhs ∧
      (primalFeasibleSet err3Closed0 err3ClosedRhs).Nonempty ∧
      IsCompact (primalFeasibleSet err3Closed0 err3ClosedRhs) ∧
      supremumMatrix err3ClosedFam ∉ closure err3ClosedFam ∧
      (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ noiseSupportBox err3Closed0 1 1 (1 / 4) ∧
      primalFeasibleSet
        (perturbMatrix err3Closed0 (supremumMatrix err3ClosedFam) 1 1 (1 / 4) 0)
        err3ClosedRhs = ∅ := by
  have hbdd : IsBoundedMatrixFamily err3ClosedFam := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨1, fun A hA i j ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      norm_num [err3Closed0, err3Closed1]
  have hint : HasNonemptyInteriorFeasible err3ClosedFam err3ClosedRhs := by
    refine nonemptyInterior_of_exists_strict fun A hA ↦ ⟨fun _ ↦ 2, fun i ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Closed0, err3Closed1,
        err3ClosedRhs]
  have hfeas : HasCommonPrimalFeasible err3ClosedFam err3ClosedRhs := by
    rw [hasCommonPrimalFeasible_iff]
    refine ⟨fun _ ↦ 2, fun A hA ↦ mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ by norm_num⟩⟩
    rcases hA with rfl | rfl <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Closed0, err3Closed1,
        err3ClosedRhs]
  have hne0 : (primalFeasibleSet err3Closed0 err3ClosedRhs).Nonempty :=
    ⟨fun _ ↦ 2, (hasCommonPrimalFeasible_iff.mp hfeas).choose_spec err3Closed0 (Or.inl rfl) |>
      fun _ ↦ mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ by
        fin_cases i <;>
          norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Closed0, err3ClosedRhs],
        fun _ ↦ by norm_num⟩⟩
  have hcomp0 : IsCompact (primalFeasibleSet err3Closed0 err3ClosedRhs) := by
    have hsub : primalFeasibleSet err3Closed0 err3ClosedRhs ⊆
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 4) := by
      intro x hx j _
      rw [mem_primalFeasibleSet_iff] at hx
      have h1 : x 0 ≤ 4 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Closed0, err3ClosedRhs] using hx.1 1
      have h2 : x 1 ≤ 4 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err3Closed0, err3ClosedRhs] using hx.1 2
      match j with
      | 0 => exact ⟨hx.2 0, h1⟩
      | 1 => exact ⟨hx.2 1, h2⟩
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      (isClosed_primalFeasibleSet err3Closed0 err3ClosedRhs) hsub
  have hsup00 : supremumMatrix err3ClosedFam 0 0 = 0 := by
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 3) (Fin 2) ℝ ↦ A 0 0) '' err3ClosedFam) = {-1, 0} := by
      ext y; simp [err3ClosedFam, err3Closed0, err3Closed1]
    rw [himg, csSup_pair]
    norm_num
  have hsup01 : supremumMatrix err3ClosedFam 0 1 = 0 := by
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 3) (Fin 2) ℝ ↦ A 0 1) '' err3ClosedFam) = {0, -1} := by
      ext y; simp [err3ClosedFam, err3Closed0, err3Closed1]
    rw [himg, csSup_pair]
    norm_num
  have hnot_clos : supremumMatrix err3ClosedFam ∉ closure err3ClosedFam := by
    have hfin : err3ClosedFam.Finite := (Set.finite_singleton err3Closed1).insert err3Closed0
    rw [hfin.isClosed.closure_eq]
    rintro (heq | heq)
    · have h := congrFun (congrFun heq 0) 0
      rw [hsup00] at h
      norm_num [err3Closed0] at h
    · have h := congrFun (congrFun heq 0) 1
      rw [hsup01] at h
      norm_num [err3Closed1] at h
  have hZ0 : (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ noiseSupportBox err3Closed0 1 1 (1 / 4) := by
    rw [mem_noiseSupportBox_iff]
    intro i _
    have hs := rowTruncationRadius_nonneg (k := 1) (ε := 1) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (rowNonzeroCount err3Closed0 i)
    exact ⟨neg_nonpos.mpr hs, hs⟩
  have hs0_gt : 1 < rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount err3Closed0 0) := by
    have hcnt : rowNonzeroCount err3Closed0 0 = 1 := by
      rw [rowNonzeroCount_def]
      have h0 : err3Closed0 0 0 ≠ 0 := by norm_num [err3Closed0]
      have h1 : err3Closed0 0 1 = 0 := rfl
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ err3Closed0 0 j ≠ 0) = {0} := by
        ext j; fin_cases j <;> simp [h0, h1]
      rw [hfilt, Finset.card_singleton]
    rw [rowTruncationRadius_def, hcnt]
    have hexp1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hexp1_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hlt : Real.exp 1 < (1 : ℝ) * (Real.exp 1 - 1) / (1 / 4) + 1 := by linarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt
  have hempty : primalFeasibleSet
      (perturbMatrix err3Closed0 (supremumMatrix err3ClosedFam) 1 1 (1 / 4) 0)
      err3ClosedRhs = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_primalFeasibleSet_iff] at hx
    have hp00 : perturbMatrix err3Closed0 (supremumMatrix err3ClosedFam) 1 1 (1 / 4) 0 0 0 = 0 := by
      rw [perturbMatrix_apply]
      have hne : err3Closed0 0 0 ≠ 0 := by norm_num [err3Closed0]
      have ha : err3Closed0 0 0 = -1 := rfl
      rw [ite_eq_right hne, hsup00, Matrix.zero_apply, add_zero, ha]
      exact min_eq_right (by linarith)
    have hp01 : perturbMatrix err3Closed0 (supremumMatrix err3ClosedFam) 1 1 (1 / 4) 0 0 1 = 0 := by
      rw [perturbMatrix_apply]
      have hz : err3Closed0 0 1 = 0 := rfl
      simp [hz]
    have hrow0 := hx.1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp00, hp01, zero_mul, add_zero,
      err3ClosedRhs] at hrow0
    norm_num at hrow0
  refine ⟨hbdd, hint, hfeas, hne0, hcomp0, hnot_clos, hZ0, hempty⟩

/-- **Unbounded feasible region counterexample for Theorem 2 (`lem:feasible`).**
Even with all assumptions (`IsBoundedMatrixFamily`, `HasNonemptyInteriorFeasible`,
`HasCommonPrimalFeasible`, `IsLipschitzConcaveOn`, and `supremumMatrix 𝒜 ∈ 𝒜`), omitting
compactness leaves `primalOptimalSet` empty when maximizing `g(x) = x 0` over `{x ≥ 0 : x ≥ 1}`. -/
theorem thm2_unoptimal_without_compactness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    let 𝒜 : Set (Matrix (Fin 1) (Fin 1) ℝ) := {A}
    let b : Fin 1 → ℝ := fun _ ↦ -1
    let g : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    IsBoundedMatrixFamily 𝒜 ∧
      HasNonemptyInteriorFeasible 𝒜 b ∧
      HasCommonPrimalFeasible 𝒜 b ∧
      IsLipschitzConcaveOn 1 g ∧
      supremumMatrix 𝒜 ∈ 𝒜 ∧
      (primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) 1 1 (1 / 4) 0) b).Nonempty ∧
      primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) 1 1 (1 / 4) 0) b g = ∅ := by
  intro A 𝒜 b g
  have hbdd : IsBoundedMatrixFamily 𝒜 := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨1, fun B hB i j ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hB]
    norm_num [A]
  have hint : HasNonemptyInteriorFeasible 𝒜 b := by
    refine nonemptyInterior_of_exists_strict fun B hB ↦ ⟨fun _ ↦ 2, fun i ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hB]
    norm_num [Matrix.mulVec, dotProduct, A, b]
  have hfeas : HasCommonPrimalFeasible 𝒜 b := by
    rw [hasCommonPrimalFeasible_iff]
    refine ⟨fun _ ↦ 1, fun B hB ↦ mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ zero_le_one⟩⟩
    rw [Set.mem_singleton_iff.mp hB]
    norm_num [Matrix.mulVec, dotProduct, A, b]
  have hg : IsLipschitzConcaveOn 1 g := by
    rw [isLipschitzConcaveOn_iff]
    refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_, convex_univ, fun x _ y _ a c _ _ _ ↦ ?_⟩
    · rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      simpa [g, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
    · dsimp [g]; exact le_rfl
  have hsup : supremumMatrix 𝒜 = A := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    rw [supremumMatrix_apply]
    have himg : ((fun B : Matrix (Fin 1) (Fin 1) ℝ ↦ B 0 0) '' 𝒜) = {-1} := by
      ext y; simp [𝒜, A]
    rw [himg, csSup_singleton]
    rfl
  have hs_pos : 0 < rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount A 0) := by
    refine rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero (j := 0) ?_)
      one_pos one_pos (by norm_num)
    norm_num [A]
  have hpert : perturbMatrix A (supremumMatrix 𝒜) 1 1 (1 / 4) 0 = A := by
    rw [hsup]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have hj : j = 0 := Subsingleton.elim j 0; subst hj
    rw [perturbMatrix_apply]
    have hne : A 0 0 ≠ 0 := by norm_num [A]
    simp only [hne, ↓reduceIte, Matrix.zero_apply, add_zero]
    exact min_eq_right (by dsimp [A]; linarith)
  have hne : (primalFeasibleSet A b).Nonempty :=
    (hasCommonPrimalFeasible_iff.mp hfeas).choose_spec A rfl |> fun _ ↦
      ⟨fun _ ↦ 1, mem_primalFeasibleSet_iff.mpr
        ⟨fun _ ↦ by norm_num [Matrix.mulVec, dotProduct, A, b], fun _ ↦ zero_le_one⟩⟩
  have hempty : primalOptimalSet A b g = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_primalOptimalSet_iff, isMaximizerOn_iff] at hx
    let y : Fin 1 → ℝ := fun j ↦ x j + 1
    have hy : y ∈ primalFeasibleSet A b := by
      rw [mem_primalFeasibleSet_iff]
      have hx0 := (mem_primalFeasibleSet_iff.mp hx.1).1 0
      have hx_nn := (mem_primalFeasibleSet_iff.mp hx.1).2 0
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, A, Matrix.of_apply, b] at hx0 ⊢
        dsimp [y]; linarith
      · have hj : j = 0 := Subsingleton.elim j 0; subst hj
        dsimp [y]; linarith
    have hle := hx.2 y hy
    dsimp [g, y] at hle
    linarith
  refine ⟨hbdd, hint, hfeas, hg, hsup ▸ rfl, ?_, ?_⟩
  · rwa [hpert]
  · rwa [hpert]

end Erratum3

/-! ### Discrepancy 4: Theorem 3 (`thm:lp_accuracy_e`) with `H_{2,2}(A)` alone and Appendix § C -/

section Erratum4

/-- Base constraint matrix for the Theorem 3 counterexample. -/
def err4MatA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -1 / 100
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 1 => -1

/-- Upper-bound constraint matrix for the Theorem 3 counterexample. -/
def err4MatAbar : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1 / 100
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 1 => -1

/-- Constraint matrix family for the Theorem 3 counterexample. -/
def err4Fam : Set (Matrix (Fin 3) (Fin 2) ℝ) := {err4MatA, err4MatAbar}

/-- Right-hand side vector for the Theorem 3 counterexample. -/
def err4Rhs : Fin 3 → ℝ :=
  fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 1

/-- Linear objective `x ↦ x 1` for the Theorem 3 counterexample. -/
def err4Obj : (Fin 2 → ℝ) → ℝ := fun x ↦ x 1

private lemma err4_hoffmanConstant_le : hoffmanConstant err4MatA ≤ 4 := by
  rw [hoffmanConstant_le_iff]
  refine ⟨by norm_num, fun J hJne hJ ↦ ?_⟩
  have huniv_not : ¬ IsHoffmanSurjectiveIndexSet err4MatA Finset.univ := by
    rw [isHoffmanSurjectiveIndexSet_iff_not_exists_dual]
    push Not
    let v : ↥(Finset.univ : Finset (Fin 3)) → ℝ :=
      fun j ↦ if j.1 = 0 then 100 else if j.1 = 1 then 101 else 100
    refine ⟨v, fun j ↦ ?_, ?_, ?_⟩
    · rcases j with ⟨i, _⟩; fin_cases i <;> norm_num [v]
    · intro hz
      have h100 : (100 : ℝ) = 0 := by
        simpa [v] using congrFun hz ⟨0, Finset.mem_univ 0⟩
      norm_num at h100
    · ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 3))
        (fun i ↦ v ⟨i, Finset.mem_univ i⟩ * err4MatA i k), Fin.sum_univ_three]
      fin_cases k <;> norm_num [v, err4MatA]
  have hmod_ge : 1 / 4 ≤ hoffmanSubsetModulus err4MatA J := by
    rw [hoffmanSubsetModulus_eq_sInf hJne hJ]
    refine le_csInf ?_ ?_
    · obtain ⟨i₀, hi₀⟩ := hJne
      let v₀ : J → ℝ := fun j ↦ if j.1 = i₀ then 1 else 0
      refine ⟨_, ⟨v₀, ⟨fun j ↦ by dsimp [v₀]; split_ifs <;> norm_num, ?_⟩, rfl⟩⟩
      rw [Finset.sum_eq_single ⟨i₀, hi₀⟩ (fun j _ hjne ↦ by
        simp [v₀, ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hjne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [v₀]
    · rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
      let w : Fin 3 → ℝ := fun i ↦ if h : i ∈ J then v ⟨i, h⟩ else 0
      have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by
        dsimp [w]
        split_ifs with hi
        · exact hv0 ⟨i, hi⟩
        · exact le_rfl
      have hsum_w : ∑ i : Fin 3, (w i) ^ 2 = ∑ j : J, (v j) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [w, hi]]
        rw [← Finset.sum_coe_sort J fun i ↦ (w i) ^ 2]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [w, j.2]
      have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
        have h := hsum_w.trans hv1
        rw [Fin.sum_univ_three] at h
        linarith
      have hsum_col (k : Fin 2) :
          ∑ j : J, v j * err4MatA j.1 k = ∑ i : Fin 3, w i * err4MatA i k := by
        rw [← Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [w, hi]]
        rw [← Finset.sum_coe_sort J fun i ↦ w i * err4MatA i k]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [w, j.2]
      have hquad :
          ∑ k : Fin 2, (∑ j : J, v j * err4MatA j.1 k) ^ 2 =
            (w 0 - w 2) ^ 2 + (-(w 0) / 100 + w 1 - w 2) ^ 2 := by
        simp_rw [hsum_col]
        rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num [err4MatA]; ring
      have hnot : (0 : Fin 3) ∉ J ∨ (1 : Fin 3) ∉ J ∨ (2 : Fin 3) ∉ J := by
        by_contra hmem
        push Not at hmem
        have hJeq : J = Finset.univ := by
          ext i; fin_cases i <;> simp [hmem]
        exact huniv_not (hJeq ▸ hJ)
      have hsq16 : 1 / 16 ≤ ∑ k : Fin 2, (∑ j : J, v j * err4MatA j.1 k) ^ 2 := by
        rw [hquad]
        rcases hnot with h0 | h1 | h2
        · have hw0z : w 0 = 0 := by simp [w, h0]
          rw [hw0z] at hw_sq ⊢
          rcases le_total (w 2) (1 / 2) with hle | hge
          · have hw1_ge : 3 / 4 ≤ w 1 := by nlinarith [hw0 1, hw0 2]
            nlinarith
          · nlinarith
        · have hw1z : w 1 = 0 := by simp [w, h1]
          rw [hw1z] at hw_sq ⊢
          rcases le_total (w 2) (1 / 2) with hle | hge
          · have hw0_ge : 3 / 4 ≤ w 0 := by nlinarith [hw0 0, hw0 2]
            nlinarith
          · nlinarith [hw0 0, hw0 2]
        · have hw2z : w 2 = 0 := by simp [w, h2]
          rw [hw2z] at hw_sq ⊢
          rcases le_total (w 0) (1 / 2) with hle | hge
          · have hw1_ge : 3 / 4 ≤ w 1 := by nlinarith [hw0 0, hw0 1]
            nlinarith
          · nlinarith
      have hsq4 : (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num
      calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := hsq4
        _ ≤ Real.sqrt (∑ k : Fin 2, (∑ j : J, v j * err4MatA j.1 k) ^ 2) :=
            Real.sqrt_le_sqrt hsq16
  exact (inv_anti₀ (by norm_num) hmod_ge).trans_eq (by norm_num)

/-- **Counterexample to unrepaired Theorem 3 (`ACC/LCSS/4-Accuracy.tex:109-125`).**
On `(err4Fam, err4MatA, err4Rhs, err4Obj)` (`m = 3, n = 2`, `k = 1`, `\varepsilon = 1`,
`\delta = 1 / 4`), every assumption of the paper (Assumptions 1–4, `HasCommonPrimalFeasible`,
compactness, `SameZeroSupport`, and `supremumMatrix 𝒜 \in 𝒜`) holds with `x^* = (0, 1)`,
`\bar{x} = (-2, 1)` (`\Vert\bar{x}\Vert_2 = \sqrt{5}`), `H_{2,2}(A) \le 4`, and
`\xi = \Vert A - \bar{A}\Vert_F = 1 / 50`, giving literal Theorem 3 RHS `\le 6 / 25`, yet for
every measurable optimal selector `\tilde{x}(Z)` of `(DP-P)` the expected objective gap exceeds
`99 / 100 > 6 / 25`. -/
theorem thm3_unrepaired_hoffman_bound_fails :
    let xStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
    let xbar : Fin 2 → ℝ := fun j ↦ if j = 0 then -2 else 1
    IsBoundedMatrixFamily err4Fam ∧
      HasNonemptyInteriorFeasible err4Fam err4Rhs ∧
      HasCommonPrimalFeasible err4Fam err4Rhs ∧
      SameZeroSupport err4MatA err4MatAbar ∧
      IsLipschitzConcaveOn 1 err4Obj ∧
      supremumMatrix err4Fam ∈ err4Fam ∧
      xStar ∈ primalOptimalSet err4MatA err4Rhs err4Obj ∧
      IsMaximizerOn (halfspaceRegion err4MatA err4Rhs)
        (fun x ↦ Real.sqrt (∑ j : Fin 2, (x j) ^ 2)) xbar ∧
      (∀ xTilde : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → ℝ,
        Measurable xTilde →
        (∀ Z ∈ noiseSupportBox err4MatA 1 1 (1 / 4),
          xTilde Z ∈ primalOptimalSet
            (perturbMatrix err4MatA (supremumMatrix err4Fam) 1 1 (1 / 4) Z) err4Rhs err4Obj) →
        ((1 : ℝ≥0) : ℝ) * Real.sqrt (∑ j : Fin 2, (xbar j) ^ 2) * hoffmanConstant err4MatA *
            xiBound err4MatA (supremumMatrix err4Fam) 1 1 (1 / 4) <
          ∫ Z, |err4Obj xStar - err4Obj (xTilde Z)| ∂noiseMatrixMeasure err4MatA 1 1 (1 / 4)) := by
  intro xStar xbar
  have hbdd : IsBoundedMatrixFamily err4Fam := by
    rw [isBoundedMatrixFamily_iff]
    refine ⟨1, fun A hA i j ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num [err4MatA, err4MatAbar]
  have hint : HasNonemptyInteriorFeasible err4Fam err4Rhs := by
    refine nonemptyInterior_of_exists_strict fun A hA ↦
      ⟨fun j ↦ if j = 0 then -1 / 2 else 1 / 2, fun i ↦ ?_⟩
    rcases hA with rfl | rfl <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4MatAbar, err4Rhs]
  have hfeas : HasCommonPrimalFeasible err4Fam err4Rhs := by
    rw [hasCommonPrimalFeasible_iff]
    refine ⟨0, fun A hA ↦ mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩⟩
    fin_cases i <;> norm_num [Matrix.mulVec, err4Rhs]
  have hsupp : SameZeroSupport err4MatA err4MatAbar := by
    rw [sameZeroSupport_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [err4MatA, err4MatAbar]
  have hg : IsLipschitzConcaveOn 1 err4Obj := by
    rw [isLipschitzConcaveOn_iff]
    refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_, convex_univ, fun x _ y _ a c _ _ _ ↦ ?_⟩
    · rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      simpa [err4Obj, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
    · dsimp [err4Obj]; exact le_rfl
  have hsup : supremumMatrix err4Fam = err4MatAbar := by
    ext i j
    rw [supremumMatrix_apply]
    have himg : ((fun A : Matrix (Fin 3) (Fin 2) ℝ ↦ A i j) '' err4Fam) =
        {err4MatA i j, err4MatAbar i j} := by
      ext y; simp [err4Fam]
    rw [himg, csSup_pair]
    fin_cases i <;> fin_cases j <;> norm_num [err4MatA, err4MatAbar]
  have hxStar : xStar ∈ primalOptimalSet err4MatA err4Rhs err4Obj := by
    rw [mem_primalOptimalSet_iff, isMaximizerOn_iff]
    refine ⟨mem_primalFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun y hy ↦ ?_⟩
    · fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs, xStar]
    · fin_cases j <;> norm_num [xStar]
    · rw [mem_primalFeasibleSet_iff] at hy
      have hy1 : y 1 ≤ 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs] using hy.1 1
      simpa [err4Obj, xStar] using hy1
  have hxbar : IsMaximizerOn (halfspaceRegion err4MatA err4Rhs)
      (fun x ↦ Real.sqrt (∑ j : Fin 2, (x j) ^ 2)) xbar := by
    rw [isMaximizerOn_iff]
    refine ⟨mem_halfspaceRegion_iff.mpr fun i ↦ ?_, fun y hy ↦ ?_⟩
    · fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs, xbar]
    · rw [mem_halfspaceRegion_iff] at hy
      have hr0 : y 0 - y 1 / 100 ≤ 0 := by
        have h0 := hy 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs,
          Matrix.of_apply] at h0
        linarith
      have hr1 : y 1 ≤ 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs] using hy 1
      have hr2 : -y 0 - y 1 ≤ 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs] using hy 2
      have hy1_lo : -1 ≤ y 1 := by linarith
      have hy0_lo : -2 ≤ y 0 := by linarith
      have hy0_hi : y 0 ≤ 2 := by linarith
      have hsq : ∑ j : Fin 2, (y j) ^ 2 ≤ ∑ j : Fin 2, (xbar j) ^ 2 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        have hxbar_sq : (xbar 0) ^ 2 + (xbar 1) ^ 2 = 5 := by norm_num [xbar]
        rw [hxbar_sq]
        nlinarith
      exact Real.sqrt_le_sqrt hsq
  have hcnt0 : rowNonzeroCount err4MatA 0 = 2 := by
    rw [rowNonzeroCount_def]
    have h00 : err4MatA 0 0 ≠ 0 := by norm_num [err4MatA]
    have h01 : err4MatA 0 1 ≠ 0 := by norm_num [err4MatA]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ err4MatA 0 j ≠ 0) = Finset.univ := by
      ext j; fin_cases j <;> simp [h00, h01]
    rw [hfilt, Finset.card_fin]
  set s₀ : ℝ := rowTruncationRadius 1 1 (1 / 4) (rowNonzeroCount err4MatA 0)
  have hs₀_eq : s₀ = Real.log (8 * (Real.exp 1 - 1) + 1) := by
    dsimp [s₀]; rw [rowTruncationRadius_def, hcnt0]; ring_nf
  have hs₀_gt : 2 < s₀ := by
    rw [hs₀_eq]
    have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hexp1' : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp 2 < 8 * (Real.exp 1 - 1) + 1 := by rw [hexp2]; nlinarith
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hlt
  have hs₀_pos : 0 < s₀ := by linarith
  have hxi_eq : xiBound err4MatA (supremumMatrix err4Fam) 1 1 (1 / 4) = 1 / 50 := by
    have hnlt : ¬ ∀ i j, err4MatA i j + 2 * rowTruncationRadius 1 1 (1 / 4)
        (rowNonzeroCount err4MatA i) < supremumMatrix err4Fam i j := by
      intro hlt
      have h00 := hlt 0 0
      rw [hsup] at h00
      change 1 + 2 * s₀ < 1 at h00
      linarith
    rw [xiBound_of_not_lt hnlt, frobeniusNorm_eq_sqrt_sum_sq, hsup, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, Matrix.sub_apply]
    have hsum_eq :
        ((err4MatA 0 0 - err4MatAbar 0 0) ^ 2 + (err4MatA 0 1 - err4MatAbar 0 1) ^ 2) +
          ((err4MatA 1 0 - err4MatAbar 1 0) ^ 2 + (err4MatA 1 1 - err4MatAbar 1 1) ^ 2) +
          ((err4MatA 2 0 - err4MatAbar 2 0) ^ 2 + (err4MatA 2 1 - err4MatAbar 2 1) ^ 2) =
          (1 / 50 : ℝ) ^ 2 := by
      norm_num [err4MatA, err4MatAbar]
    rw [hsum_eq, Real.sqrt_sq (by norm_num)]
  have hnorm_xbar : Real.sqrt (∑ j : Fin 2, (xbar j) ^ 2) ≤ 3 := by
    have hsum : ∑ j : Fin 2, (xbar j) ^ 2 = 5 := by
      rw [Fin.sum_univ_two]; norm_num [xbar]
    rw [hsum]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrhs_le :
      ((1 : ℝ≥0) : ℝ) * Real.sqrt (∑ j : Fin 2, (xbar j) ^ 2) * hoffmanConstant err4MatA *
          xiBound err4MatA (supremumMatrix err4Fam) 1 1 (1 / 4) ≤ 6 / 25 := by
    rw [NNReal.coe_one, one_mul, hxi_eq]
    have h1 := mul_le_mul hnorm_xbar err4_hoffmanConstant_le
      (hoffmanConstant_nonneg _) (by norm_num)
    linarith
  refine ⟨hbdd, hint, hfeas, hsupp, hg, by rw [hsup]; exact Or.inr rfl, hxStar, hxbar, ?_⟩
  intro xTilde hxTilde_meas hxTilde_opt
  let μ := noiseMatrixMeasure err4MatA 1 1 (1 / 4)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_noiseMatrixMeasure err4MatA one_pos one_pos (by norm_num)
  let B : Set (Matrix (Fin 3) (Fin 2) ℝ) :=
    noiseSupportBox err4MatA 1 1 (1 / 4) ∩ {Z | -s₀ + 1 / 50 ≤ Z 0 1}
  have hBm : MeasurableSet B :=
    (measurableSet_noiseSupportBox _ _ _ _).inter
      (measurableSet_Ici.preimage Matrix.measurable_apply)
  have hB_gap : ∀ Z ∈ B, 1 ≤ |err4Obj xStar - err4Obj (xTilde Z)| := by
    intro Z ⟨hZ, hZ01⟩
    let Atilde := perturbMatrix err4MatA (supremumMatrix err4Fam) 1 1 (1 / 4) Z
    have h00_lo : err4MatA 0 0 ≤ Atilde 0 0 :=
      entry_le_perturbMatrix (entry_le_supremumMatrix hbdd (Or.inl rfl)) hZ 0 0
    have h00_hi : Atilde 0 0 ≤ supremumMatrix err4Fam 0 0 :=
      perturbMatrix_le_upper (entry_le_supremumMatrix hbdd (Or.inl rfl)) 1 1 (1 / 4) Z 0 0
    have h00 : Atilde 0 0 = 1 := by
      rw [hsup] at h00_hi
      have ha : err4MatA 0 0 = 1 := rfl
      have hb : err4MatAbar 0 0 = 1 := rfl
      linarith
    have h01 : Atilde 0 1 = 1 / 100 := by
      dsimp only [Atilde]
      rw [perturbMatrix_apply, hsup]
      have hne : err4MatA 0 1 ≠ 0 := by norm_num [err4MatA]
      have ha : err4MatA 0 1 = -1 / 100 := rfl
      have hb : err4MatAbar 0 1 = 1 / 100 := rfl
      rw [ite_eq_right hne, ha, hb]
      exact min_eq_right (by
        have hZ01' : -s₀ + 1 / 50 ≤ Z 0 1 := hZ01
        change -1 / 100 + s₀ + Z 0 1 ≥ 1 / 100
        linarith)
    have hx_feas := (mem_primalOptimalSet_iff.mp (hxTilde_opt Z hZ)).1
    rw [mem_primalFeasibleSet_iff] at hx_feas
    have hrow0 : (Atilde *ᵥ xTilde Z) 0 ≤ err4Rhs 0 := hx_feas.1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, err4Rhs] at hrow0
    have hx1_nonneg : 0 ≤ xTilde Z 1 := hx_feas.2 1
    have hx0_nonneg : 0 ≤ xTilde Z 0 := hx_feas.2 0
    have hx1_zero : xTilde Z 1 = 0 := by linarith
    simp [err4Obj, xStar, hx1_zero]
  let E : Set (Matrix (Fin 3) (Fin 2) ℝ) :=
    (fun Z : Matrix (Fin 3) (Fin 2) ℝ ↦ Z 0 1) ⁻¹' Set.Ico (-s₀) (-s₀ + 1 / 50)
  have hBc_sub : Bᶜ ⊆ (noiseSupportBox err4MatA 1 1 (1 / 4))ᶜ ∪ E := by
    intro Z hZ
    by_cases hbox : Z ∈ noiseSupportBox err4MatA 1 1 (1 / 4)
    · refine Or.inr ⟨(mem_noiseSupportBox_iff.mp hbox 0 1).1, ?_⟩
      by_contra hge
      exact hZ ⟨hbox, not_lt.mp hge⟩
    · exact Or.inl hbox
  have hE_real : μ.real E = (Real.exp (1 / 50) - 1) / (2 * (Real.exp s₀ - 1)) := by
    have hmap : μ.map (fun Z : Matrix (Fin 3) (Fin 2) ℝ ↦ Z 0 1) =
        truncatedLaplaceMeasure 0 1 s₀ := by
      simpa [μ, s₀] using noiseMatrixMeasure_map_entry_local err4MatA one_pos one_pos
        (by norm_num) (i := 0) (j := 1) (by norm_num [err4MatA])
    rw [measureReal_def,
      ← Measure.map_apply (Matrix.measurable_apply (i := 0) (j := 1)) measurableSet_Ico,
      hmap, ← measureReal_def]
    simpa [zero_sub] using measureReal_Ico_left_truncatedLaplaceMeasure one_pos hs₀_pos
      (by norm_num) (by linarith : (1 / 50 : ℝ) ≤ s₀) 0
  have hE_lt : μ.real E < 1 / 100 := by
    rw [hE_real]
    have hexp_s : Real.exp s₀ - 1 = 8 * (Real.exp 1 - 1) := by
      rw [hs₀_eq, Real.exp_log (by linarith [Real.exp_one_gt_d9])]
      ring
    have hexp_den : 27 < 2 * (Real.exp s₀ - 1) := by
      rw [hexp_s]
      linarith [Real.exp_one_gt_d9]
    have hexp_num : Real.exp (1 / 50 : ℝ) - 1 ≤ 1 / 49 := by
      have hneg : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
      have hinv : Real.exp (1 / 50 : ℝ) ≤ 50 / 49 := by
        rw [show Real.exp (1 / 50 : ℝ) = (Real.exp (-(1 / 50 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hneg |>.trans_eq (by norm_num)
      linarith
    have hdiv : (Real.exp (1 / 50 : ℝ) - 1) / (2 * (Real.exp s₀ - 1)) < (1 / 49) / 27 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hexp_num (by linarith))
        (div_lt_div_of_pos_left (by positivity) (by positivity) hexp_den)
    linarith
  have hbox_null : μ.real (noiseSupportBox err4MatA 1 1 (1 / 4))ᶜ = 0 := by
    have hnull : μ (noiseSupportBox err4MatA 1 1 (1 / 4))ᶜ = 0 :=
      ae_iff.mp (ae_mem_noiseSupportBox err4MatA one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 4))
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hBc_lt : μ.real Bᶜ < 1 / 100 :=
    (measureReal_mono hBc_sub).trans_lt
      ((measureReal_union_le _ _).trans_lt (by linarith))
  have hB_gt : (99 / 100 : ℝ) < μ.real B := by
    have hcompl := probReal_compl_eq_one_sub hBm (μ := μ)
    linarith
  have hint_gap : Integrable (fun Z ↦ |err4Obj xStar - err4Obj (xTilde Z)|) μ := by
    have hmeas : Measurable (fun Z ↦ |err4Obj xStar - err4Obj (xTilde Z)|) := by
      refine continuous_abs.measurable.comp (measurable_const.sub ?_)
      exact (measurable_pi_apply 1).comp hxTilde_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_noiseSupportBox err4MatA one_pos one_pos (by norm_num)] with Z hZ
    have hx_orig : xTilde Z ∈ primalFeasibleSet err4MatA err4Rhs :=
      mem_primalFeasibleSet_of_mem_privatized_optimal hbdd (Or.inl rfl) err4Rhs err4Obj hZ
        (hxTilde_opt Z hZ)
    rw [mem_primalFeasibleSet_iff] at hx_orig
    have hy1 : xTilde Z 1 ≤ 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, err4MatA, err4Rhs] using hx_orig.1 1
    have hy0 : 0 ≤ xTilde Z 1 := hx_orig.2 1
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    dsimp [err4Obj, xStar]
    exact ⟨by linarith, by linarith⟩
  have hset_ge : μ.real B ≤ ∫ Z in B, |err4Obj xStar - err4Obj (xTilde Z)| ∂μ := by
    calc μ.real B = ∫ _ in B, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ Z in B, |err4Obj xStar - err4Obj (xTilde Z)| ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint_gap.integrableOn hBm hB_gap
  have htot_ge :
      ∫ Z in B, |err4Obj xStar - err4Obj (xTilde Z)| ∂μ ≤
        ∫ Z, |err4Obj xStar - err4Obj (xTilde Z)| ∂μ :=
    setIntegral_le_integral hint_gap (ae_of_all _ fun _ ↦ abs_nonneg _)
  linarith

/-- **Strictness in Appendix § C (`5-Appendix.tex:201-214`).**
Because truncation strictly decreases the second moment below `2 * (k / \varepsilon)^2`
(`integral_sq_sub_truncatedLaplaceMeasure_lt`), both the entrywise shifted second moment and the
expected squared Frobenius norm are strictly smaller than the equality claimed in Appendix § C
(and strictly smaller than the weakened bound `\xi^2` whenever clamping or `m \ge 2` or
`n_j^0 \ge 1` occurs). -/
theorem appendixC_moment_strict_ineq :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let s : ℝ := rowTruncationRadius 1 1 (1 / 4) 1
    ∫ y, (y + s) ^ 2 ∂truncatedLaplaceMeasure 0 1 s < 2 * (1 / 1 : ℝ) ^ 2 + s ^ 2 ∧
      ∫ Z, (∑ i : Fin 2, ∑ j : Fin 1, (Z i j + s) ^ 2) ∂noiseMatrixMeasure A 1 1 (1 / 4) <
        ∑ _ : Fin 2, (2 * (2 : ℝ) * (1 / 1 : ℝ) ^ 2 * 1 + (1 * s) ^ 2) := by
  intro A s
  have hs_pos : 0 < s := rowTruncationRadius_pos le_rfl one_pos one_pos (by norm_num)
  have hprob : IsProbabilityMeasure (truncatedLaplaceMeasure 0 1 s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure one_pos hs_pos 0
  have hint1 : Integrable (fun y : ℝ ↦ y ^ 2) (truncatedLaplaceMeasure 0 1 s) := by
    simpa only [sub_zero, sq_abs] using integrable_pow_abs_sub_truncatedLaplaceMeasure 0 1 s 2
  have hint2 : Integrable (fun y : ℝ ↦ 2 * s * y) (truncatedLaplaceMeasure 0 1 s) :=
    (integrable_id_truncatedLaplaceMeasure 0 1 s).const_mul (2 * s)
  have hint12 : Integrable (fun y : ℝ ↦ y ^ 2 + 2 * s * y) (truncatedLaplaceMeasure 0 1 s) :=
    hint1.add hint2
  have heq : (fun y : ℝ ↦ (y + s) ^ 2) = fun y ↦ (y ^ 2 + 2 * s * y) + s ^ 2 := by ext y; ring
  have hscalar :
      ∫ y, (y + s) ^ 2 ∂truncatedLaplaceMeasure 0 1 s < 2 * (1 / 1 : ℝ) ^ 2 + s ^ 2 := by
    rw [heq, integral_add hint12 (integrable_const _), integral_add hint1 hint2,
      integral_const_mul, integral_id_truncatedLaplaceMeasure one_pos hs_pos 0, mul_zero, add_zero,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hlt := integral_sq_sub_truncatedLaplaceMeasure_lt one_pos hs_pos 0
    simp only [sub_zero] at hlt
    linarith
  have hcnt : ∀ i : Fin 2, rowNonzeroCount A i = 1 := fun i ↦ by
    rw [rowNonzeroCount_def]
    have hfilt : (Finset.univ.filter fun j : Fin 1 ↦ A i j ≠ 0) = Finset.univ := by
      ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [A]
    rw [hfilt, Finset.card_fin]
  have hmap_i : ∀ i : Fin 2,
      (noiseMatrixMeasure A 1 1 (1 / 4)).map (fun Z ↦ Z i 0) = truncatedLaplaceMeasure 0 1 s :=
    fun i ↦ by
      simpa [s, hcnt i] using noiseMatrixMeasure_map_entry_local A one_pos one_pos (by norm_num)
        (i := i) (j := 0) (by norm_num [A])
  have hintZ : ∀ i : Fin 2,
      Integrable (fun Z : Matrix (Fin 2) (Fin 1) ℝ ↦ (Z i 0 + s) ^ 2)
        (noiseMatrixMeasure A 1 1 (1 / 4)) := fun i ↦ by
    have hm : Measurable (fun y : ℝ ↦ (y + s) ^ 2) :=
      (measurable_id.add measurable_const).pow_const 2
    have hint_y : Integrable (fun y : ℝ ↦ (y + s) ^ 2) (truncatedLaplaceMeasure 0 1 s) := by
      rw [heq]
      exact hint12.add (integrable_const (s ^ 2))
    rw [← hmap_i i] at hint_y
    exact (integrable_map_measure hm.aestronglyMeasurable
      (Matrix.measurable_apply (i := i) (j := 0)).aemeasurable).mp hint_y
  have hmat :
      ∫ Z, (∑ i : Fin 2, ∑ j : Fin 1, (Z i j + s) ^ 2) ∂noiseMatrixMeasure A 1 1 (1 / 4) <
        ∑ _ : Fin 2, (2 * (2 : ℝ) * (1 / 1 : ℝ) ^ 2 * 1 + (1 * s) ^ 2) := by
    simp_rw [Fin.sum_univ_one]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hintZ i]
    have hterm : ∀ i : Fin 2,
        ∫ Z, (Z i 0 + s) ^ 2 ∂noiseMatrixMeasure A 1 1 (1 / 4) <
          2 * (2 : ℝ) * (1 / 1 : ℝ) ^ 2 * 1 + (1 * s) ^ 2 := fun i ↦ by
      have him := integral_map (μ := noiseMatrixMeasure A 1 1 (1 / 4))
        Matrix.measurable_apply.aemeasurable (f := fun y : ℝ ↦ (y + s) ^ 2) (by fun_prop)
        (φ := fun Z : Matrix (Fin 2) (Fin 1) ℝ ↦ Z i 0)
      rw [hmap_i i] at him
      rw [← him]
      linarith [hscalar]
    exact Finset.sum_lt_sum (fun i _ ↦ (hterm i).le) ⟨0, Finset.mem_univ 0, hterm 0⟩
  exact ⟨hscalar, hmat⟩

end Erratum4

end Papers.arxiv_2409_08364

end
