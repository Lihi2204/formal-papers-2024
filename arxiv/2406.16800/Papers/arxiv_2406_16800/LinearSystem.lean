module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, Elżbieta Ratajczyk, "From
   snapping-out Brownian motions to Walsh’s spider processes on star-like graphs",
   arXiv:2406.16800, https://arxiv.org/abs/2406.16800, DOI: https://doi.org/10.4171/dm/1020.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.ReversibleSemigroup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Linear Systems, Boundary Resolvents, and Snapping-Out Intensity Matrices

Algebraic and Markov-semigroup foundations for snapping-out Brownian motion on a star-like graph
with $k \ge 2$ rays: (1) the singularly perturbed resolvent linear system and its $\varepsilon \to
0^+$ limit, (2) the unscaled transmission boundary system for arbitrary nonnegative permeabilities
$c_i \ge 0$, and (3) the snapping-out intensity matrix $Q$, Walsh weights $\alpha(c)$, normalized
generator $Q_0$, spectral gap $\omega$, Saloff-Coste mixing and derivative bounds, and the
scale-invariant Kelvin bound constant $M(c)$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2406.16800»`:

* `ResolventSystemEq`, `resolventSystemLimit`, `existsUnique_resolventSystem`,
  `resolventSystemSol`, `sum_mul_resolventSystemSol`, `tendsto_resolventSystemSol`.
* `BoundarySystemEq`, `existsUnique_boundarySystem`, `boundarySystemSol`,
  `boundarySystemSol_eq_resolventSystemSol`.
* `walshWeights`, `walshWeights_pos`, `sum_walshWeights`, `isProbDist_walshWeights`,
  `walshWeights_smul`, `walshWeights_div_eq`.
* `snappingIntensityMatrix`, `isMarkovGenerator_snappingIntensityMatrix`,
  `isReversibleMeasure_snappingIntensityMatrix`, `snappingIntensityMatrix_smul`,
  `maxDepartureRate_snappingIntensityMatrix`.
* `maxPermeability`, `maxPermeability_pos`, `le_maxPermeability`, `maxPermeability_smul`.
* `normalizedIntensityMatrix`, `normalizedIntensityMatrix_smul`,
  `isIrreducible_uniformizedChain_normalized`, `snappingSpectralGap`, `snappingSpectralGap_pos`,
  `snappingSpectralGap_smul`, `markovSpectralGap_snappingIntensityMatrix`.
* `abs_exp_smul_normalized_sub_walshWeights_le`, `abs_exp_smul_snapping_sub_walshWeights_le`,
  `abs_exp_smul_snapping_mul_le`, `kelvinRowConst`, `kelvinM0`, `kelvinBoundConst`,
  `kelvinBoundConst_smul`, `one_le_kelvinBoundConst`, `sum_abs_exp_smul_snapping_mul_row_le`,
  `integrableOn_abs_exp_smul_snapping_mul`, `integral_Ioi_abs_exp_smul_snapping_mul_le`.

## Source correspondence

`fromsotows.tex` (`arXiv:2406.16800`):
* Lemma `\label{lemik}`, eqs `\eqref{tgt:1}`–`\eqref{tgt:4}`: `ResolventSystemEq`,
  `existsUnique_resolventSystem`, `resolventSystemSol`, `sum_mul_resolventSystemSol`,
  `resolventSystemLimit`, `tendsto_resolventSystemSol`.
* Proposition `\label{tgt:prop1}`, eqs `\eqref{intro:1}`, `\eqref{tgt:8}`: `BoundarySystemEq`,
  `existsUnique_boundarySystem`, `boundarySystemSol`, `boundarySystemSol_eq_resolventSystemSol`.
* Section 4.2, eqs `\eqref{coo:3}`–`\eqref{coo:6}`: `walshWeights`, `snappingIntensityMatrix`,
  `maxPermeability`, `normalizedIntensityMatrix`, `snappingSpectralGap`,
  `abs_exp_smul_normalized_sub_walshWeights_le`, `kelvinRowConst`, `kelvinBoundConst`,
  `kelvinBoundConst_smul`.
* Lemma `\label{coo:lem1}` (Steps II–III), eqs `\eqref{coo:12}`–`\eqref{coo:14}`:
  `abs_exp_smul_snapping_sub_walshWeights_le`, `abs_exp_smul_snapping_mul_le`, `kelvinM0`,
  `sum_abs_exp_smul_snapping_mul_row_le`, `integral_Ioi_abs_exp_smul_snapping_mul_le`.

-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_16800

/-! ### 0. Diagonal-dominance and finite-sum helpers -/

private lemma cast_sub_one_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma card_univ_erase_fin {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hk, Nat.cast_one]

private lemma sum_avg_erase_sub_eq_zero {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, f j) - f i) = 0 := by
  have hdouble : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f j = ((k : ℝ) - 1) * ∑ j : Fin k, f j :=
    calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f j
        = ∑ i : Fin k, ((∑ j : Fin k, f j) - f i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_erase_eq_sub (Finset.mem_univ i)
      _ = (k : ℝ) * (∑ j : Fin k, f j) - ∑ j : Fin k, f j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ((k : ℝ) - 1) * ∑ j : Fin k, f j := by ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdouble]
  field_simp [(cast_sub_one_pos hk).ne']; ring

private lemma abs_mulVec_max_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (y : ι → ℝ) (i₀ : ι) :
    ∃ m : ι, |y i₀| ≤ |y m| ∧
      (|M m m| - ∑ j ∈ Finset.univ.erase m, |M m j|) * |y m| ≤ |(M *ᵥ y) m| := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |y j|) ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨m, hm i₀ (Finset.mem_univ i₀), ?_⟩
  have hrow : M m m * y m = (M *ᵥ y) m - ∑ j ∈ Finset.univ.erase m, M m j * y j := by
    have hsplit : (M *ᵥ y) m = M m m * y m + ∑ j ∈ Finset.univ.erase m, M m j * y j := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
    linarith
  have habs : |M m m| * |y m| ≤ |(M *ᵥ y) m| + (∑ j ∈ Finset.univ.erase m, |M m j|) * |y m| :=
    calc |M m m| * |y m| = |(M *ᵥ y) m - ∑ j ∈ Finset.univ.erase m, M m j * y j| := by
            rw [← abs_mul, hrow]
      _ ≤ |(M *ᵥ y) m| + |∑ j ∈ Finset.univ.erase m, M m j * y j| := abs_sub _ _
      _ ≤ |(M *ᵥ y) m| + ∑ j ∈ Finset.univ.erase m, |M m j * y j| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |(M *ᵥ y) m| + ∑ j ∈ Finset.univ.erase m, |M m j| * |y m| := by
            gcongr with j _; rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) (abs_nonneg _)
      _ = |(M *ᵥ y) m| + (∑ j ∈ Finset.univ.erase m, |M m j|) * |y m| := by rw [Finset.sum_mul]
  linarith

private lemma diagDominant_mulVec_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hdom : ∀ i, δ + ∑ j ∈ Finset.univ.erase i, |M i j| ≤ |M i i|) (y : ι → ℝ) (i : ι) :
    ∃ m : ι, δ * |y i| ≤ |(M *ᵥ y) m| := by
  obtain ⟨m, hle, hmv⟩ := abs_mulVec_max_ge M y i
  exact ⟨m, ((mul_le_mul_of_nonneg_left hle hδ).trans
    (mul_le_mul_of_nonneg_right (by linarith [hdom m]) (abs_nonneg _))).trans hmv⟩

private lemma existsUnique_mulVec_of_strictDiagDominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|)
    (b : ι → ℝ) : ∃! x : ι → ℝ, M *ᵥ x = b := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro y hy; by_contra hy0
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, y i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hy0 (funext hall)
    obtain ⟨m, hle, hmv⟩ := abs_mulVec_max_ge M y i₀
    have hmul0 : (M *ᵥ y) m = 0 := congrFun hy m
    rw [hmul0, abs_zero] at hmv
    linarith [mul_pos (sub_pos.mpr (hdom m)) (lt_of_lt_of_le (abs_pos.mpr hi₀) hle)]
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) b
  exact ⟨x, hx, fun y hy ↦ hinj (hy.trans hx.symm)⟩

/-! ### 1. Singularly perturbed resolvent linear system -/

section ResolventSystem
variable {k : ℕ}

/-- The singularly perturbed linear system for the resolvent boundary coefficients. -/
def ResolventSystemEq (A B C : Fin k → ℝ) (ε : ℝ) (D : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, ε * A i * D i =
    ε * B i + ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - C i - D i
/-- Definitional expansion of `ResolventSystemEq`. -/
theorem resolventSystemEq_def (A B C : Fin k → ℝ) (ε : ℝ) (D : Fin k → ℝ) :
    ResolventSystemEq A B C ε D ↔ ∀ i : Fin k, ε * A i * D i =
      ε * B i + ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - C i - D i := Iff.rfl
@[simp, grind =] theorem resolventSystemEq_iff {A B C : Fin k → ℝ} {ε : ℝ} {D : Fin k → ℝ} :
    ResolventSystemEq A B C ε D ↔ ∀ i : Fin k, ε * A i * D i =
      ε * B i + ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - C i - D i := Iff.rfl

/-- Weighted conservation law for `ResolventSystemEq` at `ε ≠ 0`: `∑ i, A i * D i = ∑ i, B i`. -/
theorem sum_mul_eq_of_resolventSystemEq (hk : 2 ≤ k) {A B C D : Fin k → ℝ} {ε : ℝ}
    (hε : ε ≠ 0) (hD : ResolventSystemEq A B C ε D) :
    ∑ i : Fin k, A i * D i = ∑ i : Fin k, B i := by
  have hsum : ∑ i : Fin k, ε * A i * D i = ∑ i : Fin k, ε * B i := by
    calc ∑ i : Fin k, ε * A i * D i
        = ∑ i : Fin k, (ε * B i + (((k : ℝ) - 1)⁻¹ *
            (∑ j ∈ Finset.univ.erase i, (C j + D j)) - (C i + D i))) :=
          Finset.sum_congr rfl fun i _ ↦ by linarith [hD i]
      _ = ∑ i : Fin k, ε * B i := by
          rw [Finset.sum_add_distrib, sum_avg_erase_sub_eq_zero hk (fun j ↦ C j + D j), add_zero]
  exact mul_left_cancel₀ hε (by simpa only [Finset.mul_sum, mul_assoc] using hsum)

/-- Explicit $\varepsilon \to 0^+$ limit of the solution of `ResolventSystemEq`:
`resolventSystemLimit A B C i = (∑ j, (B j + A j * C j)) / (∑ j, A j) - C i`. -/
noncomputable def resolventSystemLimit (A B C : Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ j : Fin k, (B j + A j * C j)) / (∑ j : Fin k, A j) - C i
/-- Definitional expansion of `resolventSystemLimit`. -/
theorem resolventSystemLimit_def (A B C : Fin k → ℝ) :
    resolventSystemLimit A B C =
      fun i ↦ (∑ j : Fin k, (B j + A j * C j)) / (∑ j : Fin k, A j) - C i := rfl
@[simp, grind =] theorem resolventSystemLimit_apply (A B C : Fin k → ℝ) (i : Fin k) :
    resolventSystemLimit A B C i =
      (∑ j : Fin k, (B j + A j * C j)) / (∑ j : Fin k, A j) - C i := rfl
/-- The collapsed boundary value `C i + resolventSystemLimit A B C i` is independent of `i`. -/
theorem add_resolventSystemLimit (A B C : Fin k → ℝ) (i : Fin k) :
    C i + resolventSystemLimit A B C i = (∑ j : Fin k, (B j + A j * C j)) / (∑ j : Fin k, A j) := by
  simp [resolventSystemLimit_apply]

/-- The collapsed limit satisfies the weighted conservation law `∑ i, A i * D⁰ i = ∑ i, B i`. -/
theorem sum_mul_resolventSystemLimit (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) :
    ∑ i : Fin k, A i * resolventSystemLimit A B C i = ∑ i : Fin k, B i := by
  have hsumA : 0 < ∑ j : Fin k, A j :=
    Finset.sum_pos (fun j _ ↦ hA j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set μ : ℝ := (∑ j : Fin k, (B j + A j * C j)) / (∑ j : Fin k, A j)
  calc ∑ i : Fin k, A i * resolventSystemLimit A B C i
      = (∑ i : Fin k, A i) * μ - ∑ i : Fin k, A i * C i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [resolventSystemLimit_apply, μ, mul_sub]
    _ = (∑ j : Fin k, (B j + A j * C j)) - ∑ i : Fin k, A i * C i := by
        dsimp only [μ]; rw [mul_div_cancel₀ _ hsumA.ne']
    _ = ∑ i : Fin k, B i := by rw [Finset.sum_add_distrib]; ring

/-- The collapsed limit solves `ResolventSystemEq` at `ε = 0`. -/
theorem resolventSystemEq_zero_resolventSystemLimit (hk : 2 ≤ k) (A B C : Fin k → ℝ) :
    ResolventSystemEq A B C 0 (resolventSystemLimit A B C) := by
  intro i
  set μ : ℝ := (∑ j : Fin k, (B j + A j * C j)) / (∑ j : Fin k, A j)
  rw [Finset.sum_congr rfl fun j _ ↦ add_resolventSystemLimit A B C j, Finset.sum_const,
    nsmul_eq_mul, card_univ_erase_fin (by omega)]
  have hCi : C i + resolventSystemLimit A B C i = μ := add_resolventSystemLimit A B C i
  have hinv : ((k : ℝ) - 1)⁻¹ * (((k : ℝ) - 1) * μ) = μ := by
    field_simp [(cast_sub_one_pos hk).ne']
  linarith

private noncomputable def reducedMatrix (A : Fin k → ℝ) (i₀ : Fin k) (ε : ℝ) :
    Matrix {i : Fin k // i ≠ i₀} {i : Fin k // i ≠ i₀} ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 + ε * A i.1 + A i.1 / (((k : ℝ) - 1) * A i₀)
    else -(((k : ℝ) - 1)⁻¹ * (1 - A j.1 / A i₀))

private noncomputable def reducedRhs (A B C : Fin k → ℝ) (i₀ : Fin k) (ε : ℝ)
    (i : {i : Fin k // i ≠ i₀}) : ℝ :=
  ε * B i.1 + ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i.1, C j) - C i.1 +
    (∑ j : Fin k, B j) / (((k : ℝ) - 1) * A i₀)

private noncomputable def extendFromReduced (A B : Fin k → ℝ) (i₀ : Fin k)
    (x : {i : Fin k // i ≠ i₀} → ℝ) (i : Fin k) : ℝ :=
  if h : i = i₀ then
    (A i₀)⁻¹ * ((∑ j : Fin k, B j) - ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * x j)
  else x ⟨i, h⟩

private lemma sum_subtype_ne_eq_sum_erase (i₀ : Fin k) (f : Fin k → ℝ) :
    ∑ j : {j : Fin k // j ≠ i₀}, f j.1 = ∑ j ∈ Finset.univ.erase i₀, f j :=
  Finset.sum_nbij (fun j ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
    (fun _ _ _ _ hab ↦ Subtype.ext hab)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma coord_eq_of_sum_mul {A D : Fin k → ℝ} {i₀ : Fin k} {S : ℝ}
    (hA0 : A i₀ ≠ 0) (hsum : ∑ j : Fin k, A j * D j = S) :
    D i₀ = (A i₀)⁻¹ * (S - ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * D j.1) := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ A j * D j) (Finset.mem_univ i₀)
  rw [← sum_subtype_ne_eq_sum_erase i₀ (fun j ↦ A j * D j)] at hsplit
  have hAi0 : A i₀ * D i₀ = S - ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * D j.1 := by linarith
  rw [← hAi0, ← mul_assoc, inv_mul_cancel₀ hA0, one_mul]

private lemma sum_mul_extendFromReduced {A : Fin k → ℝ} {i₀ : Fin k} (hA0 : A i₀ ≠ 0)
    (B : Fin k → ℝ) (x : {i : Fin k // i ≠ i₀} → ℝ) :
    ∑ i : Fin k, A i * extendFromReduced A B i₀ x i = ∑ i : Fin k, B i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← sum_subtype_ne_eq_sum_erase i₀ (fun i ↦ A i * extendFromReduced A B i₀ x i)]
  have hdiag : A i₀ * extendFromReduced A B i₀ x i₀ =
      (∑ j : Fin k, B j) - ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * x j := by
    simp only [extendFromReduced, ↓reduceDIte]; rw [← mul_assoc, mul_inv_cancel₀ hA0, one_mul]
  have hoff : ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * extendFromReduced A B i₀ x j.1 =
      ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * x j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [extendFromReduced, j.2]
  linarith

private lemma reducedMatrix_diagDominant (hk : 2 ≤ k) {A : Fin k → ℝ}
    (hA : ∀ i, 0 < A i) {i₀ : Fin k} (hmax : ∀ i, A i ≤ A i₀) {ε : ℝ} (hε : 0 ≤ ε)
    (i : {i : Fin k // i ≠ i₀}) :
    ((k : ℝ) - 1)⁻¹ + ∑ j ∈ Finset.univ.erase i, |reducedMatrix A i₀ ε i j| ≤
      |reducedMatrix A i₀ ε i i| := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := cast_sub_one_pos hk
  have hdiag_gt : 1 < reducedMatrix A i₀ ε i i := by
    simp only [reducedMatrix, Matrix.of_apply, ↓reduceIte]
    linarith [mul_nonneg hε (hA i.1).le, div_pos (hA i.1) (mul_pos hk1 (hA i₀))]
  have hdiag_abs : |reducedMatrix A i₀ ε i i| = reducedMatrix A i₀ ε i i :=
    abs_of_pos (zero_lt_one.trans hdiag_gt)
  have hoff_le : ∀ j ∈ Finset.univ.erase i, |reducedMatrix A i₀ ε i j| ≤ ((k : ℝ) - 1)⁻¹ := by
    intro j hj
    simp only [reducedMatrix, Matrix.of_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte,
      abs_neg]
    have hfrac_le : A j.1 / A i₀ ≤ 1 := (div_le_one (hA i₀)).mpr (hmax j.1)
    have hfrac_pos : 0 < A j.1 / A i₀ := div_pos (hA j.1) (hA i₀)
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hk1.le) (sub_nonneg.mpr hfrac_le))]
    nlinarith [inv_pos.mpr hk1]
  have hcard : ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 2 := by
    have h1 : Fintype.card {j : Fin k // j = i₀} = 1 := Fintype.card_unique
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, h1, Nat.sub_sub, Nat.cast_sub hk]; norm_num
  have hsum_le : ∑ j ∈ Finset.univ.erase i, |reducedMatrix A i₀ ε i j| ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 1)⁻¹ :=
    (Finset.sum_le_sum hoff_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  have hsum_one : ((k : ℝ) - 1)⁻¹ + ((k : ℝ) - 2) * ((k : ℝ) - 1)⁻¹ = 1 := by
    field_simp [hk1.ne']; ring
  linarith

private lemma reducedMatrix_mulVec_apply {A : Fin k → ℝ} {i₀ : Fin k} (hA0 : A i₀ ≠ 0)
    {S : ℝ} (ε : ℝ) {D : Fin k → ℝ} (hsum : ∑ j : Fin k, A j * D j = S)
    (i : {i : Fin k // i ≠ i₀}) :
    (reducedMatrix A i₀ ε *ᵥ fun j ↦ D j.1) i =
      (1 + ε * A i.1) * D i.1 + S / (((k : ℝ) - 1) * A i₀) -
        ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i.1, D j) := by
  have hsplit_D : ∑ j ∈ Finset.univ.erase i.1, D j = D i₀ + ∑ j ∈ Finset.univ.erase i, D j.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨i.2.symm, Finset.mem_univ i₀⟩)]
    congr 1
    exact (Finset.sum_nbij (fun j : {j : Fin k // j ≠ i₀} ↦ j.1)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h), Finset.mem_univ j.1⟩⟩)
      (fun _ _ _ _ hab ↦ Subtype.ext hab)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hsplit_AD := (Finset.add_sum_erase Finset.univ
    (fun j : {j : Fin k // j ≠ i₀} ↦ A j.1 * D j.1) (Finset.mem_univ i)).symm
  have hmul : (reducedMatrix A i₀ ε *ᵥ fun j ↦ D j.1) i =
      (1 + ε * A i.1 + A i.1 / (((k : ℝ) - 1) * A i₀)) * D i.1 +
        (-((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, D j.1) +
          (((k : ℝ) - 1) * A i₀)⁻¹ * (∑ j ∈ Finset.univ.erase i, A j.1 * D j.1)) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (by simp [reducedMatrix]) (Finset.sum_congr rfl fun j hj ↦ ?_)
    simp only [reducedMatrix, Matrix.of_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte,
      div_eq_mul_inv, mul_inv]; ring
  rw [hmul, hsplit_D, coord_eq_of_sum_mul hA0 hsum, hsplit_AD]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma resolventSystemEq_iff_reduced (hk : 2 ≤ k) {A B C D : Fin k → ℝ}
    {i₀ : Fin k} (hA0 : A i₀ ≠ 0) (ε : ℝ)
    (hsum : ∑ j : Fin k, A j * D j = ∑ j : Fin k, B j) :
    ResolventSystemEq A B C ε D ↔
      reducedMatrix A i₀ ε *ᵥ (fun i ↦ D i.1) = reducedRhs A B C i₀ ε := by
  have hpoint (i : {i : Fin k // i ≠ i₀}) :
      (ε * A i.1 * D i.1 = ε * B i.1 + ((k : ℝ) - 1)⁻¹ *
          (∑ j ∈ Finset.univ.erase i.1, (C j + D j)) - C i.1 - D i.1) ↔
        (reducedMatrix A i₀ ε *ᵥ fun j ↦ D j.1) i = reducedRhs A B C i₀ ε i := by
    rw [reducedMatrix_mulVec_apply hA0 ε hsum i, reducedRhs, Finset.sum_add_distrib]
    constructor <;> intro h <;> linarith
  refine ⟨fun hD ↦ funext fun i ↦ (hpoint i).mp (hD i.1), fun hred i ↦ ?_⟩
  by_cases hi : i = i₀
  · rcases hi.symm with rfl
    let R : Fin k → ℝ := fun j ↦ ε * A j * D j -
      (ε * B j + ((k : ℝ) - 1)⁻¹ * (∑ l ∈ Finset.univ.erase j, (C l + D l)) - C j - D j)
    have hR_ne : ∀ j ∈ Finset.univ.erase i₀, R j = 0 := fun j hj ↦ by
      have hEq := (hpoint ⟨j, (Finset.mem_erase.mp hj).1⟩).mpr (congrFun hred _)
      dsimp only [R]; linarith
    have hR_sum : ∑ j : Fin k, R j = 0 := by
      have hstep : ∑ j : Fin k, R j = ε * (∑ j : Fin k, A j * D j - ∑ j : Fin k, B j) -
          ∑ j : Fin k, (((k : ℝ) - 1)⁻¹ *
            (∑ l ∈ Finset.univ.erase j, (C l + D l)) - (C j + D j)) := by
        simp only [R, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hstep, hsum, sub_self, mul_zero, sum_avg_erase_sub_eq_zero hk (fun l ↦ C l + D l),
        sub_zero]
    have hsplit := Finset.add_sum_erase Finset.univ R (Finset.mem_univ i₀)
    rw [Finset.sum_eq_zero hR_ne, add_zero] at hsplit
    have hRi0 : R i₀ = 0 := hsplit.trans hR_sum
    dsimp only [R] at hRi0; linarith
  · exact (hpoint ⟨i, hi⟩).mpr (congrFun hred ⟨i, hi⟩)

/-- **Existence and uniqueness for the singularly perturbed resolvent system**: for `2 ≤ k`,
strictly positive weights `A`, arbitrary `B, C : Fin k → ℝ`, and `ε > 0`, there is a unique
`D : Fin k → ℝ` satisfying `ResolventSystemEq A B C ε D`. -/
theorem existsUnique_resolventSystem (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃! D : Fin k → ℝ, ResolventSystemEq A B C ε D := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ A ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdom : ∀ i : {i : Fin k // i ≠ i₀},
      ∑ j ∈ Finset.univ.erase i, |reducedMatrix A i₀ ε i j| < |reducedMatrix A i₀ ε i i| := fun i ↦
    by linarith [reducedMatrix_diagDominant hk hA (fun j ↦ hmax j (Finset.mem_univ j)) hε.le i,
      inv_pos.mpr (cast_sub_one_pos hk)]
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_mulVec_of_strictDiagDominant hdom (reducedRhs A B C i₀ ε)
  refine ⟨extendFromReduced A B i₀ x, ?_, fun D hD ↦ ?_⟩
  · dsimp only
    rw [resolventSystemEq_iff_reduced hk (hA i₀).ne' ε (sum_mul_extendFromReduced (hA i₀).ne' B x)]
    convert hx using 2; ext j; simp [extendFromReduced, j.2]
  · have hsum := sum_mul_eq_of_resolventSystemEq hk hε.ne' hD
    have hxeq : (fun j : {j : Fin k // j ≠ i₀} ↦ D j.1) = x :=
      hx_uniq _ ((resolventSystemEq_iff_reduced hk (hA i₀).ne' ε hsum).mp hD)
    ext i
    by_cases hi : i = i₀
    · rcases hi.symm with rfl
      simpa only [extendFromReduced, ↓reduceDIte, ← hxeq] using coord_eq_of_sum_mul (hA i₀).ne' hsum
    · simpa only [extendFromReduced, hi, ↓reduceDIte] using congrFun hxeq ⟨i, hi⟩

/-- The unique solution of `ResolventSystemEq A B C ε` for `ε > 0` (and `0` for `ε ≤ 0`). -/
noncomputable def resolventSystemSol (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) (ε : ℝ) : Fin k → ℝ :=
  if hε : 0 < ε then (existsUnique_resolventSystem hk hA B C hε).choose else 0
/-- Definitional expansion of `resolventSystemSol`. -/
theorem resolventSystemSol_def (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) (ε : ℝ) :
    resolventSystemSol hk hA B C ε =
      if hε : 0 < ε then (existsUnique_resolventSystem hk hA B C hε).choose else 0 := rfl
/-- For `ε > 0`, `resolventSystemSol hk hA B C ε` solves `ResolventSystemEq A B C ε`. -/
theorem resolventSystemSol_spec (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ResolventSystemEq A B C ε (resolventSystemSol hk hA B C ε) := by
  simp only [resolventSystemSol_def, hε, ↓reduceDIte]
  exact (existsUnique_resolventSystem hk hA B C hε).choose_spec.1
/-- Uniqueness of `resolventSystemSol` for `ε > 0`. -/
theorem resolventSystemSol_unique (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) {D : Fin k → ℝ}
    (hD : ResolventSystemEq A B C ε D) :
    D = resolventSystemSol hk hA B C ε := by
  simp only [resolventSystemSol_def, hε, ↓reduceDIte]
  exact (existsUnique_resolventSystem hk hA B C hε).choose_spec.2 D hD
/-- Weighted conservation law for `resolventSystemSol`: for `ε > 0`,
`∑ i, A i * resolventSystemSol hk hA B C ε i = ∑ i, B i`. -/
theorem sum_mul_resolventSystemSol (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∑ i : Fin k, A i * resolventSystemSol hk hA B C ε i = ∑ i : Fin k, B i :=
  sum_mul_eq_of_resolventSystemEq hk hε.ne' (resolventSystemSol_spec hk hA B C hε)

/-- **Small-`ε` convergence of the resolvent boundary system**: as `ε → 0⁺`,
`resolventSystemSol hk hA B C ε i` converges to `resolventSystemLimit A B C i` for every
`i : Fin k`. -/
theorem tendsto_resolventSystemSol (hk : 2 ≤ k) {A : Fin k → ℝ} (hA : ∀ i, 0 < A i)
    (B C : Fin k → ℝ) (i : Fin k) :
    Tendsto (fun ε ↦ resolventSystemSol hk hA B C ε i) (𝓝[>] 0)
      (𝓝 (resolventSystemLimit A B C i)) := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ A ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set D0 : Fin k → ℝ := resolventSystemLimit A B C
  have hsum0 : ∑ j : Fin k, A j * D0 j = ∑ j : Fin k, B j := sum_mul_resolventSystemLimit hk hA B C
  have hEq0 : ResolventSystemEq A B C 0 D0 := resolventSystemEq_zero_resolventSystemLimit hk A B C
  have htend_ne : ∀ j : {j : Fin k // j ≠ i₀},
      Tendsto (fun ε ↦ resolventSystemSol hk hA B C ε j.1) (𝓝[>] 0) (𝓝 (D0 j.1)) := by
    intro j
    set K : ℝ := ((k : ℝ) - 1) * ∑ l : {l : Fin k // l ≠ i₀}, |B l.1 - A l.1 * D0 l.1|
    have hK0 : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using (tendsto_const_nhds (x := K)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hK0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    set Dε : Fin k → ℝ := resolventSystemSol hk hA B C ε
    have hsum_diff : ∑ l : Fin k, A l * (Dε l - D0 l) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,
        show ∑ l : Fin k, A l * Dε l = ∑ l : Fin k, B l from
          sum_mul_resolventSystemSol hk hA B C hε, hsum0, sub_self]
    obtain ⟨m, hm⟩ := diagDominant_mulVec_bound (inv_nonneg.mpr (cast_sub_one_pos hk).le)
      (reducedMatrix_diagDominant hk hA (fun r ↦ hmax r (Finset.mem_univ r)) hε.le)
      (fun r ↦ Dε r.1 - D0 r.1) j
    have hdiff_m : (reducedMatrix A i₀ ε *ᵥ fun r ↦ Dε r.1 - D0 r.1) m =
        ε * (B m.1 - A m.1 * D0 m.1) := by
      rw [reducedMatrix_mulVec_apply (hA i₀).ne' ε hsum_diff m, zero_div, add_zero]
      have hεm := resolventSystemSol_spec hk hA B C hε m.1; have h0m := hEq0 m.1
      rw [Finset.sum_add_distrib] at hεm h0m; rw [Finset.sum_sub_distrib]; linarith
    rw [hdiff_m, abs_mul, abs_of_pos hε] at hm
    have hsingle := Finset.single_le_sum
      (f := fun l : {l : Fin k // l ≠ i₀} ↦ |B l.1 - A l.1 * D0 l.1|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
    have hmul := mul_le_mul_of_nonneg_left hm (cast_sub_one_pos hk).le
    rw [← mul_assoc, mul_inv_cancel₀ (cast_sub_one_pos hk).ne', one_mul] at hmul
    rw [norm_norm, Real.norm_eq_abs]
    calc |Dε j.1 - D0 j.1| ≤ ((k : ℝ) - 1) * (ε * |B m.1 - A m.1 * D0 m.1|) := hmul
      _ ≤ K * ε := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle hε.le)
            (cast_sub_one_pos hk).le
          dsimp only [K]; linarith
  by_cases hi : i = i₀
  · rcases hi.symm with rfl
    have htend_rhs : Tendsto (fun ε ↦ (A i₀)⁻¹ * ((∑ j : Fin k, B j) -
        ∑ j : {j : Fin k // j ≠ i₀}, A j.1 * resolventSystemSol hk hA B C ε j.1))
        (𝓝[>] 0) (𝓝 (D0 i₀)) := by
      rw [coord_eq_of_sum_mul (hA i₀).ne' hsum0]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (htend_ne j)))
    refine htend_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (coord_eq_of_sum_mul (hA i₀).ne' (sum_mul_resolventSystemSol hk hA B C hε)).symm
  · exact htend_ne ⟨i, hi⟩

end ResolventSystem

/-! ### 2. Unscaled boundary linear system for arbitrary `c i ≥ 0` -/

section BoundarySystem
variable {k : ℕ}

/-- Unscaled transmission boundary linear system for snapping-out Brownian motion (`c i ≥ 0`). -/
def BoundarySystemEq (a b c : Fin k → ℝ) (lam : ℝ) (C g0 D : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, a i * (lam * (C i + D i) - g0 i) - b i * (Real.sqrt lam * (C i - D i)) =
    c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - (C i + D i))
/-- Definitional expansion of `BoundarySystemEq`. -/
theorem boundarySystemEq_def (a b c : Fin k → ℝ) (lam : ℝ) (C g0 D : Fin k → ℝ) :
    BoundarySystemEq a b c lam C g0 D ↔ ∀ i : Fin k,
      a i * (lam * (C i + D i) - g0 i) - b i * (Real.sqrt lam * (C i - D i)) =
        c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - (C i + D i)) := Iff.rfl
@[simp, grind =] theorem boundarySystemEq_iff {a b c : Fin k → ℝ} {lam : ℝ} {C g0 D : Fin k → ℝ} :
    BoundarySystemEq a b c lam C g0 D ↔ ∀ i : Fin k,
      a i * (lam * (C i + D i) - g0 i) - b i * (Real.sqrt lam * (C i - D i)) =
        c i * (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - (C i + D i)) := Iff.rfl

/-- **Existence and uniqueness for the unscaled boundary system** for all `a i ≥ 0`, `b i > 0`,
`c i ≥ 0`, and `lam > 0` (without dividing by `c i`). -/
theorem existsUnique_boundarySystem (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (C g0 : Fin k → ℝ) :
    ∃! D : Fin k → ℝ, BoundarySystemEq a b c lam C g0 D := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if i = j then lam * a i + b i * Real.sqrt lam + c i else -(c i * ((k : ℝ) - 1)⁻¹)
  let rhs : Fin k → ℝ := fun i ↦ a i * g0 i + (b i * Real.sqrt lam - lam * a i - c i) * C i +
    c i * ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, C j)
  have hiff (D : Fin k → ℝ) : BoundarySystemEq a b c lam C g0 D ↔ M *ᵥ D = rhs := by
    rw [funext_iff]; refine forall_congr' fun i ↦ ?_
    have hmv : (M *ᵥ D) i = (lam * a i + b i * Real.sqrt lam + c i) * D i -
        c i * ((k : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, D j := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [↓reduceIte]
      have hoff : ∑ j ∈ Finset.univ.erase i,
          (if i = j then lam * a i + b i * Real.sqrt lam + c i else -(c i * ((k : ℝ) - 1)⁻¹)) *
            D j = -(c i * ((k : ℝ) - 1)⁻¹) * ∑ j ∈ Finset.univ.erase i, D j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
      linarith
    rw [hmv, Finset.sum_add_distrib]; dsimp only [rhs]; constructor <;> intro h <;> linarith
  have hdom : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i| := by
    intro i
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := cast_sub_one_pos hk
    have hdiag : c i < M i i := by
      simp only [M, Matrix.of_apply, ↓reduceIte]
      linarith [mul_nonneg hlam.le (ha i), mul_pos (hb i) (Real.sqrt_pos.mpr hlam)]
    have hoff : ∑ j ∈ Finset.univ.erase i, |M i j| = c i := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ c i * ((k : ℝ) - 1)⁻¹) fun j hj ↦ by
            simp only [M, Matrix.of_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte, abs_neg]
            exact abs_of_nonneg (mul_nonneg (hc i) (inv_nonneg.mpr hk1.le)),
        Finset.sum_const, nsmul_eq_mul, card_univ_erase_fin (by omega)]
      field_simp [hk1.ne']
    rw [abs_of_pos (lt_of_le_of_lt (hc i) hdiag), hoff]; exact hdiag
  obtain ⟨D, hD, huniq⟩ := existsUnique_mulVec_of_strictDiagDominant hdom rhs
  exact ⟨D, (hiff D).mpr hD, fun D' hD' ↦ huniq D' ((hiff D').mp hD')⟩

/-- The unique solution of the unscaled boundary system `BoundarySystemEq a b c lam C g0`. -/
noncomputable def boundarySystemSol (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (C g0 : Fin k → ℝ) : Fin k → ℝ :=
  (existsUnique_boundarySystem hk ha hb hc hlam C g0).choose
/-- Definitional expansion of `boundarySystemSol`. -/
theorem boundarySystemSol_def (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (C g0 : Fin k → ℝ) :
    boundarySystemSol hk ha hb hc hlam C g0 =
      (existsUnique_boundarySystem hk ha hb hc hlam C g0).choose := rfl
/-- `boundarySystemSol` satisfies `BoundarySystemEq`. -/
theorem boundarySystemSol_spec (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) (C g0 : Fin k → ℝ) :
    BoundarySystemEq a b c lam C g0 (boundarySystemSol hk ha hb hc hlam C g0) :=
  (existsUnique_boundarySystem hk ha hb hc hlam C g0).choose_spec.1
/-- Uniqueness of `boundarySystemSol`. -/
theorem boundarySystemSol_unique (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) {C g0 D : Fin k → ℝ}
    (hD : BoundarySystemEq a b c lam C g0 D) :
    D = boundarySystemSol hk ha hb hc hlam C g0 :=
  (existsUnique_boundarySystem hk ha hb hc hlam C g0).choose_spec.2 D hD

/-- When all `c i > 0` and `ε > 0`, `BoundarySystemEq` for `ε⁻¹ • c` is equivalent to
`ResolventSystemEq` with `A i = b i * (c i)⁻¹ * √lam + lam * a i * (c i)⁻¹` and
`B i = (b i * (c i)⁻¹ * √lam - lam * a i * (c i)⁻¹) * C i + a i * (c i)⁻¹ * g0 i`. -/
theorem boundarySystemEq_inv_smul_iff_resolventSystemEq {a b c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) (lam : ℝ) (C g0 D : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    BoundarySystemEq a b (ε⁻¹ • c) lam C g0 D ↔
      ResolventSystemEq
        (fun i ↦ b i * (c i)⁻¹ * Real.sqrt lam + lam * a i * (c i)⁻¹)
        (fun i ↦ (b i * (c i)⁻¹ * Real.sqrt lam - lam * a i * (c i)⁻¹) * C i +
          a i * (c i)⁻¹ * g0 i) C ε D := by
  refine forall_congr' fun i ↦ ?_
  rw [← mul_right_inj' (mul_ne_zero hε.ne' (inv_ne_zero (hc i).ne'))]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hlhs : ε * (c i)⁻¹ * (a i * (lam * (C i + D i) - g0 i) -
      b i * (Real.sqrt lam * (C i - D i))) =
      ε * (b i * (c i)⁻¹ * Real.sqrt lam + lam * a i * (c i)⁻¹) * D i -
        ε * ((b i * (c i)⁻¹ * Real.sqrt lam - lam * a i * (c i)⁻¹) * C i +
          a i * (c i)⁻¹ * g0 i) := by ring
  have hrhs : ε * (c i)⁻¹ * (ε⁻¹ * c i *
      (((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - (C i + D i))) =
      ((k : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (C j + D j)) - C i - D i := by
    field_simp [(hc i).ne', hε.ne']; ring
  rw [hlhs, hrhs]; constructor <;> intro h <;> linarith

/-- Identification of `boundarySystemSol` at scaled permeabilities `ε⁻¹ • c` (`c i > 0`, `ε > 0`)
with `resolventSystemSol`. -/
theorem boundarySystemSol_eq_resolventSystemSol (hk : 2 ≤ k) {a b c : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    {lam : ℝ} (hlam : 0 < lam) (C g0 : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    boundarySystemSol hk ha hb (c := ε⁻¹ • c)
        (fun i ↦ mul_nonneg (inv_nonneg.mpr hε.le) (hc i).le) hlam C g0 =
      resolventSystemSol hk
        (fun i ↦ add_pos_of_pos_of_nonneg
          (mul_pos (mul_pos (hb i) (inv_pos.mpr (hc i))) (Real.sqrt_pos.mpr hlam))
          (mul_nonneg (mul_nonneg hlam.le (ha i)) (inv_nonneg.mpr (hc i).le)))
        (fun i ↦ (b i * (c i)⁻¹ * Real.sqrt lam - lam * a i * (c i)⁻¹) * C i +
          a i * (c i)⁻¹ * g0 i) C ε :=
  (boundarySystemSol_unique hk ha hb (c := ε⁻¹ • c)
    (fun i ↦ mul_nonneg (inv_nonneg.mpr hε.le) (hc i).le) hlam <|
    (boundarySystemEq_inv_smul_iff_resolventSystemEq hc lam C g0 _ hε).mpr
      (resolventSystemSol_spec hk _ _ C hε)).symm

end BoundarySystem

/-! ### 3. Snapping-out intensity matrix, spectral gap, and Kelvin constant -/

section SnappingOutIntensity
variable {k : ℕ}

/-- Invariant Walsh spider weights `α_i = (c_i * ∑_j c_j⁻¹)⁻¹` associated to permeabilities `c`. -/
noncomputable def walshWeights (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  (c i * ∑ j : Fin k, (c j)⁻¹)⁻¹
/-- Definitional expansion of `walshWeights`. -/
theorem walshWeights_def (c : Fin k → ℝ) :
    walshWeights c = fun i ↦ (c i * ∑ j : Fin k, (c j)⁻¹)⁻¹ := rfl
@[simp, grind =] theorem walshWeights_apply (c : Fin k → ℝ) (i : Fin k) :
    walshWeights c i = (c i * ∑ j : Fin k, (c j)⁻¹)⁻¹ := rfl
/-- Strict positivity of `walshWeights c i` when all permeabilities are strictly positive. -/
theorem walshWeights_pos {c : Fin k → ℝ} (hc : ∀ j, 0 < c j) (i : Fin k) :
    0 < walshWeights c i :=
  inv_pos.mpr (mul_pos (hc i)
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hc j)) ⟨i, Finset.mem_univ i⟩))
/-- The Walsh weights sum to `1` whenever `0 < k` and all `c j > 0`. -/
theorem sum_walshWeights (hk : 0 < k) {c : Fin k → ℝ} (hc : ∀ j, 0 < c j) :
    ∑ i : Fin k, walshWeights c i = 1 := by
  have hS : 0 < ∑ j : Fin k, (c j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hc j)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  calc ∑ i : Fin k, walshWeights c i
      = (∑ i : Fin k, (c i)⁻¹) * (∑ j : Fin k, (c j)⁻¹)⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [walshWeights_apply, mul_inv]
    _ = 1 := mul_inv_cancel₀ hS.ne'
/-- `walshWeights c` is a finite probability distribution whenever `0 < k` and all `c j > 0`. -/
theorem isProbDist_walshWeights (hk : 0 < k) {c : Fin k → ℝ} (hc : ∀ j, 0 < c j) :
    IsProbDist (walshWeights c) := ⟨fun i ↦ (walshWeights_pos hc i).le, sum_walshWeights hk hc⟩
/-- Scale invariance of `walshWeights`: `walshWeights (r • c) i = walshWeights c i` for `r ≠ 0`. -/
theorem walshWeights_smul (c : Fin k → ℝ) {r : ℝ} (hr : r ≠ 0) (i : Fin k) :
    walshWeights (r • c) i = walshWeights c i := by
  simp only [walshWeights_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin k, (r * c j)⁻¹ = r⁻¹ * ∑ j : Fin k, (c j)⁻¹ := by
    simp_rw [mul_inv, ← Finset.mul_sum]
  rw [hsum]; congr 1
  calc r * c i * (r⁻¹ * ∑ j : Fin k, (c j)⁻¹) = (r * r⁻¹) * (c i * ∑ j : Fin k, (c j)⁻¹) := by ring
    _ = c i * ∑ j : Fin k, (c j)⁻¹ := by rw [mul_inv_cancel₀ hr, one_mul]
/-- Ratio identity `walshWeights c j / walshWeights c i = c i / c j` when all `c l > 0`. -/
theorem walshWeights_div_eq {c : Fin k → ℝ} (hc : ∀ l, 0 < c l) (i j : Fin k) :
    walshWeights c j / walshWeights c i = c i / c j := by
  have hS : 0 < ∑ l : Fin k, (c l)⁻¹ :=
    Finset.sum_pos (fun l _ ↦ inv_pos.mpr (hc l)) ⟨i, Finset.mem_univ i⟩
  simp only [walshWeights_apply]; field_simp [(hc i).ne', (hc j).ne', hS.ne']

/-- The snapping-out intensity matrix `Q` with diagonal `-c i` and off-diagonal `c i / (k - 1)`. -/
noncomputable def snappingIntensityMatrix (c : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then -c i else c i / ((k : ℝ) - 1)
/-- Definitional expansion of `snappingIntensityMatrix`. -/
theorem snappingIntensityMatrix_def (c : Fin k → ℝ) :
    snappingIntensityMatrix c = Matrix.of fun i j ↦ if i = j then -c i else c i / ((k : ℝ) - 1) :=
  rfl
@[simp, grind =] theorem snappingIntensityMatrix_apply (c : Fin k → ℝ) (i j : Fin k) :
    snappingIntensityMatrix c i j = if i = j then -c i else c i / ((k : ℝ) - 1) := rfl
/-- Scaling law `snappingIntensityMatrix (r • c) = r • snappingIntensityMatrix c`. -/
theorem snappingIntensityMatrix_smul (r : ℝ) (c : Fin k → ℝ) :
    snappingIntensityMatrix (r • c) = r • snappingIntensityMatrix c := by
  ext i j; by_cases hij : i = j <;> simp [hij, mul_div_assoc]
/-- The departure rate of `snappingIntensityMatrix c` at state `i` equals `c i` when `2 ≤ k`. -/
theorem departureRate_snappingIntensityMatrix (hk : 2 ≤ k) (c : Fin k → ℝ) (i : Fin k) :
    (snappingIntensityMatrix c).departureRate i = c i := by
  rw [Matrix.departureRate_def,
    Finset.sum_congr rfl (g := fun _ ↦ c i / ((k : ℝ) - 1)) fun j hj ↦ by
      simp [(Finset.ne_of_mem_erase hj).symm],
    Finset.sum_const, nsmul_eq_mul, card_univ_erase_fin (by omega)]
  field_simp [(cast_sub_one_pos hk).ne']
/-- For `2 ≤ k` and nonnegative `c`, `snappingIntensityMatrix c` is a Markov generator. -/
theorem isMarkovGenerator_snappingIntensityMatrix (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 ≤ c i) : (snappingIntensityMatrix c).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [snappingIntensityMatrix_apply, hij, ↓reduceIte]
    exact div_nonneg (hc i) (cast_sub_one_pos hk).le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), snappingIntensityMatrix_apply]
    simp only [↓reduceIte]
    rw [← Matrix.departureRate_def, departureRate_snappingIntensityMatrix hk c i]; ring
/-- Detailed balance for `snappingIntensityMatrix c` with respect to `walshWeights c`. -/
theorem isReversibleMeasure_snappingIntensityMatrix {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    IsReversibleMeasure (snappingIntensityMatrix c) (walshWeights c) := by
  intro i j; by_cases hij : i = j
  · subst hij; rfl
  · simp only [snappingIntensityMatrix_apply, hij, Ne.symm hij, ↓reduceIte, walshWeights_apply]
    have hS : 0 < ∑ l : Fin k, (c l)⁻¹ :=
      Finset.sum_pos (fun l _ ↦ inv_pos.mpr (hc l)) ⟨i, Finset.mem_univ i⟩
    field_simp [(hc i).ne', (hc j).ne', hS.ne']

/-- Maximal permeability `max_{i ∈ Fin k} c i` for `2 ≤ k`. -/
def maxPermeability (hk : 2 ≤ k) (c : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) c
/-- Definitional expansion of `maxPermeability`. -/
theorem maxPermeability_def (hk : 2 ≤ k) (c : Fin k → ℝ) :
    maxPermeability hk c =
      Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) c := rfl
/-- Every coordinate `c i` is bounded above by `maxPermeability hk c`. -/
theorem le_maxPermeability (hk : 2 ≤ k) (c : Fin k → ℝ) (i : Fin k) : c i ≤ maxPermeability hk c :=
  Finset.le_sup' c (Finset.mem_univ i)
/-- Upper-bound characterization of `maxPermeability`. -/
theorem maxPermeability_le_iff (hk : 2 ≤ k) (c : Fin k → ℝ) (M : ℝ) :
    maxPermeability hk c ≤ M ↔ ∀ i : Fin k, c i ≤ M := by
  rw [maxPermeability_def, Finset.sup'_le_iff]; simp
/-- Strict positivity of `maxPermeability hk c` when all `c i > 0`. -/
theorem maxPermeability_pos (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    0 < maxPermeability hk c :=
  lt_of_lt_of_le (hc ⟨0, by omega⟩) (le_maxPermeability hk c ⟨0, by omega⟩)
/-- Positive homogeneity `maxPermeability hk (r • c) = r * maxPermeability hk c` for `0 ≤ r`. -/
theorem maxPermeability_smul (hk : 2 ≤ k) (c : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    maxPermeability hk (r • c) = r * maxPermeability hk c := by
  refine le_antisymm ((maxPermeability_le_iff hk (r • c) _).mpr fun i ↦
    mul_le_mul_of_nonneg_left (le_maxPermeability hk c i) hr) ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) c
  calc r * maxPermeability hk c = (r • c) i := by rw [maxPermeability_def, hi]; rfl
    _ ≤ maxPermeability hk (r • c) := le_maxPermeability hk (r • c) i
/-- `maxDepartureRate` of `snappingIntensityMatrix c` equals `maxPermeability hk c`. -/
theorem maxDepartureRate_snappingIntensityMatrix [Nonempty (Fin k)] (hk : 2 ≤ k) (c : Fin k → ℝ) :
    (snappingIntensityMatrix c).maxDepartureRate = maxPermeability hk c := by
  rw [Matrix.maxDepartureRate_def, maxPermeability_def]
  exact Finset.sup'_congr _ rfl fun i _ ↦ departureRate_snappingIntensityMatrix hk c i

/-- Scale-invariant normalized intensity matrix `Q₀ = (maxPermeability hk c)⁻¹ • Q`. -/
noncomputable def normalizedIntensityMatrix (hk : 2 ≤ k) (c : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ := (maxPermeability hk c)⁻¹ • snappingIntensityMatrix c
/-- Definitional expansion of `normalizedIntensityMatrix`. -/
theorem normalizedIntensityMatrix_def (hk : 2 ≤ k) (c : Fin k → ℝ) :
    normalizedIntensityMatrix hk c = (maxPermeability hk c)⁻¹ • snappingIntensityMatrix c := rfl
/-- Scale invariance `normalizedIntensityMatrix hk (r • c) = normalizedIntensityMatrix hk c`. -/
theorem normalizedIntensityMatrix_smul (hk : 2 ≤ k) (c : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    normalizedIntensityMatrix hk (r • c) = normalizedIntensityMatrix hk c := by
  rw [normalizedIntensityMatrix_def, normalizedIntensityMatrix_def, maxPermeability_smul hk c hr.le,
    snappingIntensityMatrix_smul, smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]
/-- `normalizedIntensityMatrix hk c` is a Markov generator when all `c i > 0`. -/
theorem isMarkovGenerator_normalizedIntensityMatrix (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) : (normalizedIntensityMatrix hk c).IsMarkovGenerator :=
  (isMarkovGenerator_snappingIntensityMatrix hk fun i ↦ (hc i).le).smul
    (inv_nonneg.mpr (maxPermeability_pos hk hc).le)
/-- `normalizedIntensityMatrix hk c` is reversible with respect to `walshWeights c`. -/
theorem isReversibleMeasure_normalizedIntensityMatrix (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    IsReversibleMeasure (normalizedIntensityMatrix hk c) (walshWeights c) := fun i j ↦ by
  simp only [normalizedIntensityMatrix_def, Matrix.smul_apply, smul_eq_mul]
  linarith [congrArg (fun t ↦ (maxPermeability hk c)⁻¹ * t)
    (isReversibleMeasure_snappingIntensityMatrix hc i j)]

private lemma maxDepartureRate_normalized_le_one [Nonempty (Fin k)] (hk : 2 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    (normalizedIntensityMatrix hk c).maxDepartureRate ≤ 1 := by
  rw [Matrix.maxDepartureRate_le_iff]; intro i
  rw [normalizedIntensityMatrix_def, Matrix.departureRate_smul,
    departureRate_snappingIntensityMatrix hk c i]
  exact (inv_mul_le_one₀ (maxPermeability_pos hk hc)).mpr (le_maxPermeability hk c i)

/-- `(normalizedIntensityMatrix hk c).uniformizedChain 1` (`Q₀ + I_k`) is irreducible when `2 ≤ k`
and all `c i > 0`. -/
theorem isIrreducible_uniformizedChain_normalized (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) : ((normalizedIntensityMatrix hk c).uniformizedChain 1).IsIrreducible := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine Matrix.isIrreducible_uniformizedChain_of_offDiag_pos
    (isMarkovGenerator_normalizedIntensityMatrix hk hc) (fun i j hij ↦ ?_) zero_lt_one
    (maxDepartureRate_normalized_le_one hk hc)
  simp only [normalizedIntensityMatrix_def, Matrix.smul_apply, snappingIntensityMatrix_apply,
    hij, ↓reduceIte, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (maxPermeability_pos hk hc)) (div_pos (hc i) (cast_sub_one_pos hk))

/-- Spectral gap `ω` of the normalized snapping-out intensity matrix `Q₀`. -/
noncomputable def snappingSpectralGap (hk : 2 ≤ k) (c : Fin k → ℝ) : ℝ :=
  (normalizedIntensityMatrix hk c).markovSpectralGap
/-- Definitional expansion of `snappingSpectralGap`. -/
theorem snappingSpectralGap_def (hk : 2 ≤ k) (c : Fin k → ℝ) :
    snappingSpectralGap hk c = (normalizedIntensityMatrix hk c).markovSpectralGap := rfl
/-- Strict positivity of `snappingSpectralGap hk c` for `2 ≤ k` and strictly positive `c`. -/
theorem snappingSpectralGap_pos (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    0 < snappingSpectralGap hk c := by
  have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact Matrix.markovSpectralGap_pos (isMarkovGenerator_normalizedIntensityMatrix hk hc)
    zero_lt_one (maxDepartureRate_normalized_le_one hk hc)
    (isIrreducible_uniformizedChain_normalized hk hc)
/-- Scale invariance `snappingSpectralGap hk (r • c) = snappingSpectralGap hk c` for `r > 0`. -/
theorem snappingSpectralGap_smul (hk : 2 ≤ k) (c : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    snappingSpectralGap hk (r • c) = snappingSpectralGap hk c := by
  rw [snappingSpectralGap_def, snappingSpectralGap_def, normalizedIntensityMatrix_smul hk c hr]
/-- `(snappingIntensityMatrix c).markovSpectralGap = maxPermeability hk c * snappingSpectralGap`. -/
theorem markovSpectralGap_snappingIntensityMatrix (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ i, 0 < c i) :
    (snappingIntensityMatrix c).markovSpectralGap =
      maxPermeability hk c * snappingSpectralGap hk c := by
  have hcmax := maxPermeability_pos hk hc
  have hQ : snappingIntensityMatrix c = maxPermeability hk c • normalizedIntensityMatrix hk c := by
    rw [normalizedIntensityMatrix_def, smul_smul, mul_inv_cancel₀ hcmax.ne', one_smul]
  rw [hQ, Matrix.markovSpectralGap_smul _ hcmax.le, snappingSpectralGap_def]

/-! ### 4. Saloff-Coste mixing estimates, derivative bounds, and Kelvin constant -/

/-- Saloff-Coste pointwise mixing bound for `exp (t • Q₀)`:
`|exp (t • Q₀) i j - α_j| ≤ exp (-ω t) * √(c_i / c_j)`. -/
theorem abs_exp_smul_normalized_sub_walshWeights_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    |NormedSpace.exp (t • normalizedIntensityMatrix hk c) i j - walshWeights c j| ≤
      Real.exp (-snappingSpectralGap hk c * t) * Real.sqrt (c i / c j) := by
  have h := Matrix.abs_exp_smul_sub_stationary_le
    (isMarkovGenerator_normalizedIntensityMatrix hk hc)
    (isReversibleMeasure_normalizedIntensityMatrix hk hc)
    (isProbDist_walshWeights (by omega) hc) (walshWeights_pos hc) ht i j
  rwa [walshWeights_div_eq hc i j, ← snappingSpectralGap_def] at h

/-- Saloff-Coste pointwise mixing bound for `exp (t • Q)`:
`|exp (t • Q) i j - α_j| ≤ exp (-c_max * ω * t) * √(c_i / c_j)`. -/
theorem abs_exp_smul_snapping_sub_walshWeights_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    |NormedSpace.exp (t • snappingIntensityMatrix c) i j - walshWeights c j| ≤
      Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * t) *
        Real.sqrt (c i / c j) := by
  have h := Matrix.abs_exp_smul_sub_stationary_le
    (isMarkovGenerator_snappingIntensityMatrix hk fun l ↦ (hc l).le)
    (isReversibleMeasure_snappingIntensityMatrix hc)
    (isProbDist_walshWeights (by omega) hc) (walshWeights_pos hc) ht i j
  rwa [walshWeights_div_eq hc i j, markovSpectralGap_snappingIntensityMatrix hk hc] at h

/-- Entrywise exponential decay of `(exp (t • Q) * Q) i j` for `t ≥ 0`. -/
theorem abs_exp_smul_snapping_mul_le (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ l, 0 < c l)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j| ≤
      c i * Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * t) *
        (Real.sqrt (c i / c j) +
          ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j)) := by
  have hbase := Matrix.abs_exp_smul_mul_le
    (isMarkovGenerator_snappingIntensityMatrix hk fun l ↦ (hc l).le)
    (isReversibleMeasure_snappingIntensityMatrix hc)
    (isProbDist_walshWeights (by omega) hc) (walshWeights_pos hc) ht i j
  rw [markovSpectralGap_snappingIntensityMatrix hk hc] at hbase
  refine hbase.trans_eq ?_
  have hsqrt (l : Fin k) :
      Real.sqrt (walshWeights c j) / Real.sqrt (walshWeights c l) = Real.sqrt (c l / c j) := by
    rw [← Real.sqrt_div (walshWeights_pos hc j).le, walshWeights_div_eq hc l j]
  have hfactor : (∑ l : Fin k, |snappingIntensityMatrix c i l| / Real.sqrt (walshWeights c l)) *
      Real.sqrt (walshWeights c j) = c i * (Real.sqrt (c i / c j) +
        ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j)) := by
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l hl ↦ ?_)
    · simp only [snappingIntensityMatrix_apply, ↓reduceIte, abs_neg, abs_of_pos (hc i)]
      rw [div_mul_eq_mul_div, mul_div_assoc, hsqrt i]
    · simp only [snappingIntensityMatrix_apply, (Finset.ne_of_mem_erase hl).symm, ↓reduceIte,
        abs_of_pos (div_pos (hc i) (cast_sub_one_pos hk))]
      rw [div_mul_eq_mul_div, mul_div_assoc, hsqrt l, div_eq_mul_inv]; ring
  rw [hfactor]; ring

/-- Row constant `∑_j (√(c_i / c_j) + (k - 1)⁻¹ ∑_{l ≠ i} √(c_l / c_j))` in the Kelvin bound. -/
noncomputable def kelvinRowConst (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j : Fin k, (Real.sqrt (c i / c j) +
    ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j))
/-- Definitional expansion of `kelvinRowConst`. -/
theorem kelvinRowConst_def (c : Fin k → ℝ) :
    kelvinRowConst c = fun i ↦ ∑ j : Fin k, (Real.sqrt (c i / c j) +
      ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j)) := rfl
@[simp, grind =] theorem kelvinRowConst_apply (c : Fin k → ℝ) (i : Fin k) :
    kelvinRowConst c i = ∑ j : Fin k, (Real.sqrt (c i / c j) +
      ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j)) := rfl
/-- Nonnegativity of `kelvinRowConst c i` for `2 ≤ k`. -/
theorem kelvinRowConst_nonneg (hk : 2 ≤ k) (c : Fin k → ℝ) (i : Fin k) : 0 ≤ kelvinRowConst c i :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (cast_sub_one_pos hk).le)
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
/-- Scale invariance of `kelvinRowConst`: `kelvinRowConst (r • c) i = kelvinRowConst c i`. -/
theorem kelvinRowConst_smul (c : Fin k → ℝ) {r : ℝ} (hr : r ≠ 0) (i : Fin k) :
    kelvinRowConst (r • c) i = kelvinRowConst c i := by
  simp only [kelvinRowConst_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hr]

/-- Uniform row-sum factor `M₀ = max_i kelvinRowConst c i`. -/
noncomputable def kelvinM0 (hk : 2 ≤ k) (c : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) (kelvinRowConst c)
/-- Definitional expansion of `kelvinM0`. -/
theorem kelvinM0_def (hk : 2 ≤ k) (c : Fin k → ℝ) :
    kelvinM0 hk c =
      Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩) (kelvinRowConst c) := rfl
/-- Every row constant `kelvinRowConst c i` is bounded above by `kelvinM0 hk c`. -/
theorem kelvinRowConst_le_kelvinM0 (hk : 2 ≤ k) (c : Fin k → ℝ) (i : Fin k) :
    kelvinRowConst c i ≤ kelvinM0 hk c := Finset.le_sup' (kelvinRowConst c) (Finset.mem_univ i)
/-- Scale invariance `kelvinM0 hk (r • c) = kelvinM0 hk c` for `r ≠ 0`. -/
theorem kelvinM0_smul (hk : 2 ≤ k) (c : Fin k → ℝ) {r : ℝ} (hr : r ≠ 0) :
    kelvinM0 hk (r • c) = kelvinM0 hk c :=
  Finset.sup'_congr _ rfl fun i _ ↦ kelvinRowConst_smul c hr i

/-- Scale-invariant Kelvin cosine-family bound constant
`M(c) = 1 + 2 * max_i ((c_i / (c_max * ω)) * kelvinRowConst c i)`. -/
noncomputable def kelvinBoundConst (hk : 2 ≤ k) (c : Fin k → ℝ) : ℝ :=
  1 + 2 * Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
    (fun i ↦ (c i / (maxPermeability hk c * snappingSpectralGap hk c)) * kelvinRowConst c i)
/-- Definitional expansion of `kelvinBoundConst`. -/
theorem kelvinBoundConst_def (hk : 2 ≤ k) (c : Fin k → ℝ) :
    kelvinBoundConst hk c =
      1 + 2 * Finset.univ.sup' (@Finset.univ_nonempty (Fin k) _ ⟨⟨0, by omega⟩⟩)
        (fun i ↦ (c i / (maxPermeability hk c * snappingSpectralGap hk c)) * kelvinRowConst c i) :=
  rfl
/-- Scale invariance `kelvinBoundConst hk (r • c) = kelvinBoundConst hk c` for `r > 0`. -/
theorem kelvinBoundConst_smul (hk : 2 ≤ k) (c : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    kelvinBoundConst hk (r • c) = kelvinBoundConst hk c := by
  rw [kelvinBoundConst_def, kelvinBoundConst_def]; congr 2
  refine Finset.sup'_congr _ rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, maxPermeability_smul hk c hr.le,
    snappingSpectralGap_smul hk c hr, kelvinRowConst_smul c hr.ne', mul_assoc,
    mul_div_mul_left _ _ hr.ne']
/-- `1 ≤ kelvinBoundConst hk c` whenever all permeabilities are strictly positive. -/
theorem one_le_kelvinBoundConst (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    1 ≤ kelvinBoundConst hk c := by
  rw [kelvinBoundConst_def]
  have h0 : 0 ≤ (c ⟨0, by omega⟩ / (maxPermeability hk c * snappingSpectralGap hk c)) *
      kelvinRowConst c ⟨0, by omega⟩ :=
    mul_nonneg (div_nonneg (hc _).le
      (mul_nonneg (maxPermeability_pos hk hc).le (snappingSpectralGap_pos hk hc).le))
      (kelvinRowConst_nonneg hk c _)
  linarith [h0.trans (Finset.le_sup' (f := fun i ↦
    (c i / (maxPermeability hk c * snappingSpectralGap hk c)) * kelvinRowConst c i)
    (Finset.mem_univ ⟨0, by omega⟩))]

/-- Sharp row-specific `L¹` decay bound for `exp (t • Q) * Q`. -/
theorem sum_abs_exp_smul_snapping_mul_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    ∑ j : Fin k,
        |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j| ≤
      c i * kelvinRowConst c i *
        Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * t) := by
  refine (Finset.sum_le_sum fun j _ ↦ abs_exp_smul_snapping_mul_le hk hc ht i j).trans_eq ?_
  rw [← Finset.mul_sum, kelvinRowConst_apply]; ring

/-- Uniform row-sum (`ℓ∞` operator-norm) exponential decay bound for `exp (t • Q) * Q`:
`∑ j, |(exp (t • Q) * Q) i j| ≤ c_max * M₀ * exp (-c_max * ω * t)`. -/
theorem sum_abs_exp_smul_snapping_mul_row_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    ∑ j : Fin k,
        |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j| ≤
      maxPermeability hk c * kelvinM0 hk c *
        Real.exp (-(maxPermeability hk c * snappingSpectralGap hk c) * t) :=
  (sum_abs_exp_smul_snapping_mul_le hk hc ht i).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul (le_maxPermeability hk c i) (kelvinRowConst_le_kelvinM0 hk c i)
      (kelvinRowConst_nonneg hk c i) (maxPermeability_pos hk hc).le) (Real.exp_pos _).le

/-- Every entry `t ↦ |(exp (t • Q) * Q) i j|` is integrable on `(0, ∞)` when all `c l > 0`. -/
theorem integrableOn_abs_exp_smul_snapping_mul (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) (i j : Fin k) :
    IntegrableOn (fun t : ℝ ↦
      |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j|)
      (Set.Ioi 0) := by
  set rate := maxPermeability hk c * snappingSpectralGap hk c
  have hrate : 0 < rate := mul_pos (maxPermeability_pos hk hc) (snappingSpectralGap_pos hk hc)
  set Cij := c i * (Real.sqrt (c i / c j) +
    ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j))
  have hcont : Continuous (fun t : ℝ ↦
      |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j|) :=
    ((continuous_apply j).comp ((continuous_apply i).comp
      ((Matrix.continuous_exp_smul _).matrix_mul continuous_const))).abs
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0).const_mul Cij).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_exp_smul_snapping_mul_le hk hc (le_of_lt ht) i j).trans_eq
    (by dsimp only [Cij, rate]; ring)

/-- Improper `L¹(0, ∞)` entrywise derivative bound for `exp (t • Q) * Q`. -/
theorem integral_Ioi_abs_exp_smul_snapping_mul_le (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) (i j : Fin k) :
    ∫ t : ℝ in Set.Ioi 0,
        |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j| ≤
      (c i / (maxPermeability hk c * snappingSpectralGap hk c)) * (Real.sqrt (c i / c j) +
        ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j)) := by
  set rate := maxPermeability hk c * snappingSpectralGap hk c
  have hrate : 0 < rate := mul_pos (maxPermeability_pos hk hc) (snappingSpectralGap_pos hk hc)
  set factor := Real.sqrt (c i / c j) +
    ((k : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i, Real.sqrt (c l / c j)
  refine (MeasureTheory.setIntegral_mono_on (integrableOn_abs_exp_smul_snapping_mul hk hc i j)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0).const_mul (c i * factor))
    measurableSet_Ioi fun t ht ↦ (abs_exp_smul_snapping_mul_le hk hc (le_of_lt ht) i j).trans_eq
      (by dsimp only [factor, rate]; ring)).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0]
  simp only [mul_zero, Real.exp_zero, div_neg]; ring

/-- Total Kelvin row-integral bound: for every `i : Fin k`,
`1 + 2 * ∑ j, ∫ t in Set.Ioi 0, |(exp (t • Q) * Q) i j| ≤ kelvinBoundConst hk c`. -/
theorem one_add_two_mul_sum_integral_Ioi_le_kelvinBoundConst (hk : 2 ≤ k) {c : Fin k → ℝ}
    (hc : ∀ l, 0 < c l) (i : Fin k) :
    1 + 2 * ∑ j : Fin k, ∫ t : ℝ in Set.Ioi 0,
        |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j| ≤
      kelvinBoundConst hk c := by
  have hsum : ∑ j : Fin k, ∫ t : ℝ in Set.Ioi 0,
        |(NormedSpace.exp (t • snappingIntensityMatrix c) * snappingIntensityMatrix c) i j| ≤
      (c i / (maxPermeability hk c * snappingSpectralGap hk c)) * kelvinRowConst c i := by
    refine (Finset.sum_le_sum fun j _ ↦
      integral_Ioi_abs_exp_smul_snapping_mul_le hk hc i j).trans_eq ?_
    rw [← Finset.mul_sum, kelvinRowConst_apply]
  have hsup := Finset.le_sup' (f := fun l ↦
    (c l / (maxPermeability hk c * snappingSpectralGap hk c)) * kelvinRowConst c l)
    (Finset.mem_univ i)
  rw [kelvinBoundConst_def]; linarith

end SnappingOutIntensity

/-! ### 5. Non-vacuity and concrete `Fin 2` witnesses -/

section Witnesses

/-- Non-vacuity witness for `ResolventSystemEq` on `Fin 2`. -/
theorem exists_resolventSystemEq_fin_two :
    ∃ D : Fin 2 → ℝ, ResolventSystemEq (fun _ ↦ 1) 0 0 1 D :=
  ⟨0, fun i ↦ by fin_cases i <;> simp [Fin.univ_succ]⟩
/-- Non-tautology witness for `ResolventSystemEq` on `Fin 2`. -/
theorem exists_not_resolventSystemEq_fin_two :
    ∃ D : Fin 2 → ℝ, ¬ ResolventSystemEq (fun _ ↦ 1) 0 0 1 D := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩; have h0 := h 0; simp [Fin.univ_succ] at h0; norm_num at h0
/-- Non-vacuity witness for `BoundarySystemEq` on `Fin 2` with vanishing permeability `c = 0`. -/
theorem exists_boundarySystemEq_zero_fin_two :
    ∃ D : Fin 2 → ℝ, BoundarySystemEq 0 (fun _ ↦ 1) 0 1 0 0 D := ⟨0, fun i ↦ by simp⟩
/-- Non-tautology witness for `BoundarySystemEq` on `Fin 2`. -/
theorem exists_not_boundarySystemEq_fin_two :
    ∃ D : Fin 2 → ℝ, ¬ BoundarySystemEq 0 (fun _ ↦ 1) 0 1 0 0 D := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩; have h0 := h 0; simp at h0
/-- For `k = 2` and `c = (1, 1)`, `snappingIntensityMatrix` equals `Matrix.flipGeneratorFinTwo`. -/
theorem snappingIntensityMatrix_ones_fin_two :
    snappingIntensityMatrix (fun _ : Fin 2 ↦ (1 : ℝ)) = Matrix.flipGeneratorFinTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.flipGeneratorFinTwo_apply]

private lemma maxPermeability_ones_fin_two :
    maxPermeability (le_refl 2) (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
  le_antisymm ((maxPermeability_le_iff _ _ _).mpr fun _ ↦ le_rfl)
    (le_maxPermeability (le_refl 2) (fun _ : Fin 2 ↦ (1 : ℝ)) 0)

/-- Exact spectral gap on `Fin 2` for unit permeabilities: `snappingSpectralGap = 2`. -/
theorem snappingSpectralGap_ones_fin_two :
    snappingSpectralGap (le_refl 2) (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
  rw [snappingSpectralGap_def, normalizedIntensityMatrix_def, maxPermeability_ones_fin_two,
    inv_one, one_smul, snappingIntensityMatrix_ones_fin_two,
    Matrix.markovSpectralGap_flipGeneratorFinTwo]

/-- Exact Kelvin bound constant on `Fin 2` for unit permeabilities: `kelvinBoundConst = 5`. -/
theorem kelvinBoundConst_ones_fin_two :
    kelvinBoundConst (le_refl 2) (fun _ : Fin 2 ↦ (1 : ℝ)) = 5 := by
  have hrow (i : Fin 2) : kelvinRowConst (fun _ : Fin 2 ↦ (1 : ℝ)) i = 4 := by
    fin_cases i <;> norm_num [kelvinRowConst_apply, Fin.sum_univ_two, Fin.univ_succ]
  rw [kelvinBoundConst_def, maxPermeability_ones_fin_two, snappingSpectralGap_ones_fin_two]
  have hsup : Finset.univ.sup' (@Finset.univ_nonempty (Fin 2) _ ⟨⟨0, by omega⟩⟩)
      (fun i : Fin 2 ↦ ((1 : ℝ) / (1 * 2)) * kelvinRowConst (fun _ : Fin 2 ↦ (1 : ℝ)) i) = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [hrow i]; norm_num) ?_
    have h0 := Finset.le_sup'
      (f := fun i : Fin 2 ↦ ((1 : ℝ) / (1 * 2)) * kelvinRowConst (fun _ : Fin 2 ↦ (1 : ℝ)) i)
      (Finset.mem_univ (0 : Fin 2))
    rw [hrow 0] at h0; linarith
  rw [hsup]; norm_num

end Witnesses

end Papers.arxiv_2406_16800
