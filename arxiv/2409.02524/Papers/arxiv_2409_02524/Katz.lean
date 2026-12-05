module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Fabio Durastante, Beatrice
   Meini, "Enforcing Katz and PageRank Centrality Measures in Complex Networks",
   arXiv:2409.02524 (v2), https://arxiv.org/abs/2409.02524. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_02524/README.md.
-/

public import Papers.arxiv_2409_02524.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Enforcing Katz Centralities in Complex Networks

Formalization of Section 3 (`\label{sec:katz}`) of Cipolla–Durastante–Meini (`arXiv:2409.02524v2`):
formulating the Katz centrality enforcement problem, establishing equivalence between the nonlinear
inverse formulation and its linear feasibility formulation, proving existence of feasible pattern-
preserving perturbations via an explicit constructive witness (and characterizing exact pattern
feasibility), and proving perturbation norm lower bounds (`eq:norm2`, `eq:norm1`, `eq:anynorm`).

## Main declarations

* `Papers.arxiv_2409_02524.katzObjective`, `Papers.arxiv_2409_02524.IsKatzFeasible`,
  `Papers.arxiv_2409_02524.IsKatzLinearFeasible`.
* `Papers.arxiv_2409_02524.perronRoot_diagonal_inv_mul_diagonal`,
  `Papers.arxiv_2409_02524.linftyOpNorm_diagonal_inv_mul_add_diagonal_of_isKatzLinearFeasible`,
  `Papers.arxiv_2409_02524.perronRoot_add_lt_inv_of_isKatzLinearFeasible`,
  `Papers.arxiv_2409_02524.isUnit_one_sub_smul_add_of_isKatzLinearFeasible`,
  `Papers.arxiv_2409_02524.isKatzFeasible_iff_isKatzLinearFeasible`.
* `Papers.arxiv_2409_02524.rowSupport`, `Papers.arxiv_2409_02524.rowSupportCount`,
  `Papers.arxiv_2409_02524.katzFeasibleWitness`, `Papers.arxiv_2409_02524.katzResidualWitness`,
  `Papers.arxiv_2409_02524.exists_isKatzLinearFeasible_iff`,
  `Papers.arxiv_2409_02524.katz_feasibility_of_pattern`,
  `Papers.arxiv_2409_02524.katz_feasibility`,
  `Papers.arxiv_2409_02524.katz_feasibility_with_orig`,
  `Papers.arxiv_2409_02524.katz_feasibility_of_isIrreducible`,
  `Papers.arxiv_2409_02524.katz_remark_L252_counterexample`.
* `Papers.arxiv_2409_02524.katz_diff_identity`,
  `Papers.arxiv_2409_02524.katz_norm_bound_any_mul`,
  `Papers.arxiv_2409_02524.katz_norm_bound_any`,
  `Papers.arxiv_2409_02524.katz_frobenius_bound`,
  `Papers.arxiv_2409_02524.katz_l1_bound`.

## Source correspondence

Corresponds to `enforcingcentralities.tex` (`arXiv:2409.02524v2`),
Section 3 (`\label{sec:katz}`): Problem `eq:Katz_1_alpha_beta`,
Proposition 3.1 (`\label{pro:feasibility-conditions}`), the irreducible corollary following it,
Problem `eq:Katz_1_alpha_1`, Remark 1 (`\label{remark:generalpattern}`), and Proposition 3.2
(`\label{prop:bound_delta}`).

## Formalization notes

* Proposition 3.1 (`\label{pro:feasibility-conditions}`) assumes `perronRoot A < α⁻¹`, which is
  not needed for feasibility of the perturbed problem (`katz_feasibility` omits it;
  `katz_feasibility_with_orig` retains it to pair with the unperturbed `katzCentrality α A`).
* Remark 1 (`\label{remark:generalpattern}`) claims the feasibility result of Proposition 3.1
  holds for `Δ ∈ 𝕊(M)` for any `M ≥ 0` with `M 1 > 0`. This requires the unperturbed entries
  outside `𝕊(M)` to satisfy `α * ∑ j ∉ rowSupport M i, A i j * μHat j ≤ μHat i - 1`
  (in particular, `InPattern M A`, i.e. `Ω_A ⊆ Ω_M`, as in `katz_feasibility_of_pattern`); see
  `exists_isKatzLinearFeasible_iff` and `katz_remark_L252_counterexample`.
-/

public section

namespace Papers.arxiv_2409_02524

open scoped BigOperators Matrix NNReal

section KatzProblem

variable {ι : Type*}

/-- Objective function `J(Δ) = β ‖Δ‖_F^2 + (1 - β) ‖Δ‖_1` for Katz centrality enforcement
(`eq:Katz_1_alpha_beta`). -/
noncomputable def katzObjective [Fintype ι] (β : ℝ) (Δ : Matrix ι ι ℝ) : ℝ :=
  β * frobeniusNorm Δ ^ 2 + (1 - β) * Matrix.entryL1Norm Δ

theorem katzObjective_def [Fintype ι] :
    (katzObjective : ℝ → Matrix ι ι ℝ → ℝ) =
      fun β Δ ↦ β * frobeniusNorm Δ ^ 2 + (1 - β) * Matrix.entryL1Norm Δ := by rfl

@[simp]
theorem katzObjective_apply [Fintype ι] (β : ℝ) (Δ : Matrix ι ι ℝ) :
    katzObjective β Δ = β * frobeniusNorm Δ ^ 2 + (1 - β) * Matrix.entryL1Norm Δ := by rfl

theorem katzObjective_nonneg [Fintype ι] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (Δ : Matrix ι ι ℝ) : 0 ≤ katzObjective β Δ := by
  rw [katzObjective_apply]
  exact add_nonneg (mul_nonneg hβ0 (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hβ1) (Matrix.entryL1Norm_nonneg Δ))

/-- Feasibility predicate for the nonlinear Katz centrality enforcement problem
`eq:Katz_1_alpha_beta`. -/
def IsKatzFeasible [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (Δ : Matrix ι ι ℝ) : Prop :=
  InPattern A Δ ∧ katzCentrality α (A + Δ) = μHat ∧
    IsUnit ((1 : Matrix ι ι ℝ) - α • (A + Δ)) ∧ ∀ i j, 0 ≤ (A + Δ) i j

theorem isKatzFeasible_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    IsKatzFeasible A α μHat Δ ↔
      InPattern A Δ ∧ katzCentrality α (A + Δ) = μHat ∧
        IsUnit ((1 : Matrix ι ι ℝ) - α • (A + Δ)) ∧ ∀ i j, 0 ≤ (A + Δ) i j := by rfl

@[simp]
theorem isKatzFeasible_iff [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    IsKatzFeasible A α μHat Δ ↔
      (∀ i j, A i j = 0 → Δ i j = 0) ∧ katzCentrality α (A + Δ) = μHat ∧
        IsUnit ((1 : Matrix ι ι ℝ) - α • (A + Δ)) ∧ ∀ i j, 0 ≤ A i j + Δ i j := by
  simp only [isKatzFeasible_def, inPattern_iff, Matrix.add_apply]

/-- Linear feasibility predicate for Katz centrality enforcement with pattern matrix `M`
(`eq:Katz_1_alpha_1` and `eq:p1katz`). -/
def IsKatzLinearFeasible [Fintype ι] [DecidableEq ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) : Prop :=
  InPattern M Δ ∧ ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1) ∧
    ∀ i j, 0 ≤ (A + Δ) i j

theorem isKatzLinearFeasible_def [Fintype ι] [DecidableEq ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    IsKatzLinearFeasible M A α μHat Δ ↔
      InPattern M Δ ∧ ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1) ∧
        ∀ i j, 0 ≤ (A + Δ) i j := by rfl

@[simp]
theorem isKatzLinearFeasible_iff [Fintype ι] [DecidableEq ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) (Δ : Matrix ι ι ℝ) :
    IsKatzLinearFeasible M A α μHat Δ ↔
      (∀ i j, M i j = 0 → Δ i j = 0) ∧
        ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1) ∧
        ∀ i j, 0 ≤ A i j + Δ i j := by
  simp only [isKatzLinearFeasible_def, inPattern_iff, Matrix.add_apply]

private lemma inv_diagonal_eq [Fintype ι] [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  let u : (ι → ℝ)ˣ :=
    ⟨d, fun k ↦ (d k)⁻¹, funext fun k ↦ mul_inv_cancel₀ (hd k),
      funext fun k ↦ inv_mul_cancel₀ (hd k)⟩
  have hinv : Ring.inverse d = fun k ↦ (d k)⁻¹ := Ring.inverse_unit u
  rw [Matrix.inv_diagonal, hinv]

/-- Similarity by an invertible diagonal matrix preserves the Perron root. -/
theorem perronRoot_diagonal_inv_mul_diagonal [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (B : Matrix ι ι ℝ) :
    Matrix.perronRoot ((Matrix.diagonal d)⁻¹ * B * Matrix.diagonal d) = Matrix.perronRoot B := by
  have hmul_val : (Matrix.diagonal (fun i ↦ (d i : ℂ))) *
      (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    exact_mod_cast mul_inv_cancel₀ (hd i)
  have hmul_inv : (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ))) *
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    exact_mod_cast inv_mul_cancel₀ (hd i)
  let u : (Matrix ι ι ℂ)ˣ :=
    ⟨Matrix.diagonal (fun i ↦ (d i : ℂ)), Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ)),
      hmul_val, hmul_inv⟩
  have hmap : ((Matrix.diagonal d)⁻¹ * B * Matrix.diagonal d).map Complex.ofReal =
      (u⁻¹ : (Matrix ι ι ℂ)ˣ) * B.map Complex.ofReal * u := by
    rw [inv_diagonal_eq hd]
    ext i j
    simp [u, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, hmap]
  have hspec : spectrum ℂ ((u⁻¹ : (Matrix ι ι ℂ)ˣ) * B.map Complex.ofReal * u) =
      spectrum ℂ (B.map Complex.ofReal) := by
    simpa using (spectrum.units_conjugate' (a := B.map Complex.ofReal) (u := u))
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

/-- Key `ℓ_∞` row-sum bound for any linear-feasible perturbation `Δ` (proof of
Proposition 3.1, `\label{pro:feasibility-conditions}`). -/
theorem linftyOpNorm_diagonal_inv_mul_add_diagonal_of_isKatzLinearFeasible
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsKatzLinearFeasible M A α μHat Δ) :
    α * Matrix.linftyOpNorm ((Matrix.diagonal μHat)⁻¹ * (A + Δ) * Matrix.diagonal μHat) =
        1 - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (μHat j)⁻¹) ∧
      1 - Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (μHat j)⁻¹) < 1 := by
  have hμ_pos : ∀ i, 0 < μHat i := fun i ↦ lt_of_lt_of_le zero_lt_one (hμ i)
  have hμ_ne : ∀ i, μHat i ≠ 0 := fun i ↦ (hμ_pos i).ne'
  obtain ⟨_, hlin, hnn⟩ := (isKatzLinearFeasible_def M A α μHat Δ).mp hΔ
  set Q : Matrix ι ι ℝ := (Matrix.diagonal μHat)⁻¹ * (A + Δ) * Matrix.diagonal μHat
  have hQ_entry : ∀ i j, Q i j = (μHat i)⁻¹ * (A + Δ) i j * μHat j := by
    intro i j
    simp [Q, inv_diagonal_eq hμ_ne, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hQ_nonneg : ∀ i j, 0 ≤ Q i j := fun i j ↦ by
    rw [hQ_entry]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hμ_pos i).le) (hnn i j)) (hμ_pos j).le
  have hmulVec : α • ((A + Δ) *ᵥ μHat) = μHat - (fun _ ↦ 1) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
    ext i
    have hi := congrFun hlin i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hrowSum : ∀ i, ∑ j : ι, Q i j = α⁻¹ * (1 - (μHat i)⁻¹) := by
    intro i
    have hi : α * ((A + Δ) *ᵥ μHat) i = μHat i - 1 := congrFun hmulVec i
    have hsum_i : ∑ j : ι, Q i j = (μHat i)⁻¹ * ((A + Δ) *ᵥ μHat) i := by
      simp only [hQ_entry, Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
    rw [hsum_i]
    have hmul_eq : ((A + Δ) *ᵥ μHat) i = α⁻¹ * (μHat i - 1) := by
      calc ((A + Δ) *ᵥ μHat) i = α⁻¹ * (α * ((A + Δ) *ᵥ μHat) i) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
        _ = α⁻¹ * (μHat i - 1) := by rw [hi]
    rw [hmul_eq]
    field_simp [hμ_ne i, hα.ne']
  have hnorm_eq : Matrix.linftyOpNorm Q =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : ι, Q i j) := by
    rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hQ_nonneg i j)
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (μHat j)⁻¹)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ inv_pos.mpr (hμ_pos j)
  refine ⟨le_antisymm ?_ ?_, sub_lt_self 1 hm_pos⟩
  · rw [← le_div_iff₀' hα, hnorm_eq]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [hrowSum i, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Finset.inf'_le (fun j ↦ (μHat j)⁻¹) (Finset.mem_univ i)) 1)
      (inv_nonneg.mpr hα.le)
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
    have hj : ∑ k : ι, Q j k ≤ Matrix.linftyOpNorm Q := by
      rw [hnorm_eq]
      exact Finset.le_sup' (fun i ↦ ∑ k : ι, Q i k) (Finset.mem_univ j)
    have hj' : 1 - (μHat j)⁻¹ ≤ α * Matrix.linftyOpNorm Q := by
      calc 1 - (μHat j)⁻¹ = α * (α⁻¹ * (1 - (μHat j)⁻¹)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
        _ = α * ∑ k : ι, Q j k := by rw [hrowSum j]
        _ ≤ α * Matrix.linftyOpNorm Q := mul_le_mul_of_nonneg_left hj hα.le
    linarith

/-- Any linear-feasible perturbation `Δ` satisfies `perronRoot (A + Δ) < α⁻¹`. -/
theorem perronRoot_add_lt_inv_of_isKatzLinearFeasible
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsKatzLinearFeasible M A α μHat Δ) :
    Matrix.perronRoot (A + Δ) < α⁻¹ := by
  have hμ_ne : ∀ i, μHat i ≠ 0 := fun i ↦ (lt_of_lt_of_le zero_lt_one (hμ i)).ne'
  obtain ⟨heq, hlt⟩ := linftyOpNorm_diagonal_inv_mul_add_diagonal_of_isKatzLinearFeasible hα hμ hΔ
  have hnorm_lt :
      Matrix.linftyOpNorm ((Matrix.diagonal μHat)⁻¹ * (A + Δ) * Matrix.diagonal μHat) < α⁻¹ := by
    rw [← one_div α, lt_div_iff₀' hα]
    exact heq.symm ▸ hlt
  calc Matrix.perronRoot (A + Δ)
      = Matrix.perronRoot ((Matrix.diagonal μHat)⁻¹ * (A + Δ) * Matrix.diagonal μHat) :=
        (perronRoot_diagonal_inv_mul_diagonal μHat hμ_ne (A + Δ)).symm
    _ ≤ Matrix.linftyOpNorm ((Matrix.diagonal μHat)⁻¹ * (A + Δ) * Matrix.diagonal μHat) :=
        Matrix.perronRoot_le_linftyOpNorm _
    _ < α⁻¹ := hnorm_lt

/-- Any linear-feasible perturbation `Δ` makes `I - α (A + Δ)` invertible. -/
theorem isUnit_one_sub_smul_add_of_isKatzLinearFeasible
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsKatzLinearFeasible M A α μHat Δ) :
    IsUnit ((1 : Matrix ι ι ℝ) - α • (A + Δ)) :=
  isUnit_one_sub_smul_of_perronRoot_lt hα
    (perronRoot_add_lt_inv_of_isKatzLinearFeasible hα hμ hΔ)

/-- Any linear-feasible perturbation `Δ` enforces `katzCentrality α (A + Δ) = μHat`. -/
theorem katzCentrality_add_eq_of_isKatzLinearFeasible
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i)
    {Δ : Matrix ι ι ℝ} (hΔ : IsKatzLinearFeasible M A α μHat Δ) :
    katzCentrality α (A + Δ) = μHat := by
  have hu := isUnit_one_sub_smul_add_of_isKatzLinearFeasible hα hμ hΔ
  have hmul : ((1 : Matrix ι ι ℝ) - α • (A + Δ))⁻¹ * ((1 : Matrix ι ι ℝ) - α • (A + Δ)) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  obtain ⟨_, hlin, _⟩ := (isKatzLinearFeasible_def M A α μHat Δ).mp hΔ
  rw [katzCentrality_def, ← hlin, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Equivalence between nonlinear feasibility (`eq:Katz_1_alpha_beta`) and linear feasibility
(`eq:Katz_1_alpha_1`) when `0 < α` and `μHat ≥ 1`. -/
theorem isKatzFeasible_iff_isKatzLinearFeasible
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i)
    (Δ : Matrix ι ι ℝ) :
    IsKatzFeasible A α μHat Δ ↔ IsKatzLinearFeasible A A α μHat Δ := by
  constructor
  · intro h
    obtain ⟨hpat, hkatz, hu, hnn⟩ := (isKatzFeasible_def A α μHat Δ).mp h
    refine (isKatzLinearFeasible_def A A α μHat Δ).mpr ⟨hpat, ?_, hnn⟩
    have hmul : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) * ((1 : Matrix ι ι ℝ) - α • (A + Δ))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    rw [← hkatz, katzCentrality_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  · intro h
    obtain ⟨hpat, _, hnn⟩ := (isKatzLinearFeasible_def A A α μHat Δ).mp h
    exact (isKatzFeasible_def A α μHat Δ).mpr
      ⟨hpat, katzCentrality_add_eq_of_isKatzLinearFeasible hα hμ h,
        isUnit_one_sub_smul_add_of_isKatzLinearFeasible hα hμ h, hnn⟩

end KatzProblem

section FeasibilityConditions

variable {ι : Type*}

/-- Row support `𝕊_i = {j | M i j ≠ 0}` of row `i` of a finite square matrix `M`. -/
noncomputable def rowSupport [Fintype ι] (M : Matrix ι ι ℝ) (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j : ι ↦ M i j ≠ 0

theorem rowSupport_def [Fintype ι] (M : Matrix ι ι ℝ) :
    rowSupport M = fun i ↦ by
      classical exact Finset.univ.filter fun j : ι ↦ M i j ≠ 0 := by rfl

@[simp]
theorem mem_rowSupport_iff [Fintype ι] (M : Matrix ι ι ℝ) (i j : ι) :
    j ∈ rowSupport M i ↔ M i j ≠ 0 := by
  classical simp [rowSupport_def]

/-- Cardinality `|𝕊_i|` of row `i` of `M`. -/
noncomputable def rowSupportCount [Fintype ι] (M : Matrix ι ι ℝ) (i : ι) : ℕ :=
  (rowSupport M i).card

theorem rowSupportCount_def [Fintype ι] (M : Matrix ι ι ℝ) :
    rowSupportCount M = fun i ↦ (rowSupport M i).card := by rfl

@[simp]
theorem rowSupportCount_apply [Fintype ι] (M : Matrix ι ι ℝ) (i : ι) :
    rowSupportCount M i = (rowSupport M i).card := by rfl

theorem rowSupportCount_pos_of_degreeVec_pos [Fintype ι] {M : Matrix ι ι ℝ} {i : ι}
    (hrow : 0 < degreeVec M i) : 0 < rowSupportCount M i := by
  rw [degreeVec_apply] at hrow
  have hne : ∃ j : ι, M i j ≠ 0 := by
    by_contra! hz
    simp [hz] at hrow
  obtain ⟨j, hj⟩ := hne
  exact Finset.card_pos.mpr ⟨j, (mem_rowSupport_iff M i j).mpr hj⟩

/-- Explicit feasible perturbation witness `Δ` in `𝕊(M)` from the proof of
Proposition 3.1 (`\label{pro:feasibility-conditions}`). -/
noncomputable def katzFeasibleWitness [Fintype ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) : Matrix ι ι ℝ := by
  classical
  exact fun i j ↦
    if (i, j) ∈ supportPairs M then
      (μHat j)⁻¹ * α⁻¹ * (rowSupportCount M i : ℝ)⁻¹ * (μHat i - 1) - A i j
    else 0

theorem katzFeasibleWitness_def [Fintype ι] (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ) :
    katzFeasibleWitness M A α μHat = by
      classical
      exact fun i j ↦
        if (i, j) ∈ supportPairs M then
          (μHat j)⁻¹ * α⁻¹ * (rowSupportCount M i : ℝ)⁻¹ * (μHat i - 1) - A i j
        else 0 := by rfl

theorem katzFeasibleWitness_apply [Fintype ι] (M A : Matrix ι ι ℝ) (α : ℝ) (μHat : ι → ℝ)
    (i j : ι) :
    katzFeasibleWitness M A α μHat i j = by
      classical
      exact if (i, j) ∈ supportPairs M then
        (μHat j)⁻¹ * α⁻¹ * (rowSupportCount M i : ℝ)⁻¹ * (μHat i - 1) - A i j
      else 0 := by rfl

@[simp]
theorem katzFeasibleWitness_apply_of_eq_zero [Fintype ι] {M A : Matrix ι ι ℝ} {α : ℝ}
    {μHat : ι → ℝ} {i j : ι} (h : M i j = 0) :
    katzFeasibleWitness M A α μHat i j = 0 := by
  classical
  rw [katzFeasibleWitness_apply]
  have hnot : (i, j) ∉ supportPairs M := by simp [mem_supportPairs_iff, h]
  simp [hnot]

@[simp]
theorem katzFeasibleWitness_apply_of_ne_zero [Fintype ι] {M A : Matrix ι ι ℝ} {α : ℝ}
    {μHat : ι → ℝ} {i j : ι} (h : M i j ≠ 0) :
    katzFeasibleWitness M A α μHat i j =
      (μHat j)⁻¹ * α⁻¹ * (rowSupportCount M i : ℝ)⁻¹ * (μHat i - 1) - A i j := by
  classical
  rw [katzFeasibleWitness_apply]
  have hmem : (i, j) ∈ supportPairs M := (mem_supportPairs_iff M (i, j)).mpr h
  simp [hmem]

theorem inPattern_katzFeasibleWitness [Fintype ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) : InPattern M (katzFeasibleWitness M A α μHat) :=
  (inPattern_def M _).mpr fun _ _ hij ↦ katzFeasibleWitness_apply_of_eq_zero hij

/-- Residual-adjusted perturbation witness `Δ` in `𝕊(M)` subtracting the unperturbed mass of
entries outside `rowSupport M i`. Coincides with `katzFeasibleWitness` when `InPattern M A`. -/
noncomputable def katzResidualWitness [Fintype ι] [DecidableEq ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) : Matrix ι ι ℝ := by
  classical
  exact fun i j ↦
    if (i, j) ∈ supportPairs M then
      (μHat j)⁻¹ * (rowSupportCount M i : ℝ)⁻¹ *
        (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) - A i j
    else 0

theorem katzResidualWitness_def [Fintype ι] [DecidableEq ι] (M A : Matrix ι ι ℝ) (α : ℝ)
    (μHat : ι → ℝ) :
    katzResidualWitness M A α μHat = by
      classical
      exact fun i j ↦
        if (i, j) ∈ supportPairs M then
          (μHat j)⁻¹ * (rowSupportCount M i : ℝ)⁻¹ *
            (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) - A i j
        else 0 := by rfl

@[simp]
theorem katzResidualWitness_apply_of_eq_zero [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} {μHat : ι → ℝ} {i j : ι} (h : M i j = 0) :
    katzResidualWitness M A α μHat i j = 0 := by
  classical
  rw [katzResidualWitness_def]
  have hnot : (i, j) ∉ supportPairs M := by simp [mem_supportPairs_iff, h]
  simp [hnot]

@[simp]
theorem katzResidualWitness_apply_of_ne_zero [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} {μHat : ι → ℝ} {i j : ι} (h : M i j ≠ 0) :
    katzResidualWitness M A α μHat i j =
      (μHat j)⁻¹ * (rowSupportCount M i : ℝ)⁻¹ *
        (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) - A i j := by
  classical
  rw [katzResidualWitness_def]
  have hmem : (i, j) ∈ supportPairs M := (mem_supportPairs_iff M (i, j)).mpr h
  simp [hmem]

theorem katzResidualWitness_eq_katzFeasibleWitness_of_inPattern [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} (hMA : InPattern M A) (α : ℝ) (μHat : ι → ℝ) :
    katzResidualWitness M A α μHat = katzFeasibleWitness M A α μHat := by
  ext i j
  by_cases hM : M i j = 0
  · simp [hM]
  · have hsum0 : ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_sdiff, mem_rowSupport_iff, not_not] at hk
      rw [hMA.eq_zero hk.2, zero_mul]
    simp only [katzResidualWitness_apply_of_ne_zero hM, katzFeasibleWitness_apply_of_ne_zero hM,
      hsum0, sub_zero]
    ring

private lemma katzResidualWitness_isKatzLinearFeasible [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hA : ∀ i j, 0 ≤ A i j)
    (hM_row : ∀ i, 0 < degreeVec M i) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i)
    (htail : ∀ i, α * ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j ≤ μHat i - 1) :
    IsKatzLinearFeasible M A α μHat (katzResidualWitness M A α μHat) := by
  have hμ_pos : ∀ i, 0 < μHat i := fun i ↦ lt_of_lt_of_le zero_lt_one (hμ i)
  have hμ_ne : ∀ i, μHat i ≠ 0 := fun i ↦ (hμ_pos i).ne'
  have hcnt_pos : ∀ i, 0 < (rowSupportCount M i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (rowSupportCount_pos_of_degreeVec_pos (hM_row i))
  have hrem_nonneg : ∀ i,
      0 ≤ α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k := by
    intro i
    refine sub_nonneg.mpr (le_of_mul_le_mul_left ?_ hα)
    calc α * ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k
        ≤ μHat i - 1 := htail i
      _ = α * (α⁻¹ * (μHat i - 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  refine (isKatzLinearFeasible_def M A α μHat _).mpr ⟨?_, ?_, ?_⟩
  · exact (inPattern_def M _).mpr fun i j hij ↦ katzResidualWitness_apply_of_eq_zero hij
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.add_apply]
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ (rowSupport M i))
      (f := fun j ↦ (A i j + katzResidualWitness M A α μHat i j) * μHat j)).symm
    have hcompl : ∑ j ∈ Finset.univ \ rowSupport M i,
        (A i j + katzResidualWitness M A α μHat i j) * μHat j =
        ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_sdiff, mem_rowSupport_iff, not_not] at hj
      rw [katzResidualWitness_apply_of_eq_zero hj.2, add_zero]
    have hsupp : ∑ j ∈ rowSupport M i,
        (A i j + katzResidualWitness M A α μHat i j) * μHat j =
        α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k := by
      have hterm : ∀ j ∈ rowSupport M i,
          (A i j + katzResidualWitness M A α μHat i j) * μHat j =
            (rowSupportCount M i : ℝ)⁻¹ *
              (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) := by
        intro j hj
        rw [mem_rowSupport_iff] at hj
        rw [katzResidualWitness_apply_of_ne_zero hj]
        have hcancel : (A i j + ((μHat j)⁻¹ * (rowSupportCount M i : ℝ)⁻¹ *
            (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) -
            A i j)) * μHat j =
            (μHat j)⁻¹ * μHat j * (rowSupportCount M i : ℝ)⁻¹ *
              (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) := by
          ring
        rw [hcancel, inv_mul_cancel₀ (hμ_ne j), one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← rowSupportCount_apply, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (hcnt_pos i).ne', one_mul]
    rw [hsplit, hcompl, hsupp, add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    ring
  · intro i j
    by_cases hM : M i j = 0
    · simp [hM, hA i j]
    · rw [Matrix.add_apply, katzResidualWitness_apply_of_ne_zero hM]
      have heq : A i j + ((μHat j)⁻¹ * (rowSupportCount M i : ℝ)⁻¹ *
          (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) -
          A i j) =
          (μHat j)⁻¹ * (rowSupportCount M i : ℝ)⁻¹ *
            (α⁻¹ * (μHat i - 1) - ∑ k ∈ Finset.univ \ rowSupport M i, A i k * μHat k) := by
        ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hμ_pos j).le) (inv_nonneg.mpr (hcnt_pos i).le))
        (hrem_nonneg i)

/-- Exact necessary and sufficient condition for existence of a feasible perturbation `Δ ∈ 𝕊(M)`
(repairing Remark 1, `\label{remark:generalpattern}`, when `A` has nonzero entries outside
`𝕊(M)`). -/
theorem exists_isKatzLinearFeasible_iff [Fintype ι] [DecidableEq ι]
    (M A : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) (hA : ∀ i j, 0 ≤ A i j)
    (hM_row : ∀ i, 0 < degreeVec M i) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i) :
    (∃ Δ : Matrix ι ι ℝ, IsKatzLinearFeasible M A α μHat Δ) ↔
      ∀ i, α * ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j ≤ μHat i - 1 := by
  have hμ_pos : ∀ i, 0 < μHat i := fun i ↦ lt_of_lt_of_le zero_lt_one (hμ i)
  constructor
  · rintro ⟨Δ, hΔ⟩ i
    obtain ⟨hpat, hlin, hnn⟩ := (isKatzLinearFeasible_def M A α μHat Δ).mp hΔ
    have hi : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1) := hlin
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hi
    have hi_eq := congrFun hi i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.add_apply] at hi_eq
    have hsum_le : ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j ≤
        ∑ j : ι, (A i j + Δ i j) * μHat j := by
      have hterm : ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j =
          ∑ j ∈ Finset.univ \ rowSupport M i, (A i j + Δ i j) * μHat j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_sdiff, mem_rowSupport_iff, not_not] at hj
        rw [hpat.eq_zero hj.2, add_zero]
      rw [hterm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun j _ _ ↦
        mul_nonneg (hnn i j) (hμ_pos j).le
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le hα.le
    linarith
  · intro htail
    exact ⟨katzResidualWitness M A α μHat,
      katzResidualWitness_isKatzLinearFeasible hα hA hM_row hμ htail⟩

/-- Remark 1 (`\label{remark:generalpattern}`, repaired with `InPattern M A`, i.e., `Ω_A ⊆ Ω_M`,
and generalizing by omitting nonnegativity of `M` and `ρ(A) < α⁻¹`):
`katzFeasibleWitness M A α μHat` satisfies `IsKatzLinearFeasible`, `perronRoot (A + Δ) < α⁻¹`,
and `katzCentrality α (A + Δ) = μHat`. -/
theorem katz_feasibility_of_pattern [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hA : ∀ i j, 0 ≤ A i j)
    (hMA : InPattern M A) (hM_row : ∀ i, 0 < degreeVec M i)
    {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i) :
    let Δ := katzFeasibleWitness M A α μHat
    IsKatzLinearFeasible M A α μHat Δ ∧ Matrix.perronRoot (A + Δ) < α⁻¹ ∧
      katzCentrality α (A + Δ) = μHat := by
  have htail : ∀ i, α * ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j ≤ μHat i - 1 := by
    intro i
    have hsum0 : ∑ j ∈ Finset.univ \ rowSupport M i, A i j * μHat j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_sdiff, mem_rowSupport_iff, not_not] at hj
      rw [hMA.eq_zero hj.2, zero_mul]
    rw [hsum0, mul_zero, sub_nonneg]
    exact hμ i
  have hlin : IsKatzLinearFeasible M A α μHat (katzFeasibleWitness M A α μHat) := by
    rw [← katzResidualWitness_eq_katzFeasibleWitness_of_inPattern hMA]
    exact katzResidualWitness_isKatzLinearFeasible hα hA hM_row hμ htail
  exact ⟨hlin, perronRoot_add_lt_inv_of_isKatzLinearFeasible hα hμ hlin,
    katzCentrality_add_eq_of_isKatzLinearFeasible hα hμ hlin⟩

/-- Proposition 3.1 (`\label{pro:feasibility-conditions}`; generalizes by omitting the unused
hypothesis `perronRoot A < α⁻¹`): for `A ≥ 0` with `A 1 > 0`, `α > 0`, and `μHat ≥ 1`,
`katzFeasibleWitness A A α μHat` is feasible, and every linear-feasible `Δ` satisfies
`perronRoot (A + Δ) < α⁻¹`. -/
theorem katz_feasibility [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < degreeVec A i) {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i) :
    let Δ := katzFeasibleWitness A A α μHat
    IsKatzLinearFeasible A A α μHat Δ ∧ IsKatzFeasible A α μHat Δ ∧
      Matrix.perronRoot (A + Δ) < α⁻¹ ∧ katzCentrality α (A + Δ) = μHat := by
  obtain ⟨hlin, hρ, hkatz⟩ :=
    katz_feasibility_of_pattern hα hA (InPattern.self A) hA_row hμ
  exact ⟨hlin, (isKatzFeasible_iff_isKatzLinearFeasible hα hμ _).mpr hlin, hρ, hkatz⟩

/-- Proposition 3.1 (`\label{pro:feasibility-conditions}`) paired with the unperturbed network's
Katz centrality when `perronRoot A < α⁻¹`. -/
theorem katz_feasibility_with_orig [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hA : ∀ i j, 0 ≤ A i j)
    (hA_row : ∀ i, 0 < degreeVec A i) (hρ : Matrix.perronRoot A < α⁻¹)
    {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i) :
    let Δ := katzFeasibleWitness A A α μHat
    IsUnit ((1 : Matrix ι ι ℝ) - α • A) ∧ (∀ i, 1 ≤ katzCentrality α A i) ∧
      IsKatzFeasible A α μHat Δ ∧ Matrix.perronRoot (A + Δ) < α⁻¹ := by
  obtain ⟨_, hfeas, hρ', _⟩ := katz_feasibility hα hA hA_row hμ
  exact ⟨isUnit_one_sub_smul_of_perronRoot_lt hα hρ,
    fun i ↦ one_le_katzCentrality hα hA hρ i, hfeas, hρ'⟩

private lemma exists_hom_of_path_pos {V : Type*} [Quiver V] {i k : V} (p : Quiver.Path i k)
    (hp : 0 < p.length) : ∃ j : V, Nonempty (i ⟶ j) := by
  induction p with
  | nil => simp at hp
  | @cons _ c q e ih =>
    cases q with
    | nil => exact ⟨c, ⟨e⟩⟩
    | cons _ _ => exact ih (by simp)

/-- Corollary of Proposition 3.1: if `A` is nonnegative and irreducible, `A 1 > 0` holds
automatically and `katzFeasibleWitness A A α μHat` is feasible. -/
theorem katz_feasibility_of_isIrreducible [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hA : A.IsIrreducible)
    {μHat : ι → ℝ} (hμ : ∀ i, 1 ≤ μHat i) :
    let Δ := katzFeasibleWitness A A α μHat
    IsKatzLinearFeasible A A α μHat Δ ∧ IsKatzFeasible A α μHat Δ ∧
      Matrix.perronRoot (A + Δ) < α⁻¹ ∧ katzCentrality α (A + Δ) = μHat := by
  have hA_row : ∀ i, 0 < degreeVec A i := by
    intro i
    let _ := Matrix.toQuiver A
    obtain ⟨p, hp⟩ := hA.connected i i
    obtain ⟨j, ⟨hj⟩⟩ := @exists_hom_of_path_pos ι A.toQuiver i i p hp
    rw [degreeVec_apply]
    exact Finset.sum_pos' (fun k _ ↦ hA.nonneg i k) ⟨j, Finset.mem_univ j, hj.down⟩
  exact katz_feasibility hα hA.nonneg hA_row hμ

/-- Counterexample to Remark 1 (`\label{remark:generalpattern}`) as stated without `InPattern M A`
(or the unperturbed tail condition): `A = !![1, 1; 1, 1]`, `M = I₂`, `α = 1/3`, `μHat = ![1, 1]`
satisfy all hypotheses of Remark 1 (as well as `Ω_M ⊆ Ω_A` and `perronRoot A < α⁻¹`), yet no
feasible `Δ ∈ 𝕊(M)` exists. -/
theorem katz_remark_L252_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let α : ℝ := 1 / 3
    let μHat : Fin 2 → ℝ := ![1, 1]
    (0 < α) ∧ (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ M i j) ∧
      (∀ i, 0 < degreeVec A i) ∧ (∀ i, 0 < degreeVec M i) ∧
      Matrix.perronRoot A < α⁻¹ ∧ InPattern A M ∧ (∀ i, 1 ≤ μHat i) ∧
      ¬ ∃ Δ : Matrix (Fin 2) (Fin 2) ℝ, IsKatzLinearFeasible M A α μHat Δ := by
  intro A M α μHat
  have hα : 0 < α := by norm_num [α]
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by norm_num [A]
  have hM : ∀ i j, 0 ≤ M i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M]
  have hA_row : ∀ i, 0 < degreeVec A i := fun i ↦ by
    fin_cases i <;> simp [degreeVec_apply, A]
  have hM_row : ∀ i, 0 < degreeVec M i := fun i ↦ by
    fin_cases i <;> simp [degreeVec_apply, M]
  have hρ : Matrix.perronRoot A < α⁻¹ := by
    have hnorm : Matrix.linftyOpNorm A ≤ 2 := by
      rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> simp [A]
    calc Matrix.perronRoot A ≤ Matrix.linftyOpNorm A := Matrix.perronRoot_le_linftyOpNorm A
      _ ≤ 2 := hnorm
      _ < α⁻¹ := by norm_num [α]
  have hpat : InPattern A M := (inPattern_def A M).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij
  have hμ : ∀ i, 1 ≤ μHat i := fun i ↦ by fin_cases i <;> norm_num [μHat]
  refine ⟨hα, hA, hM, hA_row, hM_row, hρ, hpat, hμ, ?_⟩
  rw [exists_isKatzLinearFeasible_iff M A hα hA hM_row hμ]
  push Not
  refine ⟨0, ?_⟩
  have hnotin : (1 : Fin 2) ∈ Finset.univ \ rowSupport M 0 := by
    simp [mem_rowSupport_iff, M]
  have hsum_ge : 1 ≤ ∑ j ∈ Finset.univ \ rowSupport M 0, A 0 j * μHat j := by
    have hterm : A (0 : Fin 2) 1 * μHat 1 = 1 := by simp [A, μHat]
    calc (1 : ℝ) = A 0 1 * μHat 1 := hterm.symm
      _ ≤ ∑ j ∈ Finset.univ \ rowSupport M 0, A 0 j * μHat j :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA 0 j) (le_trans zero_le_one (hμ j))) hnotin
  have hμ0 : μHat 0 - 1 = 0 := by norm_num [μHat]
  dsimp only [α]
  linarith

end FeasibilityConditions

section NormLowerBounds

variable {ι : Type*}

/-- Perturbation difference identity (`eq:deltamuhat` in Proposition 3.2):
`α • ((I - α A)⁻¹ *ᵥ (Δ *ᵥ μHat)) = μHat - μ`. -/
theorem katz_diff_identity [Fintype ι] [DecidableEq ι] {A Δ : Matrix ι ι ℝ} {α : ℝ}
    (hunit : IsUnit ((1 : Matrix ι ι ℝ) - α • A)) {μ μHat : ι → ℝ}
    (hμ : μ = katzCentrality α A)
    (hlin : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1)) :
    α • (((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ μHat)) = μHat - μ := by
  have hmul_R : ((1 : Matrix ι ι ℝ) - α • A) * ((1 : Matrix ι ι ℝ) - α • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hmul_L : ((1 : Matrix ι ι ℝ) - α • A)⁻¹ * ((1 : Matrix ι ι ℝ) - α • A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hμ_eq : ((1 : Matrix ι ι ℝ) - α • A) *ᵥ μ = (fun _ ↦ 1) := by
    rw [hμ, katzCentrality_def, Matrix.mulVec_mulVec, hmul_R, Matrix.one_mulVec]
  have hsub : ((1 : Matrix ι ι ℝ) - α • A) *ᵥ (μHat - μ) = α • (Δ *ᵥ μHat) := by
    rw [Matrix.mulVec_sub, hμ_eq]
    have hexpand : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat =
        ((1 : Matrix ι ι ℝ) - α • A) *ᵥ μHat - α • (Δ *ᵥ μHat) := by
      rw [smul_add, sub_add_eq_sub_sub, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hexpand] at hlin
    ext i
    have hi := congrFun hlin i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  calc α • (((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ μHat))
      = ((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (α • (Δ *ᵥ μHat)) := by rw [Matrix.mulVec_smul]
    _ = ((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - α • A) *ᵥ (μHat - μ)) := by
      rw [hsub]
    _ = μHat - μ := by rw [Matrix.mulVec_mulVec, hmul_L, Matrix.one_mulVec]

/-- Multiplicative form of the general consistent-norm perturbation lower bound (`eq:anynorm`). -/
theorem katz_norm_bound_any_mul [Fintype ι] [DecidableEq ι]
    (N_mat : Seminorm ℝ (Matrix ι ι ℝ)) (N_vec : Seminorm ℝ (ι → ℝ))
    (hcompat : ∀ B x, N_vec (B *ᵥ x) ≤ N_mat B * N_vec x)
    {A Δ : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (hunit : IsUnit ((1 : Matrix ι ι ℝ) - α • A)) {μ μHat : ι → ℝ}
    (hμ : μ = katzCentrality α A)
    (hlin : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1)) :
    α⁻¹ * N_vec (μHat - μ) ≤ N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_mat Δ * N_vec μHat := by
  have hid := katz_diff_identity hunit hμ hlin
  have hvec_eq : α⁻¹ • (μHat - μ) = ((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ μHat) := by
    rw [← hid, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hL : N_vec (α⁻¹ • (μHat - μ)) = α⁻¹ * N_vec (μHat - μ) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
  rw [← hL, hvec_eq]
  calc N_vec (((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ μHat))
      ≤ N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_vec (Δ *ᵥ μHat) := hcompat _ _
    _ ≤ N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * (N_mat Δ * N_vec μHat) :=
      mul_le_mul_of_nonneg_left (hcompat Δ μHat) (apply_nonneg N_mat _)
    _ = N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_mat Δ * N_vec μHat := (mul_assoc _ _ _).symm

/-- General consistent-norm perturbation lower bound (`eq:anynorm` in Proposition 3.2). -/
theorem katz_norm_bound_any [Fintype ι] [DecidableEq ι]
    (N_mat : Seminorm ℝ (Matrix ι ι ℝ)) (N_vec : Seminorm ℝ (ι → ℝ))
    (hcompat : ∀ B x, N_vec (B *ᵥ x) ≤ N_mat B * N_vec x)
    (hpos_mat : ∀ B ≠ 0, 0 < N_mat B) (hpos_vec : ∀ x ≠ 0, 0 < N_vec x)
    {A Δ : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (hunit : IsUnit ((1 : Matrix ι ι ℝ) - α • A)) {μ μHat : ι → ℝ}
    (hμ : μ = katzCentrality α A) (hμHat_ne : μHat ≠ 0)
    (hlin : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1)) :
    α⁻¹ * (N_vec (μHat - μ) / (N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_vec μHat)) ≤
      N_mat Δ := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hμHat_ne
  let _ : Nonempty ι := ⟨i₀⟩
  have hinv_ne : ((1 : Matrix ι ι ℝ) - α • A)⁻¹ ≠ 0 := by
    intro h0
    have hmul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    rw [h0, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  have hden_pos : 0 < N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_vec μHat :=
    mul_pos (hpos_mat _ hinv_ne) (hpos_vec μHat hμHat_ne)
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  calc α⁻¹ * N_vec (μHat - μ)
      ≤ N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_mat Δ * N_vec μHat :=
        katz_norm_bound_any_mul N_mat N_vec hcompat hα hunit hμ hlin
    _ = N_mat Δ * (N_mat (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * N_vec μHat) := by ring

private lemma isUnit_inv_of_isUnit [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : IsUnit B) : IsUnit B⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  exact Units.isUnit
    ⟨B⁻¹, B, Matrix.nonsing_inv_mul B hdet, Matrix.mul_nonsing_inv B hdet⟩

private lemma katz_scaled_diff_identity [Fintype ι] [DecidableEq ι]
    {A Δ : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (hunit : IsUnit ((1 : Matrix ι ι ℝ) - α • A)) {μ μHat : ι → ℝ}
    (hμ : μ = katzCentrality α A) (hμHat_ne : ∀ i, μHat i ≠ 0)
    (hlin : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1)) :
    α⁻¹ • (fun i ↦ 1 - (μHat i)⁻¹ * μ i) =
      (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * ((1 : Matrix ι ι ℝ) - α • A)⁻¹ * Δ *
        Matrix.diagonal μHat) *ᵥ (fun _ ↦ 1) := by
  have hid := katz_diff_identity hunit hμ hlin
  have hvec_eq : α⁻¹ • (μHat - μ) = ((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ μHat) := by
    rw [← hid, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hdiag_one : Matrix.diagonal μHat *ᵥ (fun _ ↦ 1) = μHat := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  have hLHS : Matrix.diagonal (fun i ↦ (μHat i)⁻¹) *ᵥ (α⁻¹ • (μHat - μ)) =
      α⁻¹ • (fun i ↦ 1 - (μHat i)⁻¹ * μ i) := by
    rw [Matrix.mulVec_smul]
    refine congrArg (α⁻¹ • ·) ?_
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_sub, inv_mul_cancel₀ (hμHat_ne i)]
  rw [← hLHS, hvec_eq]
  calc Matrix.diagonal (fun i ↦ (μHat i)⁻¹) *ᵥ
        (((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ μHat))
      = Matrix.diagonal (fun i ↦ (μHat i)⁻¹) *ᵥ
          (((1 : Matrix ι ι ℝ) - α • A)⁻¹ *ᵥ (Δ *ᵥ (Matrix.diagonal μHat *ᵥ (fun _ ↦ 1)))) := by
        rw [hdiag_one]
    _ = _ := by
        simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Frobenius norm perturbation lower bound (`eq:norm2` in Proposition 3.2). -/
theorem katz_frobenius_bound [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A Δ : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (hunit : IsUnit ((1 : Matrix ι ι ℝ) - α • A)) {μ μHat : ι → ℝ}
    (hμ : μ = katzCentrality α A) (hμHat : ∀ i, 0 < μHat i)
    (hlin : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1)) :
    α⁻¹ * (Matrix.vecL2Norm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) /
        (frobeniusNorm (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * Real.sqrt (Fintype.card ι))) *
      (Finset.univ.inf' Finset.univ_nonempty μHat /
        Finset.univ.sup' Finset.univ_nonempty μHat) ≤
      frobeniusNorm Δ := by
  have hμ_ne : ∀ i, μHat i ≠ 0 := fun i ↦ (hμHat i).ne'
  set μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μHat
  set μmax : ℝ := Finset.univ.sup' Finset.univ_nonempty μHat
  have hmin_pos : 0 < μmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμHat i
  have hmax_pos : 0 < μmax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hμHat i₀) (Finset.le_sup' μHat (Finset.mem_univ i₀))
  have hid := katz_scaled_diff_identity hα hunit hμ hμ_ne hlin
  set R : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - α • A)⁻¹
  have hR_pos : 0 < frobeniusNorm R := frobeniusNorm_pos_of_isUnit (isUnit_inv_of_isUnit hunit)
  have hcard_pos : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hd_inv : ∀ i, |(μHat i)⁻¹| ≤ μmin⁻¹ := fun i ↦ by
    rw [abs_of_pos (inv_pos.mpr (hμHat i))]
    exact inv_anti₀ hmin_pos (Finset.inf'_le μHat (Finset.mem_univ i))
  have hd_max : ∀ j, |μHat j| ≤ μmax := fun j ↦ by
    rw [abs_of_pos (hμHat j)]
    exact Finset.le_sup' μHat (Finset.mem_univ j)
  have hbound : α⁻¹ * Matrix.vecL2Norm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) ≤
      μmax * (μmin⁻¹ * frobeniusNorm R * frobeniusNorm Δ) * Real.sqrt (Fintype.card ι) := by
    rw [← abs_of_nonneg (inv_nonneg.mpr hα.le), ← Matrix.vecL2Norm_smul, hid]
    calc Matrix.vecL2Norm ((Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ * Matrix.diagonal μHat) *ᵥ
            (fun _ ↦ 1))
        ≤ frobeniusNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ * Matrix.diagonal μHat) *
            Matrix.vecL2Norm (fun _ : ι ↦ (1 : ℝ)) := vecL2Norm_mulVec_le_frobeniusNorm _ _
      _ = frobeniusNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ * Matrix.diagonal μHat) *
            Real.sqrt (Fintype.card ι) := by rw [vecL2Norm_ones]
      _ ≤ (μmax * frobeniusNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ)) *
            Real.sqrt (Fintype.card ι) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact frobeniusNorm_mul_diagonal_le _ μHat hmax_pos.le hd_max
      _ ≤ (μmax * (frobeniusNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R) *
            frobeniusNorm Δ)) * Real.sqrt (Fintype.card ι) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le _ Δ) hmax_pos.le)
            (Real.sqrt_nonneg _)
      _ ≤ (μmax * ((μmin⁻¹ * frobeniusNorm R) * frobeniusNorm Δ)) *
            Real.sqrt (Fintype.card ι) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (frobeniusNorm_diagonal_mul_le _ R (inv_nonneg.mpr hmin_pos.le) hd_inv)
              (frobeniusNorm_nonneg Δ))
            hmax_pos.le) (Real.sqrt_nonneg _)
      _ = μmax * (μmin⁻¹ * frobeniusNorm R * frobeniusNorm Δ) * Real.sqrt (Fintype.card ι) := by
          ring
  have hden_pos : 0 < (frobeniusNorm R * Real.sqrt (Fintype.card ι)) * μmax :=
    mul_pos (mul_pos hR_pos hcard_pos) hmax_pos
  have hLHS_eq : α⁻¹ * (Matrix.vecL2Norm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) /
        (frobeniusNorm R * Real.sqrt (Fintype.card ι))) * (μmin / μmax) =
      (α⁻¹ * Matrix.vecL2Norm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) * μmin) /
        ((frobeniusNorm R * Real.sqrt (Fintype.card ι)) * μmax) := by
    ring
  rw [hLHS_eq, div_le_iff₀ hden_pos]
  have hmul_min := mul_le_mul_of_nonneg_right hbound hmin_pos.le
  calc α⁻¹ * Matrix.vecL2Norm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) * μmin
      ≤ μmax * (μmin⁻¹ * frobeniusNorm R * frobeniusNorm Δ) *
          Real.sqrt (Fintype.card ι) * μmin := hmul_min
    _ = frobeniusNorm Δ * ((frobeniusNorm R * Real.sqrt (Fintype.card ι)) * μmax) := by
        field_simp [hmin_pos.ne']

/-- Induced `ℓ¹` norm perturbation lower bound (`eq:norm1` in Proposition 3.2). -/
theorem katz_l1_bound [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A Δ : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (hunit : IsUnit ((1 : Matrix ι ι ℝ) - α • A)) {μ μHat : ι → ℝ}
    (hμ : μ = katzCentrality α A) (hμHat : ∀ i, 0 < μHat i)
    (hlin : ((1 : Matrix ι ι ℝ) - α • (A + Δ)) *ᵥ μHat = (fun _ ↦ 1)) :
    α⁻¹ * (Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) /
        (Matrix.l1OpNorm (((1 : Matrix ι ι ℝ) - α • A)⁻¹) * (Fintype.card ι : ℝ))) *
      (Finset.univ.inf' Finset.univ_nonempty μHat /
        Finset.univ.sup' Finset.univ_nonempty μHat) ≤
      Matrix.l1OpNorm Δ := by
  have hμ_ne : ∀ i, μHat i ≠ 0 := fun i ↦ (hμHat i).ne'
  set μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μHat
  set μmax : ℝ := Finset.univ.sup' Finset.univ_nonempty μHat
  have hmin_pos : 0 < μmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμHat i
  have hmax_pos : 0 < μmax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hμHat i₀) (Finset.le_sup' μHat (Finset.mem_univ i₀))
  have hid := katz_scaled_diff_identity hα hunit hμ hμ_ne hlin
  set R : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - α • A)⁻¹
  have hR_pos : 0 < Matrix.l1OpNorm R := l1OpNorm_pos_of_isUnit (isUnit_inv_of_isUnit hunit)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hDinv_norm : Matrix.l1OpNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹)) ≤ μmin⁻¹ := by
    rw [l1OpNorm_diagonal, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hμHat i))]
    exact inv_anti₀ hmin_pos (Finset.inf'_le μHat (Finset.mem_univ i))
  have hD_norm : Matrix.l1OpNorm (Matrix.diagonal μHat) ≤ μmax := by
    rw [l1OpNorm_diagonal, Matrix.linftyVecNorm_eq_sup'_of_nonempty]
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [abs_of_pos (hμHat j)]
    exact Finset.le_sup' μHat (Finset.mem_univ j)
  have hl1_smul : Matrix.l1VecNorm (α⁻¹ • (fun i ↦ 1 - (μHat i)⁻¹ * μ i)) =
      α⁻¹ * Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) := by
    rw [Matrix.l1VecNorm_def, Matrix.l1VecNorm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hα)]
  have hbound : α⁻¹ * Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) ≤
      μmin⁻¹ * Matrix.l1OpNorm R * Matrix.l1OpNorm Δ * μmax * (Fintype.card ι : ℝ) := by
    rw [← hl1_smul, hid]
    calc Matrix.l1VecNorm ((Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ * Matrix.diagonal μHat) *ᵥ
            (fun _ ↦ 1))
        ≤ Matrix.l1OpNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ * Matrix.diagonal μHat) *
            Matrix.l1VecNorm (fun _ : ι ↦ (1 : ℝ)) := l1VecNorm_mulVec_le _ _
      _ = Matrix.l1OpNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ * Matrix.diagonal μHat) *
            (Fintype.card ι : ℝ) := by rw [l1VecNorm_ones]
      _ ≤ (Matrix.l1OpNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R * Δ) *
            Matrix.l1OpNorm (Matrix.diagonal μHat)) * (Fintype.card ι : ℝ) := by
          exact mul_le_mul_of_nonneg_right (l1OpNorm_mul_le _ _) hcard_pos.le
      _ ≤ ((Matrix.l1OpNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹) * R) * Matrix.l1OpNorm Δ) *
            Matrix.l1OpNorm (Matrix.diagonal μHat)) * (Fintype.card ι : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (l1OpNorm_mul_le _ _) (Matrix.l1OpNorm_nonneg _)) hcard_pos.le
      _ ≤ (((Matrix.l1OpNorm (Matrix.diagonal (fun i ↦ (μHat i)⁻¹)) * Matrix.l1OpNorm R) *
            Matrix.l1OpNorm Δ) * Matrix.l1OpNorm (Matrix.diagonal μHat)) *
            (Fintype.card ι : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (l1OpNorm_mul_le _ _) (Matrix.l1OpNorm_nonneg _))
            (Matrix.l1OpNorm_nonneg _)) hcard_pos.le
      _ ≤ (((μmin⁻¹ * Matrix.l1OpNorm R) * Matrix.l1OpNorm Δ) * μmax) *
            (Fintype.card ι : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hcard_pos.le
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDinv_norm (Matrix.l1OpNorm_nonneg _))
            (Matrix.l1OpNorm_nonneg _)) hD_norm (Matrix.l1OpNorm_nonneg _) ?_
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hmin_pos.le) (Matrix.l1OpNorm_nonneg _))
            (Matrix.l1OpNorm_nonneg _)
  have hden_pos : 0 < (Matrix.l1OpNorm R * (Fintype.card ι : ℝ)) * μmax :=
    mul_pos (mul_pos hR_pos hcard_pos) hmax_pos
  have hLHS_eq : α⁻¹ * (Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) /
        (Matrix.l1OpNorm R * (Fintype.card ι : ℝ))) * (μmin / μmax) =
      (α⁻¹ * Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) * μmin) /
        ((Matrix.l1OpNorm R * (Fintype.card ι : ℝ)) * μmax) := by
    ring
  rw [hLHS_eq, div_le_iff₀ hden_pos]
  have hmul_min := mul_le_mul_of_nonneg_right hbound hmin_pos.le
  calc α⁻¹ * Matrix.l1VecNorm (fun i ↦ 1 - (μHat i)⁻¹ * μ i) * μmin
      ≤ μmin⁻¹ * Matrix.l1OpNorm R * Matrix.l1OpNorm Δ * μmax *
          (Fintype.card ι : ℝ) * μmin := hmul_min
    _ = Matrix.l1OpNorm Δ * ((Matrix.l1OpNorm R * (Fintype.card ι : ℝ)) * μmax) := by
        field_simp [hmin_pos.ne']

end NormLowerBounds

end Papers.arxiv_2409_02524
