module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.UpwindPetrovGalerkin1D

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Streamline Diffusion (SD) Discretization, PG Comparison, and Error Analysis

Formalization of Section 4.4 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».sdBilin`, `Papers.«arxiv-2402.03314».sdRhs`,
  `Papers.«arxiv-2402.03314».sdBilin_const_eq`, `Papers.«arxiv-2402.03314».sdRhs_const_eq`,
  `Papers.«arxiv-2402.03314».sdLoadVec`,
  `Papers.«arxiv-2402.03314».sdDiscretization_iff_linearSystem`, and
  `Papers.«arxiv-2402.03314».existsUnique_sdDiscretization`: streamline-diffusion variational form,
  uniform-weight reduction, matrix system, and unique solvability.
* `Papers.«arxiv-2402.03314».pgSolution_eq_sdSolution_iff` and
  `Papers.«arxiv-2402.03314».pgSolution_eq_sdSolution_of_ae_const`: exact equivalence criterion
  between upwinding Petrov–Galerkin and `δ₀ = 2h / 3` streamline diffusion (`f = 1` included).
* `Papers.«arxiv-2402.03314».sdNorm`, `Papers.«arxiv-2402.03314».sdNorm_sub_le`, and
  `Papers.«arxiv-2402.03314».sdNorm_sub_le_of_le_mul_meshStep`: streamline-diffusion norm and
  repaired `H²` error estimates.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Streamline diffusion (`\label{SD4model-h}`, `\label{eq:RHS-sd}`, `\label{eq:RHS=}`,
  `\label{eq:EE-sd}`, `L977–1035`): `sdBilin`, `sdRhs`, `sdBilin_const_eq`, `sdRhs_const_eq`,
  `sdLoadVec`, `sdDiscretization_iff_linearSystem`, `existsUnique_sdDiscretization`,
  `pgSolution_eq_sdSolution_iff`, `pgSolution_eq_sdSolution_of_ae_const`, `sdNorm`,
  `sdNorm_sub_le`, `sdNorm_sub_le_of_le_mul_meshStep`.

## Formalization notes

* `\label{eq:EE-sd}` (`L1023–1025`): `‖u - u_h‖_{sd} ≤ c_{sd} h^{3/2} ‖u''‖` holds in the
  convection-dominated regime `ε ≤ κ h` (`sdNorm_sub_le_of_le_mul_meshStep`), whereas for general
  `ε ≥ 0` omitting `-ε u''` from the streamline test residual introduces an `O(√ε h) ‖u''‖` term
  (`sdNorm_sub_le`; counterexample in `Papers/arxiv-2402.03314/Errata.lean`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

/-! ### Private Measure-Theory Helpers -/

private lemma cell_Ioo_subset_unit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Ioo (meshNode n j.1) (meshNode n (j.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := j.1) (by omega)).1 hx.1,
    lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := j.1 + 1) (by omega)).2⟩

private lemma intervalIntegrable_l2_mul (f g : L2Unit) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h : Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [RCLike.inner_apply, mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f g
  exact h

private lemma intervalIntegrable_value_zero_one (v : H10Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.value (v : H1Unit) x) volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp (TauCeti.W1p.value (v : H1Unit))).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegral_congr_ae_cell {n : ℕ} (hn : 1 ≤ n) (k : Fin n) {f g : ℝ → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x ∈ Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) → f x = g x) :
    ∫ x in meshNode n k.1..meshNode n (k.1 + 1), f x =
      ∫ x in meshNode n k.1..meshNode n (k.1 + 1), g x := by
  have hle : meshNode n k.1 ≤ meshNode n (k.1 + 1) := meshNode_mono n (Nat.le_succ k.1)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (Ioo (meshNode n k.1) (meshNode n (k.1 + 1))), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_imp_of_ae_restrict h] with x hx hxk
  exact hx (cell_Ioo_subset_unit hn k hxk) hxk

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simp [intervalIntegrable_const]
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_cons_self i s))
      (intervalIntegrable_finset_sum s fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)]

/-! ### Section 4.4: Streamline Diffusion (SD) Discretization & Comparison (`\label{ssec:SD}`) -/

/-- Streamline-diffusion bilinear form
`b_{sd}(w_h, u_h) = ε a₀(u_h, w_h) + (u'_h, w_h) + ∑_i δ_i ∫_{x_i}^{x_{i+1}} u'_h w'_h`
(`L987`). -/
def sdBilin (n : ℕ) (_hn : 1 ≤ n) (ε : ℝ) (δ : Fin n → ℝ) (w u : H10Unit) : ℝ :=
  ε * dirichletInner u w + convectionInner u w +
    ∑ i : Fin n, δ i * ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.gradient (w : H1Unit) x

theorem sdBilin_def (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (δ : Fin n → ℝ) (w u : H10Unit) :
    sdBilin n hn ε δ w u =
      ε * dirichletInner u w + convectionInner u w +
        ∑ i : Fin n, δ i * ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.W1p.gradient (u : H1Unit) x * TauCeti.W1p.gradient (w : H1Unit) x := by
  rfl

/-- Streamline-diffusion right-hand side functional
`F_{sd}(w_h) = (f, w_h) + ∑_i δ_i ∫_{x_i}^{x_{i+1}} f w'_h` (`L991`). -/
def sdRhs (n : ℕ) (_hn : 1 ≤ n) (δ : Fin n → ℝ) (f : L2Unit) (w : H10Unit) : ℝ :=
  rhsFunctional f w +
    ∑ i : Fin n, δ i * ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      f x * TauCeti.W1p.gradient (w : H1Unit) x

theorem sdRhs_def (n : ℕ) (hn : 1 ≤ n) (δ : Fin n → ℝ) (f : L2Unit) (w : H10Unit) :
    sdRhs n hn δ f w =
      rhsFunctional f w +
        ∑ i : Fin n, δ i * ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          f x * TauCeti.W1p.gradient (w : H1Unit) x := by
  rfl

/-- Uniform-weight reduction `b_{sd}(w, u) = (ε + δ₀) a₀(u, w) + (u', w)` (`L995–1000`). -/
theorem sdBilin_const_eq (n : ℕ) (hn : 1 ≤ n) (ε δ₀ : ℝ) (w u : H10Unit) :
    sdBilin n hn ε (fun _ ↦ δ₀) w u =
      (ε + δ₀) * dirichletInner u w + convectionInner u w := by
  have hint := intervalIntegrable_l2_mul
    (TauCeti.W1p.gradient (u : H1Unit)) (TauCeti.W1p.gradient (w : H1Unit))
  rw [sdBilin_def, ← Finset.mul_sum, ← intervalIntegral_zero_one_eq_sum_cells hint n hn,
    ← dirichletInner_eq_integral]
  ring

/-- Uniform-weight RHS `F_{sd}(w) = (f, w) + δ₀ (f, w')` (`\label{eq:RHS-sd}`, `L1003`). -/
theorem sdRhs_const_eq (n : ℕ) (hn : 1 ≤ n) (δ₀ : ℝ) (f : L2Unit) (w : H10Unit) :
    sdRhs n hn (fun _ ↦ δ₀) f w =
      rhsFunctional f w + δ₀ * ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (w : H1Unit) x := by
  have hint := intervalIntegrable_l2_mul f (TauCeti.W1p.gradient (w : H1Unit))
  rw [sdRhs_def, ← Finset.mul_sum, ← intervalIntegral_zero_one_eq_sum_cells hint n hn]

/-- Streamline-diffusion load vector `F_{SD}` with `δ₀ = 2h / 3` (`L1031–1034`):
`(F_{SD})_j = (f, φ_{j+1}) + (2h / 3) (f, φ'_{j+1})`. -/
def sdLoadVec (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) : Fin (n - 1) → ℝ :=
  fun j ↦ rhsFunctional f (hatH10 n hn j) +
    (2 * meshStep n / 3) * ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (hatH10 n hn j : H1Unit) x

theorem sdLoadVec_def (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) :
    sdLoadVec n hn f = fun j ↦ rhsFunctional f (hatH10 n hn j) +
      (2 * meshStep n / 3) *
        ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (hatH10 n hn j : H1Unit) x := by
  rfl

@[simp]
theorem sdLoadVec_apply (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) (j : Fin (n - 1)) :
    sdLoadVec n hn f j = rhsFunctional f (hatH10 n hn j) +
      (2 * meshStep n / 3) *
        ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (hatH10 n hn j : H1Unit) x := by
  rfl

private lemma sdBilin_const_add_left (n : ℕ) (hn : 1 ≤ n) (ε δ₀ : ℝ) (w₁ w₂ u : H10Unit) :
    sdBilin n hn ε (fun _ ↦ δ₀) (w₁ + w₂) u =
      sdBilin n hn ε (fun _ ↦ δ₀) w₁ u + sdBilin n hn ε (fun _ ↦ δ₀) w₂ u := by
  simp only [sdBilin_const_eq, dirichletInner_add_right, convectionInner_add_right]; ring

private lemma sdBilin_const_smul_left (n : ℕ) (hn : 1 ≤ n) (ε δ₀ c : ℝ) (w u : H10Unit) :
    sdBilin n hn ε (fun _ ↦ δ₀) (c • w) u = c * sdBilin n hn ε (fun _ ↦ δ₀) w u := by
  simp only [sdBilin_const_eq, dirichletInner_smul_right, convectionInner_smul_right]; ring

private lemma sdBilin_const_zero_left (n : ℕ) (hn : 1 ≤ n) (ε δ₀ : ℝ) (u : H10Unit) :
    sdBilin n hn ε (fun _ ↦ δ₀) 0 u = 0 := by
  simp [sdBilin_const_eq]

private lemma sdRhs_const_add (n : ℕ) (hn : 1 ≤ n) (δ₀ : ℝ) (f : L2Unit) (w₁ w₂ : H10Unit) :
    sdRhs n hn (fun _ ↦ δ₀) f (w₁ + w₂) =
      sdRhs n hn (fun _ ↦ δ₀) f w₁ + sdRhs n hn (fun _ ↦ δ₀) f w₂ := by
  simp only [sdRhs_const_eq, map_add]
  have hgrad : TauCeti.W1p.gradient ((w₁ + w₂ : H10Unit) : H1Unit) =
      TauCeti.W1p.gradient (w₁ : H1Unit) + TauCeti.W1p.gradient (w₂ : H1Unit) := by
    rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_add, map_add,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  have hid : ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient ((w₁ + w₂ : H10Unit) : H1Unit) x =
      (∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (w₁ : H1Unit) x) +
        (∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (w₂ : H1Unit) x) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_l2_mul f _)
      (intervalIntegrable_l2_mul f _)]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hgrad ▸ Lp.coeFn_add (TauCeti.W1p.gradient (w₁ : H1Unit))
      (TauCeti.W1p.gradient (w₂ : H1Unit))] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [hid]; ring

private lemma sdRhs_const_smul (n : ℕ) (hn : 1 ≤ n) (δ₀ c : ℝ) (f : L2Unit) (w : H10Unit) :
    sdRhs n hn (fun _ ↦ δ₀) f (c • w) = c * sdRhs n hn (fun _ ↦ δ₀) f w := by
  simp only [sdRhs_const_eq, map_smul, smul_eq_mul]
  have hgrad : TauCeti.W1p.gradient ((c • w : H10Unit) : H1Unit) =
      c • TauCeti.W1p.gradient (w : H1Unit) := by
    rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_smul, map_smul, TauCeti.W1p.gradientL_apply]
  have hid : ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient ((c • w : H10Unit) : H1Unit) x =
      c * ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (w : H1Unit) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hgrad ▸ Lp.coeFn_smul c (TauCeti.W1p.gradient (w : H1Unit))] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [hid]; ring

private lemma sdDiscretization_const_iff_linearSystem (n : ℕ) (hn : 1 ≤ n) (ε δ₀ : ℝ)
    (f : L2Unit) (U : Fin (n - 1) → ℝ) :
    (∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ δ₀) w_h (p1Expand n hn U) =
        sdRhs n hn (fun _ ↦ δ₀) f w_h) ↔
      (((ε + δ₀) / meshStep n) • Matrix.poissonTridiag (n - 1) +
        convectionMatrix (n - 1)) *ᵥ U =
        fun j ↦ sdRhs n hn (fun _ ↦ δ₀) f (hatH10 n hn j) := by
  have hspan : (∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ δ₀) w_h (p1Expand n hn U) =
        sdRhs n hn (fun _ ↦ δ₀) f w_h) ↔
      ∀ j : Fin (n - 1),
        sdBilin n hn ε (fun _ ↦ δ₀) (hatH10 n hn j) (p1Expand n hn U) =
          sdRhs n hn (fun _ ↦ δ₀) f (hatH10 n hn j) := by
    constructor
    · intro h j; rw [p1TrialSpace_def] at h; exact h _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro h w_h hw_h
      rw [p1TrialSpace_def] at hw_h
      induction hw_h using Submodule.span_induction with
      | mem x hx => rcases hx with ⟨j, rfl⟩; exact h j
      | zero => simpa [sdBilin_const_zero_left] using (sdRhs_const_smul n hn δ₀ 0 f 0).symm
      | add x y _ _ hx hy => rw [sdBilin_const_add_left, sdRhs_const_add, hx, hy]
      | smul a x _ hx => rw [sdBilin_const_smul_left, sdRhs_const_smul, hx]
  rw [hspan, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [sdBilin_const_eq, dirichletInner_p1Expand_hatH10, convectionInner_p1Expand_hatH10]
  have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (ε + δ₀) * (1 / meshStep n * (Matrix.poissonTridiag (n - 1) *ᵥ U) j) =
    (ε + δ₀) / meshStep n * (Matrix.poissonTridiag (n - 1) *ᵥ U) j by field_simp]

/-- Matrix equivalence for `\eqref{SD4model-h}` with `δ₀ = 2h / 3` (`L1030–1034`):
`((ε / h + 2 / 3) S + C) U = F_{SD}`. -/
theorem sdDiscretization_iff_linearSystem (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (f : L2Unit)
    (U : Fin (n - 1) → ℝ) :
    (∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ 2 * meshStep n / 3) w_h (p1Expand n hn U) =
        sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f w_h) ↔
      ((ε / meshStep n + 2 / 3) • Matrix.poissonTridiag (n - 1) +
        convectionMatrix (n - 1)) *ᵥ U = sdLoadVec n hn f := by
  have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
  have hcoef : (ε + 2 * meshStep n / 3) / meshStep n = ε / meshStep n + 2 / 3 := by field_simp
  have hrhs : (fun j ↦ sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f (hatH10 n hn j)) =
      sdLoadVec n hn f := by
    ext j; rw [sdRhs_const_eq, sdLoadVec_apply]
  simpa [hcoef, hrhs] using
    sdDiscretization_const_iff_linearSystem n hn ε (2 * meshStep n / 3) f U

/-- Unique solvability of the uniform-weight SD discretization `\eqref{SD4model-h}` whenever
`0 < ε + δ₀` (for arbitrary uniform `δ₀`, e.g., `δ₀ = 2h / 3`). -/
theorem existsUnique_sdDiscretization (n : ℕ) (hn : 1 ≤ n) {ε δ₀ : ℝ} (hε : 0 < ε + δ₀)
    (f : L2Unit) :
    ∃! u_h : H10Unit, u_h ∈ p1TrialSpace n hn ∧
      ∀ w_h ∈ p1TrialSpace n hn,
        sdBilin n hn ε (fun _ ↦ δ₀) w_h u_h = sdRhs n hn (fun _ ↦ δ₀) f w_h := by
  have hα : 0 < (ε + δ₀) / meshStep n := div_pos hε (meshStep_pos hn)
  let F : Fin (n - 1) → ℝ := fun j ↦ sdRhs n hn (fun _ ↦ δ₀) f (hatH10 n hn j)
  rcases (mulVec_smul_poissonTridiag_add_convectionMatrix_bijective hα).existsUnique F with
    ⟨U, hU, hU_uniq⟩
  refine ⟨p1Expand n hn U, ⟨p1Expand_mem n hn U,
    (sdDiscretization_const_iff_linearSystem n hn ε δ₀ f U).2 hU⟩, ?_⟩
  rintro u_h ⟨hu_mem, hu_sol⟩
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_mem with ⟨V, rfl⟩
  rw [hU_uniq V ((sdDiscretization_const_iff_linearSystem n hn ε δ₀ f V).1 hu_sol)]

/-- **Exact PG = SD Solution Equivalence (`\label{eq:RHS=}`, `L1005–1010`)**: for `0 < ε + 2h / 3`,
the unique PG solution equals the unique `δ₀ = 2h / 3` SD solution iff
`(f, w'_h ∑ B_i) = (2 / 3) (f, w'_h)` for all `w_h ∈ M_h`. -/
theorem pgSolution_eq_sdSolution_iff (n : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε + 2 * meshStep n / 3) (f : L2Unit)
    {u_pg u_sd : H10Unit} (hpg_mem : u_pg ∈ p1TrialSpace n hn)
    (hpg_sol : ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_pg = rhsFunctional f v_h)
    (hsd_mem : u_sd ∈ p1TrialSpace n hn)
    (hsd_sol : ∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ 2 * meshStep n / 3) w_h u_sd =
        sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f w_h) :
    u_pg = u_sd ↔
      ∀ w_h ∈ p1TrialSpace n hn,
        ∫ x in (0 : ℝ)..1,
            f x * TauCeti.W1p.gradient (w_h : H1Unit) x *
              TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x =
          (2 / 3 : ℝ) * ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (w_h : H1Unit) x := by
  have hh_ne : meshStep n ≠ 0 := (meshStep_pos hn).ne'
  have hpg_ref := (pgDiscretization_iff_reformulated n hn ε f hpg_mem).1 hpg_sol
  have hsd_ref : ∀ w_h ∈ p1TrialSpace n hn,
      (ε + 2 * meshStep n / 3) * dirichletInner u_sd w_h + convectionInner u_sd w_h =
        rhsFunctional f w_h +
          (2 * meshStep n / 3) *
            ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (w_h : H1Unit) x := fun w_h hw_h ↦ by
    have h := hsd_sol w_h hw_h
    rwa [sdBilin_const_eq, sdRhs_const_eq] at h
  constructor
  · rintro rfl w_h hw_h
    have h1 := hpg_ref w_h hw_h
    have h2 := hsd_ref w_h hw_h
    exact mul_left_cancel₀ hh_ne (by linarith)
  · intro hrhs
    have hsd_is_pg : ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_sd = rhsFunctional f v_h := by
      rw [pgDiscretization_iff_reformulated n hn ε f hsd_mem]
      intro w_h hw_h
      rw [hsd_ref w_h hw_h, hrhs w_h hw_h]; ring
    rcases existsUnique_pgDiscretization n hn hε f with ⟨u₀, _, hu₀⟩
    exact (hu₀ u_pg ⟨hpg_mem, hpg_sol⟩).trans (hu₀ u_sd ⟨hsd_mem, hsd_is_pg⟩).symm

/-- Constant-RHS verification (`L1014`): when `f =ᵐ c` on `(0, 1)` (in particular `f = 1`), both
sides of `\eqref{eq:RHS=}` vanish for every `w_h ∈ M_h`, hence `u_{h,PG} = u_{h,SD}`. -/
theorem pgSolution_eq_sdSolution_of_ae_const (n : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε + 2 * meshStep n / 3) (f : L2Unit) (c : ℝ)
    (hf : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c)
    {u_pg u_sd : H10Unit} (hpg_mem : u_pg ∈ p1TrialSpace n hn)
    (hpg_sol : ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_pg = rhsFunctional f v_h)
    (hsd_mem : u_sd ∈ p1TrialSpace n hn)
    (hsd_sol : ∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ 2 * meshStep n / 3) w_h u_sd =
        sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f w_h) :
    u_pg = u_sd := by
  rw [pgSolution_eq_sdSolution_iff n hn hε f hpg_mem hpg_sol hsd_mem hsd_sol]
  intro w_h hw_h
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hw_h with ⟨β, rfl⟩
  have hrhs0 : ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x =
      0 := by
    rw [intervalIntegral_congr_ae_Ioo (by filter_upwards [hf] with x hx; rw [hx]),
      intervalIntegral.integral_const_mul, integral_gradient_eq_zero, mul_zero]
  have hint_prod := intervalIntegrable_l2_mul
    (TauCeti.W1p.gradient (p1Expand n hn β : H1Unit))
    (TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit))
  have hconv : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x *
        TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x = 0 := by
    rw [intervalIntegral_zero_one_eq_sum_cells hint_prod n hn]
    have hcell : ∀ i : Fin n,
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x *
            TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x =
          (2 / 3 : ℝ) * (nodalPad n β (i.1 + 1) - nodalPad n β i.1) := fun i ↦ by
      have hcongr_cell : ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x *
            TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x =
          p1CellSlope n β i *
            ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
              TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral_congr_ae_cell hn i ?_
        filter_upwards [gradient_p1Expand_ae n hn β] with x hx hxi
        rw [hx i hxi]
      have hint_sum : ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x = 2 * meshStep n / 3 := by
        have hsub : ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
            TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x =
            ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
              ∑ k : Fin n, TauCeti.W1p.value (bubbleH10 n hn k : H1Unit) x := by
          refine intervalIntegral_congr_ae_cell hn i ?_
          filter_upwards [value_bubbleSumH10_ae hn] with x hx _
          exact hx
        have hmono : ∀ k : Fin n, IntervalIntegrable
            (fun x ↦ TauCeti.W1p.value (bubbleH10 n hn k : H1Unit) x) volume
            (meshNode n i.1) (meshNode n (i.1 + 1)) := fun k ↦
          (intervalIntegrable_value_zero_one (bubbleH10 n hn k)).mono_set
            (uIcc_subset_uIcc
              (by simp [(meshNode_mem_Icc hn (k := i.1) (by omega)).1,
                (meshNode_mem_Icc hn (k := i.1) (by omega)).2])
              (by simp [(meshNode_mem_Icc hn (k := i.1 + 1) (by omega)).1,
                (meshNode_mem_Icc hn (k := i.1 + 1) (by omega)).2]))
        rw [hsub, intervalIntegral_finset_sum Finset.univ fun k _ ↦ hmono k]
        simp_rw [fun k ↦ integral_bubbleH10_cell n hn k i]; simp
      rw [hcongr_cell, hint_sum, p1CellSlope_def, meshStep_def]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    simp_rw [hcell, ← Finset.mul_sum]
    have hteles : (∑ i : Fin n, (nodalPad n β (i.1 + 1) - nodalPad n β i.1)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ nodalPad n β (k + 1) - nodalPad n β k),
        Finset.sum_range_sub (fun k ↦ nodalPad n β k) n, nodalPad_self_index hn,
        nodalPad_zero_index, sub_zero]
    rw [hteles, mul_zero]
  have hlhs0 : ∫ x in (0 : ℝ)..1,
      f x * TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x *
        TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x = 0 := by
    rw [intervalIntegral_congr_ae_Ioo (by
      filter_upwards [hf] with x hx; rw [hx, mul_assoc]),
      intervalIntegral.integral_const_mul, hconv, mul_zero]
  rw [hlhs0, hrhs0, mul_zero]

/-! ### Streamline Diffusion Norm and Repaired Error Estimate (`\label{eq:EE-sd}`) -/

/-- Streamline-diffusion norm `‖v‖_{sd} = √((ε + δ) |v|²)` (`L1018`). -/
def sdNorm (ε δ : ℝ) (v : H10Unit) : ℝ :=
  Real.sqrt ((ε + δ) * dirichletSeminorm v ^ 2)

theorem sdNorm_def (ε δ : ℝ) (v : H10Unit) :
    sdNorm ε δ v = Real.sqrt ((ε + δ) * dirichletSeminorm v ^ 2) := by
  rfl

@[simp]
theorem sdNorm_nonneg (ε δ : ℝ) (v : H10Unit) : 0 ≤ sdNorm ε δ v :=
  Real.sqrt_nonneg _

theorem sdNorm_sq {ε δ : ℝ} (h : 0 ≤ ε + δ) (v : H10Unit) :
    sdNorm ε δ v ^ 2 = (ε + δ) * dirichletSeminorm v ^ 2 := by
  rw [sdNorm_def, Real.sq_sqrt (mul_nonneg h (sq_nonneg _))]

theorem sdNorm_triangle {ε δ : ℝ} (h : 0 ≤ ε + δ) (u v : H10Unit) :
    sdNorm ε δ (u + v) ≤ sdNorm ε δ u + sdNorm ε δ v := by
  have h1 : dirichletSeminorm (u + v) ≤ dirichletSeminorm u + dirichletSeminorm v := by
    rw [dirichletSeminorm_def, dirichletSeminorm_def, dirichletSeminorm_def]
    have hgrad : TauCeti.W1p.gradient ((u + v : H10Unit) : H1Unit) =
        TauCeti.W1p.gradient (u : H1Unit) + TauCeti.W1p.gradient (v : H1Unit) := by
      rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_add, map_add,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
    rw [hgrad]; exact norm_add_le _ _
  have hs : ∀ w : H10Unit, sdNorm ε δ w = Real.sqrt (ε + δ) * dirichletSeminorm w := fun w ↦ by
    rw [sdNorm_def, Real.sqrt_mul h, Real.sqrt_sq (dirichletSeminorm_nonneg w)]
  rw [hs, hs, hs, ← mul_add]
  exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

/-- **Repaired `\label{eq:EE-sd}` (general `ε ≥ 0` bound)** (`L1020–1025`): for `ε ≥ 0`,
`1 ≤ n`, `h = 1 / n`, `δ = 2h / 3`, `u ∈ H²(0, 1) ∩ H¹₀(0, 1)` solving `b(v, u) = (f, v)`,
and `u_h ∈ M_h` solving `\eqref{SD4model-h}` with uniform weight `δ`,
`‖u - u_h‖_{sd} ≤ ((1/π + 2/3) √ε h + (√(2/3)/π + √(3/2)/π²) h^{3/2}) ‖u''‖`. -/
theorem sdNorm_sub_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
    (f : L2Unit)
    (hu_sol : ∀ v : H10Unit,
      cdBilin ε v ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h_sol : ∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ 2 * meshStep n / 3) w_h u_h =
        sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f w_h) :
    let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
    let h := meshStep n
    sdNorm ε (2 * h / 3) (u₀ - u_h) ≤
      ((1 / Real.pi + 2 / 3) * Real.sqrt ε * h +
        (Real.sqrt (2 / 3) / Real.pi + Real.sqrt (3 / 2) / Real.pi ^ 2) *
          h ^ (3 / 2 : ℝ)) * ‖h2SecondDeriv u‖ := by
  dsimp only
  set u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  set h : ℝ := meshStep n
  set δ : ℝ := 2 * h / 3
  have hh_pos : 0 < h := meshStep_pos hn
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hεδ_pos : 0 < ε + δ := by linarith
  set u_I : H10Unit := p1InterpH10 n hn u₀
  set η : H10Unit := u₀ - u_I
  set ξ_h : H10Unit := u_I - u_h
  have hξ_mem : ξ_h ∈ p1TrialSpace n hn :=
    Submodule.sub_mem (p1TrialSpace n hn) (p1InterpH10_mem n hn u₀) hu_h_mem
  have hsplit : u₀ - u_h = η + ξ_h := by dsimp [η, ξ_h]; abel
  have hf_eq : f = -(ε • h2SecondDeriv u) + TauCeti.W1p.gradient (u₀ : H1Unit) :=
    ((cdBilin_eq_rhsFunctional_iff ε u hu0 f).1 hu_sol).symm
  have hds_orth : dirichletInner u₀ ξ_h = dirichletInner u_I ξ_h := by
    have h1 := dirichletInner_sub_p1InterpH10_eq_zero n hn u₀ hξ_mem
    have h2 : dirichletInner η ξ_h = dirichletInner u₀ ξ_h - dirichletInner u_I ξ_h :=
      dirichletInner_sub_left u₀ u_I ξ_h
    linarith
  have hgrad_inner : ∫ x in (0 : ℝ)..1,
      f x * TauCeti.W1p.gradient (ξ_h : H1Unit) x =
      ⟪f, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
  have hf_grad : ⟪f, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ =
      -ε * ⟪h2SecondDeriv u, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ +
        dirichletInner u_I ξ_h := by
    rw [hf_eq, inner_add_left, inner_neg_left, real_inner_smul_left]
    have hdi : ⟪TauCeti.W1p.gradient (u₀ : H1Unit), TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ =
        dirichletInner u₀ ξ_h := (dirichletInner_def u₀ ξ_h).symm
    rw [hdi, hds_orth]; ring
  have hdiff : sdBilin n hn ε (fun _ ↦ δ) ξ_h u_I - sdRhs n hn (fun _ ↦ δ) f ξ_h =
      (ε + δ) * dirichletSeminorm ξ_h ^ 2 := by
    have hsd_ξ := hu_h_sol ξ_h hξ_mem
    rw [sdBilin_const_eq, sdRhs_const_eq] at hsd_ξ
    rw [sdBilin_const_eq, sdRhs_const_eq, ← hsd_ξ, ← dirichletInner_self_eq_sq]
    have hds : dirichletInner ξ_h ξ_h = dirichletInner u_I ξ_h - dirichletInner u_h ξ_h :=
      dirichletInner_sub_left u_I u_h ξ_h
    have hcs : convectionInner u_I ξ_h - convectionInner u_h ξ_h = 0 := by
      rw [← convectionInner_sub_left u_I u_h ξ_h]; exact convectionInner_self ξ_h
    rw [hds, mul_sub]; linarith
  have hid : (ε + δ) * dirichletSeminorm ξ_h ^ 2 =
      convectionInner ξ_h η +
        δ * ε * ⟪h2SecondDeriv u, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ := by
    have hu_test := hu_sol ξ_h
    rw [cdBilin_apply] at hu_test
    rw [← hdiff, sdBilin_const_eq, sdRhs_const_eq, hgrad_inner, hf_grad, ← hu_test, hds_orth]
    have hcon_sub : convectionInner u₀ ξ_h - convectionInner u_I ξ_h = convectionInner η ξ_h :=
      (convectionInner_sub_left u₀ u_I ξ_h).symm
    have hcon_skew : convectionInner η ξ_h = -convectionInner ξ_h η := convectionInner_skew η ξ_h
    linarith
  have hconv_bound : |convectionInner ξ_h η| ≤
      ‖TauCeti.W1p.value (η : H1Unit)‖ * dirichletSeminorm ξ_h := by
    have hinner : convectionInner ξ_h η =
        ⟪TauCeti.W1p.gradient (ξ_h : H1Unit), TauCeti.W1p.value (η : H1Unit)⟫_ℝ := by
      rw [convectionInner_eq_integral, MeasureTheory.L2.inner_def,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
    rw [hinner, real_inner_comm, dirichletSeminorm_def]
    exact abs_real_inner_le_norm _ _
  have hsec_bound : |⟪h2SecondDeriv u, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ| ≤
      ‖h2SecondDeriv u‖ * dirichletSeminorm ξ_h := by
    rw [dirichletSeminorm_def]; exact abs_real_inner_le_norm _ _
  have hξ_sq_bound : (ε + δ) * dirichletSeminorm ξ_h ^ 2 ≤
      (‖TauCeti.W1p.value (η : H1Unit)‖ + δ * ε * ‖h2SecondDeriv u‖) *
        dirichletSeminorm ξ_h := by
    have hδε_nn : 0 ≤ δ * ε := mul_nonneg hδ_pos.le hε
    calc (ε + δ) * dirichletSeminorm ξ_h ^ 2
        = convectionInner ξ_h η +
            δ * ε * ⟪h2SecondDeriv u, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ := hid
      _ ≤ |convectionInner ξ_h η| +
            δ * ε * |⟪h2SecondDeriv u, TauCeti.W1p.gradient (ξ_h : H1Unit)⟫_ℝ| := by
          gcongr <;> exact le_abs_self _
      _ ≤ ‖TauCeti.W1p.value (η : H1Unit)‖ * dirichletSeminorm ξ_h +
            δ * ε * (‖h2SecondDeriv u‖ * dirichletSeminorm ξ_h) := by gcongr
      _ = (‖TauCeti.W1p.value (η : H1Unit)‖ + δ * ε * ‖h2SecondDeriv u‖) *
            dirichletSeminorm ξ_h := by ring
  have hξ_lin : (ε + δ) * dirichletSeminorm ξ_h ≤
      ‖TauCeti.W1p.value (η : H1Unit)‖ + δ * ε * ‖h2SecondDeriv u‖ := by
    rcases eq_or_lt_of_le (dirichletSeminorm_nonneg ξ_h) with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hξ_sq_bound) hpos
  have hξ_sd_le : sdNorm ε δ ξ_h ≤
      (‖TauCeti.W1p.value (η : H1Unit)‖ + δ * ε * ‖h2SecondDeriv u‖) / Real.sqrt (ε + δ) := by
    rw [sdNorm_def, Real.sqrt_mul hεδ_pos.le, Real.sqrt_sq (dirichletSeminorm_nonneg ξ_h),
      le_div_iff₀ (Real.sqrt_pos.2 hεδ_pos)]
    calc Real.sqrt (ε + δ) * dirichletSeminorm ξ_h * Real.sqrt (ε + δ)
        = (Real.sqrt (ε + δ) * Real.sqrt (ε + δ)) * dirichletSeminorm ξ_h := by ring
      _ = (ε + δ) * dirichletSeminorm ξ_h := by rw [Real.mul_self_sqrt hεδ_pos.le]
      _ ≤ ‖TauCeti.W1p.value (η : H1Unit)‖ + δ * ε * ‖h2SecondDeriv u‖ := hξ_lin
  have hη_grad : dirichletSeminorm η ≤ (h / Real.pi) * ‖h2SecondDeriv u‖ :=
    dirichletSeminorm_sub_p1InterpH10_le hn u hu0
  have hη_val : ‖TauCeti.W1p.value (η : H1Unit)‖ ≤ (h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ :=
    norm_value_sub_p1InterpH10_le hn u hu0
  have hη_sd_le : sdNorm ε δ η ≤ Real.sqrt (ε + δ) * ((h / Real.pi) * ‖h2SecondDeriv u‖) := by
    rw [sdNorm_def, Real.sqrt_mul hεδ_pos.le, Real.sqrt_sq (dirichletSeminorm_nonneg η)]
    exact mul_le_mul_of_nonneg_left hη_grad (Real.sqrt_nonneg _)
  have hξ_sd_le' : sdNorm ε δ ξ_h ≤
      ((h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ + δ * ε * ‖h2SecondDeriv u‖) / Real.sqrt (ε + δ) :=
    hξ_sd_le.trans (div_le_div_of_nonneg_right (by gcongr) (Real.sqrt_nonneg _))
  have hsqrt_sum : Real.sqrt (ε + δ) ≤ Real.sqrt ε + Real.sqrt δ := by
    nlinarith [Real.sq_sqrt hε, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hεδ_pos.le,
      mul_nonneg (Real.sqrt_nonneg ε) (Real.sqrt_nonneg δ),
      add_nonneg (Real.sqrt_nonneg ε) (Real.sqrt_nonneg δ)]
  have hrpow : Real.sqrt h * h = h ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc h ^ (1 / 2 : ℝ) * h = h ^ (1 / 2 : ℝ) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = h ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hh_pos _ _).symm
      _ = h ^ (3 / 2 : ℝ) := by norm_num
  have hδ_sqrt : Real.sqrt δ = Real.sqrt (2 / 3) * Real.sqrt h := by
    dsimp [δ]; rw [show 2 * h / 3 = (2 / 3 : ℝ) * h by ring, Real.sqrt_mul (by norm_num)]
  have hη_split : Real.sqrt (ε + δ) * (h / Real.pi) ≤
      (1 / Real.pi) * Real.sqrt ε * h + (Real.sqrt (2 / 3) / Real.pi) * h ^ (3 / 2 : ℝ) := by
    calc Real.sqrt (ε + δ) * (h / Real.pi)
        ≤ (Real.sqrt ε + Real.sqrt δ) * (h / Real.pi) :=
          mul_le_mul_of_nonneg_right hsqrt_sum (div_nonneg hh_pos.le Real.pi_pos.le)
      _ = (1 / Real.pi) * Real.sqrt ε * h + (Real.sqrt (2 / 3) / Real.pi) * (Real.sqrt h * h) := by
          rw [hδ_sqrt]; ring
      _ = _ := by rw [hrpow]
  have hξ_val_term : (h / Real.pi) ^ 2 / Real.sqrt (ε + δ) ≤
      (Real.sqrt (3 / 2) / Real.pi ^ 2) * h ^ (3 / 2 : ℝ) := by
    have h1 : (h / Real.pi) ^ 2 / Real.sqrt (ε + δ) ≤ (h / Real.pi) ^ 2 / Real.sqrt δ :=
      div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.2 hδ_pos)
        (Real.sqrt_le_sqrt (by linarith))
    have h2 : (h / Real.pi) ^ 2 / Real.sqrt δ =
        (Real.sqrt (3 / 2) / Real.pi ^ 2) * h ^ (3 / 2 : ℝ) := by
      have hrpow2 : h ^ 2 / Real.sqrt h = h ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, div_eq_iff (Real.rpow_pos_of_pos hh_pos _).ne',
          ← Real.rpow_natCast h 2, ← Real.rpow_add hh_pos]
        norm_num
      have hδ_inv : 1 / Real.sqrt (2 / 3 : ℝ) = Real.sqrt (3 / 2 : ℝ) := by
        rw [one_div, ← Real.sqrt_inv (2 / 3 : ℝ), inv_div]
      calc (h / Real.pi) ^ 2 / Real.sqrt δ
          = (1 / Real.pi ^ 2) * (1 / Real.sqrt (2 / 3 : ℝ)) * (h ^ 2 / Real.sqrt h) := by
            rw [hδ_sqrt, div_pow]; ring
        _ = _ := by rw [hδ_inv, hrpow2]; ring
    exact h1.trans h2.le
  have hξ_sec_term : (δ * ε) / Real.sqrt (ε + δ) ≤ (2 / 3 : ℝ) * Real.sqrt ε * h := by
    have hε_le : ε ≤ Real.sqrt ε * Real.sqrt (ε + δ) := by
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε).symm
        _ ≤ Real.sqrt ε * Real.sqrt (ε + δ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    calc (δ * ε) / Real.sqrt (ε + δ)
        ≤ (δ * (Real.sqrt ε * Real.sqrt (ε + δ))) / Real.sqrt (ε + δ) := by gcongr
      _ = δ * Real.sqrt ε := by
          have hs : Real.sqrt (ε + δ) ≠ 0 := (Real.sqrt_pos.2 hεδ_pos).ne'
          field_simp
      _ = (2 / 3 : ℝ) * Real.sqrt ε * h := by dsimp [δ]; ring
  calc sdNorm ε δ (u₀ - u_h)
      = sdNorm ε δ (η + ξ_h) := by rw [hsplit]
    _ ≤ sdNorm ε δ η + sdNorm ε δ ξ_h := sdNorm_triangle hεδ_pos.le η ξ_h
    _ ≤ Real.sqrt (ε + δ) * ((h / Real.pi) * ‖h2SecondDeriv u‖) +
        ((h / Real.pi) ^ 2 * ‖h2SecondDeriv u‖ + δ * ε * ‖h2SecondDeriv u‖) /
          Real.sqrt (ε + δ) := add_le_add hη_sd_le hξ_sd_le'
    _ = (Real.sqrt (ε + δ) * (h / Real.pi) + (h / Real.pi) ^ 2 / Real.sqrt (ε + δ) +
        (δ * ε) / Real.sqrt (ε + δ)) * ‖h2SecondDeriv u‖ := by ring
    _ ≤ ((1 / Real.pi) * Real.sqrt ε * h + (Real.sqrt (2 / 3) / Real.pi) * h ^ (3 / 2 : ℝ) +
        (Real.sqrt (3 / 2) / Real.pi ^ 2) * h ^ (3 / 2 : ℝ) + (2 / 3 : ℝ) * Real.sqrt ε * h) *
          ‖h2SecondDeriv u‖ := by gcongr
    _ = ((1 / Real.pi + 2 / 3) * Real.sqrt ε * h +
        (Real.sqrt (2 / 3) / Real.pi + Real.sqrt (3 / 2) / Real.pi ^ 2) *
          h ^ (3 / 2 : ℝ)) * ‖h2SecondDeriv u‖ := by ring

/-- **Convection-dominated SD error estimate (`\label{eq:EE-sd}`, `ε ≤ κ h`)** (`L1023–1025`):
under `0 ≤ ε ≤ κ h` with `0 ≤ κ`, `‖u - u_h‖_{sd} ≤ c_{sd}(κ) h^{3/2} ‖u''‖`. -/
theorem sdNorm_sub_le_of_le_mul_meshStep {n : ℕ} (hn : 1 ≤ n) {ε κ : ℝ} (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) (hdom : ε ≤ κ * meshStep n) (u : H2Unit)
    (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
    (f : L2Unit)
    (hu_sol : ∀ v : H10Unit,
      cdBilin ε v ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h_sol : ∀ w_h ∈ p1TrialSpace n hn,
      sdBilin n hn ε (fun _ ↦ 2 * meshStep n / 3) w_h u_h =
        sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f w_h) :
    let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
    let h := meshStep n
    sdNorm ε (2 * h / 3) (u₀ - u_h) ≤
      ((1 / Real.pi + 2 / 3) * Real.sqrt κ + Real.sqrt (2 / 3) / Real.pi +
        Real.sqrt (3 / 2) / Real.pi ^ 2) * h ^ (3 / 2 : ℝ) * ‖h2SecondDeriv u‖ := by
  dsimp only
  set h := meshStep n
  have hh_pos : 0 < h := meshStep_pos hn
  have hgen := sdNorm_sub_le hn hε u hu0 f hu_sol hu_h_mem hu_h_sol
  have hsqrt : Real.sqrt ε ≤ Real.sqrt κ * Real.sqrt h :=
    (Real.sqrt_le_sqrt hdom).trans_eq (Real.sqrt_mul hκ h)
  have hrpow : Real.sqrt h * h = h ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc h ^ (1 / 2 : ℝ) * h = h ^ (1 / 2 : ℝ) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = h ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hh_pos _ _).symm
      _ = h ^ (3 / 2 : ℝ) := by norm_num
  have hmain : (1 / Real.pi + 2 / 3) * Real.sqrt ε * h ≤
      (1 / Real.pi + 2 / 3) * Real.sqrt κ * h ^ (3 / 2 : ℝ) := by
    calc (1 / Real.pi + 2 / 3) * Real.sqrt ε * h
        ≤ (1 / Real.pi + 2 / 3) * (Real.sqrt κ * Real.sqrt h) * h := by gcongr
      _ = (1 / Real.pi + 2 / 3) * Real.sqrt κ * (Real.sqrt h * h) := by ring
      _ = _ := by rw [hrpow]
  calc sdNorm ε (2 * h / 3) (⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ - u_h)
      ≤ ((1 / Real.pi + 2 / 3) * Real.sqrt ε * h +
          (Real.sqrt (2 / 3) / Real.pi + Real.sqrt (3 / 2) / Real.pi ^ 2) *
            h ^ (3 / 2 : ℝ)) * ‖h2SecondDeriv u‖ := hgen
    _ ≤ ((1 / Real.pi + 2 / 3) * Real.sqrt κ * h ^ (3 / 2 : ℝ) +
          (Real.sqrt (2 / 3) / Real.pi + Real.sqrt (3 / 2) / Real.pi ^ 2) *
            h ^ (3 / 2 : ℝ)) * ‖h2SecondDeriv u‖ := by gcongr
    _ = ((1 / Real.pi + 2 / 3) * Real.sqrt κ + Real.sqrt (2 / 3) / Real.pi +
          Real.sqrt (3 / 2) / Real.pi ^ 2) * h ^ (3 / 2 : ℝ) * ‖h2SecondDeriv u‖ := by ring

end Papers.arxiv_2402_03314

end
