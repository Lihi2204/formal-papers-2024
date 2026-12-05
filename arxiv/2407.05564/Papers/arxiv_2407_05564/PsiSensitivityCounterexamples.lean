module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05564.PsiSensitivity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Intended-Domain Non-Vacuity Witness and Counterexamples for `Ψ` Stability

Concrete non-degenerate model witness (`N = 2, M = 1, K = 2`) inhabiting `AssumptionsA1A2A3` and
genuine counterexamples at `B₀ = 1/1000` refuting the un-repaired `8 M² K N B₀³ / χ₀²` Hessian
and stability constants of `arXiv:2407.05564` when `B₀ < 1`.

## Main declarations

- `Papers.arxiv_2407_05564.exists_assumptionsA1A2A3_witness`: intended-domain inhabitation
  (`N = 2, M = 1, K = 2`) of `AssumptionsA1A2A3`.
- `Papers.arxiv_2407_05564.lem_hessian_counterexample`: genuine counterexample refuting
  `‖∂²Ψ‖_op ≤ 8 M² K N B₀³ / χ₀²` at `B₀ = 1/1000`.
- `Papers.arxiv_2407_05564.lem_psi_stability_counterexample`: genuine counterexample refuting
  the quadratic stability coefficient bound `η_h ≤ 8 M² K N B₀³ / χ₀²` at `B₀ = 1/1000`.

## Source correspondence

- Counterexamples for `\label{lem:hessian}` and `\label{lem:psi-stability}` in
  `arxiv.tex`.

## Formalization notes

See `Papers/arxiv_2407_05564/README.md` (Formalization Notes) and
`Papers/arxiv_2407_05564/PsiSensitivity.lean`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix

section WitnessesAndCounterexamples

private noncomputable def witnessModel (b₀ : ℝ) (hb₀ : 0 < b₀) : MNLAssortmentModel 2 1 where
  A := Matrix.of fun i _ ↦ if i = 0 then 2 else 1 / 5
  r := fun i ↦ if i = 0 then 1 else 1 / 10
  v := fun _ ↦ b₀
  A_nonneg := fun i _ ↦ by fin_cases i <;> norm_num
  r_nonneg := fun i ↦ by fin_cases i <;> norm_num
  r_le_one := fun i ↦ by fin_cases i <;> norm_num
  v_pos := fun _ ↦ hb₀

private noncomputable def witnessXF (b₀ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 19 / 90 + b₀ / 6 else 7 / 18 - b₀ / 6

private def witnessBasis : Fin 2 → PsiConstraintIdx 2 1 :=
  fun r ↦ if r = 0 then .resource 0 else .denom

private lemma witness_res_eq {b₀ : ℝ} (hb₀ : 0 < b₀) (x : Fin 2 → ℝ) :
    fluidResourceUse (witnessModel b₀ hb₀) x 0 = 2 * fluidRevenue (witnessModel b₀ hb₀) x := by
  simp [fluidResourceUse_apply, fluidPurchaseProb_apply, fluidRevenue_def, witnessModel,
    Fin.sum_univ_two]; ring

private lemma witness_cube_stability {b₀ : ℝ} (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ 1)
    (γ : Fin 1 → ℝ) (s : ℝ) (hγ : |γ 0 - b₀ / 2| ≤ b₀ / 20)
    (hs : |s - (1 + 3 * b₀ / 5)| ≤ b₀ / 20) :
    let mdl := witnessModel b₀ hb₀
    (∃ x', IsPsiOptimal mdl 2 γ s x' ∧ psiObj mdl x' = (1 / 2) * γ 0 * s ∧
      (∀ y, IsPsiOptimal mdl 2 γ s y → y = x') ∧
      {c | (psiStdMatrix mdl γ *ᵥ x') c = psiStdRhs 2 γ s c} = Set.range witnessBasis) ∧
    IsUnit ((psiStdMatrix mdl γ).submatrix witnessBasis id) ∧
    2 * b₀ / 5 ≤ ((psiStdMatrix mdl γ).submatrix witnessBasis id).singularValue 1 := by
  let mdl := witnessModel b₀ hb₀; let g := γ 0
  have hg_lo : 9 * b₀ / 20 ≤ g := by linarith [(abs_le.mp hγ).1]
  have hg_hi : g ≤ 11 * b₀ / 20 := by linarith [(abs_le.mp hγ).2]
  have hs_lo : 11 * b₀ / 20 ≤ s - 1 := by linarith [(abs_le.mp hs).1]
  have hs_hi : s - 1 ≤ 13 * b₀ / 20 := by linarith [(abs_le.mp hs).2]
  have hden_eq : ∀ x : Fin 2 → ℝ, mnlDenom mdl x = 1 + b₀ * (x 0 + x 1) := fun x ↦ by
    simp [mnlDenom_def, mdl, witnessModel, Fin.sum_univ_two]; ring
  have hobj_eq : ∀ x : Fin 2 → ℝ, psiObj mdl x = b₀ * (x 0 + (1 / 10) * x 1) := fun x ↦ by
    simp [psiObj_def, mdl, witnessModel, Fin.sum_univ_two]; ring
  let Bmat := (psiStdMatrix mdl γ).submatrix witnessBasis id
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ (5 / (9 * b₀)) *
    match i, k with | 0, 0 => 1 | 0, 1 => g - 1 / 5 | 1, 0 => -1 | _, _ => 2 - g
  have hmul_r : Bmat * Binv = 1 := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;>
      (simp only [Bmat, Binv, witnessBasis, mdl, witnessModel, submatrix_apply, id_eq,
        Matrix.of_apply, psiStdMatrix_apply, Matrix.one_apply, ↓reduceIte, one_ne_zero,
        zero_ne_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
       field_simp; ring)
  have hmul_l : Binv * Bmat = 1 := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;>
      (simp only [Bmat, Binv, witnessBasis, mdl, witnessModel, submatrix_apply, id_eq,
        Matrix.of_apply, psiStdMatrix_apply, Matrix.one_apply, ↓reduceIte, one_ne_zero,
        zero_ne_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
       field_simp; ring)
  let xOpt : Fin 2 → ℝ := Binv *ᵥ psiBasisRhs 2 witnessBasis γ s
  have hBx : Bmat *ᵥ xOpt = psiBasisRhs 2 witnessBasis γ s := by
    dsimp only [xOpt]; rw [Matrix.mulVec_mulVec, hmul_r, Matrix.one_mulVec]
  have hx0_eq : xOpt 0 = (5 * g * s - (s - 1)) / (9 * b₀) := by
    simp [xOpt, Binv, witnessBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two, g]
    field_simp; ring
  have hx1_eq : xOpt 1 = (10 * (s - 1) - 5 * g * s) / (9 * b₀) := by
    simp [xOpt, Binv, witnessBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two, g]
    field_simp; ring
  have hx0_pos : 0 < xOpt 0 := hx0_eq ▸ div_pos (by nlinarith) (by positivity)
  have hx1_pos : 0 < xOpt 1 := hx1_eq ▸ div_pos (by nlinarith) (by positivity)
  have hx_sum : xOpt 0 + xOpt 1 = (s - 1) / b₀ := by rw [hx0_eq, hx1_eq]; field_simp; ring
  have hx_sum_lt1 : xOpt 0 + xOpt 1 < 1 := by rw [hx_sum, div_lt_one hb₀]; linarith
  have hx_den : mnlDenom mdl xOpt = s := by
    rw [hden_eq, hx_sum, mul_div_cancel₀ _ hb₀.ne']; ring
  have hx_obj : psiObj mdl xOpt = (1 / 2) * g * s := by
    rw [hobj_eq, hx0_eq, hx1_eq]; field_simp; ring
  have hx_feas : PsiFeasible mdl 2 γ s xOpt := by
    rw [psiFeasible_iff, fluidFeasible_iff]
    refine ⟨⟨fun i ↦ by
        fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one]; exact ⟨by linarith, by linarith⟩),
      by rw [Fin.sum_univ_two]; norm_num; linarith, fun j ↦ ?_⟩, hx_den.le⟩
    fin_cases j; rw [Fin.zero_eta, witness_res_eq hb₀, fluidRevenue_def, ← psiObj_def, hx_obj,
      hx_den, mul_div_assoc', div_le_iff₀ (show 0 < s by linarith)]; linarith
  have hy_ub : ∀ y, PsiFeasible mdl 2 γ s y →
      2 * psiObj mdl y ≤ g * mnlDenom mdl y ∧ mnlDenom mdl y ≤ s := fun y hy ↦ by
    have hr0 := (psiFeasible_iff_std mdl 2 γ s y).mp hy (.resource 0)
    rw [(psiStdMatrix_mulVec_eq mdl γ y).2.1 0, psiStdRhs_apply] at hr0; dsimp only at hr0
    have hrew : ∑ i : Fin 2, (mdl.A i 0 - g) * mdl.v i * y i =
        2 * psiObj mdl y - g * (mnlDenom mdl y - 1) := by
      rw [hobj_eq, hden_eq]; simp [mdl, witnessModel, Fin.sum_univ_two]; ring
    exact ⟨by linarith, ((psiFeasible_iff mdl 2 γ s y).mp hy).2⟩
  have hx_opt : IsPsiOptimal mdl 2 γ s xOpt :=
    (isPsiOptimal_iff mdl 2 γ s xOpt).mpr ⟨hx_feas, fun y hy ↦ by
      obtain ⟨hub1, hub2⟩ := hy_ub y hy; nlinarith [hx_obj]⟩
  have hx_uniq : ∀ y, IsPsiOptimal mdl 2 γ s y → y = xOpt := fun y hy ↦ by
    have hge := ((isPsiOptimal_iff mdl 2 γ s y).mp hy).2 xOpt hx_feas
    obtain ⟨hub1, hub2⟩ := hy_ub y ((isPsiOptimal_iff mdl 2 γ s y).mp hy).1
    have hy_den : mnlDenom mdl y = s := by nlinarith [hx_obj]
    have hy_obj : 2 * psiObj mdl y = g * s := by nlinarith [hx_obj]
    have hBy : Bmat *ᵥ y = psiBasisRhs 2 witnessBasis γ s := by
      ext r; fin_cases r
      · simp only [Fin.zero_eta, Bmat, submatrix_apply, id_eq, witnessBasis, ↓reduceIte,
          psiBasisRhs_apply, psiStdRhs_apply, Matrix.mulVec, dotProduct, psiStdMatrix_apply,
          Fin.sum_univ_two]
        rw [hobj_eq] at hy_obj; rw [hden_eq] at hy_den
        simp only [mdl, witnessModel, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
        calc (2 - γ 0) * b₀ * y 0 + (1 / 5 - γ 0) * b₀ * y 1
            = 2 * (b₀ * (y 0 + 1 / 10 * y 1)) - g * ((1 + b₀ * (y 0 + y 1)) - 1) := by
              dsimp only [g]; ring
          _ = γ 0 := by rw [hy_obj, hy_den]; dsimp only [g]; ring
      · simp only [Fin.mk_one, Bmat, submatrix_apply, id_eq, witnessBasis, one_ne_zero,
          ↓reduceIte, psiBasisRhs_apply, psiStdRhs_apply, Matrix.mulVec, dotProduct,
          psiStdMatrix_apply, Fin.sum_univ_two]
        rw [hden_eq] at hy_den; simp only [mdl, witnessModel]; linarith
    calc y = (Binv * Bmat) *ᵥ y := by rw [hmul_l, Matrix.one_mulVec]
      _ = Binv *ᵥ (Bmat *ᵥ y) := (Matrix.mulVec_mulVec y Binv Bmat).symm
      _ = xOpt := by rw [hBy]
  have hx_bind : {c | (psiStdMatrix mdl γ *ᵥ xOpt) c = psiStdRhs 2 γ s c} =
      Set.range witnessBasis := by
    ext c; obtain ⟨hcap, _, _, hup, hlo⟩ := psiStdMatrix_mulVec_eq mdl γ xOpt
    change ((psiStdMatrix mdl γ *ᵥ xOpt) c = psiStdRhs 2 γ s c) ↔ c ∈ Set.range witnessBasis
    rw [Set.mem_range]
    cases c with
    | cap =>
      rw [hcap, psiStdRhs_apply, Fin.sum_univ_two]; dsimp only
      exact ⟨fun h ↦ by norm_num at h; linarith,
        by rintro ⟨r, hr⟩; fin_cases r <;> simp [witnessBasis] at hr⟩
    | resource j =>
      fin_cases j; rw [Fin.zero_eta]; refine ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ?_⟩
      simpa [Bmat, Matrix.mulVec, dotProduct, witnessBasis, psiBasisRhs_apply] using congrFun hBx 0
    | denom =>
      refine ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ ?_⟩
      simpa [Bmat, Matrix.mulVec, dotProduct, witnessBasis, psiBasisRhs_apply] using congrFun hBx 1
    | upper i =>
      rw [hup i, psiStdRhs_apply]; dsimp only
      exact ⟨fun h ↦ by fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one] at h; linarith),
        by rintro ⟨r, hr⟩; fin_cases r <;> simp [witnessBasis] at hr⟩
    | lower i =>
      rw [hlo i, psiStdRhs_apply]; dsimp only
      exact ⟨fun h ↦ by fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one] at h; linarith),
        by rintro ⟨r, hr⟩; fin_cases r <;> simp [witnessBasis] at hr⟩
  have hσ : 2 * b₀ / 5 ≤ Bmat.singularValue 1 := by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨1, by simp [finrank_euclideanSpace]⟩
    let e := Bmat.toEuclideanLin.rightSingularBasis idx
    have he_norm : ‖e‖ = 1 := Bmat.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    have hy_norm : ‖Bmat.toEuclideanLin e‖ = Bmat.singularValue 1 := by
      rw [Matrix.singularValue_def]; exact LinearMap.norm_apply_rightSingularBasis _ idx
    let y := Bmat.toEuclideanLin e
    have he_eq : Binv.toEuclideanLin y = e := by
      ext i; change (Binv *ᵥ (Bmat *ᵥ e.ofLp)) i = e.ofLp i
      rw [Matrix.mulVec_mulVec, hmul_l, Matrix.one_mulVec]
    have h1 : (1 : ℝ) ≤
        (∑ i : Fin 2, ∑ k : Fin 2, (Binv i k) ^ 2) * (Bmat.singularValue 1) ^ 2 := by
      have he_sq : (1 : ℝ) = ‖Binv.toEuclideanLin y‖ ^ 2 := by rw [he_eq, he_norm, one_pow]
      rw [he_sq, ← hy_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [Real.norm_eq_abs, sq_abs]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ Binv i k) (fun k ↦ y.ofLp k)
    have hfrob : ∑ i : Fin 2, ∑ k : Fin 2, (Binv i k) ^ 2 ≤ (5 / (2 * b₀)) ^ 2 := by
      simp only [Binv, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
      have hnum : 1 + (g - 1 / 5) ^ 2 + 1 + (2 - g) ^ 2 ≤ 7 := by nlinarith
      have hrew : ((5 / (9 * b₀) * 1) ^ 2 + (5 / (9 * b₀) * (g - 1 / 5)) ^ 2) +
          ((5 / (9 * b₀) * -1) ^ 2 + (5 / (9 * b₀) * (2 - g)) ^ 2) =
          (25 / 81) * (1 + (g - 1 / 5) ^ 2 + 1 + (2 - g) ^ 2) / b₀ ^ 2 := by ring
      rw [hrew, show (5 / (2 * b₀)) ^ 2 = (25 / 4) / b₀ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg b₀)
    have hsq : (1 : ℝ) ^ 2 ≤ ((5 / (2 * b₀)) * Bmat.singularValue 1) ^ 2 := by
      rw [one_pow, mul_pow]; exact h1.trans (mul_le_mul_of_nonneg_right hfrob (sq_nonneg _))
    have hprod := (sq_le_sq₀ zero_le_one
      (mul_nonneg (by positivity) (Matrix.singularValue_nonneg Bmat 1))).mp hsq
    have hmul_b := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * b₀ by positivity)
    have hsimp : 2 * b₀ * (5 / (2 * b₀) * Bmat.singularValue 1) = 5 * Bmat.singularValue 1 := by
      field_simp
    rw [mul_one, hsimp] at hmul_b; linarith
  exact ⟨⟨xOpt, hx_opt, hx_obj, hx_uniq, hx_bind⟩, ⟨⟨Bmat, Binv, hmul_r, hmul_l⟩, rfl⟩, hσ⟩

private lemma witness_family_spec {b₀ : ℝ} (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ 1) :
    AssumptionsA1A2A3 (witnessModel b₀ hb₀) 2 (fun _ ↦ b₀ / 2) 2 b₀ (b₀ / 2)
      (b₀ / 20) (2 * b₀ / 5) (witnessXF b₀) witnessBasis ∧
    mnlDenom (witnessModel b₀ hb₀) (witnessXF b₀) = 1 + 3 * b₀ / 5 ∧
    ∀ (γ : Fin 1 → ℝ) (s : ℝ),
      (∀ j, |γ j - b₀ / 2| ≤ b₀ / 20) → |s - (1 + 3 * b₀ / 5)| ≤ b₀ / 20 →
      psiOptVal (witnessModel b₀ hb₀) 2 γ s = (1 / 2) * γ 0 * s := by
  let mdl := witnessModel b₀ hb₀
  have hxF_den : mnlDenom mdl (witnessXF b₀) = 1 + 3 * b₀ / 5 := by
    simp [mnlDenom_def, mdl, witnessModel, witnessXF, Fin.sum_univ_two]; ring
  have hxF_opt : IsFluidOptimal mdl 2 (fun _ ↦ b₀ / 2) (witnessXF b₀) := by
    rw [isFluidOptimal_iff, fluidFeasible_iff]
    have hxF_res : fluidResourceUse mdl (witnessXF b₀) 0 = b₀ / 2 := by
      rw [fluidResourceUse_apply]; simp only [fluidPurchaseProb_apply, Fin.sum_univ_two]
      rw [hxF_den]; simp only [mdl, witnessModel, witnessXF, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      field_simp [show (1 : ℝ) + 3 * b₀ / 5 ≠ 0 by linarith]; ring
    refine ⟨⟨fun i ↦ by fin_cases i <;> (simp [witnessXF]; constructor <;> linarith),
      by simp [witnessXF, Fin.sum_univ_two]; norm_num,
      fun j ↦ by fin_cases j; exact hxF_res.le⟩, fun y hy ↦ ?_⟩
    rw [fluidFeasible_iff] at hy
    linarith [hy.2.2 0, witness_res_eq hb₀ y, witness_res_eq hb₀ (witnessXF b₀), hxF_res]
  refine ⟨{
    A₀_nonneg := by norm_num, B₀_pos := hb₀, v_le_B₀ := fun _ ↦ le_rfl
    A_le_A₀ := fun i _ ↦ by fin_cases i <;> norm_num [witnessModel]
    γmin_pos := by positivity, γmin_le_γ₀ := fun _ ↦ le_rfl
    ρ₀_pos := by positivity, χ₀_pos := by positivity
    ρ₀_lt_γmin := by linarith, χ₀_lt_γmin := by linarith, xF_opt := hxF_opt
    denom_slack_gt_ρ₀ := by have := hxF_den; rw [mnlDenom_def] at this; linarith
    basis_injective := fun r₁ r₂ h ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [witnessBasis] at h ⊢
    local_stability := fun δ ε hδ hε ↦ by
      obtain ⟨⟨xOpt, hx_opt, _, hx_uniq, hx_bind⟩, hunit, hσ⟩ :=
        witness_cube_stability hb₀ hb₁ ((fun _ ↦ b₀ / 2) + δ)
          (mnlDenom mdl (witnessXF b₀) + ε) (by simpa using hδ 0) (by simpa [hxF_den] using hε)
      exact ⟨⟨xOpt, hx_opt⟩, fun x' hx' ↦ hx_uniq x' hx' ▸ hx_bind, hunit, fun _ ↦ hσ⟩
  }, hxF_den, fun γ s hγ hs ↦ ?_⟩
  obtain ⟨⟨xOpt, hx_opt, hx_obj, _, _⟩, _, _⟩ := witness_cube_stability hb₀ hb₁ γ s (hγ 0) hs
  rw [← isPsiOptimal_eq_psiOptVal mdl hx_opt, hx_obj]

/-- Concrete intended-domain non-vacuity witness (`N = 2` products, `M = 1` resource, `K = 2`
capacity, strictly positive profits and resource consumptions) inhabiting `AssumptionsA1A2A3`. -/
theorem exists_assumptionsA1A2A3_witness :
    ∃ (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (A₀ B₀ γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      AssumptionsA1A2A3 model 2 γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B :=
  ⟨witnessModel 1 zero_lt_one, fun _ ↦ 1 / 2, 2, 1, 1 / 2, 1 / 20, 2 / 5, witnessXF 1,
    witnessBasis, by simpa using (witness_family_spec (b₀ := 1) zero_lt_one le_rfl).1⟩

/-- Genuine counterexample at `N = 2, M = 1, K = 2, B₀ = 1/1000` refuting the un-repaired
Hessian operator-norm bound `8 M² K N B₀³ / χ₀²` under `AssumptionsA1A2A3`: at the center point
`p₀ = (γ₀, mnlDenom model xF)`, `Ψ` is twice Fréchet differentiable with
`‖∂²Ψ(p₀)‖_op ≥ 1/2 > 1/5 = 8 M² K N B₀³ / χ₀²`. -/
theorem lem_hessian_counterexample :
    ∃ (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (A₀ γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      AssumptionsA1A2A3 model 2 γ₀ A₀ (1 / 1000) γmin ρ₀ χ₀ xF B ∧
      let p₀ := mkPsiParam γ₀ (mnlDenom model xF)
      (∀ j, |paramGamma p₀ j - γ₀ j| < ρ₀) ∧ |paramS p₀ - mnlDenom model xF| < ρ₀ ∧
      DifferentiableAt ℝ (psiParamFn model 2) p₀ ∧
      DifferentiableAt ℝ (fderiv ℝ (psiParamFn model 2)) p₀ ∧
      8 * (1 : ℝ) ^ 2 * (2 : ℝ) * (2 : ℝ) * (1 / 1000 : ℝ) ^ 3 / χ₀ ^ 2 <
        ‖fderiv ℝ (fderiv ℝ (psiParamFn model 2)) p₀‖ := by
  let b₀ : ℝ := 1 / 1000; have hb₀ : 0 < b₀ := by norm_num
  obtain ⟨hA, hden, hval⟩ := witness_family_spec hb₀ (by norm_num)
  let mdl := witnessModel b₀ hb₀; let γ₀ : Fin 1 → ℝ := fun _ ↦ b₀ / 2
  let ρ₀ : ℝ := b₀ / 20; let χ₀ : ℝ := 2 * b₀ / 5
  let p₀ : PsiParam 1 := mkPsiParam γ₀ (mnlDenom mdl (witnessXF b₀))
  have hp₀γ : ∀ j, |paramGamma p₀ j - γ₀ j| < ρ₀ := fun _ ↦ by
    dsimp only [p₀]; rw [paramGamma_mkPsiParam, sub_self, abs_zero]; exact hA.ρ₀_pos
  have hp₀s : |paramS p₀ - mnlDenom mdl (witnessXF b₀)| < ρ₀ := by
    dsimp only [p₀]; rw [paramS_mkPsiParam, sub_self, abs_zero]; exact hA.ρ₀_pos
  obtain ⟨hd1, hd2, _⟩ := psiParamFn_hessian_norm_le hA hp₀γ hp₀s
  refine ⟨mdl, γ₀, 2, b₀ / 2, ρ₀, χ₀, witnessXF b₀, witnessBasis, hA, hp₀γ, hp₀s, hd1, hd2, ?_⟩
  let prγ : PsiParam 1 →L[ℝ] ℝ := EuclideanSpace.proj (.inl 0)
  let prs : PsiParam 1 →L[ℝ] ℝ := EuclideanSpace.proj (.inr ())
  let q2 : PsiParam 1 →L[ℝ] (PsiParam 1 →L[ℝ] ℝ) :=
    ((1 / 2 : ℝ) • prs).smulRight prγ + ((1 / 2 : ℝ) • prγ).smulRight prs
  let q : PsiParam 1 → ℝ := fun p ↦ (1 / 2) * paramGamma p 0 * paramS p
  have hq_deriv1 : ∀ p : PsiParam 1, HasFDerivAt q (q2 p) p := fun p ↦ by
    refine hasFDerivAt_of_quad_bound zero_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num) fun w _ ↦ ?_
    change |q (p + w) - q p - q2 p w| ≤ (1 / 2) * ‖w‖ ^ 2
    have hrew : q (p + w) - q p - q2 p w = (1 / 2) * paramGamma w 0 * paramS w := by
      have hinl : ∀ z : PsiParam 1, prγ z = paramGamma z 0 := fun z ↦ by
        dsimp only [prγ]; rw [PiLp.proj_apply, paramGamma_apply]
      have hinr : ∀ z : PsiParam 1, prs z = paramS z := fun z ↦ by
        dsimp only [prs]; rw [PiLp.proj_apply, paramS_def]
      simp only [q, q2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, hinl, hinr]
      have hpg : paramGamma (p + w) 0 = paramGamma p 0 + paramGamma w 0 := by
        simp [paramGamma_apply]
      have hps : paramS (p + w) = paramS p + paramS w := by
        simp [paramS_def]
      rw [hpg, hps]; ring
    rw [hrew]; have hsq := norm_psiParam_sq w; rw [Fin.sum_univ_one] at hsq
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (paramGamma w 0 + paramS w),
      sq_nonneg (paramGamma w 0 - paramS w)]
  obtain ⟨r, hr, hball⟩ := exists_radius_in_open_cube hp₀γ hp₀s
  have hev_f : psiParamFn mdl 2 =ᶠ[nhds p₀] q := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball p₀ r, Metric.ball_mem_nhds p₀ hr, fun p hp ↦ ?_⟩
    have hw : ‖p - p₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    obtain ⟨hγ_p, hs_p⟩ := hball (p - p₀) hw; rw [add_sub_cancel p₀ p] at hγ_p hs_p
    rw [psiParamFn_def]
    exact hval (paramGamma p) (paramS p) (fun j ↦ (hγ_p j).le) (by rw [← hden]; exact hs_p.le)
  have hf2_eq : fderiv ℝ (fderiv ℝ (psiParamFn mdl 2)) p₀ = q2 :=
    (hev_f.fderiv.trans (Filter.Eventually.of_forall fun p ↦ (hq_deriv1 p).fderiv)).fderiv_eq.trans
      q2.hasFDerivAt.fderiv
  let eγ : PsiParam 1 := mkPsiParam (fun _ ↦ 1) 0; let es : PsiParam 1 := mkPsiParam 0 1
  have hunit : ∀ g s : ℝ, g ^ 2 + s ^ 2 = 1 → ‖mkPsiParam (fun (_ : Fin 1) ↦ g) s‖ = 1 :=
    fun g s hgs ↦ by
      have h := norm_psiParam_sq (mkPsiParam (fun (_ : Fin 1) ↦ g) s)
      rw [Fin.sum_univ_one, paramGamma_mkPsiParam, paramS_mkPsiParam, hgs] at h
      have hnn : 0 ≤ ‖mkPsiParam (fun (_ : Fin 1) ↦ g) s‖ := norm_nonneg _
      exact (sq_eq_one_iff.mp h).resolve_right (by linarith)
  have heγ_norm : ‖eγ‖ = 1 := hunit 1 0 (by norm_num)
  have hes_norm : ‖es‖ = 1 := by simpa [es, Pi.zero_def] using hunit 0 1 (by norm_num)
  have hge : (1 / 2 : ℝ) ≤ ‖q2‖ := by
    have hq2_eval : q2 eγ es = 1 / 2 := by
      have hinl : ∀ z : PsiParam 1, prγ z = paramGamma z 0 := fun z ↦ by
        dsimp only [prγ]; rw [PiLp.proj_apply, paramGamma_apply]
      have hinr : ∀ z : PsiParam 1, prs z = paramS z := fun z ↦ by
        dsimp only [prs]; rw [PiLp.proj_apply, paramS_def]
      simp only [q2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, hinl, hinr, eγ, es, paramS_mkPsiParam, paramGamma_mkPsiParam, Pi.zero_apply]
      ring
    have h1 : ‖q2 eγ es‖ ≤ ‖q2 eγ‖ * ‖es‖ := (q2 eγ).le_opNorm es
    have h2 : ‖q2 eγ‖ ≤ ‖q2‖ * ‖eγ‖ := q2.le_opNorm eγ
    rw [hq2_eval, Real.norm_eq_abs, abs_of_pos (by norm_num), hes_norm, mul_one] at h1
    rw [heγ_norm, mul_one] at h2; exact h1.trans h2
  rw [hf2_eq]; exact (show 8 * (1 : ℝ) ^ 2 * 2 * 2 * (1 / 1000) ^ 3 / χ₀ ^ 2 < 1 / 2 by
    norm_num [χ₀, b₀]).trans_le hge

/-- Genuine counterexample at `N = 2, M = 1, K = 2, B₀ = 1/1000` refuting the un-repaired
quadratic stability bound `η_h ≤ 8 M² K N B₀³ / χ₀²` under `AssumptionsA1A2A3` even on the
closed `ρ₀`-cube (and hence also when omitting the `ρ₀`-cube hypothesis). -/
theorem lem_psi_stability_counterexample :
    ∃ (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (A₀ γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      AssumptionsA1A2A3 model 2 γ₀ A₀ (1 / 1000) γmin ρ₀ χ₀ xF B ∧
      ¬ ∃ (η_γ : Fin 1 → ℝ) (η_s η_h : ℝ),
          (∀ j, 0 ≤ η_γ j) ∧ 0 ≤ η_s ∧ 0 ≤ η_h ∧
          η_h ≤ 8 * (1 : ℝ) ^ 2 * (2 : ℝ) * (2 : ℝ) * (1 / 1000 : ℝ) ^ 3 / χ₀ ^ 2 ∧
          ∀ (γTilde : Fin 1 → ℝ) (sTilde : ℝ),
            (∀ j, |γTilde j - γ₀ j| ≤ ρ₀) → |sTilde - mnlDenom model xF| ≤ ρ₀ →
            psiOptVal model 2 γ₀ (mnlDenom model xF) -
                (∑ j : Fin 1, η_γ j * (γ₀ j - γTilde j)) -
                η_s * (mnlDenom model xF - sTilde) -
                η_h * ((∑ j : Fin 1, (γ₀ j - γTilde j) ^ 2) +
                  (mnlDenom model xF - sTilde) ^ 2) ≤
              psiOptVal model 2 γTilde sTilde := by
  let b₀ : ℝ := 1 / 1000; have hb₀ : 0 < b₀ := by norm_num
  obtain ⟨hA, hden, hval⟩ := witness_family_spec hb₀ (by norm_num)
  let mdl := witnessModel b₀ hb₀; let γ₀ : Fin 1 → ℝ := fun _ ↦ b₀ / 2
  let ρ₀ : ℝ := b₀ / 20; let χ₀ : ℝ := 2 * b₀ / 5; let s₀ := mnlDenom mdl (witnessXF b₀)
  refine ⟨mdl, γ₀, 2, b₀ / 2, ρ₀, χ₀, witnessXF b₀, witnessBasis, hA, ?_⟩
  rintro ⟨η_γ, η_s, η_h, _, _, _, hηh_le, hstab⟩
  have hρ_nn : 0 ≤ b₀ / 20 := by positivity
  have hρ_abs : |ρ₀| ≤ b₀ / 20 := by dsimp only [ρ₀]; rw [abs_of_nonneg hρ_nn]
  have hρ_abs' : |-ρ₀| ≤ b₀ / 20 := by rw [abs_neg]; exact hρ_abs
  have hv0 : psiOptVal mdl 2 γ₀ s₀ = (1 / 2) * (b₀ / 2) * s₀ :=
    hval γ₀ s₀ (fun _ ↦ by dsimp only [γ₀]; rw [sub_self, abs_zero]; exact hρ_nn)
      (by dsimp only [s₀]; rw [hden, sub_self, abs_zero]; exact hρ_nn)
  let γ₁ : Fin 1 → ℝ := fun _ ↦ b₀ / 2 - ρ₀; let s₁ : ℝ := s₀ + ρ₀
  have h1 := hstab γ₁ s₁ (fun _ ↦ by simpa [γ₁, γ₀] using hρ_abs')
    (by simpa [s₁, s₀] using hρ_abs)
  have hv1 : psiOptVal mdl 2 γ₁ s₁ = (1 / 2) * (b₀ / 2 - ρ₀) * (s₀ + ρ₀) :=
    hval γ₁ s₁ (fun _ ↦ by simpa [γ₁] using hρ_abs')
      (by dsimp only [s₁, s₀]; rw [hden, add_sub_cancel_left]; exact hρ_abs)
  let γ₂ : Fin 1 → ℝ := fun _ ↦ b₀ / 2 + ρ₀; let s₂ : ℝ := s₀ - ρ₀
  have h2 := hstab γ₂ s₂ (fun _ ↦ by simpa [γ₂, γ₀] using hρ_abs)
    (by simpa [s₂, s₀] using hρ_abs')
  have hv2 : psiOptVal mdl 2 γ₂ s₂ = (1 / 2) * (b₀ / 2 + ρ₀) * (s₀ - ρ₀) :=
    hval γ₂ s₂ (fun _ ↦ by simpa [γ₂] using hρ_abs)
      (by dsimp only [s₂, s₀]; rw [hden, sub_right_comm, sub_self, zero_sub]; exact hρ_abs')
  rw [hv0, hv1, Fin.sum_univ_one, Fin.sum_univ_one] at h1
  rw [hv0, hv2, Fin.sum_univ_one, Fin.sum_univ_one] at h2
  simp only [γ₀, γ₁, s₁, γ₂, s₂] at h1 h2
  have hsum : ρ₀ ^ 2 ≤ 4 * η_h * ρ₀ ^ 2 := by linarith
  have hηh_ge : (1 / 4 : ℝ) ≤ η_h := by nlinarith [sq_pos_of_pos hA.ρ₀_pos]
  linarith [show 8 * (1 : ℝ) ^ 2 * 2 * 2 * (1 / 1000) ^ 3 / χ₀ ^ 2 < 1 / 4 by norm_num [χ₀, b₀]]

end WitnessesAndCounterexamples

end

end Papers.arxiv_2407_05564
