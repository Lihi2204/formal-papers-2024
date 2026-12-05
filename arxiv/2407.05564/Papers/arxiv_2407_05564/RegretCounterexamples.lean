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

public import Papers.arxiv_2407_05564.FluidDuality
public import Papers.arxiv_2407_05564.PsiSensitivity
public import Papers.arxiv_2407_05564.RegretStopping
import all Papers.arxiv_2407_05564.ResolveExecution

/-!
# Counterexamples to Un-Repaired Stopping-Time and Regret Bounds

Concrete model witnesses (`N = 2, M = 1, K = 2`) inhabiting `AssumptionsA1A2A3` and refuting the
un-repaired polynomial constants of Lemma 7 and Theorem 1 in `arXiv:2407.05564` under standard
Lean axioms. Specifically,
the un-repaired bounds vanish or become nonpositive when `A₀ = 0`, `T = 1`, or `B₀ → 0⁺`, whereas
the true stopping time `τ♯` is at least `2` and the true regret remains strictly positive.

## Main declarations

- `Papers.arxiv_2407_05564.lem_tausharp_A0_zero_counterexample`: `A₀ = 0` counterexample to the
  un-repaired `tauSharp` expectation bound at `T = 5`.
- `Papers.arxiv_2407_05564.thm_constant_regret_A0_zero_counterexample`: `A₀ = 0` counterexample
  to the un-repaired constant regret bound at `T = 2`.
- `Papers.arxiv_2407_05564.thm_constant_regret_T_eq_one_counterexample`: `T = 1` counterexample
  (`log 1 = 0`) to the un-repaired constant regret bound with `1 ≤ A₀, 1 ≤ B₀`.
- `Papers.arxiv_2407_05564.lem_tausharp_small_B0_counterexample`: small-`B₀` (`0 < B₀ < 1`)
  counterexample showing `O(B₀⁴ / ρ₀²) = O(B₀²)` fails for every `C` at `T = 5`.
- `Papers.arxiv_2407_05564.thm_constant_regret_small_B0_counterexample`: small-`B₀`
  (`0 < B₀ < 1`) counterexample showing `O(B₀⁷ / min(ρ₀², χ₀²)) = O(B₀⁵)` fails against regret
  `B₀ / 2` at `T = 2`.

## Source correspondence

- Counterexamples for `\label{lem:tausharp-bound}` and `\label{thm:constant-regret}` in
  `arxiv.tex`.

## Formalization notes

See `Papers/arxiv_2407_05564/README.md` (Formalization Notes) and
`Papers/arxiv_2407_05564/RegretStopping.lean`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix MeasureTheory

section ZeroAWitness

private noncomputable def zeroAModel : MNLAssortmentModel 2 1 where
  A := 0
  r := fun i ↦ if i = 0 then 1 else 1 / 2
  v := fun _ ↦ 1
  A_nonneg := fun _ _ ↦ le_rfl
  r_nonneg := fun i ↦ by fin_cases i <;> norm_num
  r_le_one := fun i ↦ by fin_cases i <;> norm_num
  v_pos := fun _ ↦ zero_lt_one

private noncomputable def zeroAXF : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else 1 / 2

private def zeroABasis : Fin 2 → PsiConstraintIdx 2 1 :=
  fun r ↦ if r = 0 then .upper 0 else .denom

private lemma zeroA_mnlDenom : mnlDenom zeroAModel zeroAXF = 5 / 2 := by
  simp only [mnlDenom_def, zeroAModel, zeroAXF, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  norm_num

private lemma zeroA_fluidRevenue : fluidRevenue zeroAModel zeroAXF = 1 / 2 := by
  rw [fluidRevenue_def, zeroA_mnlDenom]
  simp only [zeroAModel, zeroAXF, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  norm_num

private lemma zeroA_assumptions :
    AssumptionsA1A2A3 zeroAModel 2 (fun _ ↦ 1) 0 1 1 (1 / 10) (1 / 4) zeroAXF zeroABasis := by
  have hxF_opt : IsFluidOptimal zeroAModel 2 (fun _ ↦ 1) zeroAXF := by
    rw [isFluidOptimal_iff, fluidFeasible_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [zeroAXF],
        by simp only [zeroAXF, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num,
        fun j ↦ by simp [fluidResourceUse_apply, zeroAModel]⟩, fun y hy ↦ ?_⟩
    rw [fluidFeasible_iff] at hy
    have hden_pos : 0 < mnlDenom zeroAModel y := mnlDenom_pos zeroAModel fun i ↦ (hy.1 i).1
    have hden_eq : mnlDenom zeroAModel y = 1 + y 0 + y 1 := by
      simp only [mnlDenom_def, zeroAModel, Fin.sum_univ_two]; ring
    have hnum_eq : ∑ i : Fin 2, zeroAModel.r i * zeroAModel.v i * y i = y 0 + y 1 / 2 := by
      simp only [zeroAModel, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    rw [zeroA_fluidRevenue, fluidRevenue_def, hden_eq, hnum_eq, div_le_div_iff₀ (by
      linarith [hden_eq ▸ hden_pos]) zero_lt_two]
    linarith [(hy.1 0).2]
  refine {
    A₀_nonneg := le_rfl, B₀_pos := zero_lt_one, v_le_B₀ := fun _ ↦ le_rfl
    A_le_A₀ := fun _ _ ↦ le_rfl, γmin_pos := zero_lt_one, γmin_le_γ₀ := fun _ ↦ le_rfl
    ρ₀_pos := by norm_num, χ₀_pos := by norm_num
    ρ₀_lt_γmin := by norm_num, χ₀_lt_γmin := by norm_num, xF_opt := hxF_opt
    denom_slack_gt_ρ₀ := by
      simp only [zeroAModel, zeroAXF, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    basis_injective := fun r₁ r₂ h ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [zeroABasis] at h ⊢
    local_stability := fun δ ε hδ hε ↦ by
      dsimp only
      set γ := (fun _ : Fin 1 ↦ (1 : ℝ)) + δ
      set s := mnlDenom zeroAModel zeroAXF + ε
      have hs_eq : s = 5 / 2 + ε := by rw [← zeroA_mnlDenom]
      have hδ0 : |δ 0| ≤ 1 / 10 := hδ 0
      have hγ_lo : 9 / 10 ≤ γ 0 := by
        change 9 / 10 ≤ 1 + δ 0; linarith [(abs_le.mp hδ0).1]
      have hε_lo : -(1 / 10) ≤ ε := (abs_le.mp hε).1
      have hε_hi : ε ≤ 1 / 10 := (abs_le.mp hε).2
      let xOpt : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2 + ε
      have hden_eq : ∀ x : Fin 2 → ℝ, mnlDenom zeroAModel x = 1 + x 0 + x 1 := fun x ↦ by
        simp only [mnlDenom_def, zeroAModel, Fin.sum_univ_two]; ring
      have hobj_eq : ∀ x : Fin 2 → ℝ, psiObj zeroAModel x = x 0 + x 1 / 2 := fun x ↦ by
        simp only [psiObj_def, zeroAModel, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
          one_ne_zero]; ring
      have hx_feas : PsiFeasible zeroAModel 2 γ s xOpt := by
        rw [psiFeasible_iff, fluidFeasible_iff]
        refine ⟨⟨fun i ↦ by fin_cases i <;> (simp only [xOpt, Fin.zero_eta, Fin.mk_one,
              Fin.isValue, ↓reduceIte, one_ne_zero]; constructor <;> linarith),
            by simp only [xOpt, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; linarith,
            fun j ↦ by
              fin_cases j
              rw [Fin.zero_eta]
              simp only [fluidResourceUse_apply, zeroAModel, Matrix.zero_apply, zero_mul,
                Finset.sum_const_zero]
              linarith [show (0 : ℝ) ≤ γ 0 by linarith]⟩,
          by
            rw [hden_eq, hs_eq]
            simp only [xOpt, Fin.isValue, ↓reduceIte, one_ne_zero]; linarith⟩
      have hx_opt : IsPsiOptimal zeroAModel 2 γ s xOpt := by
        rw [isPsiOptimal_iff]
        refine ⟨hx_feas, fun y hy ↦ ?_⟩
        rw [psiFeasible_iff, fluidFeasible_iff] at hy
        rw [hobj_eq, hobj_eq]
        rw [hden_eq, hs_eq] at hy
        simp only [xOpt, Fin.isValue, ↓reduceIte, one_ne_zero]
        linarith [(hy.1.1 0).2, hy.2]
      have hx_bind : ∀ x', IsPsiOptimal zeroAModel 2 γ s x' →
          {c | (psiStdMatrix zeroAModel γ *ᵥ x') c = psiStdRhs 2 γ s c} =
            Set.range zeroABasis := fun x' hx' ↦ by
        have hx'_eq : x' = xOpt := by
          have hge := ((isPsiOptimal_iff zeroAModel 2 γ s x').mp hx').2 xOpt hx_feas
          have hfeas' := ((psiFeasible_iff zeroAModel 2 γ s x').mp
            ((isPsiOptimal_iff zeroAModel 2 γ s x').mp hx').1)
          have hy0 : x' 0 ≤ 1 := (((fluidFeasible_iff zeroAModel 2 γ x').mp hfeas'.1).1 0).2
          have hy_den := hfeas'.2
          rw [hobj_eq, hobj_eq] at hge
          rw [hden_eq, hs_eq] at hy_den
          simp only [xOpt, Fin.isValue, ↓reduceIte, one_ne_zero] at hge
          ext i; fin_cases i <;> simp only [xOpt, Fin.zero_eta, Fin.mk_one, Fin.isValue,
            ↓reduceIte, one_ne_zero] <;> linarith
        subst hx'_eq
        obtain ⟨hcap, hres, hden, hup, hlo⟩ := psiStdMatrix_mulVec_eq zeroAModel γ xOpt
        ext c
        change ((psiStdMatrix zeroAModel γ *ᵥ xOpt) c = psiStdRhs 2 γ s c) ↔
          c ∈ Set.range zeroABasis
        rw [Set.mem_range]
        cases c with
        | cap =>
          rw [hcap, psiStdRhs_apply, Fin.sum_univ_two]
          simp only [xOpt, Fin.isValue, ↓reduceIte, one_ne_zero]
          exact ⟨fun h ↦ by linarith,
            by rintro ⟨r, hr⟩; fin_cases r <;> simp [zeroABasis] at hr⟩
        | resource j =>
          fin_cases j; rw [hres, psiStdRhs_apply]
          have hval : ∑ i : Fin 2, (zeroAModel.A i 0 - γ 0) * zeroAModel.v i * xOpt i =
              -γ 0 * (3 / 2 + ε) := by
            simp only [zeroAModel, xOpt, Matrix.zero_apply, zero_sub, Fin.sum_univ_two,
              Fin.isValue, ↓reduceIte, one_ne_zero]; ring
          change (∑ i : Fin 2, (zeroAModel.A i 0 - γ 0) * zeroAModel.v i * xOpt i = γ 0) ↔ _
          rw [hval]
          have hneg : -γ 0 * (3 / 2 + ε) < 0 := by nlinarith
          exact ⟨fun h ↦ by linarith,
            by rintro ⟨r, hr⟩; fin_cases r <;> simp [zeroABasis] at hr⟩
        | denom =>
          rw [hden, psiStdRhs_apply, hs_eq, Fin.sum_univ_two]
          simp only [zeroAModel, xOpt, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul]
          exact ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ by ring⟩
        | upper i =>
          rw [hup i, psiStdRhs_apply]
          fin_cases i
          · refine ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [xOpt]⟩
          · simp only [xOpt, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
            exact ⟨fun h ↦ by linarith,
              by rintro ⟨r, hr⟩; fin_cases r <;> simp [zeroABasis] at hr⟩
        | lower i =>
          rw [hlo i, psiStdRhs_apply]
          fin_cases i
          · simp only [xOpt, Fin.zero_eta, Fin.isValue, ↓reduceIte]
            exact ⟨fun h ↦ by linarith,
              by rintro ⟨r, hr⟩; fin_cases r <;> simp [zeroABasis] at hr⟩
          · simp only [xOpt, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
            exact ⟨fun h ↦ by linarith,
              by rintro ⟨r, hr⟩; fin_cases r <;> simp [zeroABasis] at hr⟩
      let Bmat := (psiStdMatrix zeroAModel γ).submatrix zeroABasis id
      let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦
        match i, k with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => -1 | _, _ => 1
      have hmul_r : Bmat * Binv = 1 := by
        ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases k <;>
          simp [Bmat, Binv, zeroABasis, zeroAModel, submatrix_apply, psiStdMatrix_apply]
      have hmul_l : Binv * Bmat = 1 := by
        ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases k <;>
          simp [Bmat, Binv, zeroABasis, zeroAModel, submatrix_apply, psiStdMatrix_apply]
      have hσ : (1 / 4 : ℝ) ≤ Bmat.singularValue 1 := by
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
          rw [he_sq, ← hy_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [Real.norm_eq_abs, sq_abs]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ Binv i k) (fun k ↦ y.ofLp k)
        have hfrob : ∑ i : Fin 2, ∑ k : Fin 2, (Binv i k) ^ 2 = 3 := by
          simp only [Binv, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]; norm_num
        rw [hfrob] at h1
        exact (sq_le_sq₀ (by norm_num) (Matrix.singularValue_nonneg Bmat 1)).mp (by linarith)
      exact ⟨⟨xOpt, hx_opt⟩, hx_bind, ⟨⟨Bmat, Binv, hmul_r, hmul_l⟩, rfl⟩, fun _ ↦ hσ⟩
  }

end ZeroAWitness

section WitnessFamily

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
  simp only [fluidResourceUse_apply, fluidPurchaseProb_apply, fluidRevenue_def, witnessModel,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private lemma witness_cube_stability {b₀ : ℝ} (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ 1)
    (γ : Fin 1 → ℝ) (s : ℝ) (hγ : |γ 0 - b₀ / 2| ≤ b₀ / 20)
    (hs : |s - (1 + 3 * b₀ / 5)| ≤ b₀ / 20) :
    let mdl := witnessModel b₀ hb₀
    (∃ x', IsPsiOptimal mdl 2 γ s x' ∧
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
    simp only [mnlDenom_def, mdl, witnessModel, Fin.sum_univ_two]; ring
  have hobj_eq : ∀ x : Fin 2 → ℝ, psiObj mdl x = b₀ * (x 0 + (1 / 10) * x 1) := fun x ↦ by
    simp only [psiObj_def, mdl, witnessModel, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    ring
  let Bmat := (psiStdMatrix mdl γ).submatrix witnessBasis id
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ (5 / (9 * b₀)) *
    match i, k with | 0, 0 => 1 | 0, 1 => g - 1 / 5 | 1, 0 => -1 | _, _ => 2 - g
  have hmul_r : Bmat * Binv = 1 := by
    ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;>
      (simp only [Bmat, Binv, witnessBasis, mdl, witnessModel, submatrix_apply, id_eq,
        Matrix.of_apply, psiStdMatrix_apply, Matrix.one_apply, ↓reduceIte, one_ne_zero,
        zero_ne_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
       field_simp; ring)
  have hmul_l : Binv * Bmat = 1 := by
    ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;>
      (simp only [Bmat, Binv, witnessBasis, mdl, witnessModel, submatrix_apply, id_eq,
        Matrix.of_apply, psiStdMatrix_apply, Matrix.one_apply, ↓reduceIte, one_ne_zero,
        zero_ne_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
       field_simp; ring)
  let xOpt : Fin 2 → ℝ := Binv *ᵥ psiBasisRhs 2 witnessBasis γ s
  have hBx : Bmat *ᵥ xOpt = psiBasisRhs 2 witnessBasis γ s := by
    dsimp only [xOpt]; rw [Matrix.mulVec_mulVec, hmul_r, Matrix.one_mulVec]
  have hx0_eq : xOpt 0 = (5 * g * s - (s - 1)) / (9 * b₀) := by
    simp only [xOpt, Binv, witnessBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, psiBasisRhs_apply, psiStdRhs_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, g]
    field_simp; ring
  have hx1_eq : xOpt 1 = (10 * (s - 1) - 5 * g * s) / (9 * b₀) := by
    simp only [xOpt, Binv, witnessBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, psiBasisRhs_apply, psiStdRhs_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, g]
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
      rw [hobj_eq, hden_eq]
      simp only [mdl, witnessModel, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      ring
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
      simpa [Bmat, Matrix.mulVec, dotProduct, witnessBasis, psiBasisRhs_apply] using
        congrFun hBx 0
    | denom =>
      refine ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ ?_⟩
      simpa [Bmat, Matrix.mulVec, dotProduct, witnessBasis, psiBasisRhs_apply] using
        congrFun hBx 1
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
  exact ⟨⟨xOpt, hx_opt, hx_uniq, hx_bind⟩, ⟨⟨Bmat, Binv, hmul_r, hmul_l⟩, rfl⟩, hσ⟩

private lemma witness_family_spec {b₀ : ℝ} (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ 1) :
    AssumptionsA1A2A3 (witnessModel b₀ hb₀) 2 (fun _ ↦ b₀ / 2) 2 b₀ (b₀ / 2)
      (b₀ / 20) (2 * b₀ / 5) (witnessXF b₀) witnessBasis ∧
    mnlDenom (witnessModel b₀ hb₀) (witnessXF b₀) = 1 + 3 * b₀ / 5 ∧
    fluidRevenue (witnessModel b₀ hb₀) (witnessXF b₀) = b₀ / 4 := by
  let mdl := witnessModel b₀ hb₀
  have hxF_den : mnlDenom mdl (witnessXF b₀) = 1 + 3 * b₀ / 5 := by
    simp only [mnlDenom_def, mdl, witnessModel, witnessXF, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero]
    ring
  have hxF_rev : fluidRevenue mdl (witnessXF b₀) = b₀ / 4 := by
    rw [fluidRevenue_def, hxF_den]
    simp only [mdl, witnessModel, witnessXF, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    field_simp [show (1 : ℝ) + 3 * b₀ / 5 ≠ 0 by linarith]; ring
  have hxF_opt : IsFluidOptimal mdl 2 (fun _ ↦ b₀ / 2) (witnessXF b₀) := by
    rw [isFluidOptimal_iff, fluidFeasible_iff]
    have hxF_res : fluidResourceUse mdl (witnessXF b₀) 0 = b₀ / 2 := by
      rw [witness_res_eq hb₀, hxF_rev]; ring
    refine ⟨⟨fun i ↦ by fin_cases i <;> (simp only [witnessXF, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, ↓reduceIte, one_ne_zero]; constructor <;> linarith),
      by simp only [witnessXF, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num,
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
      obtain ⟨⟨xOpt, hx_opt, hx_uniq, hx_bind⟩, hunit, hσ⟩ :=
        witness_cube_stability hb₀ hb₁ ((fun _ ↦ b₀ / 2) + δ)
          (mnlDenom mdl (witnessXF b₀) + ε) (by simpa using hδ 0) (by simpa [hxF_den] using hε)
      exact ⟨⟨xOpt, hx_opt⟩, fun x' hx' ↦ hx_uniq x' hx' ▸ hx_bind, hunit, fun _ ↦ hσ⟩
  }, hxF_den, hxF_rev⟩

private lemma two_le_integral_tauSharp {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T : ℕ) (C₀ : Fin M → ℝ) {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (A₀ B₀ ρ₀ : ℝ)
    (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) :
    2 ≤ ∫ ω, (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ)
      ∂(resolveMeasure model K T C₀ τ₀) := by
  have hle : ∀ ω, (2 : ℝ) ≤ (tauSharp model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ) := fun ω ↦ by
    exact_mod_cast two_le_tauSharp model K T C₀ hτ₀ A₀ B₀ ρ₀ γ₀ xF ω
  have hint := integral_mono (integrable_const (2 : ℝ))
    (tauSharp_integrable model K T C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF) hle
  simpa using hint

private lemma integrable_sum_choiceProfit {N M : ℕ} (model : MNLAssortmentModel N M)
    (K T τ₀ : ℕ) (C₀ : Fin M → ℝ) :
    Integrable (fun ω ↦ ∑ t : Fin T,
      choiceProfit model (resolveChoice model K C₀ T τ₀ t ω))
      (resolveMeasure model K T C₀ τ₀) := by
  have hπ := resolvePolicy_isAdmissible model K C₀ T τ₀
  refine integrable_finsetSum _ fun t _ ↦ ?_
  have heq : (fun ω ↦ choiceProfit model (resolveChoice model K C₀ T τ₀ t ω)) =
      fun ω ↦ ∑ c : Option (Fin N),
        ({ω' | resolveChoice model K C₀ T τ₀ t ω' = c}).indicator
          (fun _ ↦ choiceProfit model c) ω := by
    ext ω
    rw [Finset.sum_eq_single (resolveChoice model K C₀ T τ₀ t ω)]
    · simp
    · intro c _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  exact integrable_finsetSum _ fun c _ ↦
    (integrable_const (choiceProfit model c)).indicator (hπ.measurableSet_choice t c)

private lemma resolveChoice_profit_zero_of_lt_one_fifth {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hb₅ : b₀ < 1 / 5) :
    let mdl := witnessModel b₀ hb₀
    let C₀ : Fin 1 → ℝ := fun _ ↦ b₀
    ∀ (ω : EpochTraj 2) (t : Fin 2),
      choiceProfit mdl (resolveChoice mdl 2 C₀ 2 1 t ω) = 0 := by
  intro mdl C₀ ω t
  have hπ := resolvePolicy_isAdmissible mdl 2 C₀ 2 1
  have hnot : ∀ i : Fin 2, ¬ (mdl.A i 0 ≤ C₀ 0) := fun i ↦ by
    fin_cases i
    · simp only [mdl, witnessModel, C₀, Matrix.of_apply, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      linarith
    · simp only [mdl, witnessModel, C₀, Matrix.of_apply, Fin.mk_one, Fin.isValue, one_ne_zero,
        ↓reduceIte]
      linarith
  cases hc : resolveChoice mdl 2 C₀ 2 1 t ω with
  | none => exact choiceProfit_none mdl
  | some i =>
    exfalso
    have hinv := hπ.inv_sufficient t ω i 0 (hπ.choice_mem t ω i hc)
    have hrem : remainingInv mdl C₀ (resolveChoice mdl 2 C₀ 2 1) t.castSucc ω 0 ≤ C₀ 0 := by
      rw [remainingInv_def]
      have hnn : 0 ≤ ∑ s : Fin 2, if (s : ℕ) < (t.castSucc : ℕ) then
          choiceResourceUse mdl (resolveChoice mdl 2 C₀ 2 1 s ω) 0 else 0 :=
        Finset.sum_nonneg fun s _ ↦ by
          split_ifs
          · exact choiceResourceUse_nonneg mdl _ 0
          · exact le_rfl
      linarith
    exact hnot i (hinv.trans hrem)

end WitnessFamily

section Counterexamples

/-- `A₀ = 0` counterexample refuting the un-repaired `tauSharp` expectation bound of
Lemma 7 under `AssumptionsA1A2A3` at `T = 5`: `τ₀ = 2 ≥ 1`, so
`E[τ♯] ≥ 2 > 0` while the un-repaired `A₀²` bound vanishes. -/
theorem lem_tausharp_A0_zero_counterexample :
    ∃ (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      AssumptionsA1A2A3 model 2 γ₀ 0 1 γmin ρ₀ χ₀ xF B ∧
      (let C₀ : Fin 1 → ℝ := fun j ↦ (5 : ℝ) * γ₀ j
       let τ₀ : ℕ := resolveNumEpochs model 5 xF
       let P := resolveMeasure model 2 5 C₀ τ₀
       1 ≤ τ₀ ∧
       ∀ C : ℝ, C * (0 : ℝ) ^ 2 * (1 : ℝ) ^ 4 * (2 : ℝ) ^ 4 * (1 : ℝ) *
           Real.log (5 : ℝ) / ρ₀ ^ 2 <
         ∫ ω, (tauSharp model 2 5 C₀ τ₀ 0 1 ρ₀ γ₀ xF ω : ℝ) ∂P) := by
  refine ⟨zeroAModel, fun _ ↦ 1, 1, 1 / 10, 1 / 4, zeroAXF, zeroABasis, zeroA_assumptions, ?_⟩
  dsimp only
  have hτ : resolveNumEpochs zeroAModel 5 zeroAXF = 2 := by
    rw [resolveNumEpochs_def, zeroA_mnlDenom, show ((5 : ℕ) : ℝ) / (5 / 2) = ((2 : ℕ) : ℝ) by
      norm_num, Nat.floor_natCast]
  rw [hτ]
  refine ⟨by norm_num, fun C ↦ ?_⟩
  have hE := two_le_integral_tauSharp zeroAModel 2 5 (fun j ↦ (5 : ℝ) * 1) (by norm_num : 1 ≤ 2)
    0 1 (1 / 10) (fun _ ↦ 1) zeroAXF
  have hlhs : C * (0 : ℝ) ^ 2 * (1 : ℝ) ^ 4 * (2 : ℝ) ^ 4 * (1 : ℝ) *
      Real.log (5 : ℝ) / (1 / 10 : ℝ) ^ 2 = 0 := by ring
  linarith

/-- `A₀ = 0` counterexample refuting the un-repaired constant regret bound of Theorem 1 under
`AssumptionsA1A2A3` at `T = 2`, `M = 1`, `B₀ = 1`:
`τ₀ = 0`, so regret equals `2 * (1 / 2) = 1 > 0` while the un-repaired `A₀²` bound vanishes. -/
theorem thm_constant_regret_A0_zero_counterexample :
    ∃ (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      AssumptionsA1A2A3 model 2 γ₀ 0 1 γmin ρ₀ χ₀ xF B ∧
      (let C₀ : Fin 1 → ℝ := fun j ↦ (2 : ℝ) * γ₀ j
       let τ₀ : ℕ := resolveNumEpochs model 2 xF
       let P := resolveMeasure model 2 2 C₀ τ₀
       ∀ C : ℝ,
         C * (0 : ℝ) ^ 2 * (1 : ℝ) ^ 7 * (2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 * (2 : ℝ) *
             Real.log (2 : ℝ) / min (ρ₀ ^ 2) (χ₀ ^ 2) <
           (2 : ℝ) * fluidRevenue model xF -
             ∫ ω, (∑ t : Fin 2, choiceProfit model (resolveChoice model 2 C₀ 2 τ₀ t ω)) ∂P) := by
  refine ⟨zeroAModel, fun _ ↦ 1, 1, 1 / 10, 1 / 4, zeroAXF, zeroABasis, zeroA_assumptions, ?_⟩
  dsimp only
  have hτ : resolveNumEpochs zeroAModel 2 zeroAXF = 0 := by
    rw [resolveNumEpochs_def, zeroA_mnlDenom]
    exact Nat.floor_eq_zero.mpr (by norm_num)
  rw [hτ]
  have hint : ∫ ω, (∑ t : Fin 2, choiceProfit zeroAModel
      (resolveChoice zeroAModel 2 (fun j ↦ (2 : ℝ) * 1) 2 0 t ω))
      ∂(resolveMeasure zeroAModel 2 2 (fun j ↦ (2 : ℝ) * 1) 0) = 0 := by
    have hfun : (fun ω ↦ ∑ t : Fin 2, choiceProfit zeroAModel
        (resolveChoice zeroAModel 2 (fun j ↦ (2 : ℝ) * 1) 2 0 t ω)) = fun _ ↦ (0 : ℝ) := by
      ext ω
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      change choiceProfit zeroAModel
        ((execEpochs zeroAModel 2 (fun j ↦ (2 : ℝ) * 1) ω 0).2.2.getD t.1 (∅, none)).2 = 0
      rw [execEpochs_zero]
      simp
    rw [hfun, integral_zero]
  rw [hint, zeroA_fluidRevenue]
  intro C
  have hlhs : C * (0 : ℝ) ^ 2 * (1 : ℝ) ^ 7 * (2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 * (2 : ℝ) *
      Real.log (2 : ℝ) / min ((1 / 10 : ℝ) ^ 2) ((1 / 4 : ℝ) ^ 2) = 0 := by ring
  linarith

/-- `T = 1` counterexample refuting the un-repaired constant regret bound of Theorem 1 even with
`1 ≤ A₀, 1 ≤ B₀, 1 ≤ M`: at `T = 1`, `log 1 = 0`,
whereas `τ₀ = 0` yields strictly positive regret `1 / 4`. -/
theorem thm_constant_regret_T_eq_one_counterexample :
    ∃ (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (A₀ B₀ γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      1 ≤ A₀ ∧ 1 ≤ B₀ ∧ AssumptionsA1A2A3 model 2 γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B ∧
      (let C₀ : Fin 1 → ℝ := fun j ↦ (1 : ℝ) * γ₀ j
       let τ₀ : ℕ := resolveNumEpochs model 1 xF
       let P := resolveMeasure model 2 1 C₀ τ₀
       ∀ C : ℝ,
         C * A₀ ^ 2 * B₀ ^ 7 * (2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 * (2 : ℝ) *
             Real.log (1 : ℝ) / min (ρ₀ ^ 2) (χ₀ ^ 2) <
           (1 : ℝ) * fluidRevenue model xF -
             ∫ ω, (∑ t : Fin 1, choiceProfit model (resolveChoice model 2 C₀ 1 τ₀ t ω)) ∂P) := by
  obtain ⟨hA, _, hrev⟩ := witness_family_spec (b₀ := 1) zero_lt_one le_rfl
  rw [show (2 * (1 : ℝ) / 5) = 2 / 5 by norm_num] at hA
  let mdl := witnessModel 1 zero_lt_one
  let C₀ : Fin 1 → ℝ := fun _ ↦ (1 : ℝ) * (1 / 2)
  let τ₀ : ℕ := resolveNumEpochs mdl 1 (witnessXF 1)
  let P := resolveMeasure mdl 2 1 C₀ τ₀
  refine ⟨mdl, fun _ ↦ 1 / 2, 2, 1, 1 / 2, 1 / 20, 2 / 5, witnessXF 1,
    witnessBasis, by norm_num, le_rfl, hA, ?_⟩
  dsimp only
  have hπ := resolvePolicy_isAdmissible mdl 2 C₀ 1 τ₀
  have hpt : ∀ ω, ∑ t : Fin 1, choiceProfit mdl (resolveChoice mdl 2 C₀ 1 τ₀ t ω) ≤ 1 / 10 := by
    intro ω
    rw [Fin.sum_univ_one]
    cases hc : resolveChoice mdl 2 C₀ 1 τ₀ 0 ω with
    | none => rw [choiceProfit_none]; norm_num
    | some i =>
      have hinv := hπ.inv_sufficient 0 ω i 0 (hπ.choice_mem 0 ω i hc)
      rw [Fin.castSucc_zero, remainingInv_zero] at hinv
      fin_cases i
      · exfalso
        simp only [mdl, witnessModel, C₀, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
          ↓reduceIte] at hinv
        linarith
      · simp [choiceProfit_some, mdl, witnessModel]
  have hint_le : ∫ ω, (∑ t : Fin 1, choiceProfit mdl (resolveChoice mdl 2 C₀ 1 τ₀ t ω)) ∂P ≤
      1 / 10 := by
    have h := integral_mono (integrable_sum_choiceProfit mdl 2 1 τ₀ C₀)
      (integrable_const (1 / 10 : ℝ)) hpt
    rwa [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul] at h
  intro C
  have hlhs : C * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 7 * (2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 * (2 : ℝ) *
      Real.log (1 : ℝ) / min ((1 / 20 : ℝ) ^ 2) ((2 / 5 : ℝ) ^ 2) = 0 := by simp
  rw [hlhs, hrev]
  dsimp only [C₀, τ₀, P] at hint_le
  linarith

/-- Small-`B₀` (`0 < B₀ < 1`) counterexample refuting the un-repaired stopping-time bound
`C A₀² B₀⁴ K⁴ M log T / ρ₀²` of Lemma 7 for every constant `C`:
at `T = 5`, `E[τ♯] ≥ 2` while the un-repaired bound is `O(B₀²) ≤ 1 / 4`. -/
theorem lem_tausharp_small_B0_counterexample (C : ℝ) :
    ∃ (B₀ : ℝ) (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (A₀ γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      1 ≤ A₀ ∧ 0 < B₀ ∧ B₀ < 1 ∧
      AssumptionsA1A2A3 model 2 γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B ∧
      (let C₀ : Fin 1 → ℝ := fun j ↦ (5 : ℝ) * γ₀ j
       let τ₀ : ℕ := resolveNumEpochs model 5 xF
       let P := resolveMeasure model 2 5 C₀ τ₀
       1 ≤ τ₀ ∧
       C * A₀ ^ 2 * B₀ ^ 4 * (2 : ℝ) ^ 4 * (1 : ℝ) * Real.log (5 : ℝ) / ρ₀ ^ 2 <
         ∫ ω, (tauSharp model 2 5 C₀ τ₀ A₀ B₀ ρ₀ γ₀ xF ω : ℝ) ∂P) := by
  let b₀ : ℝ := 1 / ((Nat.ceil (102400 * |C|) : ℝ) + 4)
  have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (102400 * |C|) : ℝ) := Nat.cast_nonneg _
  have hb₀_pos : 0 < b₀ := by positivity
  have hb₀_le : b₀ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb₀_lt1 : b₀ < 1 := hb₀_le.trans_lt (by norm_num)
  obtain ⟨hA, hden, _⟩ := witness_family_spec hb₀_pos hb₀_lt1.le
  refine ⟨b₀, witnessModel b₀ hb₀_pos, fun _ ↦ b₀ / 2, 2, b₀ / 2, b₀ / 20, 2 * b₀ / 5,
    witnessXF b₀, witnessBasis, by norm_num, hb₀_pos, hb₀_lt1, hA, ?_⟩
  dsimp only
  set τ₀ := resolveNumEpochs (witnessModel b₀ hb₀_pos) 5 (witnessXF b₀)
  have hτ_ge1 : 1 ≤ τ₀ := by
    rw [show τ₀ = resolveNumEpochs (witnessModel b₀ hb₀_pos) 5 (witnessXF b₀) from rfl,
      resolveNumEpochs_def, hden]
    exact Nat.succ_le_of_lt (Nat.floor_pos.mpr ((one_le_div (by linarith)).mpr (by linarith)))
  refine ⟨hτ_ge1, ?_⟩
  have hE := two_le_integral_tauSharp (witnessModel b₀ hb₀_pos) 2 5 (fun _ ↦ (5 : ℝ) * (b₀ / 2))
    hτ_ge1 2 b₀ (b₀ / 20) (fun _ ↦ b₀ / 2) (witnessXF b₀)
  have hlog_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by
    norm_num)]
  have hrew : C * (2 : ℝ) ^ 2 * b₀ ^ 4 * (2 : ℝ) ^ 4 * (1 : ℝ) * Real.log (5 : ℝ) /
      (b₀ / 20) ^ 2 = 25600 * C * Real.log 5 * b₀ ^ 2 := by
    field_simp [hb₀_pos.ne']; ring
  have hC_bd : 102400 * |C| * b₀ ≤ 1 := by
    have h1 : 102400 * |C| ≤ (Nat.ceil (102400 * |C|) : ℝ) + 4 :=
      (Nat.le_ceil _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h1 hb₀_pos.le
    rwa [show ((Nat.ceil (102400 * |C|) : ℝ) + 4) * b₀ = 1 by dsimp only [b₀]; field_simp] at hmul
  have hlhs_le : 25600 * C * Real.log 5 * b₀ ^ 2 ≤ 1 / 4 := by
    calc 25600 * C * Real.log 5 * b₀ ^ 2
        ≤ 25600 * |C| * 4 * b₀ ^ 2 := by
          gcongr; exact le_abs_self C
      _ = (102400 * |C| * b₀) * b₀ := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hC_bd hb₀_le hb₀_pos.le zero_le_one
      _ = 1 / 4 := one_mul _
  linarith [hrew]

/-- Small-`B₀` (`0 < B₀ < 1`) counterexample refuting the un-repaired constant regret bound
`C A₀² B₀⁷ K⁵ M² T log T / min(ρ₀², χ₀²)` of Theorem 1 for
every constant `C`: at `T = 2`, `τ₀ = 1` and `C₀ = b₀ < 1 / 5` prevent any purchase, giving
regret `b₀ / 2` while the un-repaired bound is `O(B₀⁵) ≤ b₀ / 4`. -/
theorem thm_constant_regret_small_B0_counterexample (C : ℝ) :
    ∃ (B₀ : ℝ) (model : MNLAssortmentModel 2 1) (γ₀ : Fin 1 → ℝ) (A₀ γmin ρ₀ χ₀ : ℝ)
      (xF : Fin 2 → ℝ) (B : Fin 2 → PsiConstraintIdx 2 1),
      1 ≤ A₀ ∧ 0 < B₀ ∧ B₀ < 1 ∧
      AssumptionsA1A2A3 model 2 γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B ∧
      (let C₀ : Fin 1 → ℝ := fun j ↦ (2 : ℝ) * γ₀ j
       let τ₀ : ℕ := resolveNumEpochs model 2 xF
       let P := resolveMeasure model 2 2 C₀ τ₀
       C * A₀ ^ 2 * B₀ ^ 7 * (2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 * (2 : ℝ) *
           Real.log (2 : ℝ) / min (ρ₀ ^ 2) (χ₀ ^ 2) <
         (2 : ℝ) * fluidRevenue model xF -
           ∫ ω, (∑ t : Fin 2, choiceProfit model (resolveChoice model 2 C₀ 2 τ₀ t ω)) ∂P) := by
  let b₀ : ℝ := 1 / ((Nat.ceil (409600 * |C|) : ℝ) + 10)
  have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (409600 * |C|) : ℝ) := Nat.cast_nonneg _
  have hb₀_pos : 0 < b₀ := by positivity
  have hb₀_le : b₀ ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb₀_lt5 : b₀ < 1 / 5 := hb₀_le.trans_lt (by norm_num)
  have hb₀_lt1 : b₀ < 1 := hb₀_le.trans_lt (by norm_num)
  obtain ⟨hA, hden, hrev⟩ := witness_family_spec hb₀_pos hb₀_lt1.le
  refine ⟨b₀, witnessModel b₀ hb₀_pos, fun _ ↦ b₀ / 2, 2, b₀ / 2, b₀ / 20, 2 * b₀ / 5,
    witnessXF b₀, witnessBasis, by norm_num, hb₀_pos, hb₀_lt1, hA, ?_⟩
  dsimp only
  have hτ : resolveNumEpochs (witnessModel b₀ hb₀_pos) 2 (witnessXF b₀) = 1 := by
    rw [resolveNumEpochs_def, hden]
    refine (Nat.floor_eq_iff (div_nonneg zero_le_two (by linarith))).mpr ⟨?_, ?_⟩
    · rw [Nat.cast_one, one_le_div (by linarith)]; linarith
    · rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, div_lt_iff₀ (by linarith)]; linarith
  have hC₀_eq : (fun _ : Fin 1 ↦ (2 : ℝ) * (b₀ / 2)) = fun _ ↦ b₀ := by ext; ring
  rw [hτ, hC₀_eq]
  have hint : ∫ ω, (∑ t : Fin 2, choiceProfit (witnessModel b₀ hb₀_pos)
      (resolveChoice (witnessModel b₀ hb₀_pos) 2 (fun _ ↦ b₀) 2 1 t ω))
      ∂(resolveMeasure (witnessModel b₀ hb₀_pos) 2 2 (fun _ ↦ b₀) 1) = 0 := by
    have hfun : (fun ω ↦ ∑ t : Fin 2, choiceProfit (witnessModel b₀ hb₀_pos)
        (resolveChoice (witnessModel b₀ hb₀_pos) 2 (fun _ ↦ b₀) 2 1 t ω)) =
        fun _ ↦ (0 : ℝ) := by
      ext ω; simp [resolveChoice_profit_zero_of_lt_one_fifth hb₀_pos hb₀_lt5 ω]
    rw [hfun, integral_zero]
  rw [hint, hrev, sub_zero]
  have hmin : min ((b₀ / 20) ^ 2) ((2 * b₀ / 5) ^ 2) = b₀ ^ 2 / 400 := by
    have hle : (b₀ / 20) ^ 2 ≤ (2 * b₀ / 5) ^ 2 := by nlinarith
    rw [min_eq_left hle]; ring
  have hrew : C * (2 : ℝ) ^ 2 * b₀ ^ 7 * (2 : ℝ) ^ 5 * (1 : ℝ) ^ 2 * (2 : ℝ) *
      Real.log (2 : ℝ) / min ((b₀ / 20) ^ 2) ((2 * b₀ / 5) ^ 2) =
      102400 * C * Real.log 2 * b₀ ^ 5 := by
    rw [hmin]; field_simp [hb₀_pos.ne']; ring
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by
    norm_num)]
  have hC_bd : 102400 * |C| * b₀ ≤ 1 / 4 := by
    have h1 : 409600 * |C| ≤ (Nat.ceil (409600 * |C|) : ℝ) + 10 :=
      (Nat.le_ceil _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h1 hb₀_pos.le
    rw [show ((Nat.ceil (409600 * |C|) : ℝ) + 10) * b₀ = 1 by dsimp only [b₀]; field_simp] at hmul
    linarith
  have hb4_le : b₀ ^ 4 ≤ b₀ := by
    have h3 : b₀ ^ 3 ≤ 1 := pow_le_one₀ hb₀_pos.le hb₀_lt1.le
    calc b₀ ^ 4 = b₀ ^ 3 * b₀ := by ring
      _ ≤ 1 * b₀ := mul_le_mul_of_nonneg_right h3 hb₀_pos.le
      _ = b₀ := one_mul b₀
  have hlhs_le : 102400 * C * Real.log 2 * b₀ ^ 5 ≤ b₀ / 4 := by
    calc 102400 * C * Real.log 2 * b₀ ^ 5
        ≤ 102400 * |C| * 1 * b₀ ^ 5 := by gcongr; exact le_abs_self C
      _ = (102400 * |C| * b₀) * b₀ ^ 4 := by ring
      _ ≤ (1 / 4) * b₀ := mul_le_mul hC_bd hb4_le (by positivity) (by norm_num)
      _ = b₀ / 4 := by ring
  linarith [hrew]

end Counterexamples

end

end Papers.arxiv_2407_05564
