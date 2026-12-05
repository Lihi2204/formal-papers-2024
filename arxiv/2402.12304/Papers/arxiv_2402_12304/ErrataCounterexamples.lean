module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Pollock, Leo G. Rebholz, Xuemin Tu,
   Mengying Xiao, "Analysis of the Picard-Newton Iteration for the Navier-Stokes Equations:
   Global Stability and Quadratic Convergence", arXiv:2402.12304 (v1),
   https://arxiv.org/abs/2402.12304, DOI: https://doi.org/10.1007/s10915-025-02946-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12304.AnalyticalBenchmark
public import Papers.arxiv_2402_12304.AndersonPicardNewton
public import Papers.arxiv_2402_12304.Defs
public import Papers.arxiv_2402_12304.LargeData
public import Papers.arxiv_2402_12304.SmallData

/-!
# Intended-Domain Non-Vacuity Witnesses and PDE Errata Counterexamples on $V(B(0, 1))$

Manufactured steady Navier--Stokes forcing functionals, joint intended-domain non-vacuity and
quadratic-convergence witnesses on `solenoidalH10Submodule ballTwo` in both the small-data
($0 < \alpha \le 0.682 < 1$) and large-data ($\alpha > 1$) nonsingular regimes, and PDE
counterexamples for Lemma 3.1 and Algorithm 4.3 Step 3 of
Pollock--Rebholz--Tu--Xiao (`arXiv:2402.12304v1`,
`PicardNewton_2_19_24.tex`).

## Main declarations

- `manufacturedForcing`, `isWeakSteadyNSSolution_manufacturedForcing`,
  `mul_formNorm_le_dualFormNorm_manufacturedForcing`, `dualFormNorm_manufacturedForcing_le`.
- `exists_smallData_intended_witness_ballTwo`, `exists_smallData_picardNewton_convergence_ballTwo`,
  `exists_largeData_nonsingular_witness_ballTwo`,
  `exists_largeData_picardNewton_convergence_ballTwo`.
- `lemma1_paper_bound_counterexample`, `alg_aapn_step3_literal_counterexample`,
  `alg_aapn_step3_literal_vs_residual_ballTwo`.

## Source correspondence

Section 3.1 (Lemma 3.1 `\label{lemma1}`, Theorem 3.1 `\label{convthm}`, Remark 3.3), Section 3.2
(`\eqref{nsenonsingular}`, Theorem 3.4, `\eqref{eqn:q1}`), and Section 4.2 (Algorithm 4.3
`\label{alg:aapn}`) of `PicardNewton_2_19_24.tex`
(`arXiv:2402.12304v1`).

## Formalization Notes

1. Lemma 3.1 (`\label{lemma1}`, lines 346 and 387) omits $\nu^{-1}$ on the forcing term when
   dividing by $\nu > 0$ (`\nu = 1/4` counterexample `lemma1_paper_bound_counterexample`).
2. Algorithm 4.3 (`\label{alg:aapn}`, line 942) Step 3 writes stage iterates
   $\tilde{\tilde u}_{k+1}, \tilde u_{k+1}$ in place of stage residuals $w_2, w_1$
   (`alg_aapn_step3_literal_counterexample`, `alg_aapn_step3_literal_vs_residual_ballTwo`).
-/

public section
noncomputable section
namespace Papers.arxiv_2402_12304

open Bornology Filter MeasureTheory Metric Set SteadyNavierStokes TopologicalSpace TauCeti
  TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instErrataSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instErrataSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instErrataSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instErrataSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance
/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance (priority := high) instErrataSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance
/-- Local `CompleteSpace` shortcut on `solenoidalH10Submodule Ω`. -/
local instance instErrataCompleteSolenoidal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : CompleteSpace (solenoidalH10Submodule Ω) :=
  completeSpace_solenoidalH10Submodule

/-! ### Abstract Vector-Space Algebra Helpers -/

section AbstractHelpers

private theorem mul_formNorm_le_dualFormNorm_of_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {c : ℝ} (f : E →ₗ[ℝ] ℝ) (u : E)
    (hpair : c * formNorm A u ^ 2 ≤ |f u|) (hbdd : |f u| ≤ dualFormNorm A f * formNorm A u) :
    c * formNorm A u ≤ dualFormNorm A f := by
  by_cases hu : u = 0
  · rw [hu, formNorm_zero, mul_zero]; exact dualFormNorm_nonneg A f
  · exact le_of_mul_le_mul_right
      (by simpa only [sq, mul_assoc] using hpair.trans hbdd) ((formNorm_pos_iff hA).mpr hu)

private theorem formNorm_smul_eq_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {w : E} (hw : w ≠ 0) {r : ℝ}
    (hr : 0 < r) : 0 < r / formNorm A w ∧ (r / formNorm A w) • w ≠ 0 ∧
      formNorm A ((r / formNorm A w) • w) = r := by
  have hgw := (formNorm_pos_iff hA).mpr hw; have hε := div_pos hr hgw
  exact ⟨hε, smul_ne_zero hε.ne' hw,
    by rw [formNorm_smul, abs_of_pos hε]; exact div_mul_cancel₀ r hgw.ne'⟩

private theorem formNorm_pos_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) (u : E) :
    formNorm A (c • u) = c * formNorm A u := by rw [formNorm_smul, abs_of_pos hc]

private theorem formNorm_sub_zero_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : E) : formNorm A (u - 0) = formNorm A u := by rw [sub_zero]

private theorem formNorm_sub_one_sub_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {η : ℝ} (hη : 0 < η) {u : E} (hu : 0 < formNorm A u) :
    (1 - η) • u ≠ u ∧ formNorm A (u - (1 - η) • u) = η * formNorm A u := by
  have hnorm : formNorm A (u - (1 - η) • u) = η * formNorm A u := by
    rw [show u - (1 - η) • u = η • u by rw [sub_smul, one_smul, sub_sub_cancel],
      formNorm_smul, abs_of_pos hη]
  exact ⟨fun heq ↦ (mul_pos hη hu).ne'
    (by rw [heq, sub_self, formNorm_zero] at hnorm; exact hnorm.symm), hnorm⟩

private theorem not_isAndersonMinimizer_pair_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {w₂ w₁ wComb : E} {α : ℝ}
    (hwComb : wComb = (1 - α) • w₂ + α • w₁) (hlt : formNorm A w₂ < formNorm A wComb) :
    ¬ IsAndersonMinimizer A ![w₂, w₁] ![1 - α, α] := fun hmin ↦ by
  have hle := hmin.formNorm_affineComb_le_zero; rw [affineComb_def, Fin.sum_univ_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hwComb] at hle
  exact (not_le_of_gt hlt) hle

private theorem aapn_picard_error_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hself : ∀ x y : E, B x y y = 0)
    (hskew : ∀ x y z : E, B x y z = -B x z y) {M : ℝ} (hM : 0 < M)
    (hbBound : ∀ x y z : E, |B x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {w v₀ : E} {ℓ : E →ₗ[ℝ] ℝ} (hℓ_eq : ∀ z : E, ℓ z = B w v₀ z)
    (hℓ_bd : ∀ z : E, |ℓ z| ≤ dualFormNorm A ℓ * formNorm A z) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hCα4 : (M * formNorm A v₀ + M ^ 2 * formNorm A v₀ ^ 2) * t ^ 4 ≤ 1 / 16)
    (ht_Mgw : M * formNorm A w * t ≤ 1 / 3)
    (ht_K₄ : (M * formNorm A v₀ ^ 2 + formNorm A v₀ *
      (M * formNorm A v₀ + M ^ 2 * formNorm A v₀ ^ 2)) * t ≤ dualFormNorm A ℓ / 32)
    {uStar u₀ uTilde uTildeTilde w₂ : E} (huStar : uStar = (t ^ 4) • v₀) (hu₀ : u₀ = t • w)
    (hw₂ : w₂ = uTildeTilde - uTilde)
    (hstep1 : ∀ v : E, A uTilde v + B u₀ uTilde v = A uStar v + B uStar uStar v)
    (hstep2 : formNorm A (uStar - uTildeTilde) ≤
      (M * formNorm A v₀ + M ^ 2 * formNorm A v₀ ^ 2) * t ^ 4 * formNorm A (uStar - uTilde)) :
    (dualFormNorm A ℓ / 2) * t ^ 5 ≤ formNorm A (uTilde - uStar) ∧
      formNorm A (uTilde - uStar) ≤ (dualFormNorm A ℓ + M * formNorm A v₀ ^ 2) * t ^ 5 ∧
      formNorm A (uTildeTilde - uStar) ≤ (1 / 16 : ℝ) * formNorm A (uTilde - uStar) ∧
      (3 / 4 : ℝ) * formNorm A (uTilde - uStar) ^ 2 ≤ A uTildeTilde w₂ ∧
      A uTildeTilde w₂ ≤ (5 / 4 : ℝ) * formNorm A (uTilde - uStar) ^ 2 := by
  let c := dualFormNorm A ℓ; let gv := formNorm A v₀; let gw := formNorm A w
  let δ₁ := uTilde - uStar; let δ₂ := uTildeTilde - uStar; let Cα := M * gv + M ^ 2 * gv ^ 2
  have hgw_nn : 0 ≤ gw := formNorm_nonneg A w; have hgv_nn : 0 ≤ gv := formNorm_nonneg A v₀
  have hCα_nn : 0 ≤ Cα := by dsimp only [Cα]; positivity
  have ht3_le : t ^ 3 ≤ t := by
    rw [show t ^ 3 = t ^ 2 * t by ring]; exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1)
  have huStar_norm : formNorm A uStar = t ^ 4 * gv := by
    rw [huStar]; exact formNorm_pos_smul_eq A (pow_pos ht 4) v₀
  have hu₀_norm : formNorm A u₀ = t * gw := by rw [hu₀]; exact formNorm_pos_smul_eq A ht w
  have heq_δ₁ (v : E) : A δ₁ v + B u₀ δ₁ v = -B u₀ uStar v + B uStar uStar v := by
    have h1 := hstep1 v; dsimp only [δ₁]; simp only [map_sub, LinearMap.sub_apply]; linarith
  have hBu0uStar (v : E) : B u₀ uStar v = t ^ 5 * ℓ v := by
    rw [hu₀, huStar, hℓ_eq]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hBuStarSq (v : E) : |B uStar uStar v| ≤ M * gv ^ 2 * t ^ 8 * formNorm A v :=
    (hbBound uStar uStar v).trans_eq (by rw [huStar_norm]; ring)
  have ht8_M : M * gv ^ 2 * t ^ 8 ≤ (c / 32) * t ^ 5 := by
    rw [show M * gv ^ 2 * t ^ 8 = (M * gv ^ 2 * t ^ 3) * t ^ 5 by ring]
    have h1 := mul_le_mul_of_nonneg_left ht3_le (by positivity : 0 ≤ M * gv ^ 2)
    have h2 : 0 ≤ gv * Cα * t := mul_nonneg (mul_nonneg hgv_nn hCα_nn) ht.le
    exact mul_le_mul_of_nonneg_right ((by linarith :
      M * gv ^ 2 * t ^ 3 ≤ (M * gv ^ 2 + gv * Cα) * t).trans ht_K₄) (pow_nonneg ht.le 5)
  let d₁ := formNorm A δ₁; let d₂ := formNorm A δ₂
  have hd₁_nn : 0 ≤ d₁ := formNorm_nonneg A δ₁; have hc_nn : 0 ≤ c := dualFormNorm_nonneg A ℓ
  have hd₁_hi : d₁ ≤ (c + M * gv ^ 2) * t ^ 5 := by
    have hself1 := heq_δ₁ δ₁; rw [← formNorm_sq hA, hself, add_zero, hBu0uStar] at hself1
    have h1 : -(t ^ 5 * ℓ δ₁) ≤ c * t ^ 5 * d₁ := by
      calc -(t ^ 5 * ℓ δ₁) = t ^ 5 * (-ℓ δ₁) := by ring
        _ ≤ t ^ 5 * |ℓ δ₁| := mul_le_mul_of_nonneg_left (neg_le_abs _) (pow_nonneg ht.le 5)
        _ ≤ t ^ 5 * (c * d₁) := mul_le_mul_of_nonneg_left (hℓ_bd δ₁) (pow_nonneg ht.le 5)
        _ = c * t ^ 5 * d₁ := by ring
    have hsq : d₁ * d₁ ≤ (c * t ^ 5 + M * gv ^ 2 * t ^ 8) * d₁ := by
      rw [← sq, hself1]; linarith [(le_abs_self _).trans (hBuStarSq δ₁)]
    have ht8_t5 : M * gv ^ 2 * t ^ 8 ≤ M * gv ^ 2 * t ^ 5 := by
      rw [show M * gv ^ 2 * t ^ 8 = (M * gv ^ 2 * t ^ 5) * t ^ 3 by ring]
      exact mul_le_of_le_one_right (by positivity) (ht3_le.trans ht1)
    by_cases hd0 : d₁ = 0
    · rw [hd0]; positivity
    · exact (le_of_mul_le_mul_right hsq (lt_of_le_of_ne hd₁_nn (Ne.symm hd0))).trans (by linarith)
  have hd₁_lo : (c / 2) * t ^ 5 ≤ d₁ := by
    have hlin_bd (v : E) : |((t ^ 5) • ℓ) v| ≤
        ((1 + M * gw * t) * d₁ + M * gv ^ 2 * t ^ 8) * formNorm A v := by
      rw [LinearMap.smul_apply, smul_eq_mul, ← hBu0uStar v,
        show B u₀ uStar v = -A δ₁ v - B u₀ δ₁ v + B uStar uStar v by linarith [heq_δ₁ v]]
      have hB_bd : |B u₀ δ₁ v| ≤ M * gw * t * d₁ * formNorm A v :=
        (hbBound u₀ δ₁ v).trans_eq (by rw [hu₀_norm]; ring)
      have h12 : |-A δ₁ v - B u₀ δ₁ v| ≤ |A δ₁ v| + |B u₀ δ₁ v| := by
        rw [← neg_add', abs_neg]; exact abs_add_le _ _
      exact ((abs_add_le (-A δ₁ v - B u₀ δ₁ v) (B uStar uStar v)).trans
        (add_le_add h12 le_rfl)).trans ((add_le_add (add_le_add
          (abs_apply_le_formNorm_mul hA δ₁ v) hB_bd) (hBuStarSq v)).trans_eq (by ring))
    have hc_le := dualFormNorm_le_of_forall_le (by positivity) hlin_bd
    rw [dualFormNorm_smul, abs_of_pos (pow_pos ht 5)] at hc_le
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 + M * gw * t ≤ 4 / 3) hd₁_nn,
      mul_nonneg hc_nn (pow_nonneg ht.le 5)]
  have hd₂_Cα : d₂ ≤ Cα * t ^ 4 * d₁ := by
    dsimp only [d₂, d₁, δ₂, δ₁]
    rwa [formNorm_sub_comm A uStar uTildeTilde, formNorm_sub_comm A uStar uTilde] at hstep2
  have hd₂_le : d₂ ≤ (1 / 16 : ℝ) * d₁ := hd₂_Cα.trans (mul_le_mul_of_nonneg_right hCα4 hd₁_nn)
  have hAuStar_δ₁ : -A uStar δ₁ = d₁ ^ 2 - B uStar uStar δ₁ := by
    have h_ustar := heq_δ₁ uStar; rw [hself, hself, neg_zero, add_zero] at h_ustar
    have h_d1 := heq_δ₁ δ₁; rw [← formNorm_sq hA, hself, add_zero] at h_d1
    rw [hA.symm uStar δ₁]; linarith [hskew u₀ δ₁ uStar]
  have hcs_d1 : (c / 32) * t ^ 5 * d₁ ≤ (1 / 16 : ℝ) * d₁ ^ 2 := by
    calc (c / 32) * t ^ 5 * d₁ ≤ ((1 / 16 : ℝ) * ((c / 2) * t ^ 5)) * d₁ := by
          linarith [mul_nonneg (mul_nonneg hc_nn (pow_nonneg ht.le 5)) hd₁_nn]
      _ ≤ ((1 / 16 : ℝ) * d₁) * d₁ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd₁_lo (by norm_num)) hd₁_nn
      _ = (1 / 16 : ℝ) * d₁ ^ 2 := by ring
  have hBsq_bd : |B uStar uStar δ₁| ≤ (1 / 16 : ℝ) * d₁ ^ 2 :=
    (hBuStarSq δ₁).trans ((mul_le_mul_of_nonneg_right ht8_M hd₁_nn).trans hcs_d1)
  have hAuStar_δ₂ : |A uStar δ₂| ≤ (1 / 16 : ℝ) * d₁ ^ 2 := by
    have hcs := abs_apply_le_formNorm_mul hA uStar δ₂; rw [huStar_norm] at hcs
    have hk : gv * Cα * t ^ 8 ≤ (c / 32) * t ^ 5 := by
      rw [show gv * Cα * t ^ 8 = (gv * Cα * t ^ 3) * t ^ 5 by ring]
      have h1 := mul_le_mul_of_nonneg_left ht3_le (mul_nonneg hgv_nn hCα_nn)
      have h2 : 0 ≤ M * gv ^ 2 * t := by positivity
      exact mul_le_mul_of_nonneg_right ((by linarith :
        gv * Cα * t ^ 3 ≤ (M * gv ^ 2 + gv * Cα) * t).trans ht_K₄) (pow_nonneg ht.le 5)
    exact hcs.trans (((mul_le_mul_of_nonneg_left hd₂_Cα (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right hk hd₁_nn).trans hcs_d1))
  have hw₂_eq : w₂ = δ₂ - δ₁ := by rw [hw₂]; dsimp only [δ₁, δ₂]; abel
  have hw₂_hi : formNorm A w₂ ≤ (17 / 16 : ℝ) * d₁ := by
    rw [hw₂_eq, sub_eq_add_neg]
    have htri := formNorm_add_le hA δ₂ (-δ₁); rw [formNorm_neg] at htri; linarith
  have hAδ₂_w₂ : |A δ₂ w₂| ≤ (2 / 16 : ℝ) * d₁ ^ 2 :=
    (abs_apply_le_formNorm_mul hA δ₂ w₂).trans ((mul_le_mul hd₂_le hw₂_hi (formNorm_nonneg A w₂)
      (by positivity)).trans (by linarith [sq_nonneg d₁]))
  have hN_split : A uTildeTilde w₂ = -A uStar δ₁ + A uStar δ₂ + A δ₂ w₂ := by
    have h1 : A uTildeTilde w₂ = A uStar w₂ + A δ₂ w₂ := by
      rw [show uTildeTilde = uStar + δ₂ by dsimp only [δ₂]; abel, map_add, LinearMap.add_apply]
    have h2 : A uStar w₂ = A uStar δ₂ - A uStar δ₁ := by rw [hw₂_eq, map_sub]
    linarith
  exact ⟨hd₁_lo, hd₁_hi, hd₂_le,
    by rw [hN_split, hAuStar_δ₁]; linarith [abs_le.mp hBsq_bd, abs_le.mp hAuStar_δ₂,
      abs_le.mp hAδ₂_w₂],
    by rw [hN_split, hAuStar_δ₁]; linarith [abs_le.mp hBsq_bd, abs_le.mp hAuStar_δ₂,
      abs_le.mp hAδ₂_w₂]⟩

private theorem aapn_step3_abstract_counterexample {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {B : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hself : ∀ x y : E, B x y y = 0)
    (hskew : ∀ x y z : E, B x y z = -B x z y) {M : ℝ} (hM : 0 < M)
    (hbBound : ∀ x y z : E, |B x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {w v₀ : E} (hBpos : 0 < B w w v₀) {ℓ : E →ₗ[ℝ] ℝ} (hℓ_eq : ∀ z : E, ℓ z = B w v₀ z)
    (hℓ_bd : ∀ z : E, |ℓ z| ≤ dualFormNorm A ℓ * formNorm A z) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (M * formNorm A v₀ + M ^ 2 * formNorm A v₀ ^ 2) * t ^ 4 ≤ 1 / 16 ∧ v₀ ≠ 0 ∧
      ∀ (uStar u₀ uTilde uTildeTilde w₁ w₂ wComb : E) (α_lit : ℝ),
        uStar = (t ^ 4) • v₀ → u₀ = t • w → w₁ = uTilde - u₀ → w₂ = uTildeTilde - uTilde →
        α_lit = A uTildeTilde w₂ / formNorm A w₂ ^ 2 → wComb = (1 - α_lit) • w₂ + α_lit • w₁ →
        (∀ v : E, A uTilde v + B u₀ uTilde v = A uStar v + B uStar uStar v) →
        formNorm A (uStar - uTildeTilde) ≤
          (M * formNorm A v₀ + M ^ 2 * formNorm A v₀ ^ 2) * t ^ 4 * formNorm A (uStar - uTilde) →
        uTildeTilde ≠ uTilde ∧ formNorm A w₂ < formNorm A wComb := by
  have hw_ne : w ≠ 0 := fun h ↦ by
    simp only [h, map_zero, LinearMap.zero_apply] at hBpos; exact lt_irrefl 0 hBpos
  have hv_ne : v₀ ≠ 0 := fun h ↦ by rw [h, map_zero] at hBpos; exact lt_irrefl 0 hBpos
  let gw := formNorm A w; let gv := formNorm A v₀; let c := dualFormNorm A ℓ
  have hgw : 0 < gw := (formNorm_pos_iff hA).mpr hw_ne
  have hgv : 0 < gv := (formNorm_pos_iff hA).mpr hv_ne
  have hc : 0 < c := pos_of_mul_pos_left
    (hBpos.trans_le ((by rw [hℓ_eq, hskew]; exact neg_le_abs _ : B w w v₀ ≤ |ℓ w|).trans
      (hℓ_bd w))) hgw.le
  let Cα := M * gv + M ^ 2 * gv ^ 2; have hCα : 0 < Cα := by positivity
  let C₁ := c + M * gv ^ 2; have hC₁ : 0 < C₁ := by positivity
  let K₄ := M * gv ^ 2 + gv * Cα; have hK₄ : 0 < K₄ := by positivity
  let t := min (1 : ℝ) (min ((1 : ℝ) / (16 * Cα)) (min ((1 : ℝ) / (3 * M * gw))
    (min (c / (32 * K₄)) (gw / (4 * (gv + 20 * C₁))))))
  have ht : 0 < t := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht_Cα : Cα * t ≤ 1 / 16 := by
    have h : t ≤ 1 / (16 * Cα) := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 16 * Cα)).mp h]
  have ht_Mgw : M * gw * t ≤ 1 / 3 := by
    have h : t ≤ 1 / (3 * M * gw) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(le_div_iff₀ (by positivity : 0 < 3 * M * gw)).mp h]
  have ht_K₄ : K₄ * t ≤ c / 32 := by
    have h : t ≤ c / (32 * K₄) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 32 * K₄)).mp h]
  have ht_gw : (gv + 20 * C₁) * t ≤ gw / 4 := by
    have h : t ≤ gw / (4 * (gv + 20 * C₁)) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * (gv + 20 * C₁))).mp h]
  have ht3_le : t ^ 3 ≤ t := by
    rw [show t ^ 3 = t ^ 2 * t by ring]; exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1)
  have ht4_le : t ^ 4 ≤ t := by
    rw [show t ^ 4 = t ^ 3 * t by ring]; exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1)
  have hCα4 : Cα * t ^ 4 ≤ 1 / 16 := (mul_le_mul_of_nonneg_left ht4_le hCα.le).trans ht_Cα
  refine ⟨t, ht, ht1, hCα4, hv_ne,
    fun uStar u₀ uTilde uTildeTilde w₁ w₂ wComb α_lit huStar hu₀ hw₁ hw₂ hα_def hwComb
      hstep1 hstep2 ↦ ?_⟩
  let δ₁ := uTilde - uStar; let δ₂ := uTildeTilde - uStar; let d₁ := formNorm A δ₁
  have hbds := aapn_picard_error_bounds hA hself hskew hM hbBound hℓ_eq hℓ_bd ht ht1 hCα4 ht_Mgw
    ht_K₄ huStar hu₀ hw₂ hstep1 hstep2
  have hd₁_lo : (c / 2) * t ^ 5 ≤ d₁ := hbds.1; have hd₁_hi : d₁ ≤ C₁ * t ^ 5 := hbds.2.1
  have hd₂_le : formNorm A δ₂ ≤ (1 / 16 : ℝ) * d₁ := hbds.2.2.1
  have hw₂_eq : w₂ = δ₂ - δ₁ := by rw [hw₂]; dsimp only [δ₁, δ₂]; abel
  have hw₂_lo : (15 / 16 : ℝ) * d₁ ≤ formNorm A w₂ := by
    have htri := formNorm_sub_formNorm_le hA δ₁ δ₂
    rw [formNorm_sub_comm A δ₁ δ₂, ← hw₂_eq] at htri; linarith
  have hw₂_hi : formNorm A w₂ ≤ (17 / 16 : ℝ) * d₁ := by
    rw [hw₂_eq, sub_eq_add_neg]
    have htri := formNorm_add_le hA δ₂ (-δ₁); rw [formNorm_neg] at htri; linarith
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (by positivity) hd₁_lo
  have hw₂_pos : 0 < formNorm A w₂ := lt_of_lt_of_le (by positivity) hw₂_lo
  have huTT_ne : uTildeTilde ≠ uTilde := fun heq ↦ hw₂_pos.ne'
    (by rw [hw₂, heq, sub_self, formNorm_zero])
  have hα_lit_lo : 3 / 5 ≤ α_lit := by
    rw [hα_def, le_div_iff₀ (sq_pos_of_pos hw₂_pos)]
    linarith [pow_le_pow_left₀ hw₂_pos.le hw₂_hi 2, hbds.2.2.2.1, sq_nonneg d₁,
      show ((17 / 16 : ℝ) * d₁) ^ 2 = (289 / 256) * d₁ ^ 2 by ring]
  have hα_lit_hi : α_lit ≤ 2 := by
    rw [hα_def, div_le_iff₀ (sq_pos_of_pos hw₂_pos)]
    linarith [pow_le_pow_left₀ (by positivity) hw₂_lo 2, hbds.2.2.2.2, sq_nonneg d₁,
      show ((15 / 16 : ℝ) * d₁) ^ 2 = (225 / 256) * d₁ ^ 2 by ring]
  have hw₁_lo : (1 / 2 : ℝ) * gw * t ≤ formNorm A w₁ := by
    have hw₁_eq : u₀ - (uStar + δ₁) = -w₁ := by rw [hw₁]; dsimp only [δ₁]; abel
    have htri1 := formNorm_sub_formNorm_le hA u₀ (uStar + δ₁)
    rw [hw₁_eq, formNorm_neg, hu₀, formNorm_smul, abs_of_pos ht] at htri1
    have htri2 := formNorm_add_le hA uStar δ₁
    rw [show formNorm A uStar = t ^ 4 * gv by
      rw [huStar]; exact formNorm_pos_smul_eq A (pow_pos ht 4) v₀] at htri2
    have h_gv_bd : t ^ 4 * gv ≤ (1 / 4 : ℝ) * gw * t := by
      rw [show t ^ 4 * gv = (gv * t ^ 3) * t by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht3_le hgv.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith : gv ≤ gv + 20 * C₁) ht.le).trans
          (by linarith [ht_gw]))) ht.le
    have h_d1_bd : d₁ ≤ (1 / 4 : ℝ) * gw * t := hd₁_hi.trans <| by
      rw [show C₁ * t ^ 5 = (C₁ * t ^ 4) * t by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht4_le hC₁.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith [hgv] : C₁ ≤ (gv + 20 * C₁) / 20) ht.le).trans
          (by linarith [ht_gw]))) ht.le
    linarith
  have hw₂_tiny : formNorm A w₂ < (1 / 10 : ℝ) * gw * t := by
    have h1 : formNorm A w₂ ≤ 2 * (C₁ * t ^ 5) := by linarith [hw₂_hi, hd₁_hi]
    have h2 : 2 * (C₁ * t ^ 5) ≤ (1 / 40 : ℝ) * gw * t := by
      rw [show 2 * (C₁ * t ^ 5) = (2 * C₁ * t ^ 4) * t by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht4_le (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (by linarith [hgv] : 2 * C₁ ≤ (gv + 20 * C₁) / 10)
          ht.le).trans (by linarith [ht_gw]))) ht.le
    linarith [mul_pos hgw ht]
  refine ⟨huTT_ne, ?_⟩; rw [hwComb]
  have hrev := formNorm_sub_formNorm_le hA (α_lit • w₁) (-((1 - α_lit) • w₂))
  rw [sub_neg_eq_add, add_comm (α_lit • w₁), formNorm_neg, formNorm_smul, formNorm_smul,
    abs_of_pos (by linarith : 0 < α_lit)] at hrev
  have hprod_w1 : (3 / 10 : ℝ) * gw * t ≤ α_lit * formNorm A w₁ :=
    (by ring : (3 / 10 : ℝ) * gw * t = (3 / 5) * ((1 / 2) * gw * t)).trans_le
      (mul_le_mul hα_lit_lo hw₁_lo (by positivity) (by linarith))
  have hprod_w2 : |1 - α_lit| * formNorm A w₂ ≤ formNorm A w₂ :=
    mul_le_of_le_one_left hw₂_pos.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith

end AbstractHelpers

/-! ### Subspace Constructions & Public Exports on $V(B(0, 1))$ -/

section SubspaceConstructions

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω))

private def subspaceManufacturedForcing (ν : ℝ) (uStar : Vh) : StrongDual ℝ Vh :=
  ν • subspaceGradBilinL Vh uStar + subspaceTemamTrilinL hb hd1 hd3 Vh uStar uStar

private theorem subspaceManufacturedForcing_apply (ν : ℝ) (uStar v : Vh) :
    subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar v =
      ν * galerkinGradForm Vh uStar v + galerkinTemamForm hb hd1 hd3 Vh uStar uStar v := by
  simp [subspaceManufacturedForcing]

private theorem isWeakSteadyNSSolution_subspaceManufacturedForcing (ν : ℝ) (uStar : Vh) :
    IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν
      (subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar).toLinearMap uStar := fun v ↦
  (subspaceManufacturedForcing_apply hb hd1 hd3 Vh ν uStar v).symm

private theorem mul_formNorm_le_dualFormNorm_subspace {ν : ℝ} (_hν : 0 ≤ ν) (uStar : Vh) :
    ν * formNorm (galerkinGradForm Vh) uStar ≤
      dualFormNorm (galerkinGradForm Vh)
        (subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar).toLinearMap := by
  have hA := isInnerProductForm_galerkinGradForm hb Vh
  refine mul_formNorm_le_dualFormNorm_of_self hA _ uStar ?_
    (abs_strongDual_apply_le_dualFormNorm hb _ uStar)
  have heq : (subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar).toLinearMap uStar =
      ν * formNorm (galerkinGradForm Vh) uStar ^ 2 := by
    change subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar uStar = _
    rw [subspaceManufacturedForcing_apply, galerkinTemamForm_self_eq_zero, add_zero,
      ← formNorm_sq hA]
  rw [heq]; exact le_abs_self _

private theorem dualFormNorm_subspaceManufacturedForcing_le {ν : ℝ} (hν : 0 ≤ ν) (uStar : Vh) :
    dualFormNorm (galerkinGradForm Vh)
        (subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar).toLinearMap ≤
      ν * formNorm (galerkinGradForm Vh) uStar +
        temamConst hb hd1 hd3 * formNorm (galerkinGradForm Vh) uStar ^ 2 := by
  have hA := isInnerProductForm_galerkinGradForm hb Vh; have hM := (temamConst_pos hb hd1 hd3).le
  have hg_nn := formNorm_nonneg (galerkinGradForm Vh) uStar
  refine dualFormNorm_le_of_forall_le (by positivity) fun v ↦ ?_
  change |subspaceManufacturedForcing hb hd1 hd3 Vh ν uStar v| ≤ _
  rw [subspaceManufacturedForcing_apply]
  have h1 : |ν * galerkinGradForm Vh uStar v| ≤
      ν * formNorm (galerkinGradForm Vh) uStar * formNorm (galerkinGradForm Vh) v := by
    rw [abs_mul, abs_of_nonneg hν, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_formNorm_mul hA uStar v) hν
  exact (abs_add_le _ _).trans
    ((add_le_add h1 (abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh uStar uStar v)).trans_eq
      (by ring))

private theorem exists_smallData_witness_subspace (hnt : ∃ w : Vh, w ≠ 0) :
    let M := temamConst hb hd1 hd3
    ∃ (ν : ℝ) (f : StrongDual ℝ Vh) (uStar u₀ : Vh),
      0 < ν ∧ uStar ≠ 0 ∧ u₀ = 0 ∧ 0 < steadyNSAlpha M ν f ∧ steadyNSAlpha M ν f ≤ 682 / 1000 ∧
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν
        f.toLinearMap uStar ∧
      (M * ν⁻¹ * steadyNSAlpha M ν f ^ 2 / (1 - steadyNSAlpha M ν f)) *
        formNorm (galerkinGradForm Vh) (uStar - u₀) < 1 := by
  intro M; refine hnt.elim fun w hw ↦ ?_
  have hA := isInnerProductForm_galerkinGradForm hb Vh
  have hM : 0 < M := temamConst_pos hb hd1 hd3; have hM0 : temamConst hb hd1 hd3 ≠ 0 := hM.ne'
  have hscale := formNorm_smul_eq_of_pos hA hw (by positivity : (0 : ℝ) < 1 / (4 * M))
  let uStar : Vh := ((1 / (4 * M)) / formNorm (galerkinGradForm Vh) w) • w
  have hg : formNorm (galerkinGradForm Vh) uStar = 1 / (4 * M) := hscale.2.2
  let f := subspaceManufacturedForcing hb hd1 hd3 Vh 1 uStar
  have hF_lo := mul_formNorm_le_dualFormNorm_subspace hb hd1 hd3 Vh zero_le_one uStar
  have hF_hi := dualFormNorm_subspaceManufacturedForcing_le hb hd1 hd3 Vh zero_le_one uStar
  have hα_eq : steadyNSAlpha M 1 f = M * dualFormNorm (galerkinGradForm Vh) f.toLinearMap := by
    rw [steadyNSAlpha_eq_mul]; ring
  have hα_pos : 0 < steadyNSAlpha M 1 f := by
    rw [hα_eq]; have := mul_le_mul_of_nonneg_left hF_lo hM.le; rw [one_mul, hg] at this
    exact lt_of_lt_of_le (by norm_num)
      ((by field_simp [hM.ne'] : (1 / 4 : ℝ) = M * (1 / (4 * M))).trans_le this)
  have hα_le : steadyNSAlpha M 1 f ≤ 5 / 16 := by
    rw [hα_eq]; have := mul_le_mul_of_nonneg_left hF_hi hM.le; rw [one_mul, hg] at this
    exact this.trans_eq (by dsimp only [M]; field_simp [hM0]; ring)
  refine ⟨1, f, uStar, 0, zero_lt_one, hscale.2.1, rfl, hα_pos, by linarith,
    isWeakSteadyNSSolution_subspaceManufacturedForcing hb hd1 hd3 Vh 1 uStar, ?_⟩
  rw [formNorm_sub_zero_eq, hg, inv_one, mul_one, div_mul_eq_mul_div, div_lt_one (by linarith),
    show M * steadyNSAlpha M 1 f ^ 2 * (1 / (4 * M)) = steadyNSAlpha M 1 f ^ 2 / 4 by
      field_simp [hM.ne']]
  linarith [mul_le_mul_of_nonneg_right hα_le hα_pos.le, sq (steadyNSAlpha M 1 f)]

private theorem exists_largeData_witness_subspace {L₀ G₀ : ℝ} (hL₀ : 0 ≤ L₀) (hG₀ : 0 < G₀)
    (hdil : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ u_r : Vh,
      formNorm (velocityL2Form Ω) u_r.1 = L₀ ∧ formNorm (velocityGradForm Ω) u_r.1 = r⁻¹ * G₀) :
    let M := temamConst hb hd1 hd3
    ∃ (f : StrongDual ℝ Vh) (uStar u₀ : Vh), 1 < steadyNSAlpha M 1 f ∧ u₀ ≠ uStar ∧
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) 1
        f.toLinearMap uStar ∧
      (∀ w : Vh, (1 / 2 : ℝ) * formNorm (galerkinGradForm Vh) w ≤
        dualFormNorm (galerkinGradForm Vh)
          (newtonLinearizedForm hb hd1 hd3 Vh 1 uStar w).toLinearMap) ∧
      (let lam₀ := (1 / 2 : ℝ) - 2 * M * steadyNSAlpha M 1 f *
          formNorm (galerkinGradForm Vh) (uStar - u₀);
        0 < lam₀ ∧ (M * steadyNSAlpha M 1 f ^ 2 / lam₀) *
          formNorm (galerkinGradForm Vh) (uStar - u₀) < 1) := by
  intro M; have hA := isInnerProductForm_galerkinGradForm hb Vh
  have hM : 0 < M := temamConst_pos hb hd1 hd3
  refine (exists_abs_temamTrilinearForm_mid_interp hb hd1 hd3).elim
    fun Cmid hC' ↦ hC'.elim fun hCmid hmid ↦ ?_
  let K := Real.sqrt (L₀ * G₀) + 1; have hK : 0 < K := by positivity
  let t := min (1 / 2 : ℝ) (min (M * G₀ / 2) (1 / (2 * Cmid * K)))
  have ht : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_MG : t ≤ M * G₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_mid : t ≤ 1 / (2 * Cmid * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hr0 : 0 < t ^ 4 := pow_pos ht 4
  have hr1 : t ^ 4 ≤ 1 := pow_le_one₀ ht.le (ht_half.trans (by norm_num))
  refine (hdil (t ^ 4) hr0 hr1).elim fun u_r hur ↦ ?_
  let uStar : Vh := (t ^ 3) • u_r
  have huL2 : formNorm (velocityL2Form Ω) uStar.1 = t ^ 3 * L₀ := by
    rw [Submodule.coe_smul_of_tower, formNorm_pos_smul_eq _ (pow_pos ht 3), hur.1]
  have huGrad : formNorm (galerkinGradForm Vh) uStar = G₀ / t := by
    rw [formNorm_pos_smul_eq _ (pow_pos ht 3), formNorm_galerkinGradForm_eq, hur.2]
    field_simp [ht.ne']
  have hprod : Real.sqrt (formNorm (velocityL2Form Ω) uStar.1) *
      Real.sqrt (formNorm (velocityGradForm Ω) uStar.1) = t * Real.sqrt (L₀ * G₀) := by
    rw [huL2, ← formNorm_galerkinGradForm_eq Vh uStar, huGrad, ← Real.sqrt_mul (by positivity),
      show (t ^ 3 * L₀) * (G₀ / t) = t ^ 2 * (L₀ * G₀) by field_simp [ht.ne'],
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  let f := subspaceManufacturedForcing hb hd1 hd3 Vh 1 uStar
  have hα_gt : 1 < steadyNSAlpha M 1 f := by
    have hlo := mul_formNorm_le_dualFormNorm_subspace hb hd1 hd3 Vh zero_le_one uStar
    rw [one_mul, huGrad] at hlo
    have hMlo : 2 ≤ M * (G₀ / t) := by rw [mul_div_assoc', le_div_iff₀ ht]; linarith
    rw [steadyNSAlpha_eq_mul, inv_one, one_pow, mul_one]
    linarith [mul_le_mul_of_nonneg_left hlo hM.le]
  have hnsing (w : Vh) : (1 / 2 : ℝ) * formNorm (galerkinGradForm Vh) w ≤
      dualFormNorm (galerkinGradForm Vh)
        (newtonLinearizedForm hb hd1 hd3 Vh 1 uStar w).toLinearMap := by
    refine mul_formNorm_le_dualFormNorm_of_self hA _ w ?_ (abs_strongDual_apply_le_dualFormNorm
      hb (newtonLinearizedForm hb hd1 hd3 Vh 1 uStar w) w)
    have hm := hmid w.1 uStar.1 w.1
    rw [← galerkinTemamForm_apply (Vh := Vh), ← formNorm_galerkinGradForm_eq Vh w,
      mul_assoc (Cmid * formNorm (galerkinGradForm Vh) w), hprod] at hm
    have hcoef : Cmid * (t * Real.sqrt (L₀ * G₀)) ≤ 1 / 2 := by
      have h1 : Real.sqrt (L₀ * G₀) ≤ K := by dsimp only [K]; linarith
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Cmid * K)).mp ht_mid
      calc Cmid * (t * Real.sqrt (L₀ * G₀)) = Cmid * t * Real.sqrt (L₀ * G₀) := by ring
        _ ≤ Cmid * t * K := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 / 2 := by linarith
    have hb_le : |galerkinTemamForm hb hd1 hd3 Vh w uStar w| ≤
        (1 / 2 : ℝ) * formNorm (galerkinGradForm Vh) w ^ 2 :=
      (hm.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
    have hdiag : (1 / 2 : ℝ) * formNorm (galerkinGradForm Vh) w ^ 2 ≤
        (newtonLinearizedForm hb hd1 hd3 Vh 1 uStar w).toLinearMap w := by
      change (1 / 2 : ℝ) * _ ≤ newtonLinearizedForm hb hd1 hd3 Vh 1 uStar w w
      rw [newtonLinearizedForm_apply, one_mul, ← formNorm_sq hA,
        galerkinTemamForm_self_eq_zero, add_zero]
      linarith [neg_abs_le (galerkinTemamForm hb hd1 hd3 Vh w uStar w)]
    exact hdiag.trans (le_abs_self _)
  let α := steadyNSAlpha M 1 f; have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hgStar : 0 < formNorm (galerkinGradForm Vh) uStar := by rw [huGrad]; exact div_pos hG₀ ht
  let η : ℝ := 1 / (8 * M * α ^ 2 * (G₀ / t))
  have hη : 0 < η := by dsimp only [η]; positivity [div_pos hG₀ ht]
  have hsub := formNorm_sub_one_sub_smul (galerkinGradForm Vh) hη hgStar
  let u₀ : Vh := (1 - η) • uStar
  have he₀ : formNorm (galerkinGradForm Vh) (uStar - u₀) = 1 / (8 * M * α ^ 2) := by
    rw [hsub.2, huGrad]; dsimp only [η]
    have hg_ne : (G₀ / t) ≠ 0 := (div_pos hG₀ ht).ne'; field_simp [hM.ne', hα_pos.ne', hg_ne]
  refine ⟨f, uStar, u₀, hα_gt, hsub.1,
    isWeakSteadyNSSolution_subspaceManufacturedForcing hb hd1 hd3 Vh 1 uStar, hnsing, ?_⟩
  dsimp only; rw [he₀]
  have hprod1 : 2 * M * α * (1 / (8 * M * α ^ 2)) = 1 / (4 * α) := by
    field_simp [hM.ne', hα_pos.ne']; ring
  have hprod2 : M * α ^ 2 * (1 / (8 * M * α ^ 2)) = 1 / 8 := by field_simp [hM.ne', hα_pos.ne']
  have hquarter : 1 / (4 * α) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨by linarith, by rw [div_mul_eq_mul_div, hprod2, div_lt_one (by linarith)]; linarith⟩

private theorem lemma1_counterexample_subspace (hnt : ∃ w : Vh, w ≠ 0) :
    let M := temamConst hb hd1 hd3
    ∃ (ν : ℝ) (f : StrongDual ℝ Vh) (u₀ : Vh) (uSeq uHatSeq : ℕ → Vh),
      0 < ν ∧ steadyNSAlpha M ν f < 1 ∧ uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν
        f.toLinearMap uSeq uHatSeq ∧
      ∀ k : ℕ, ((1 + steadyNSAlpha M ν f * ν⁻¹) / (1 - steadyNSAlpha M ν f)) *
          dualFormNorm (galerkinGradForm Vh) f.toLinearMap <
        formNorm (galerkinGradForm Vh) (uSeq k) := by
  intro M; refine hnt.elim fun w hw ↦ ?_
  have hA := isInnerProductForm_galerkinGradForm hb Vh
  have hM : 0 < M := temamConst_pos hb hd1 hd3
  have hscale := formNorm_smul_eq_of_pos hA hw (by positivity : (0 : ℝ) < 1 / (64 * M))
  let uStar : Vh := ((1 / (64 * M)) / formNorm (galerkinGradForm Vh) w) • w
  have hg : formNorm (galerkinGradForm Vh) uStar = 1 / (64 * M) := hscale.2.2
  have hg_pos : 0 < formNorm (galerkinGradForm Vh) uStar := by rw [hg]; positivity
  let f := subspaceManufacturedForcing hb hd1 hd3 Vh (1 / 4) uStar
  have hsol := isWeakSteadyNSSolution_subspaceManufacturedForcing hb hd1 hd3 Vh (1 / 4) uStar
  have htraj : IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
      (1 / 4) f.toLinearMap (fun _ ↦ uStar) (fun _ ↦ uStar) :=
    isPicardNewtonTrajectory_iff.mpr fun _ ↦ isPicardNewtonStep_iff.mpr
      ⟨isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol,
        isWeakSteadyNSSolution_iff_isNewtonSteadyNSStep_self.mp hsol⟩
  have hF_hi := dualFormNorm_subspaceManufacturedForcing_le hb hd1 hd3 Vh
    (by norm_num : (0 : ℝ) ≤ 1 / 4) uStar
  have hF_le : dualFormNorm (galerkinGradForm Vh) f.toLinearMap ≤
      (17 / 64 : ℝ) * formNorm (galerkinGradForm Vh) uStar := by
    refine hF_hi.trans_eq ?_
    have hMg : M * formNorm (galerkinGradForm Vh) uStar ^ 2 =
        (1 / 64 : ℝ) * formNorm (galerkinGradForm Vh) uStar := by rw [hg]; field_simp [hM.ne']
    rw [hMg]; ring
  have hα_nn : 0 ≤ steadyNSAlpha M (1 / 4) f := steadyNSAlpha_nonneg hM.le (1 / 4) f
  have hα_le : steadyNSAlpha M (1 / 4) f ≤ 17 / 256 := by
    rw [steadyNSAlpha_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hF_le (by positivity : (0 : ℝ) ≤ M * (1 / 4 : ℝ)⁻¹ ^ 2)
    rw [hg] at h1; exact h1.trans_eq (by field_simp [hM.ne']; ring)
  refine ⟨1 / 4, f, uStar, fun _ ↦ uStar, fun _ ↦ uStar, by norm_num, by linarith, rfl, htraj,
    fun _ ↦ ?_⟩
  have hratio : (1 + steadyNSAlpha M (1 / 4) f * (1 / 4 : ℝ)⁻¹) /
      (1 - steadyNSAlpha M (1 / 4) f) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul hratio hF_le (dualFormNorm_nonneg _ _) zero_le_two).trans_lt (by linarith)

private theorem alg_aapn_alpha_le_real {M t gv F α : ℝ} (hM : 0 ≤ M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hα : α = M * (1 : ℝ)⁻¹ ^ 2 * F) (hF : F ≤ 1 * (t ^ 4 * gv) + M * (t ^ 4 * gv) ^ 2) :
    α ≤ (M * gv + M ^ 2 * gv ^ 2) * t ^ 4 := by
  have ht8_4 : (t ^ 4) ^ 2 ≤ t ^ 4 := by
    rw [sq]; exact mul_le_of_le_one_left (pow_nonneg ht0 4) (pow_le_one₀ ht0 ht1)
  have hsq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht8_4 (sq_nonneg gv))
    (sq_nonneg M)
  have hm := mul_le_mul_of_nonneg_left hF hM
  rw [hα, inv_one, one_pow, mul_one]; linarith

private theorem alg_aapn_counterexample_subspace [CompleteSpace Vh]
    (hpos : ∃ w v₀ : Vh, 0 < galerkinTemamForm hb hd1 hd3 Vh w w v₀) :
    let M := temamConst hb hd1 hd3
    ∃ (f : StrongDual ℝ Vh) (uStar u₀ : Vh), uStar ≠ 0 ∧ steadyNSAlpha M 1 f < 1 ∧
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) 1
        f.toLinearMap uStar ∧
      (let uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f u₀;
        let uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f uTilde;
        let w₁ := uTilde - u₀; let w₂ := uTildeTilde - uTilde;
        let α_lit := galerkinGradForm Vh uTildeTilde (uTildeTilde - uTilde) /
          formNorm (galerkinGradForm Vh) (uTildeTilde - uTilde) ^ 2;
        uTildeTilde ≠ uTilde ∧
          formNorm (galerkinGradForm Vh) w₂ <
            formNorm (galerkinGradForm Vh) ((1 - α_lit) • w₂ + α_lit • w₁) ∧
          ¬ IsAndersonMinimizer (galerkinGradForm Vh) ![w₂, w₁] ![1 - α_lit, α_lit]) := by
  intro M; have hA := isInnerProductForm_galerkinGradForm hb Vh
  have hM : 0 < M := temamConst_pos hb hd1 hd3
  have hbBound := abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh
  refine hpos.elim fun w hw' ↦ hw'.elim fun v₀ hBpos ↦ ?_
  let ℓ : StrongDual ℝ Vh := subspaceTemamTrilinL hb hd1 hd3 Vh w v₀
  refine (aapn_step3_abstract_counterexample hA (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh)
    (galerkinTemamForm_skew hb hd1 hd3 Vh) hM hbBound hBpos
    (fun z ↦ subspaceTemamTrilinL_apply hb hd1 hd3 Vh w v₀ z)
    (abs_strongDual_apply_le_dualFormNorm hb ℓ)).elim fun t ht' ↦
      ht'.elim fun ht ht0 ↦ ht0.elim fun ht1 ht2 ↦ ht2.elim fun hCα4 ht3 ↦
        ht3.elim fun hv_ne hmain ↦ ?_
  let uStar : Vh := (t ^ 4) • v₀; let u₀ : Vh := t • w
  let f := subspaceManufacturedForcing hb hd1 hd3 Vh 1 uStar
  have hsol := isWeakSteadyNSSolution_subspaceManufacturedForcing hb hd1 hd3 Vh 1 uStar
  have hF_bd := dualFormNorm_subspaceManufacturedForcing_le hb hd1 hd3 Vh zero_le_one uStar
  rw [formNorm_pos_smul_eq _ (pow_pos ht 4)] at hF_bd
  have hα_le := alg_aapn_alpha_le_real hM.le ht.le ht1 (steadyNSAlpha_eq_mul M 1 f) hF_bd
  let uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f u₀
  let uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f uTilde
  let w₁ : Vh := uTilde - u₀; let w₂ : Vh := uTildeTilde - uTilde
  let α_lit := galerkinGradForm Vh uTildeTilde w₂ / formNorm (galerkinGradForm Vh) w₂ ^ 2
  let wComb : Vh := (1 - α_lit) • w₂ + α_lit • w₁
  have hstep1 (v : Vh) : galerkinGradForm Vh uTilde v +
      galerkinTemamForm hb hd1 hd3 Vh u₀ uTilde v =
        galerkinGradForm Vh uStar v + galerkinTemamForm hb hd1 hd3 Vh uStar uStar v := by
    linarith [subspaceOseenPicardMap_spec hb hd1 hd3 Vh zero_lt_one f u₀ v, hsol v]
  have hstep2 := (formNorm_sub_subspaceOseenPicardMap_le hb hd1 hd3 Vh zero_lt_one hM.le hbBound
    hsol uTilde).trans (mul_le_mul_of_nonneg_right hα_le (formNorm_nonneg _ _))
  have hm := hmain uStar u₀ uTilde uTildeTilde w₁ w₂ wComb α_lit rfl rfl rfl rfl rfl rfl
    hstep1 hstep2
  exact ⟨f, uStar, u₀, smul_ne_zero (pow_ne_zero 4 ht.ne') hv_ne,
    hα_le.trans_lt (hCα4.trans_lt (by norm_num)), hsol, hm.1, hm.2,
    not_isAndersonMinimizer_pair_of_lt rfl hm.2⟩

private theorem exists_smallData_convergence_subspace [CompleteSpace Vh]
    (hnt : ∃ w : Vh, w ≠ 0) :
    let M := temamConst hb hd1 hd3
    ∃ (ν : ℝ) (f : StrongDual ℝ Vh) (uStar : Vh) (uSeq uHatSeq : ℕ → Vh),
      0 < ν ∧ uStar ≠ 0 ∧ 0 < steadyNSAlpha M ν f ∧ steadyNSAlpha M ν f ≤ 682 / 1000 ∧
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν
        f.toLinearMap uStar ∧
      uSeq 0 = 0 ∧
      IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν
        f.toLinearMap uSeq uHatSeq ∧
      (∀ k : ℕ, formNorm (galerkinGradForm Vh) (uStar - uSeq (k + 1)) ≤
        smallDataQuadRate M ν f * formNorm (galerkinGradForm Vh) (uStar - uSeq k) ^ 2) ∧
      Tendsto uSeq atTop (𝓝 uStar) := by
  intro M
  have hM := (temamConst_pos hb hd1 hd3).le
  have hbB := abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh
  refine (exists_smallData_witness_subspace hb hd1 hd3 Vh hnt).elim
    fun ν h1 ↦ h1.elim fun f h2 ↦ h2.elim fun uStar h3 ↦ h3.elim fun u₀ h4 ↦ ?_
  have hν := h4.1; have hu_ne := h4.2.1; have hu₀ := h4.2.2.1
  have hα_pos := h4.2.2.2.1; have hα_682 := h4.2.2.2.2.1
  have hsol := h4.2.2.2.2.2.1
  have hconv := picardNewton_zero_init_convergence_of_alpha_le_682 hb hd1 hd3 Vh hν hM hbB
    hα_682 hsol
  refine hconv.elim fun hα hrest ↦ ?_
  have hquad := (picardNewton_quadratic_convergence_of_alpha_lt_one hb hd1 hd3 Vh hν hM hbB hα
    hsol hrest.1).1
  exact ⟨ν, f, uStar, picardNewtonSeq hb hd1 hd3 Vh hν hM hbB f hα 0,
    picardHalfStepSeq hb hd1 hd3 Vh hν hM hbB f hα 0, hν, hu_ne, hα_pos, hα_682, hsol,
    picardNewtonSeq_zero hb hd1 hd3 Vh hν hM hbB f hα 0,
    isPicardNewtonTrajectory_picardNewtonSeq hb hd1 hd3 Vh hν hM hbB f hα 0, hquad,
    hrest.2.2⟩

private theorem exists_largeData_convergence_subspace [CompleteSpace Vh] {L₀ G₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hG₀ : 0 < G₀)
    (hdil : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ u_r : Vh,
      formNorm (velocityL2Form Ω) u_r.1 = L₀ ∧ formNorm (velocityGradForm Ω) u_r.1 = r⁻¹ * G₀) :
    let M := temamConst hb hd1 hd3
    ∃ (f : StrongDual ℝ Vh) (uStar u₀ : Vh) (uSeq uHatSeq : ℕ → Vh),
      1 < steadyNSAlpha M 1 f ∧ u₀ ≠ uStar ∧
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) 1
        f.toLinearMap uStar ∧
      IsNonsingularSteadyNSSolution hb hd1 hd3 Vh 1 uStar (1 / 2) ∧
      0 < nonsingularLambda M 1 (1 / 2) f uStar u₀ ∧
      (M * steadyNSAlpha M 1 f ^ 2 / nonsingularLambda M 1 (1 / 2) f uStar u₀) *
        formNorm (galerkinGradForm Vh) (uStar - u₀) < 1 ∧
      uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) 1
        f.toLinearMap uSeq uHatSeq ∧
      Tendsto uSeq atTop (𝓝 uStar) := by
  intro M
  have hM := (temamConst_pos hb hd1 hd3).le
  have hbB := abs_galerkinTemamForm_le_temamConst hb hd1 hd3 Vh
  refine (exists_largeData_witness_subspace hb hd1 hd3 Vh hL₀ hG₀ hdil).elim
    fun f h1 ↦ h1.elim fun uStar h2 ↦ h2.elim fun u₀ h3 ↦ ?_
  have hns : IsNonsingularSteadyNSSolution hb hd1 hd3 Vh 1 uStar (1 / 2) :=
    (isNonsingularSteadyNSSolution_iff hb hd1 hd3 Vh).mpr ⟨by norm_num, h3.2.2.2.1⟩
  have hlam' : 0 < nonsingularLambda M 1 (1 / 2) f uStar u₀ := by
    rw [nonsingularLambda_def]; exact h3.2.2.2.2.1
  have hq' : (M * steadyNSAlpha M 1 f ^ 2 / nonsingularLambda M 1 (1 / 2) f uStar u₀) *
      formNorm (galerkinGradForm Vh) (uStar - u₀) < 1 := by
    rw [nonsingularLambda_def]; exact h3.2.2.2.2.2
  refine (existsUnique_picardNewtonTrajectory_quadratic_of_nonsingular hb hd1 hd3 Vh zero_lt_one
    hM hbB f h3.2.2.1 hns hlam' hq').elim fun uSeq h4 ↦ h4.elim fun uHatSeq h5 ↦ ?_
  exact ⟨f, uStar, u₀, uSeq, uHatSeq, h3.1, h3.2.1, h3.2.2.1, hns, hlam', hq', h5.1, h5.2.1,
    h5.2.2.2.2.2.2.2.2⟩

private theorem alg_aapn_literal_vs_residual_subspace [CompleteSpace Vh]
    (hpos : ∃ w v₀ : Vh, 0 < galerkinTemamForm hb hd1 hd3 Vh w w v₀) :
    let M := temamConst hb hd1 hd3
    ∃ (f : StrongDual ℝ Vh) (uStar u₀ : Vh), uStar ≠ 0 ∧ steadyNSAlpha M 1 f < 1 ∧
      IsWeakSteadyNSSolution (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) 1
        f.toLinearMap uStar ∧
      (let uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f u₀;
        let uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f uTilde;
        let w₁ := uTilde - u₀; let w₂ := uTildeTilde - uTilde;
        let α_lit := algAAPNLiteralWeight Vh uTilde uTildeTilde;
        let α_aa := aaPicardWeight Vh u₀ uTilde uTildeTilde;
        uTildeTilde ≠ uTilde ∧
          formNorm (galerkinGradForm Vh) ((1 - α_aa) • w₂ + α_aa • w₁) ≤
            formNorm (galerkinGradForm Vh) w₂ ∧
          formNorm (galerkinGradForm Vh) w₂ <
            formNorm (galerkinGradForm Vh) ((1 - α_lit) • w₂ + α_lit • w₁) ∧
          IsAndersonMinimizer (galerkinGradForm Vh) ![w₂, w₁] ![1 - α_aa, α_aa] ∧
          ¬ IsAndersonMinimizer (galerkinGradForm Vh) ![w₂, w₁] ![1 - α_lit, α_lit]) := by
  intro M
  refine (alg_aapn_counterexample_subspace hb hd1 hd3 Vh hpos).elim
    fun f h1 ↦ h1.elim fun uStar h2 ↦ h2.elim fun u₀ h3 ↦ ?_
  let uTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f u₀
  let uTildeTilde := subspaceOseenPicardMap hb hd1 hd3 Vh zero_lt_one f uTilde
  refine ⟨f, uStar, u₀, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1,
    formNorm_aaPicardWeight_residual_le hb Vh u₀ uTilde uTildeTilde, ?_,
    isAndersonMinimizer_aaPicardWeight hb Vh u₀ uTilde uTildeTilde, ?_⟩
  · have hgt := h3.2.2.2.2.1
    rwa [← algAAPNLiteralWeight_def Vh uTilde uTildeTilde] at hgt
  · have hnot := h3.2.2.2.2.2
    rwa [← algAAPNLiteralWeight_def Vh uTilde uTildeTilde] at hnot

end SubspaceConstructions

section PublicExports

/-- Manufactured continuous linear forcing
$f = \nu (\nabla u^*, \nabla \cdot) + b^*(u^*, u^*, \cdot)$ on `solenoidalH10Submodule ballTwo`
making $u^*$ an exact weak steady Navier--Stokes solution at viscosity $\nu$. -/
def manufacturedForcing (ν : ℝ) (uStar : solenoidalH10Submodule ballTwo) :
    StrongDual ℝ (solenoidalH10Submodule ballTwo) :=
  ν • subspaceGradBilinL (solenoidalH10Submodule ballTwo) uStar +
    subspaceTemamTrilinL isBounded_ballTwo (by omega) (by omega)
      (solenoidalH10Submodule ballTwo) uStar uStar
/-- Definitional formula unfolding `manufacturedForcing`. -/
theorem manufacturedForcing_def (ν : ℝ) (uStar : solenoidalH10Submodule ballTwo) :
    manufacturedForcing ν uStar =
      ν • subspaceGradBilinL (solenoidalH10Submodule ballTwo) uStar +
        subspaceTemamTrilinL isBounded_ballTwo (by omega) (by omega)
          (solenoidalH10Submodule ballTwo) uStar uStar := by rfl
/-- Evaluation formula for `manufacturedForcing`. -/
@[simp, grind =]
theorem manufacturedForcing_apply (ν : ℝ) (uStar v : solenoidalH10Submodule ballTwo) :
    manufacturedForcing ν uStar v =
      ν * galerkinGradForm (solenoidalH10Submodule ballTwo) uStar v +
        galerkinTemamForm isBounded_ballTwo (by omega) (by omega)
          (solenoidalH10Submodule ballTwo) uStar uStar v :=
  subspaceManufacturedForcing_apply isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) ν uStar v
/-- Every $u^* \in V(B(0, 1))$ is a weak steady Navier--Stokes solution for
`manufacturedForcing ν uStar`. -/
theorem isWeakSteadyNSSolution_manufacturedForcing (ν : ℝ)
    (uStar : solenoidalH10Submodule ballTwo) :
    IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule ballTwo))
      (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) (solenoidalH10Submodule ballTwo))
      ν (manufacturedForcing ν uStar).toLinearMap uStar :=
  isWeakSteadyNSSolution_subspaceManufacturedForcing isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) ν uStar
/-- Lower dual-norm bound $\nu \|\nabla u^*\| \le \|\mathrm{manufacturedForcing}(\nu, u^*)\|_{V'}$
for $\nu \ge 0$, obtained by testing on $u^*$ and applying skew-symmetry. -/
theorem mul_formNorm_le_dualFormNorm_manufacturedForcing {ν : ℝ} (hν : 0 ≤ ν)
    (uStar : solenoidalH10Submodule ballTwo) :
    ν * formNorm (galerkinGradForm (solenoidalH10Submodule ballTwo)) uStar ≤
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule ballTwo))
        (manufacturedForcing ν uStar).toLinearMap :=
  mul_formNorm_le_dualFormNorm_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) hν uStar
/-- Upper dual-norm bound $\|\mathrm{manufacturedForcing}(\nu, u^*)\|_{V'} \le
\nu \|\nabla u^*\| + M \|\nabla u^*\|^2$ for $\nu \ge 0$. -/
theorem dualFormNorm_manufacturedForcing_le {ν : ℝ} (hν : 0 ≤ ν)
    (uStar : solenoidalH10Submodule ballTwo) :
    dualFormNorm (galerkinGradForm (solenoidalH10Submodule ballTwo))
        (manufacturedForcing ν uStar).toLinearMap ≤
      ν * formNorm (galerkinGradForm (solenoidalH10Submodule ballTwo)) uStar +
        temamConst isBounded_ballTwo (by omega) (by omega) *
          formNorm (galerkinGradForm (solenoidalH10Submodule ballTwo)) uStar ^ 2 :=
  dualFormNorm_subspaceManufacturedForcing_le isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) hν uStar

/-- Small-data intended-domain joint non-vacuity witness on `solenoidalH10Submodule ballTwo`:
there exist $\nu > 0$, forcing $f \in V'$, nonzero weak steady Navier--Stokes solution $u^* \in V$,
and $u_0 = 0$ satisfying $0 < \alpha \le 0.682$ and
$\frac{M \nu^{-1} \alpha^2}{1 - \alpha} \|\nabla(u^* - u_0)\| < 1$. -/
theorem exists_smallData_intended_witness_ballTwo :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (ν : ℝ) (f : StrongDual ℝ V) (uStar u₀ : V),
      0 < ν ∧ uStar ≠ 0 ∧ u₀ = 0 ∧ 0 < steadyNSAlpha M ν f ∧ steadyNSAlpha M ν f ≤ 682 / 1000 ∧
      IsWeakSteadyNSSolution (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) ν f.toLinearMap uStar ∧
      (M * ν⁻¹ * steadyNSAlpha M ν f ^ 2 / (1 - steadyNSAlpha M ν f)) *
        formNorm (galerkinGradForm V) (uStar - u₀) < 1 :=
  exists_smallData_witness_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) nontrivial_solenoidal_ballTwo

/-- End-to-end small-data quadratic-convergence witness on `solenoidalH10Submodule ballTwo`:
there exist $\nu > 0$, forcing $f \in V'$, nonzero weak steady Navier--Stokes solution $u^* \in V$,
and Picard--Newton sequences starting at $u_0 = 0$ with $0 < \alpha \le 0.682$ converging
quadratically to $u^*$ in $V$. -/
theorem exists_smallData_picardNewton_convergence_ballTwo :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (ν : ℝ) (f : StrongDual ℝ V) (uStar : V) (uSeq uHatSeq : ℕ → V),
      0 < ν ∧ uStar ≠ 0 ∧ 0 < steadyNSAlpha M ν f ∧ steadyNSAlpha M ν f ≤ 682 / 1000 ∧
      IsWeakSteadyNSSolution (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) ν f.toLinearMap uStar ∧
      uSeq 0 = 0 ∧
      IsPicardNewtonTrajectory (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) ν f.toLinearMap
        uSeq uHatSeq ∧
      (∀ k : ℕ, formNorm (galerkinGradForm V) (uStar - uSeq (k + 1)) ≤
        smallDataQuadRate M ν f * formNorm (galerkinGradForm V) (uStar - uSeq k) ^ 2) ∧
      Tendsto uSeq atTop (𝓝 uStar) :=
  exists_smallData_convergence_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) nontrivial_solenoidal_ballTwo

/-- Large-data ($\alpha > 1$) nonsingular intended-domain joint non-vacuity witness on
`solenoidalH10Submodule ballTwo`: at $\nu = 1$, there exist $f \in V'$, weak steady solution
$u^* \in V$, and $u_0 \in V$ ($u_0 \neq u^*$) satisfying $1 < \alpha$, nonsingularity with
$\delta = 1/2$, and positive contraction margin $\lambda_0 > 0$, $q_0 < 1$. -/
theorem exists_largeData_nonsingular_witness_ballTwo :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (f : StrongDual ℝ V) (uStar u₀ : V), 1 < steadyNSAlpha M 1 f ∧ u₀ ≠ uStar ∧
      IsWeakSteadyNSSolution (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) 1 f.toLinearMap uStar ∧
      (∀ w : V, (1 / 2 : ℝ) * formNorm (galerkinGradForm V) w ≤
        dualFormNorm (galerkinGradForm V)
          (newtonLinearizedForm isBounded_ballTwo (by omega) (by omega) V 1 uStar w).toLinearMap) ∧
      (let lam₀ := (1 / 2 : ℝ) - 2 * M * steadyNSAlpha M 1 f *
          formNorm (galerkinGradForm V) (uStar - u₀);
        0 < lam₀ ∧ (M * steadyNSAlpha M 1 f ^ 2 / lam₀) *
          formNorm (galerkinGradForm V) (uStar - u₀) < 1) := by
  refine exists_curlTestVec_ballTwo_temam_pos.elim fun _ hψ' ↦ hψ'.elim fun ψ hψ_pos ↦ ?_
  have hψ_ne : (curlTestVec ψ).1 ≠ 0 := fun h0 ↦ by
    have hsub : curlTestVec ψ = 0 := Subtype.ext h0
    rw [hsub, map_zero] at hψ_pos; exact lt_irrefl 0 hψ_pos
  exact exists_largeData_witness_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) (formNorm_nonneg _ (curlTestVec ψ).1)
    ((formNorm_pos_iff (isInnerProductForm_velocityGradForm isBounded_ballTwo)).mpr hψ_ne)
    fun _ hr0 hr1 ↦ exists_curlTestVec_dilate_ballTwo ψ hr0 hr1

/-- End-to-end large-data ($\alpha > 1$) nonsingular quadratic-convergence witness on
`solenoidalH10Submodule ballTwo`: at $\nu = 1$, there exist $f \in V'$, nonsingular weak steady
Navier--Stokes solution $u^* \in V$ (`IsNonsingularSteadyNSSolution` with $\delta = 1/2$), initial
guess $u_0 \neq u^*$ in the local basin with $1 < \alpha$, and unique Picard--Newton sequences
converging quadratically to $u^*$ in $V$. -/
theorem exists_largeData_picardNewton_convergence_ballTwo :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (f : StrongDual ℝ V) (uStar u₀ : V) (uSeq uHatSeq : ℕ → V),
      1 < steadyNSAlpha M 1 f ∧ u₀ ≠ uStar ∧
      IsWeakSteadyNSSolution (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) 1 f.toLinearMap uStar ∧
      IsNonsingularSteadyNSSolution isBounded_ballTwo (by omega) (by omega) V 1 uStar (1 / 2) ∧
      0 < nonsingularLambda M 1 (1 / 2) f uStar u₀ ∧
      (M * steadyNSAlpha M 1 f ^ 2 / nonsingularLambda M 1 (1 / 2) f uStar u₀) *
        formNorm (galerkinGradForm V) (uStar - u₀) < 1 ∧
      uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) 1 f.toLinearMap
        uSeq uHatSeq ∧
      Tendsto uSeq atTop (𝓝 uStar) := by
  refine exists_curlTestVec_ballTwo_temam_pos.elim fun _ hψ' ↦ hψ'.elim fun ψ hψ_pos ↦ ?_
  have hψ_ne : (curlTestVec ψ).1 ≠ 0 := fun h0 ↦ by
    have hsub : curlTestVec ψ = 0 := Subtype.ext h0
    rw [hsub, map_zero] at hψ_pos; exact lt_irrefl 0 hψ_pos
  exact exists_largeData_convergence_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) (formNorm_nonneg _ (curlTestVec ψ).1)
    ((formNorm_pos_iff (isInnerProductForm_velocityGradForm isBounded_ballTwo)).mpr hψ_ne)
    fun _ hr0 hr1 ↦ exists_curlTestVec_dilate_ballTwo ψ hr0 hr1

/-- Counterexample on $V(B(0, 1))$ showing that for $\nu = 1/4 > 0$ and $\alpha < 1$, a valid
Picard--Newton trajectory violates the $\nu^{-1}$-omitted upper bound
$\|\nabla u_k\| \le \frac{1 + \alpha \nu^{-1}}{1 - \alpha} \|f\|_{V'}$ for every
$k \in \mathbb{N}$. -/
theorem lemma1_paper_bound_counterexample :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (ν : ℝ) (f : StrongDual ℝ V) (u₀ : V) (uSeq uHatSeq : ℕ → V),
      0 < ν ∧ steadyNSAlpha M ν f < 1 ∧ uSeq 0 = u₀ ∧
      IsPicardNewtonTrajectory (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) ν f.toLinearMap
        uSeq uHatSeq ∧
      ∀ k : ℕ, ((1 + steadyNSAlpha M ν f * ν⁻¹) / (1 - steadyNSAlpha M ν f)) *
          dualFormNorm (galerkinGradForm V) f.toLinearMap <
        formNorm (galerkinGradForm V) (uSeq k) :=
  lemma1_counterexample_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) nontrivial_solenoidal_ballTwo

/-- Counterexample on $V(B(0, 1))$ at $\nu = 1$ ($\alpha < 1$) showing that the iterate-based
mixing weight $\alpha_{\mathrm{lit}}$ strictly increases the gradient residual norm and fails
`IsAndersonMinimizer` on two consecutive Oseen--Picard stages with
$\tilde{\tilde u} \neq \tilde u$. -/
theorem alg_aapn_step3_literal_counterexample :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (f : StrongDual ℝ V) (uStar u₀ : V), uStar ≠ 0 ∧ steadyNSAlpha M 1 f < 1 ∧
      IsWeakSteadyNSSolution (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) 1 f.toLinearMap uStar ∧
      (let uTilde := subspaceOseenPicardMap isBounded_ballTwo (by omega) (by omega) V
          zero_lt_one f u₀;
        let uTildeTilde := subspaceOseenPicardMap isBounded_ballTwo (by omega) (by omega) V
          zero_lt_one f uTilde;
        let w₁ := uTilde - u₀; let w₂ := uTildeTilde - uTilde;
        let α_lit := galerkinGradForm V uTildeTilde (uTildeTilde - uTilde) /
          formNorm (galerkinGradForm V) (uTildeTilde - uTilde) ^ 2;
        uTildeTilde ≠ uTilde ∧
          formNorm (galerkinGradForm V) w₂ <
            formNorm (galerkinGradForm V) ((1 - α_lit) • w₂ + α_lit • w₁) ∧
          ¬ IsAndersonMinimizer (galerkinGradForm V) ![w₂, w₁] ![1 - α_lit, α_lit]) :=
  alg_aapn_counterexample_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) exists_solenoidal_ballTwo_temam_pos

/-- Direct comparison of `algAAPNLiteralWeight` and `aaPicardWeight` on $V(B(0, 1))$: there exist
$f \in V'$, nonzero weak steady solution $u^* \in V$ ($\alpha < 1$), and $u_0 \in V$ such that
$\tilde{\tilde u} \neq \tilde u$, `algAAPNLiteralWeight` strictly increases the stage-residual
gradient norm and fails `IsAndersonMinimizer`, while `aaPicardWeight` satisfies
`IsAndersonMinimizer` and contracts the stage-residual gradient norm. -/
theorem alg_aapn_step3_literal_vs_residual_ballTwo :
    let V := solenoidalH10Submodule ballTwo
    let M := temamConst isBounded_ballTwo (by omega) (by omega)
    ∃ (f : StrongDual ℝ V) (uStar u₀ : V), uStar ≠ 0 ∧ steadyNSAlpha M 1 f < 1 ∧
      IsWeakSteadyNSSolution (galerkinGradForm V)
        (galerkinTemamForm isBounded_ballTwo (by omega) (by omega) V) 1 f.toLinearMap uStar ∧
      (let uTilde := subspaceOseenPicardMap isBounded_ballTwo (by omega) (by omega) V
          zero_lt_one f u₀;
        let uTildeTilde := subspaceOseenPicardMap isBounded_ballTwo (by omega) (by omega) V
          zero_lt_one f uTilde;
        let w₁ := uTilde - u₀; let w₂ := uTildeTilde - uTilde;
        let α_lit := algAAPNLiteralWeight V uTilde uTildeTilde;
        let α_aa := aaPicardWeight V u₀ uTilde uTildeTilde;
        uTildeTilde ≠ uTilde ∧
          formNorm (galerkinGradForm V) ((1 - α_aa) • w₂ + α_aa • w₁) ≤
            formNorm (galerkinGradForm V) w₂ ∧
          formNorm (galerkinGradForm V) w₂ <
            formNorm (galerkinGradForm V) ((1 - α_lit) • w₂ + α_lit • w₁) ∧
          IsAndersonMinimizer (galerkinGradForm V) ![w₂, w₁] ![1 - α_aa, α_aa] ∧
          ¬ IsAndersonMinimizer (galerkinGradForm V) ![w₂, w₁] ![1 - α_lit, α_lit]) :=
  alg_aapn_literal_vs_residual_subspace isBounded_ballTwo (by omega) (by omega)
    (solenoidalH10Submodule ballTwo) exists_solenoidal_ballTwo_temam_pos

end PublicExports

end Papers.arxiv_2402_12304
