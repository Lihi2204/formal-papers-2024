module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v4), https://arxiv.org/abs/2401.00310v4, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Modified Newton's Method under the Kantorovich Condition

This module formalizes the Banach-space modified Newton's method
$$x_{k+1} = x_k - L_0^{-1} f(x_k)$$
with fixed initial Fréchet derivative $L_0 = Df(x_0)$, together with its scalar majorant sequence
$$s_0 = 0, \qquad s_{k+1} = \frac{K}{2} s_k^2 + \eta,$$
convergence to `kantorovichLimit f x₀` under `HasKantorovichConditionOn`, and the
geometric error rate estimate
$$\|x_k - x_\star\| \le \frac{\eta}{h} \left(1 - \sqrt{1 - 2h}\right)^{k+1}, \qquad h = K\eta,$$
used in Theorem 3.4 (equations (3.2) and (3.19)) of Zuyev and Benner (`arXiv:2401.00310v4`).
All results are proved under standard Lean axioms.
-/

public section

open Filter PaperLib.Optimization Set Topology

namespace Papers.arxiv_2401_00310

/-! ### Modified Newton Step and Iteration -/

section ModifiedNewtonDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The *modified Newton step map* $G(x) = x - L_0^{-1} f(x)$ with frozen derivative $L_0$. -/
noncomputable def modifiedNewtonStep (L₀ : E ≃L[ℝ] F) (f : E → F) (x : E) : E :=
  x - L₀.symm (f x)

/-- Defining formula of `modifiedNewtonStep`. -/
theorem modifiedNewtonStep_def (L₀ : E ≃L[ℝ] F) (f : E → F) (x : E) :
    modifiedNewtonStep L₀ f x = x - L₀.symm (f x) := by rfl

/-- Every zero of `f` is a fixed point of `modifiedNewtonStep L₀ f`. -/
theorem modifiedNewtonStep_of_eq_zero {L₀ : E ≃L[ℝ] F} {f : E → F} {x : E} (hx : f x = 0) :
    modifiedNewtonStep L₀ f x = x := by
  simp [modifiedNewtonStep_def, hx]

/-- The *modified Newton iterate sequence* $x_k = G^{[k]}(x_0)$ starting from $x_0 \in E$. -/
noncomputable def modifiedNewtonIter (L₀ : E ≃L[ℝ] F) (f : E → F) (x₀ : E) : ℕ → E :=
  fun k ↦ (modifiedNewtonStep L₀ f)^[k] x₀

/-- Defining formula of `modifiedNewtonIter` as iterated `modifiedNewtonStep`. -/
theorem modifiedNewtonIter_def (L₀ : E ≃L[ℝ] F) (f : E → F) (x₀ : E) (k : ℕ) :
    modifiedNewtonIter L₀ f x₀ k = (modifiedNewtonStep L₀ f)^[k] x₀ := by rfl

/-- Base case `k = 0` of `modifiedNewtonIter`. -/
@[simp] theorem modifiedNewtonIter_zero (L₀ : E ≃L[ℝ] F) (f : E → F) (x₀ : E) :
    modifiedNewtonIter L₀ f x₀ 0 = x₀ := by rfl

/-- One-step recursion identity for `modifiedNewtonIter`. -/
theorem modifiedNewtonIter_succ (L₀ : E ≃L[ℝ] F) (f : E → F) (x₀ : E) (k : ℕ) :
    modifiedNewtonIter L₀ f x₀ (k + 1) =
      modifiedNewtonStep L₀ f (modifiedNewtonIter L₀ f x₀ k) :=
  Function.iterate_succ_apply' (modifiedNewtonStep L₀ f) k x₀

end ModifiedNewtonDefs

/-! ### Scalar Modified Kantorovich Majorant Sequence -/

section ScalarMajorant

/-- The *scalar modified Kantorovich majorant sequence* defined recursively by $s_0 = 0$ and
$s_{k+1} = \frac{K}{2} s_k^2 + \eta$. -/
noncomputable def modifiedMajorantSeq (η K : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => K / 2 * (modifiedMajorantSeq η K k) ^ 2 + η

/-- Base case `k = 0` of `modifiedMajorantSeq`. -/
@[simp] theorem modifiedMajorantSeq_zero (η K : ℝ) : modifiedMajorantSeq η K 0 = 0 := by rfl

/-- One-step recursion identity for `modifiedMajorantSeq`. -/
theorem modifiedMajorantSeq_succ (η K : ℝ) (k : ℕ) :
    modifiedMajorantSeq η K (k + 1) = K / 2 * (modifiedMajorantSeq η K k) ^ 2 + η := by rfl

/-- Every term of `modifiedMajorantSeq η K` is nonnegative when `0 ≤ η` and `0 < K`. -/
theorem modifiedMajorantSeq_nonneg {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) (k : ℕ) :
    0 ≤ modifiedMajorantSeq η K k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
    rw [modifiedMajorantSeq_succ]
    positivity

private lemma smallerRoot_fixed_point {η K : ℝ} (hK : 0 < K) (hh : K * η ≤ 1 / 2) :
    K / 2 * (kantorovichSmallerRoot η K) ^ 2 + η = kantorovichSmallerRoot η K := by
  have hroot := kantorovichMajorant_smallerRoot hK hh
  rw [kantorovichMajorant_def] at hroot
  linarith

/-- Every term of `modifiedMajorantSeq η K` is bounded above by the smaller Kantorovich root
$t_\star(\eta, K)$. -/
theorem modifiedMajorantSeq_le_smallerRoot {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) (k : ℕ) :
    modifiedMajorantSeq η K k ≤ kantorovichSmallerRoot η K := by
  induction k with
  | zero =>
    rw [modifiedMajorantSeq_zero]
    exact hη.trans (eta_le_kantorovichSmallerRoot hη hK hh)
  | succ k ih =>
    rw [modifiedMajorantSeq_succ, ← smallerRoot_fixed_point hK hh]
    have hsq : (modifiedMajorantSeq η K k) ^ 2 ≤ (kantorovichSmallerRoot η K) ^ 2 :=
      pow_le_pow_left₀ (modifiedMajorantSeq_nonneg hη hK k) ih 2
    nlinarith

/-- Stepwise monotonicity of `modifiedMajorantSeq η K`. -/
theorem modifiedMajorantSeq_le_succ {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) (k : ℕ) :
    modifiedMajorantSeq η K k ≤ modifiedMajorantSeq η K (k + 1) := by
  induction k with
  | zero =>
    simp [modifiedMajorantSeq_succ, hη]
  | succ k ih =>
    rw [modifiedMajorantSeq_succ, modifiedMajorantSeq_succ]
    have hsq : (modifiedMajorantSeq η K k) ^ 2 ≤ (modifiedMajorantSeq η K (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (modifiedMajorantSeq_nonneg hη hK k) ih 2
    nlinarith

/-- The scalar modified majorant sequence `modifiedMajorantSeq η K` is monotone increasing. -/
theorem monotone_modifiedMajorantSeq {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K) :
    Monotone (modifiedMajorantSeq η K) :=
  monotone_nat_of_le_succ (modifiedMajorantSeq_le_succ hη hK)

/-- The scalar modified majorant sequence converges to `kantorovichSmallerRoot η K` for
all $K \eta \le 1/2$ (including the critical case $K \eta = 1/2$). -/
theorem tendsto_modifiedMajorantSeq {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) :
    Tendsto (modifiedMajorantSeq η K) atTop (𝓝 (kantorovichSmallerRoot η K)) := by
  have hmono := monotone_modifiedMajorantSeq hη hK
  have hbdd : BddAbove (Set.range (modifiedMajorantSeq η K)) :=
    ⟨kantorovichSmallerRoot η K, by
      rintro _ ⟨k, rfl⟩
      exact modifiedMajorantSeq_le_smallerRoot hη hK hh k⟩
  set L := ⨆ k, modifiedMajorantSeq η K k
  have htend : Tendsto (modifiedMajorantSeq η K) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono hbdd
  have hL_le : L ≤ kantorovichSmallerRoot η K :=
    ciSup_le (modifiedMajorantSeq_le_smallerRoot hη hK hh)
  have htend_succ : Tendsto (fun k ↦ modifiedMajorantSeq η K (k + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have htend_rhs :
      Tendsto (fun k ↦ K / 2 * (modifiedMajorantSeq η K k) ^ 2 + η)
        atTop (𝓝 (K / 2 * L ^ 2 + η)) :=
    ((htend.pow 2).const_mul (K / 2)).add_const η
  have hL_eq : L = K / 2 * L ^ 2 + η :=
    tendsto_nhds_unique htend_succ (by simpa only [modifiedMajorantSeq_succ] using htend_rhs)
  have hmaj_zero : kantorovichMajorant η K L = 0 := by
    rw [kantorovichMajorant_def]
    linarith
  rw [kantorovichMajorant_eq_mul_sub_roots hK hh L] at hmaj_zero
  have hK2 : K / 2 ≠ 0 := by positivity
  have hmul : (L - kantorovichSmallerRoot η K) *
      (L - kantorovichLargerRoot η K) = 0 := by
    rcases mul_eq_zero.mp hmaj_zero with h1 | h2
    · rcases mul_eq_zero.mp h1 with hK0 | hroot1
      · exact absurd hK0 hK2
      · simp [hroot1]
    · simp [h2]
  have hroots_le : kantorovichSmallerRoot η K ≤ kantorovichLargerRoot η K := by
    rw [kantorovichSmallerRoot_def, kantorovichLargerRoot_def]
    have hsqrt : 0 ≤ Real.sqrt (1 - 2 * K * η) := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  have hL_star : L = kantorovichSmallerRoot η K := by
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · have hL_large : L = kantorovichLargerRoot η K := by linarith
      linarith
  rwa [hL_star] at htend

/-- Exact geometric remainder bound for the scalar modified majorant sequence:
$t_\star(\eta, K) - s_k \le \frac{(1 - \sqrt{1 - 2 K \eta})^{k+1}}{K}$. -/
theorem kantorovichSmallerRoot_sub_modifiedMajorantSeq_le {η K : ℝ} (hη : 0 ≤ η) (hK : 0 < K)
    (hh : K * η ≤ 1 / 2) (k : ℕ) :
    kantorovichSmallerRoot η K - modifiedMajorantSeq η K k ≤
      (1 - Real.sqrt (1 - 2 * K * η)) ^ (k + 1) / K := by
  have hq_eq : K * kantorovichSmallerRoot η K = 1 - Real.sqrt (1 - 2 * K * η) := by
    rw [kantorovichSmallerRoot_def]
    field_simp [hK.ne']
  have hq_nonneg : 0 ≤ 1 - Real.sqrt (1 - 2 * K * η) := by
    rw [← hq_eq]
    have hroot_nonneg : 0 ≤ kantorovichSmallerRoot η K :=
      hη.trans (eta_le_kantorovichSmallerRoot hη hK hh)
    exact mul_nonneg hK.le hroot_nonneg
  induction k with
  | zero =>
    rw [modifiedMajorantSeq_zero, sub_zero, pow_one, kantorovichSmallerRoot_def]
  | succ k ih =>
    have hle := modifiedMajorantSeq_le_smallerRoot hη hK hh k
    have hdiff_eq : kantorovichSmallerRoot η K - modifiedMajorantSeq η K (k + 1) =
        K / 2 * (kantorovichSmallerRoot η K + modifiedMajorantSeq η K k) *
          (kantorovichSmallerRoot η K - modifiedMajorantSeq η K k) := by
      have hfp := smallerRoot_fixed_point hK hh
      rw [modifiedMajorantSeq_succ]
      linarith [show K / 2 * (kantorovichSmallerRoot η K + modifiedMajorantSeq η K k) *
          (kantorovichSmallerRoot η K - modifiedMajorantSeq η K k) =
        K / 2 * (kantorovichSmallerRoot η K) ^ 2 -
          K / 2 * (modifiedMajorantSeq η K k) ^ 2 by ring]
    have hstep1 : kantorovichSmallerRoot η K - modifiedMajorantSeq η K (k + 1) ≤
        (K * kantorovichSmallerRoot η K) *
          (kantorovichSmallerRoot η K - modifiedMajorantSeq η K k) := by
      rw [hdiff_eq]
      have hsum : kantorovichSmallerRoot η K + modifiedMajorantSeq η K k ≤
          2 * kantorovichSmallerRoot η K := by linarith
      have hsub_nonneg : 0 ≤ kantorovichSmallerRoot η K - modifiedMajorantSeq η K k :=
        sub_nonneg.mpr hle
      have hfactor : K / 2 * (kantorovichSmallerRoot η K + modifiedMajorantSeq η K k) ≤
          K * kantorovichSmallerRoot η K := by nlinarith
      exact mul_le_mul_of_nonneg_right hfactor hsub_nonneg
    calc kantorovichSmallerRoot η K - modifiedMajorantSeq η K (k + 1)
        ≤ (1 - Real.sqrt (1 - 2 * K * η)) *
            (kantorovichSmallerRoot η K - modifiedMajorantSeq η K k) := by
          rwa [hq_eq] at hstep1
      _ ≤ (1 - Real.sqrt (1 - 2 * K * η)) *
            ((1 - Real.sqrt (1 - 2 * K * η)) ^ (k + 1) / K) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = (1 - Real.sqrt (1 - 2 * K * η)) ^ (k + 1 + 1) / K := by
          rw [pow_succ']
          ring

/-- Algebraic rewrite of the geometric bound into the `(η / (K * η))` form when `0 < K * η`. -/
theorem geom_bound_eq_paper_form {η K : ℝ} (hh_pos : 0 < K * η) (k : ℕ) :
    (1 - Real.sqrt (1 - 2 * K * η)) ^ (k + 1) / K =
      (η / (K * η)) * (1 - Real.sqrt (1 - 2 * (K * η))) ^ (k + 1) := by
  have hK_ne : K ≠ 0 := left_ne_zero_of_mul hh_pos.ne'
  have hη_ne : η ≠ 0 := right_ne_zero_of_mul hh_pos.ne'
  have hmul : 2 * K * η = 2 * (K * η) := by ring
  rw [hmul]
  field_simp [hK_ne, hη_ne]

end ScalarMajorant

/-! ### Banach-Space Modified Newton Convergence Theorem -/

section BanachConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Segment Lipschitz bound for the modified Newton step $G(x) = x - L_0^{-1} f(x)$ on `D`:
$$\|G(y) - G(x)\| \le \frac{K}{2} (\|x - x_0\| + \|y - x_0\|) \|y - x\|.$$ -/
theorem norm_modifiedNewtonStep_sub_le {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ}
    {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖modifiedNewtonStep L₀ f y - modifiedNewtonStep L₀ f x‖ ≤
      K / 2 * (‖x - x₀‖ + ‖y - x₀‖) * ‖y - x‖ := by
  let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • x + t • y := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]
      abel
    rw [hcomb]
    exact hf.convex hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hG_fderiv : ∀ z ∈ D, HasFDerivAt (modifiedNewtonStep L₀ f)
      ((L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x₀ - fderiv ℝ f z)) z := fun z hz ↦ by
    have hsub : HasFDerivAt (fun w ↦ w - L₀.symm (f w))
        (ContinuousLinearMap.id ℝ E - (L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f z)) z :=
      (hasFDerivAt_id z).sub
        ((L₀.symm : F →L[ℝ] E).hasFDerivAt.comp z (hf.differentiableAt hz).hasFDerivAt)
    have hclm : ContinuousLinearMap.id ℝ E - (L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f z) =
        (L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x₀ - fderiv ℝ f z) := by
      ext w
      simp [hf.fderiv_init]
    have hfun : modifiedNewtonStep L₀ f = fun w ↦ w - L₀.symm (f w) := by
      funext w
      exact modifiedNewtonStep_def L₀ f w
    rw [hfun, ← hclm]
    exact hsub
  let φ : ℝ → E := fun t ↦ modifiedNewtonStep L₀ f (γ t) - modifiedNewtonStep L₀ f x
  let φ' : ℝ → E := fun t ↦
    ((L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x₀ - fderiv ℝ f (γ t))) v
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    ((hG_fderiv (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)).sub_const _
  let B : ℝ → ℝ := fun t ↦
    K * ((t - t ^ 2 / 2) * ‖x - x₀‖ + (t ^ 2 / 2) * ‖y - x₀‖) * ‖v‖
  let B' : ℝ → ℝ := fun t ↦ K * ((1 - t) * ‖x - x₀‖ + t * ‖y - x₀‖) * ‖v‖
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - s ^ 2 / 2) * ‖x - x₀‖) ((1 - t) * ‖x - x₀‖) t :=
      ((hasDerivAt_id t).sub ht2).mul_const ‖x - x₀‖
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ‖y - x₀‖) (t * ‖y - x₀‖) t :=
      ht2.mul_const ‖y - x₀‖
    exact ((h1.add h2).const_mul K).mul_const ‖v‖
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    have hmem := hγ_mem t (Set.Ico_subset_Icc_self ht)
    have hop := hf.norm_comp_fderiv_sub_le hmem hf.init_mem
    have hnorm_φ' : ‖φ' t‖ ≤ K * ‖γ t - x₀‖ * ‖v‖ := by
      have h1 := ((L₀.symm : F →L[ℝ] E).comp (fderiv ℝ f x₀ - fderiv ℝ f (γ t))).le_opNorm v
      have h2 := mul_le_mul_of_nonneg_right hop (norm_nonneg v)
      rw [norm_sub_rev x₀ (γ t)] at h2
      exact h1.trans h2
    have hγ_sub : γ t - x₀ = (1 - t) • (x - x₀) + t • (y - x₀) := by
      simp only [γ, v, smul_sub, sub_smul, one_smul]
      abel
    have hγ_norm : ‖γ t - x₀‖ ≤ (1 - t) * ‖x - x₀‖ + t * ‖y - x₀‖ := by
      rw [hγ_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
        Real.norm_of_nonneg ht.1]
    have hK_nonneg : 0 ≤ K := hf.lip_pos.le
    have h3 : K * ‖γ t - x₀‖ * ‖v‖ ≤ B' t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_norm hK_nonneg) (norm_nonneg v)
    exact hnorm_φ'.trans h3
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, B, γ])
    hB_deriv
    hbound
    (Set.right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = modifiedNewtonStep L₀ f y - modifiedNewtonStep L₀ f x := by
    simp [φ, γ, v]
  have hB1 : B 1 = K / 2 * (‖x - x₀‖ + ‖y - x₀‖) * ‖y - x‖ := by
    simp only [B, v]
    ring
  rwa [hφ1, hB1] at hle

private lemma modifiedNewtonIter_majorant_ind {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ}
    {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖modifiedNewtonIter L₀ f x₀ k - x₀‖ ≤ modifiedMajorantSeq η K k ∧
      ‖modifiedNewtonIter L₀ f x₀ (k + 1) - modifiedNewtonIter L₀ f x₀ k‖ ≤
        modifiedMajorantSeq η K (k + 1) - modifiedMajorantSeq η K k := by
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [modifiedNewtonIter_succ, modifiedNewtonIter_zero, modifiedNewtonStep_def,
      modifiedMajorantSeq_succ, modifiedMajorantSeq_zero]
    have hsub : x₀ - L₀.symm (f x₀) - x₀ = -L₀.symm (f x₀) := by abel
    rw [hsub, norm_neg]
    simpa using hf.norm_symm_apply_init_le
  | succ k ih =>
    rcases ih with ⟨hdist_k, hstep_k⟩
    set xk := modifiedNewtonIter L₀ f x₀ k
    set xk1 := modifiedNewtonIter L₀ f x₀ (k + 1)
    have hdist_succ : ‖xk1 - x₀‖ ≤ modifiedMajorantSeq η K (k + 1) := by
      have htri : ‖xk1 - x₀‖ ≤ ‖xk1 - xk‖ + ‖xk - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (xk1 - xk) (xk - x₀)
      linarith
    have hxk_mem : xk ∈ D := hf.closedBall_subset <| Metric.mem_closedBall.mpr <|
      (dist_eq_norm xk x₀).trans_le <| hdist_k.trans <|
        modifiedMajorantSeq_le_smallerRoot hf.eta_nonneg hf.lip_pos hf.mul_le_half k
    have hxk1_mem : xk1 ∈ D := hf.closedBall_subset <| Metric.mem_closedBall.mpr <|
      (dist_eq_norm xk1 x₀).trans_le <| hdist_succ.trans <|
        modifiedMajorantSeq_le_smallerRoot hf.eta_nonneg hf.lip_pos hf.mul_le_half (k + 1)
    refine ⟨hdist_succ, ?_⟩
    have hseg : ‖modifiedNewtonIter L₀ f x₀ (k + 2) - xk1‖ ≤
        K / 2 * (‖xk - x₀‖ + ‖xk1 - x₀‖) * ‖xk1 - xk‖ := by
      have hstep2 : modifiedNewtonIter L₀ f x₀ (k + 2) = modifiedNewtonStep L₀ f xk1 :=
        modifiedNewtonIter_succ L₀ f x₀ (k + 1)
      have hstep1 : xk1 = modifiedNewtonStep L₀ f xk := modifiedNewtonIter_succ L₀ f x₀ k
      have hsub : modifiedNewtonIter L₀ f x₀ (k + 2) - xk1 =
          modifiedNewtonStep L₀ f xk1 - modifiedNewtonStep L₀ f xk := by
        rw [hstep2, ← hstep1]
      rw [hsub]
      exact norm_modifiedNewtonStep_sub_le hf hxk_mem hxk1_mem
    have hK2 : 0 ≤ K / 2 := by linarith [hf.lip_pos]
    have hsum_nonneg : 0 ≤ modifiedMajorantSeq η K k + modifiedMajorantSeq η K (k + 1) :=
      add_nonneg (modifiedMajorantSeq_nonneg hf.eta_nonneg hf.lip_pos k)
        (modifiedMajorantSeq_nonneg hf.eta_nonneg hf.lip_pos (k + 1))
    have hprod : K / 2 * (‖xk - x₀‖ + ‖xk1 - x₀‖) * ‖xk1 - xk‖ ≤
        K / 2 * (modifiedMajorantSeq η K k + modifiedMajorantSeq η K (k + 1)) *
          (modifiedMajorantSeq η K (k + 1) - modifiedMajorantSeq η K k) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add hdist_k hdist_succ) hK2)
        hstep_k
        (norm_nonneg _)
        (mul_nonneg hK2 hsum_nonneg)
    refine (hseg.trans hprod).trans_eq ?_
    rw [modifiedMajorantSeq_succ η K (k + 1), modifiedMajorantSeq_succ η K k]
    ring

/-- Distance bound from the initial point for the modified Newton iterates:
$\|x_k - x_0\| \le s_k$. -/
theorem norm_modifiedNewtonIter_sub_init_le {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ}
    {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖modifiedNewtonIter L₀ f x₀ k - x₀‖ ≤ modifiedMajorantSeq η K k :=
  (modifiedNewtonIter_majorant_ind hf k).1

/-- Stepwise majorization for the modified Newton iterates:
$\|x_{k+1} - x_k\| \le s_{k+1} - s_k$. -/
theorem norm_modifiedNewtonIter_succ_sub_le {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ}
    {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖modifiedNewtonIter L₀ f x₀ (k + 1) - modifiedNewtonIter L₀ f x₀ k‖ ≤
      modifiedMajorantSeq η K (k + 1) - modifiedMajorantSeq η K k :=
  (modifiedNewtonIter_majorant_ind hf k).2

/-- Every modified Newton iterate stays in the Kantorovich closed ball
$\overline{B}(x_0, t_\star(\eta, K))$. -/
theorem modifiedNewtonIter_mem_closedBall {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F} {η K : ℝ}
    {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    modifiedNewtonIter L₀ f x₀ k ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K) :=
  Metric.mem_closedBall.mpr <| (dist_eq_norm _ _).trans_le <|
    (norm_modifiedNewtonIter_sub_init_le hf k).trans <|
      modifiedMajorantSeq_le_smallerRoot hf.eta_nonneg hf.lip_pos hf.mul_le_half k

private lemma exists_tendsto_modifiedNewtonIter [CompleteSpace E] {D : Set E} {x₀ : E}
    {L₀ : E ≃L[ℝ] F} {η K : ℝ} {f : E → F}
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    ∃ x_bar : E,
      Tendsto (modifiedNewtonIter L₀ f x₀) atTop (𝓝 x_bar) ∧
      ∀ k : ℕ, ‖modifiedNewtonIter L₀ f x₀ k - x_bar‖ ≤
        kantorovichSmallerRoot η K - modifiedMajorantSeq η K k := by
  have hdist : ∀ k m : ℕ,
      ‖modifiedNewtonIter L₀ f x₀ (k + m) - modifiedNewtonIter L₀ f x₀ k‖ ≤
        modifiedMajorantSeq η K (k + m) - modifiedMajorantSeq η K k := fun k m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := norm_modifiedNewtonIter_succ_sub_le hf (k + m)
      have htri : ‖modifiedNewtonIter L₀ f x₀ (k + (m + 1)) - modifiedNewtonIter L₀ f x₀ k‖ ≤
          ‖modifiedNewtonIter L₀ f x₀ (k + m + 1) - modifiedNewtonIter L₀ f x₀ (k + m)‖ +
            ‖modifiedNewtonIter L₀ f x₀ (k + m) - modifiedNewtonIter L₀ f x₀ k‖ := by
        rw [← Nat.add_assoc]
        simpa [sub_add_sub_cancel] using norm_add_le
          (modifiedNewtonIter L₀ f x₀ (k + m + 1) - modifiedNewtonIter L₀ f x₀ (k + m))
          (modifiedNewtonIter L₀ f x₀ (k + m) - modifiedNewtonIter L₀ f x₀ k)
      rw [← Nat.add_assoc] at htri ⊢
      linarith
  have htend_s := tendsto_modifiedMajorantSeq hf.eta_nonneg hf.lip_pos hf.mul_le_half
  have hcauchy_s : CauchySeq (modifiedMajorantSeq η K) := htend_s.cauchySeq
  have hcauchy_x : CauchySeq (modifiedNewtonIter L₀ f x₀) := by
    rw [Metric.cauchySeq_iff] at hcauchy_s ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_s ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hle : n ≤ m generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hle)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact ((dist_eq_norm _ _).trans_le ((hdist n d).trans
      (by rw [Real.dist_eq]; exact le_abs_self _))).trans_lt (hN (n + d) hm n hn)
  obtain ⟨x_bar, hx_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  refine ⟨x_bar, hx_tend, fun k ↦ ?_⟩
  have hx_shift : Tendsto
      (fun m ↦ ‖modifiedNewtonIter L₀ f x₀ (k + m) - modifiedNewtonIter L₀ f x₀ k‖)
      atTop (𝓝 ‖x_bar - modifiedNewtonIter L₀ f x₀ k‖) := by
    have h1 := ((tendsto_add_atTop_iff_nat k).mpr hx_tend).congr fun m ↦
      congrArg (modifiedNewtonIter L₀ f x₀) (Nat.add_comm m k)
    simpa only [dist_eq_norm] using h1.dist (tendsto_const_nhds (x := modifiedNewtonIter L₀ f x₀ k))
  have hs_shift := (((tendsto_add_atTop_iff_nat k).mpr htend_s).congr fun m ↦
    congrArg (modifiedMajorantSeq η K) (Nat.add_comm m k)).sub_const (modifiedMajorantSeq η K k)
  rw [norm_sub_rev]
  exact le_of_tendsto_of_tendsto hx_shift hs_shift (Eventually.of_forall (hdist k))

private lemma limit_eq_kantorovichLimit [CompleteSpace E] {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F}
    {η K : ℝ} {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f)
    {x_bar : E} (hx_tend : Tendsto (modifiedNewtonIter L₀ f x₀) atTop (𝓝 x_bar))
    (hbound0 : ‖x₀ - x_bar‖ ≤ kantorovichSmallerRoot η K) :
    x_bar = kantorovichLimit f x₀ := by
  have hx_ball : x_bar ∈ Metric.closedBall x₀ (kantorovichSmallerRoot η K) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hbound0
  have hx_mem : x_bar ∈ D := hf.closedBall_subset hx_ball
  have hcont_G : ContinuousAt (modifiedNewtonStep L₀ f) x_bar :=
    continuousAt_id.sub
      (L₀.symm.continuous.continuousAt.comp (hf.differentiableAt hx_mem).continuousAt)
  have htend_succ : Tendsto (fun k ↦ modifiedNewtonIter L₀ f x₀ (k + 1)) atTop (𝓝 x_bar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx_tend
  have htend_G : Tendsto (fun k ↦ modifiedNewtonStep L₀ f (modifiedNewtonIter L₀ f x₀ k))
      atTop (𝓝 (modifiedNewtonStep L₀ f x_bar)) :=
    hcont_G.tendsto.comp hx_tend
  have hfix : x_bar = modifiedNewtonStep L₀ f x_bar :=
    tendsto_nhds_unique htend_succ (by simpa only [modifiedNewtonIter_succ] using htend_G)
  rw [modifiedNewtonStep_def] at hfix
  have hL0_zero : L₀.symm (f x_bar) = 0 := by
    have hsub : x_bar - L₀.symm (f x_bar) = x_bar := hfix.symm
    have hzero : L₀.symm (f x_bar) = x_bar - x_bar := by
      calc L₀.symm (f x_bar) = x_bar - (x_bar - L₀.symm (f x_bar)) := by abel
        _ = x_bar - x_bar := by rw [hsub]
    simpa using hzero
  have hfx_bar : f x_bar = 0 := by
    have := congrArg L₀ hL0_zero
    simpa using this
  rcases lt_or_eq_of_le hf.mul_le_half with hlt | heq
  · have hsqrt_pos : 0 < Real.sqrt (1 - 2 * K * η) := Real.sqrt_pos.mpr (by linarith)
    have hlt_root : kantorovichSmallerRoot η K < kantorovichLargerRoot η K := by
      rw [kantorovichSmallerRoot_def, kantorovichLargerRoot_def]
      exact div_lt_div_of_pos_right (by linarith) hf.lip_pos
    have hx_lt : ‖x_bar - x₀‖ < kantorovichLargerRoot η K := by
      rw [norm_sub_rev]
      exact hbound0.trans_lt hlt_root
    exact hf.eq_kantorovichLimit_of_apply_eq_zero hx_mem hfx_bar hx_lt
  · exact hf.eq_kantorovichLimit_of_mem_closedBall_of_mul_eq_half heq hx_ball hfx_bar

/-- **Banach-space modified Newton convergence theorem**: under
`HasKantorovichConditionOn D x₀ L₀ η K f` in a real Banach space `E`, the modified Newton
iterates converge to `kantorovichLimit f x₀` (for both $K\eta < 1/2$ and $K\eta = 1/2$). -/
theorem tendsto_modifiedNewtonIter [CompleteSpace E] {D : Set E} {x₀ : E} {L₀ : E ≃L[ℝ] F}
    {η K : ℝ} {f : E → F} (hf : HasKantorovichConditionOn D x₀ L₀ η K f) :
    Tendsto (modifiedNewtonIter L₀ f x₀) atTop (𝓝 (kantorovichLimit f x₀)) := by
  obtain ⟨x_bar, hx_tend, hbound⟩ := exists_tendsto_modifiedNewtonIter hf
  have hbound0 : ‖x₀ - x_bar‖ ≤ kantorovichSmallerRoot η K := by
    simpa using hbound 0
  rwa [limit_eq_kantorovichLimit hf hx_tend hbound0] at hx_tend

/-- Sharp scalar majorant error bound for the modified Newton iterates:
$\|x_k - x_\star\| \le t_\star(\eta, K) - s_k$. -/
theorem norm_modifiedNewtonIter_sub_kantorovichLimit_le [CompleteSpace E] {D : Set E} {x₀ : E}
    {L₀ : E ≃L[ℝ] F} {η K : ℝ} {f : E → F}
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖modifiedNewtonIter L₀ f x₀ k - kantorovichLimit f x₀‖ ≤
      kantorovichSmallerRoot η K - modifiedMajorantSeq η K k := by
  obtain ⟨x_bar, hx_tend, hbound⟩ := exists_tendsto_modifiedNewtonIter hf
  have hbound0 : ‖x₀ - x_bar‖ ≤ kantorovichSmallerRoot η K := by
    simpa using hbound 0
  rw [← limit_eq_kantorovichLimit hf hx_tend hbound0]
  exact hbound k

/-- Geometric error rate estimate for the modified Newton iterates:
$\|x_k - x_\star\| \le \frac{(1 - \sqrt{1 - 2 K \eta})^{k+1}}{K}$. -/
theorem norm_modifiedNewtonIter_sub_kantorovichLimit_le_geom [CompleteSpace E] {D : Set E} {x₀ : E}
    {L₀ : E ≃L[ℝ] F} {η K : ℝ} {f : E → F}
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (k : ℕ) :
    ‖modifiedNewtonIter L₀ f x₀ k - kantorovichLimit f x₀‖ ≤
      (1 - Real.sqrt (1 - 2 * K * η)) ^ (k + 1) / K :=
  (norm_modifiedNewtonIter_sub_kantorovichLimit_le hf k).trans
    (kantorovichSmallerRoot_sub_modifiedMajorantSeq_le hf.eta_nonneg hf.lip_pos hf.mul_le_half k)

/-- Geometric error rate estimate for the modified Newton iterates in terms of $h = K \eta > 0$:
$\|x_k - x_\star\| \le \frac{\eta}{h} (1 - \sqrt{1 - 2h})^{k+1}$. -/
theorem norm_modifiedNewtonIter_sub_kantorovichLimit_le_paper [CompleteSpace E] {D : Set E} {x₀ : E}
    {L₀ : E ≃L[ℝ] F} {η K : ℝ} {f : E → F}
    (hf : HasKantorovichConditionOn D x₀ L₀ η K f) (hh_pos : 0 < K * η) (k : ℕ) :
    ‖modifiedNewtonIter L₀ f x₀ k - kantorovichLimit f x₀‖ ≤
      (η / (K * η)) * (1 - Real.sqrt (1 - 2 * (K * η))) ^ (k + 1) :=
  (norm_modifiedNewtonIter_sub_kantorovichLimit_le_geom hf k).trans_eq
    (geom_bound_eq_paper_form hh_pos k)

end BanachConvergence

end Papers.arxiv_2401_00310
