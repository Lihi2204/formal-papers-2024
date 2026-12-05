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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2402_03314.StreamlineDiffusion1D

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Discrepancy Counterexamples

Compiling counterexamples on canonical spaces for the mathematical discrepancies in
Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».th_ap_PG_counterexample`: `ℝ²` (`ℓ²` vs `ℓ¹`) counterexample for
  Theorem 3.2 (`\label{th:ap-PG}` / `\label{eq:Approx-Disc}`, `AA-ResultsOnFE4CR.tex`, L576–610),
  showing both that `‖I - T_h‖ ≠ ‖T_h‖` (`2 ≠ 1`) and that `\eqref{eq:Approx-Disc}` fails when
  `‖·‖_{*,h}` is not induced by an inner product.
* `Papers.«arxiv-2402.03314».pg_linearSystem_printed_counterexample`: `n = 2`, `ε = 1`, `f = 1`
  counterexample showing the printed linear system `\eqref{1d-PG-ls}` (`L960–962`, with
  `2h / 3` instead of `2 / 3`) does not match `\eqref{PG4model-h}`.
* `Papers.«arxiv-2402.03314».sd_error_estimate_general_eps_counterexample`: counterexample on
  `H²(0, 1) ∩ H¹₀(0, 1)` (`n = 2`, `u(x) = x(1 - x)`) showing `\eqref{eq:EE-sd}` (`L1023–1025`)
  cannot hold with an `ε`-independent constant `c_{sd}` across all `ε > 0`.

Note: the fourth discrepancy, the extra `1 / n` factor in the middle display of `\label{weekN}`
(`L1158`), is proved in `Papers.«arxiv-2402.03314».weekN_middle_prefactor_counterexample` inside
`Papers/arxiv-2402.03314/LinearStability1D.lean`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

private lemma err_dirichletSeminorm_smul (c : ℝ) (u : H10Unit) :
    dirichletSeminorm (c • u) = |c| * dirichletSeminorm u := by
  rw [dirichletSeminorm_def, dirichletSeminorm_def, Submodule.coe_smul,
    ← TauCeti.W1p.gradientL_apply, map_smul, norm_smul, Real.norm_eq_abs,
    TauCeti.W1p.gradientL_apply]

private lemma err_intervalIntegrable_l2_mul (f g : L2Unit) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h : Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [RCLike.inner_apply, mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f g
  exact h

/-! ### 1. Non-Hilbert Counterexample for Theorem 3.2 (`\label{th:ap-PG}`, L576–610) -/

private lemma err_euclid_le_l1 (q : EuclideanSpace ℝ (Fin 2)) :
    ‖q‖ ≤ ‖WithLp.toLp 1 (fun i : Fin 2 ↦ q i)‖ := by
  have hnorm2 : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hnorm1 : ‖WithLp.toLp 1 (fun i : Fin 2 ↦ q i)‖ = |q 0| + |q 1| := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have hsq : ‖q‖ ^ 2 ≤ ‖WithLp.toLp 1 (fun i : Fin 2 ↦ q i)‖ ^ 2 := by
    rw [hnorm2, hnorm1]
    nlinarith [sq_abs (q 0), sq_abs (q 1), abs_nonneg (q 0), abs_nonneg (q 1)]
  nlinarith [norm_nonneg q, norm_nonneg (WithLp.toLp 1 (fun i : Fin 2 ↦ q i))]

/-- Canonical linear equivalence `ℓ²(ℝ²) ≃ₗ[ℝ] ℓ¹(ℝ²)` used in `th_ap_PG_counterexample`. -/
def errL2ToL1 :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun q := WithLp.toLp 1 (fun i ↦ q i)
  invFun y := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ y i)
  left_inv q := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

theorem errL2ToL1_apply (q : EuclideanSpace ℝ (Fin 2)) :
    errL2ToL1 q = WithLp.toLp 1 (fun i ↦ q i) := by rfl

private def errProjL1LM :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun y := WithLp.toLp 1 ![y 0 + y 1, 0]
  map_add' x y := by
    ext i
    fin_cases i
    · change (WithLp.toLp 1 ![(x + y) 0 + (x + y) 1, (0 : ℝ)]).ofLp 0 =
        (WithLp.toLp 1 ![x 0 + x 1, (0 : ℝ)] + WithLp.toLp 1 ![y 0 + y 1, (0 : ℝ)]).ofLp 0
      rw [PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      change (x + y).ofLp 0 + (x + y).ofLp 1 = (x.ofLp 0 + x.ofLp 1) + (y.ofLp 0 + y.ofLp 1)
      rw [PiLp.add_apply, PiLp.add_apply]; ring
    · change (WithLp.toLp 1 ![(x + y) 0 + (x + y) 1, (0 : ℝ)]).ofLp 1 =
        (WithLp.toLp 1 ![x 0 + x 1, (0 : ℝ)] + WithLp.toLp 1 ![y 0 + y 1, (0 : ℝ)]).ofLp 1
      rw [PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      norm_num
  map_smul' c x := by
    ext i
    fin_cases i
    · change (WithLp.toLp 1 ![(c • x) 0 + (c • x) 1, (0 : ℝ)]).ofLp 0 =
        (c • WithLp.toLp 1 ![x 0 + x 1, (0 : ℝ)]).ofLp 0
      rw [PiLp.smul_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      change (c • x).ofLp 0 + (c • x).ofLp 1 = c • (x.ofLp 0 + x.ofLp 1)
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    · change (WithLp.toLp 1 ![(c • x) 0 + (c • x) 1, (0 : ℝ)]).ofLp 1 =
        (c • WithLp.toLp 1 ![x 0 + x 1, (0 : ℝ)]).ofLp 1
      rw [PiLp.smul_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      change (0 : ℝ) = c • (0 : ℝ); simp

/-- Rank-one oblique projector `T_h(y₀, y₁) = (y₀ + y₁, 0)` on `ℓ¹(ℝ²)` used in
`th_ap_PG_counterexample`. -/
def errProjL1 :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  LinearMap.mkContinuous errProjL1LM 1 fun y ↦ by
    change ‖WithLp.toLp 1 ![y 0 + y 1, (0 : ℝ)]‖ ≤ 1 * ‖y‖
    have h1 : ‖WithLp.toLp 1 ![y 0 + y 1, (0 : ℝ)]‖ = |y 0 + y 1| := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have h2 : ‖y‖ = |y 0| + |y 1| := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    rw [one_mul, h1, h2]
    exact abs_add_le (y 0) (y 1)

theorem errProjL1_apply (y : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    errProjL1 y = WithLp.toLp 1 ![y 0 + y 1, 0] := by rfl

/-- **Counterexample for Theorem 3.2 (`\label{th:ap-PG}` / `\label{eq:Approx-Disc}`, `L576–610`)**:
with `V = Q_* = ℓ²(ℝ²)`, `‖·‖_{*,h} = ‖·‖_{ℓ¹(ℝ²)}`, `b(v, q) = ⟪v, q⟫_ℝ`,
`M_h = span {(1, 0)}`, and `V_h = span {(1, 1)}`, all continuity, inf–sup (`M = m = 1`, `c₀ = 1`,
`m_h = 1 / √2`), and nondegeneracy assumptions hold, yet the idempotent PG projector `T_h` on
`(ℝ², ‖·‖₁)` satisfies `T_h² = T_h`, `‖T_h‖ = 1`, `‖I - T_h‖ = 2 ≠ ‖T_h‖`, and at `u = (0, 1)`
with discrete solution `u_h = (1, 0)`,
`‖u - u_h‖₁ = 2 > √2 = c₀ (M / m_h) ⨅_{p_h ∈ M_h} ‖u - p_h‖₁`. -/
theorem th_ap_PG_counterexample :
    let V := EuclideanSpace ℝ (Fin 2)
    let Qh := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
    let e : V ≃ₗ[ℝ] Qh := errL2ToL1
    let b : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    let mVec : V := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let vVec : V := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let M_h : Submodule ℝ V := Submodule.span ℝ {mVec}
    let V_h : Submodule ℝ V := Submodule.span ℝ {vVec}
    let T_h : Qh →L[ℝ] Qh := errProjL1
    let u : V := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    let u_h : V := mVec
    (∀ v q : V, |b v q| ≤ 1 * ‖v‖ * ‖q‖) ∧
      b.flip.SatisfiesInfSupWith 1 ∧
      (∀ v : V, ‖v‖ ≤ 1 * ‖e v‖) ∧
      Nontrivial M_h ∧
      (∀ q_h ∈ M_h, ∀ C : ℝ, 0 ≤ C → (∀ v_h ∈ V_h, |b v_h q_h| ≤ C * ‖v_h‖) →
        (1 / Real.sqrt 2) * ‖e q_h‖ ≤ C) ∧
      (∀ v_h ∈ V_h, (∀ q_h ∈ M_h, b v_h q_h = 0) → v_h = 0) ∧
      (T_h.comp T_h = T_h) ∧
      (∀ z : V, (∃ w_h ∈ M_h, (∀ v_h ∈ V_h, b v_h w_h = b v_h z) ∧ T_h (e z) = e w_h)) ∧
      ‖T_h‖ = 1 ∧
      ‖ContinuousLinearMap.id ℝ Qh - T_h‖ = 2 ∧
      u_h ∈ M_h ∧
      (∀ v_h ∈ V_h, b v_h u_h = b v_h u) ∧
      ‖e (u - u_h)‖ = 2 ∧
      (⨅ p_h : M_h, ‖e (u - p_h.1)‖) = 1 ∧
      ¬ (‖e (u - u_h)‖ ≤ 1 * (1 / (1 / Real.sqrt 2)) * ⨅ p_h : M_h, ‖e (u - p_h.1)‖) := by
  dsimp only
  set V := EuclideanSpace ℝ (Fin 2)
  set Qh := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
  let e : V ≃ₗ[ℝ] Qh := errL2ToL1
  let b : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let mVec : V := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let vVec : V := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  let M_h : Submodule ℝ V := Submodule.span ℝ {mVec}
  let V_h : Submodule ℝ V := Submodule.span ℝ {vVec}
  let T_h : Qh →L[ℝ] Qh := errProjL1
  let u : V := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let u_h : V := mVec
  have hmVec_ne : mVec ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : V ↦ x 0) h
    simp [mVec] at h0
  have hvVec_norm : ‖vVec‖ = Real.sqrt 2 := by
    have hsq : ‖vVec‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have hv0 : vVec.ofLp 0 = 1 := rfl
      have hv1 : vVec.ofLp 1 = 1 := rfl
      rw [hv0, hv1]; norm_num
    nlinarith [norm_nonneg vVec, Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb_eval : ∀ v q : V, b v q = v 0 * q 0 + v 1 * q 1 := fun v q ↦ by
    change ⟪v, q⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial]
    change q.ofLp 0 * v.ofLp 0 + q.ofLp 1 * v.ofLp 1 = v.ofLp 0 * q.ofLp 0 + v.ofLp 1 * q.ofLp 1
    ring
  have he_norm : ∀ v : V, ‖e v‖ = |v 0| + |v 1| := fun v ↦ by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [e, errL2ToL1, Fin.sum_univ_two, Real.norm_eq_abs]
  have hq_norm1 : ∀ y : Qh, ‖y‖ = |y 0| + |y 1| := fun y ↦ by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have hM_sup : ∀ v q : V, |b v q| ≤ 1 * ‖v‖ * ‖q‖ := fun v q ↦ by
    rw [one_mul]; exact abs_real_inner_le_norm v q
  have hm_infsup : b.flip.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun q ↦ ?_⟩
    rw [one_mul]
    by_cases hq : q = 0
    · simp [hq]
    · have hqpos : 0 < ‖q‖ := norm_pos_iff.2 hq
      have hle := (b.flip q).le_opNorm q
      change |⟪q, q⟫_ℝ| ≤ ‖b.flip q‖ * ‖q‖ at hle
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hle
      exact le_of_mul_le_mul_right hle hqpos
  have hc0_cmp : ∀ v : V, ‖v‖ ≤ 1 * ‖e v‖ := fun v ↦ by
    rw [one_mul]; exact err_euclid_le_l1 v
  have hM_nontriv : Nontrivial M_h :=
    ⟨⟨⟨mVec, Submodule.subset_span (Set.mem_singleton mVec)⟩, 0,
      fun h ↦ hmVec_ne (congrArg Subtype.val h)⟩⟩
  have hinf_h : ∀ q_h ∈ M_h, ∀ C : ℝ, 0 ≤ C →
      (∀ v_h ∈ V_h, |b v_h q_h| ≤ C * ‖v_h‖) → (1 / Real.sqrt 2) * ‖e q_h‖ ≤ C := by
    intro q_h hq_h C _ hbnd
    rw [Submodule.mem_span_singleton] at hq_h
    rcases hq_h with ⟨s, rfl⟩
    have htest := hbnd vVec (Submodule.subset_span (Set.mem_singleton vVec))
    have hq_val0 : (s • mVec).ofLp 0 = s := by
      rw [PiLp.smul_apply, smul_eq_mul, show mVec.ofLp 0 = 1 from rfl, mul_one]
    have hq_val1 : (s • mVec).ofLp 1 = 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, show mVec.ofLp 1 = 0 from rfl, mul_zero]
    have hv_val0 : vVec.ofLp 0 = 1 := rfl
    have hv_val1 : vVec.ofLp 1 = 1 := rfl
    rw [hb_eval] at htest
    change |vVec.ofLp 0 * (s • mVec).ofLp 0 + vVec.ofLp 1 * (s • mVec).ofLp 1| ≤
      C * ‖vVec‖ at htest
    rw [hq_val0, hq_val1, hv_val0, hv_val1, one_mul, mul_zero, add_zero, hvVec_norm] at htest
    rw [he_norm]
    change (1 / Real.sqrt 2) * (|(s • mVec).ofLp 0| + |(s • mVec).ofLp 1|) ≤ C
    rw [hq_val0, hq_val1, abs_zero, add_zero, one_div_mul_eq_div,
      div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    exact htest
  have hnd_h : ∀ v_h ∈ V_h, (∀ q_h ∈ M_h, b v_h q_h = 0) → v_h = 0 := by
    intro v_h hv_h hzero
    rw [Submodule.mem_span_singleton] at hv_h
    rcases hv_h with ⟨t, rfl⟩
    have h1 := hzero mVec (Submodule.subset_span (Set.mem_singleton mVec))
    have hm0 : mVec.ofLp 0 = 1 := rfl
    have hm1 : mVec.ofLp 1 = 0 := rfl
    have hv0 : (t • vVec).ofLp 0 = t := by
      rw [PiLp.smul_apply, smul_eq_mul, show vVec.ofLp 0 = 1 from rfl, mul_one]
    have hv1 : (t • vVec).ofLp 1 = t := by
      rw [PiLp.smul_apply, smul_eq_mul, show vVec.ofLp 1 = 1 from rfl, mul_one]
    rw [hb_eval] at h1
    change (t • vVec).ofLp 0 * mVec.ofLp 0 + (t • vVec).ofLp 1 * mVec.ofLp 1 = 0 at h1
    rw [hv0, hv1, hm0, hm1, mul_one, mul_zero, add_zero] at h1
    rw [h1, zero_smul]
  have hT_idem : T_h.comp T_h = T_h := by
    ext y i
    fin_cases i
    · change (errProjL1 (errProjL1 y)).ofLp 0 = (errProjL1 y).ofLp 0
      simp only [errProjL1_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero]
    · change (errProjL1 (errProjL1 y)).ofLp 1 = (errProjL1 y).ofLp 1
      simp only [errProjL1_apply, WithLp.ofLp_toLp, Matrix.cons_val_one]
  have hT_gal : ∀ z : V, ∃ w_h ∈ M_h, (∀ v_h ∈ V_h, b v_h w_h = b v_h z) ∧ T_h (e z) = e w_h := by
    intro z
    refine ⟨(z 0 + z 1) • mVec,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
      fun v_h hv_h ↦ ?_, ?_⟩
    · rw [Submodule.mem_span_singleton] at hv_h
      rcases hv_h with ⟨t, rfl⟩
      rw [hb_eval, hb_eval]
      change (t • vVec).ofLp 0 * ((z.ofLp 0 + z.ofLp 1) • mVec).ofLp 0 +
          (t • vVec).ofLp 1 * ((z.ofLp 0 + z.ofLp 1) • mVec).ofLp 1 =
        (t • vVec).ofLp 0 * z.ofLp 0 + (t • vVec).ofLp 1 * z.ofLp 1
      rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show vVec.ofLp 0 = 1 from rfl, show vVec.ofLp 1 = 1 from rfl,
        show mVec.ofLp 0 = 1 from rfl, show mVec.ofLp 1 = 0 from rfl]
      ring
    · ext i
      fin_cases i
      · change (errProjL1 (errL2ToL1 z)).ofLp 0 = (errL2ToL1 ((z.ofLp 0 + z.ofLp 1) • mVec)).ofLp 0
        rw [errProjL1_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, errL2ToL1_apply,
          errL2ToL1_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
          show mVec.ofLp 0 = 1 from rfl, mul_one]
      · change (errProjL1 (errL2ToL1 z)).ofLp 1 = (errL2ToL1 ((z.ofLp 0 + z.ofLp 1) • mVec)).ofLp 1
        rw [errProjL1_apply, WithLp.ofLp_toLp, Matrix.cons_val_one, errL2ToL1_apply,
          WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, show mVec.ofLp 1 = 0 from rfl, mul_zero]
        rfl
  have hT_norm : ‖T_h‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine T_h.opNorm_le_bound zero_le_one fun y ↦ ?_
      have hy1 : ‖errProjL1 y‖ = |y 0 + y 1| := by
        rw [hq_norm1, errProjL1_apply]
        change |(WithLp.toLp 1 ![y.ofLp 0 + y.ofLp 1, 0]).ofLp 0| +
          |(WithLp.toLp 1 ![y.ofLp 0 + y.ofLp 1, 0]).ofLp 1| = |y.ofLp 0 + y.ofLp 1|
        simp
      rw [one_mul, show T_h = errProjL1 from rfl, hy1, hq_norm1]
      exact abs_add_le _ _
    · let y₀ : Qh := WithLp.toLp 1 ![1, 0]
      have hy₀ : ‖y₀‖ = 1 := by
        rw [hq_norm1]
        change |y₀.ofLp 0| + |y₀.ofLp 1| = 1
        simp [y₀]
      have hTy₀ : ‖T_h y₀‖ = 1 := by
        rw [hq_norm1, show T_h = errProjL1 from rfl, errProjL1_apply]
        change |(WithLp.toLp 1 ![y₀.ofLp 0 + y₀.ofLp 1, 0]).ofLp 0| +
          |(WithLp.toLp 1 ![y₀.ofLp 0 + y₀.ofLp 1, 0]).ofLp 1| = 1
        simp [y₀]
      have hle := T_h.le_opNorm y₀
      rwa [hy₀, mul_one, hTy₀] at hle
  have hIT_norm : ‖ContinuousLinearMap.id ℝ Qh - T_h‖ = 2 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousLinearMap.id ℝ Qh - T_h).opNorm_le_bound (by norm_num) fun y ↦ ?_
      have hid : ‖(ContinuousLinearMap.id ℝ Qh - T_h) y‖ = 2 * |y 1| := by
        rw [hq_norm1]
        have h0 : ((ContinuousLinearMap.id ℝ Qh - T_h) y).ofLp 0 = -y.ofLp 1 := by
          rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
            show T_h = errProjL1 from rfl, errProjL1_apply]
          change y.ofLp 0 - (y.ofLp 0 + y.ofLp 1) = -y.ofLp 1; ring
        have h1 : ((ContinuousLinearMap.id ℝ Qh - T_h) y).ofLp 1 = y.ofLp 1 := by
          rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
            show T_h = errProjL1 from rfl, errProjL1_apply]
          change y.ofLp 1 - 0 = y.ofLp 1; ring
        change |((ContinuousLinearMap.id ℝ Qh - T_h) y).ofLp 0| +
          |((ContinuousLinearMap.id ℝ Qh - T_h) y).ofLp 1| = 2 * |y.ofLp 1|
        rw [h0, h1, abs_neg]; ring
      rw [hid, hq_norm1]
      linarith [abs_nonneg (y 0)]
    · let y₁ : Qh := WithLp.toLp 1 ![0, 1]
      have hy₁ : ‖y₁‖ = 1 := by
        rw [hq_norm1]
        change |y₁.ofLp 0| + |y₁.ofLp 1| = 1
        simp [y₁]
      have hITy₁ : ‖(ContinuousLinearMap.id ℝ Qh - T_h) y₁‖ = 2 := by
        rw [hq_norm1]
        have h0 : ((ContinuousLinearMap.id ℝ Qh - T_h) y₁).ofLp 0 = -1 := by
          rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
            show T_h = errProjL1 from rfl, errProjL1_apply]
          change y₁.ofLp 0 - (y₁.ofLp 0 + y₁.ofLp 1) = -1
          rw [show y₁.ofLp 0 = 0 from rfl, show y₁.ofLp 1 = 1 from rfl]; norm_num
        have h1 : ((ContinuousLinearMap.id ℝ Qh - T_h) y₁).ofLp 1 = 1 := by
          rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
            show T_h = errProjL1 from rfl, errProjL1_apply]
          change y₁.ofLp 1 - 0 = 1
          rw [show y₁.ofLp 1 = 1 from rfl]; norm_num
        change |((ContinuousLinearMap.id ℝ Qh - T_h) y₁).ofLp 0| +
          |((ContinuousLinearMap.id ℝ Qh - T_h) y₁).ofLp 1| = 2
        rw [h0, h1]; norm_num
      have hle := (ContinuousLinearMap.id ℝ Qh - T_h).le_opNorm y₁
      rwa [hy₁, mul_one, hITy₁] at hle
  have hu_mem : u_h ∈ M_h := Submodule.subset_span (Set.mem_singleton mVec)
  have hu_gal : ∀ v_h ∈ V_h, b v_h u_h = b v_h u := by
    intro v_h hv_h
    rw [Submodule.mem_span_singleton] at hv_h
    rcases hv_h with ⟨t, rfl⟩
    rw [hb_eval, hb_eval]
    change (t • vVec).ofLp 0 * mVec.ofLp 0 + (t • vVec).ofLp 1 * mVec.ofLp 1 =
      (t • vVec).ofLp 0 * u.ofLp 0 + (t • vVec).ofLp 1 * u.ofLp 1
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      show vVec.ofLp 0 = 1 from rfl, show vVec.ofLp 1 = 1 from rfl,
      show mVec.ofLp 0 = 1 from rfl, show mVec.ofLp 1 = 0 from rfl,
      show u.ofLp 0 = 0 from rfl, show u.ofLp 1 = 1 from rfl]
    ring
  have herr_norm : ‖e (u - u_h)‖ = 2 := by
    rw [he_norm]
    change |(u - mVec).ofLp 0| + |(u - mVec).ofLp 1| = 2
    rw [PiLp.sub_apply, PiLp.sub_apply, show u.ofLp 0 = 0 from rfl,
      show u.ofLp 1 = 1 from rfl, show mVec.ofLp 0 = 1 from rfl, show mVec.ofLp 1 = 0 from rfl]
    norm_num
  have hinf_eq : (⨅ p_h : M_h, ‖e (u - p_h.1)‖) = 1 := by
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow (Set.range fun p_h : M_h ↦ ‖e (u - p_h.1)‖) :=
        ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      have h0 := ciInf_le hbdd 0
      rw [he_norm, ZeroMemClass.coe_zero, sub_zero] at h0
      refine h0.trans_eq ?_
      change |u.ofLp 0| + |u.ofLp 1| = 1
      rw [show u.ofLp 0 = 0 from rfl, show u.ofLp 1 = 1 from rfl]; norm_num
    · refine le_ciInf fun p_h ↦ ?_
      have hp := p_h.2
      rw [Submodule.mem_span_singleton] at hp
      rcases hp with ⟨s, hs⟩
      rw [← hs, he_norm]
      have h1 : (u - s • mVec).ofLp 1 = 1 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, show u.ofLp 1 = 1 from rfl,
          show mVec.ofLp 1 = 0 from rfl]
        ring
      change |(u - s • mVec).ofLp 0| + |(u - s • mVec).ofLp 1| ≥ 1
      rw [h1, abs_one]
      linarith [abs_nonneg ((u - s • mVec).ofLp 0)]
  have hfail : ¬ (‖e (u - u_h)‖ ≤ 1 * (1 / (1 / Real.sqrt 2)) * ⨅ p_h : M_h, ‖e (u - p_h.1)‖) := by
    rw [herr_norm, hinf_eq, one_div_one_div, one_mul, mul_one]
    intro hle
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
      sq_le_sq.2
        (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]; exact hle)
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith
  exact ⟨hM_sup, hm_infsup, hc0_cmp, hM_nontriv, hinf_h, hnd_h, hT_idem, hT_gal, hT_norm,
    hIT_norm, hu_mem, hu_gal, herr_norm, hinf_eq, hfail⟩

/-! ### 2. Counterexample for Printed `\eqref{1d-PG-ls}` (`L960–962`) -/

/-- **Counterexample for printed `\eqref{1d-PG-ls}` (`L960–962`)**: for `n = 2`, `ε = 1`, and
`f = 1`, `U_p = fun _ ↦ 3 / 28` solves `((ε / h + 2h / 3) S + C) U = F_{PG}`, yet
`b(pgTestBasisVec 2 hn 0, p1Expand 2 hn U_p) = 4 / 7 ≠ 1 / 2`, failing `\eqref{PG4model-h}`. -/
theorem pg_linearSystem_printed_counterexample :
    let hn : 1 ≤ 2 := by decide
    let U_p : Fin (2 - 1) → ℝ := fun _ ↦ 3 / 28
    (((1 : ℝ) / meshStep 2 + 2 * meshStep 2 / 3) • Matrix.poissonTridiag (2 - 1) +
        convectionMatrix (2 - 1)) *ᵥ U_p = pgLoadVec 2 hn constOneL2 ∧
      ¬ (∀ v_h ∈ pgTestSpace 2 hn,
        cdBilin 1 v_h (p1Expand 2 hn U_p) = rhsFunctional constOneL2 v_h) := by
  dsimp only
  have hn : 1 ≤ 2 := by decide
  set U_p : Fin (2 - 1) → ℝ := fun _ ↦ 3 / 28
  have hload : pgLoadVec 2 hn constOneL2 0 = 1 / 2 := by
    rw [pgLoadVec_apply, rhsFunctional_constOneL2_hatH10, map_sub, meshStep_def]
    have hb0 : rhsFunctional constOneL2 (bubbleH10 2 hn ⟨0, by decide⟩) = 1 / 3 := by
      rw [rhsFunctional_apply]
      have hcongr : ∫ x in (0 : ℝ)..1,
          (constOneL2 : ℝ → ℝ) x * TauCeti.W1p.value (bubbleH10 2 hn ⟨0, by decide⟩ : H1Unit) x =
          ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (bubbleH10 2 hn ⟨0, by decide⟩ : H1Unit) x := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [constOneL2_ae] with x hx; rw [hx, one_mul]
      rw [hcongr, integral_bubbleH10, meshStep_def]; norm_num
    have hb1 : rhsFunctional constOneL2 (bubbleH10 2 hn ⟨1, by decide⟩) = 1 / 3 := by
      rw [rhsFunctional_apply]
      have hcongr : ∫ x in (0 : ℝ)..1,
          (constOneL2 : ℝ → ℝ) x * TauCeti.W1p.value (bubbleH10 2 hn ⟨1, by decide⟩ : H1Unit) x =
          ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (bubbleH10 2 hn ⟨1, by decide⟩ : H1Unit) x := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [constOneL2_ae] with x hx; rw [hx, one_mul]
      rw [hcongr, integral_bubbleH10, meshStep_def]; norm_num
    change 1 / ((2 : ℕ) : ℝ) +
      (rhsFunctional constOneL2 (bubbleH10 2 hn ⟨0, by decide⟩) -
        rhsFunctional constOneL2 (bubbleH10 2 hn ⟨1, by decide⟩)) = 1 / 2
    rw [hb0, hb1]; norm_num
  have hS0 : (Matrix.poissonTridiag (2 - 1) *ᵥ U_p) 0 = 3 / 14 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (2 - 1))]
    · simp only [Matrix.poissonTridiag_apply, ↓reduceIte, U_p]; norm_num
    · intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
    · intro hm; exact absurd (Finset.mem_univ 0) hm
  have hC0 : (convectionMatrix (2 - 1) *ᵥ U_p) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct]
    simp [convectionMatrix_apply, U_p]
  have hsys : (((1 : ℝ) / meshStep 2 + 2 * meshStep 2 / 3) • Matrix.poissonTridiag (2 - 1) +
      convectionMatrix (2 - 1)) *ᵥ U_p = pgLoadVec 2 hn constOneL2 := by
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hS0, hC0, hload, meshStep_def]
    norm_num
  refine ⟨hsys, fun hsol ↦ ?_⟩
  rw [pgDiscretization_iff_linearSystem] at hsol
  have h0 := congrFun hsol 0
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hS0, hC0, hload, meshStep_def] at h0
  norm_num at h0

/-! ### 3. Counterexample for General-`ε` `\eqref{eq:EE-sd}` (`L1023–1025`) -/

private lemma err_hatFun_two_one_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    hatFun 2 1 x = 2 * x := by
  rw [hatFun_apply, Real.hatBasisFun_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def]
  simp only [zero_add, sub_zero, one_div, Nat.cast_ofNat, Nat.cast_one]
  have hneg : x - (1 : ℝ) * (2 : ℝ)⁻¹ ≤ 0 := by linarith [hx.2]
  rw [abs_of_nonpos hneg]
  have hpos : 0 ≤ 1 - -(x - (1 : ℝ) * (2 : ℝ)⁻¹) / (2 : ℝ)⁻¹ := by
    rw [div_inv_eq_mul]; linarith [hx.1]
  rw [max_eq_right hpos]; field_simp; ring

private lemma err_hatFun_two_one_right {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    hatFun 2 1 x = 2 * (1 - x) := by
  rw [hatFun_apply, Real.hatBasisFun_def, Real.uniformMeshNode_def, Real.uniformMeshStep_def]
  simp only [zero_add, sub_zero, one_div, Nat.cast_ofNat, Nat.cast_one]
  have hpos1 : 0 ≤ x - (1 : ℝ) * (2 : ℝ)⁻¹ := by linarith [hx.1]
  rw [abs_of_nonneg hpos1]
  have hpos2 : 0 ≤ 1 - (x - (1 : ℝ) * (2 : ℝ)⁻¹) / (2 : ℝ)⁻¹ := by
    rw [div_inv_eq_mul]; linarith [hx.2]
  rw [max_eq_right hpos2]; field_simp; ring

/-- **Counterexample for general-`ε` `\eqref{eq:EE-sd}` (`L1023–1025`)**: for `n = 2` (`h = 1 / 2`),
`u(x) = x (1 - x) ∈ H²(0, 1) ∩ H¹₀(0, 1)`, and any candidate constant `c_{sd}`, taking `ε`
sufficiently large violates `‖u - u_h‖_{sd} ≤ c_{sd} h^{3/2} ‖u''‖` (since `‖u - u_h‖_{sd}` grows
as `√(ε / 12)` while `c_{sd} h^{3/2} ‖u''‖` is independent of `ε`). -/
theorem sd_error_estimate_general_eps_counterexample :
    ∀ c_sd : ℝ, ∃ (ε : ℝ) (_hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) (u : H2Unit)
      (hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2)
      (f : L2Unit) (u_h : H10Unit),
      u_h ∈ p1TrialSpace n hn ∧
      (∀ v : H10Unit, cdBilin ε v ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ = rhsFunctional f v) ∧
      (∀ w_h ∈ p1TrialSpace n hn,
        sdBilin n hn ε (fun _ ↦ 2 * meshStep n / 3) w_h u_h =
          sdRhs n hn (fun _ ↦ 2 * meshStep n / 3) f w_h) ∧
      c_sd * meshStep n ^ (3 / 2 : ℝ) * ‖h2SecondDeriv u‖ <
        sdNorm ε (2 * meshStep n / 3) (⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩ - u_h) := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hg_d1 : deriv g = fun x ↦ 1 - 2 * x := by
    ext x
    have hd : HasDerivAt g (1 - 2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      exact (h1.mul h2).congr_deriv (by ring)
    exact hd.deriv
  have hg_d2 : iteratedDeriv 2 g = fun _ ↦ (-2 : ℝ) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg_d1]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
    exact hd.deriv
  have hmem0 : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MeasureTheory.memLp_unitInterval_of_continuousOn
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hmem1 : MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hg_d1]
    exact MeasureTheory.memLp_unitInterval_of_continuousOn
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hmem2 : MemLp (iteratedDeriv 2 g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hg_d2]
    exact MeasureTheory.memLp_unitInterval_of_continuousOn continuousOn_const
  obtain ⟨(u : H2Unit), hu_val, hu_grad, hu_g2⟩ :=
    TauCeti.Wkp.exists_two_of_contDiffOn hg_cd hmem0 hmem1 hmem2
  let u1 : H1Unit := TauCeti.Wkp.lowerOrder 1 u
  have hu0_val : TauCeti.W1p.value u1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
    rw [TauCeti.Wkp.value_lowerOrder_one]; exact hu_val
  have hu0_h1 : u1 ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
      (by norm_num : (2 : ENNReal) ≠ ⊤) zero_lt_one, TauCeti.W1p.intervalTraceL_apply]
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    have ha := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      u1 hg_cont hu0_val (left_mem_Icc.2 zero_le_one)
    have hb := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      u1 hg_cont hu0_val (right_mem_Icc.2 zero_le_one)
    ext
    · exact ha.trans (by dsimp [g]; norm_num)
    · exact hb.trans (by dsimp [g]; norm_num)
  have hu0 : TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := hu0_h1
  let hn : 1 ≤ 2 := by decide
  let u₀ : H10Unit := ⟨TauCeti.Wkp.lowerOrder 1 u, hu0⟩
  let u_h : H10Unit := p1InterpH10 2 hn u₀
  have hu_h_mem : u_h ∈ p1TrialSpace 2 hn := p1InterpH10_mem 2 hn u₀
  have hmid : contRep u₀ (meshNodeIcc 2 hn 1 (by decide)) = 1 / 4 := by
    have hrep := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
      u1 (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
      hu0_val (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
    rw [contRep_def]
    have hnod : (meshNodeIcc 2 hn 1 (by decide) : ℝ) = 1 / 2 := by
      simp [meshNode_def]
    have hnode : meshNodeIcc 2 hn 1 (by decide) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
      Subtype.ext hnod
    rw [hnode, hrep]
    dsimp [g]; norm_num
  have hu_h_eq : u_h = (1 / 4 : ℝ) • hatH10 2 hn ⟨0, by decide⟩ := by
    rw [show u_h = p1InterpH10 2 hn u₀ from rfl, p1InterpH10_def]
    simp only [Nat.add_one_sub_one, Fin.sum_univ_one, Fin.isValue, Fin.val_zero, zero_add]
    have hnode : (⟨meshNode 2 1, by simp [meshNode_def]; norm_num⟩ : Icc (0 : ℝ) 1) =
        meshNodeIcc 2 hn 1 (by decide) :=
      Subtype.ext (by simp [meshNodeIcc_coe])
    rw [hnode, hmid, show (0 : Fin (2 - 1)) = ⟨0, by decide⟩ from rfl]
  have hphi_ds : dirichletSeminorm (hatH10 2 hn ⟨0, by decide⟩) ^ 2 = 4 := by
    rw [← dirichletInner_self_eq_sq, dirichletInner_hatH10]
    simp [meshStep_def, Matrix.poissonTridiag_apply]; norm_num
  have hu_h_ds : dirichletSeminorm u_h ^ 2 = 1 / 4 := by
    rw [hu_h_eq, err_dirichletSeminorm_smul, mul_pow, sq_abs, hphi_ds]; norm_num
  have hu0_ds : dirichletSeminorm u₀ ^ 2 = 1 / 3 := by
    rw [dirichletSeminorm_sq_eq_integral]
    have hcongr : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient (u₀ : H1Unit) x) ^ 2 =
        ∫ x in (0 : ℝ)..1, (1 - 2 * x) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad] with x hx
      have hx' : TauCeti.W1p.gradient (u₀ : H1Unit) x = 1 - 2 * x := by
        simpa [u₀, hg_d1] using hx
      rw [hx']
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -((1 - 2 * x) ^ 3 / 6))
      (fun x _ ↦ by
        have hd : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
          simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
        exact ((hd.pow 3).div_const 6).neg.congr_deriv (by norm_num; ring))
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 - 2 * x) ^ 2).intervalIntegrable 0 1)]
    norm_num
  have herr_ds : dirichletSeminorm (u₀ - u_h) ^ 2 = 1 / 12 := by
    have hpyth : dirichletSeminorm u₀ ^ 2 = dirichletSeminorm u_h ^ 2 +
        dirichletSeminorm (u₀ - u_h) ^ 2 := by
      conv_lhs => rw [(add_sub_cancel u_h u₀).symm, ← dirichletInner_self_eq_sq]
      rw [dirichletInner_add_left, dirichletInner_add_right, dirichletInner_add_right,
        dirichletInner_symm u_h (u₀ - u_h),
        dirichletInner_sub_p1InterpH10_eq_zero 2 hn u₀ hu_h_mem,
        dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]
      ring
    linarith [hu0_ds, hu_h_ds]
  have hu2_norm : ‖h2SecondDeriv u‖ = 2 := by
    have hsq : ‖h2SecondDeriv u‖ ^ 2 = 4 := by
      rw [norm_l2Unit_sq_eq_integral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, (h2SecondDeriv u x) ^ 2 =
          ∫ _ in Ioo (0 : ℝ) 1, (4 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [h2SecondDeriv_ae u, hu_g2] with x hx1 hx2
        rw [hx1, hx2, hg_d2]; norm_num
      rw [hcongr]; simp [Measure.real]
    nlinarith [norm_nonneg (h2SecondDeriv u)]
  have hconv_u0_phi : convectionInner u₀ (hatH10 2 hn ⟨0, by decide⟩) = 0 := by
    rw [convectionInner_eq_integral]
    have hcongr : ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (u₀ : H1Unit) x *
          TauCeti.W1p.value (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x =
        ∫ x in (0 : ℝ)..1, (1 - 2 * x) * hatFun 2 1 x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad, value_hatH10_ae 2 hn ⟨0, by decide⟩] with x hxg hxv
      have hxg' : TauCeti.W1p.gradient (u₀ : H1Unit) x = 1 - 2 * x := by
        simpa [u₀, hg_d1] using hxg
      rw [hxg', hxv]
    have hint1 : IntervalIntegrable (fun x ↦ (1 - 2 * x) * hatFun 2 1 x) volume 0 (1 / 2) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (lipschitzWith_hatFun hn 1).continuous).intervalIntegrable 0 (1 / 2)
    have hint2 : IntervalIntegrable (fun x ↦ (1 - 2 * x) * hatFun 2 1 x) volume (1 / 2) 1 :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (lipschitzWith_hatFun hn 1).continuous).intervalIntegrable (1 / 2) 1
    have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * x) * hatFun 2 1 x = 1 / 12 := by
      have hc : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * x) * hatFun 2 1 x =
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (2 * x - 4 * x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [err_hatFun_two_one_left hx]; ring
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ x ^ 2 - 4 / 3 * x ^ 3)
        (fun x _ ↦ by
          have hd2 := hasDerivAt_pow 2 x
          have hd3 := (hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)
          exact (hd2.sub hd3).congr_deriv (by norm_num; ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 4 * x ^ 2).intervalIntegrable 0 (1 / 2))]
      norm_num
    have hright : ∫ x in (1 / 2 : ℝ)..1, (1 - 2 * x) * hatFun 2 1 x = -(1 / 12) := by
      have hc : ∫ x in (1 / 2 : ℝ)..1, (1 - 2 * x) * hatFun 2 1 x =
          ∫ x in (1 / 2 : ℝ)..1, (2 - 6 * x + 4 * x ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [err_hatFun_two_one_right hx]; ring
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ 2 * x - 3 * x ^ 2 + 4 / 3 * x ^ 3)
        (fun x _ ↦ by
          have hd1 := (hasDerivAt_id x).const_mul (2 : ℝ)
          have hd2 := (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
          have hd3 := (hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)
          exact ((hd1.sub hd2).add hd3).congr_deriv (by norm_num; ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 - 6 * x + 4 * x ^ 2).intervalIntegrable
          (1 / 2) 1)]
      norm_num
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hleft, hright]
    norm_num
  have hmem_hat0 : hatH10 2 hn ⟨0, by decide⟩ ∈ p1TrialSpace 2 hn := by
    rw [p1TrialSpace_def]
    exact Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
  have hgrad_u0_phi : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient (u₀ : H1Unit) x *
        TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x = 1 := by
    have hdi : ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (u₀ : H1Unit) x *
          TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x =
        dirichletInner u₀ (hatH10 2 hn ⟨0, by decide⟩) :=
      (dirichletInner_eq_integral u₀ _).symm
    have hsub_inner : dirichletInner u₀ (hatH10 2 hn ⟨0, by decide⟩) =
        dirichletInner u_h (hatH10 2 hn ⟨0, by decide⟩) := by
      have hsub := dirichletInner_sub_p1InterpH10_eq_zero 2 hn u₀ hmem_hat0
      rw [dirichletInner_sub_left, sub_eq_zero] at hsub
      exact hsub
    rw [hdi, hsub_inner, hu_h_eq, dirichletInner_smul_left, dirichletInner_self_eq_sq, hphi_ds]
    norm_num
  intro c_sd
  let ε : ℝ := 12 * (max c_sd 0 * 2) ^ 2 + 1
  have hε : 0 < ε := by positivity
  let f : L2Unit := -(ε • h2SecondDeriv u) + TauCeti.W1p.gradient (u₀ : H1Unit)
  have hu_sol : ∀ v : H10Unit, cdBilin ε v u₀ = rhsFunctional f v :=
    (cdBilin_eq_rhsFunctional_iff ε u hu0 f).2 rfl
  have hsd_phi : sdBilin 2 hn ε (fun _ ↦ 2 * meshStep 2 / 3) (hatH10 2 hn ⟨0, by decide⟩) u_h =
      sdRhs 2 hn (fun _ ↦ 2 * meshStep 2 / 3) f (hatH10 2 hn ⟨0, by decide⟩) := by
    rw [sdBilin_const_eq, sdRhs_const_eq]
    have hlhs : (ε + 2 * meshStep 2 / 3) *
        dirichletInner u_h (hatH10 2 hn ⟨0, by decide⟩) +
        convectionInner u_h (hatH10 2 hn ⟨0, by decide⟩) = ε + 1 / 3 := by
      rw [hu_h_eq, dirichletInner_smul_left, dirichletInner_self_eq_sq, hphi_ds,
        convectionInner_smul_left, convectionInner_self, mul_zero, add_zero, meshStep_def]
      norm_num
    have hrhs1 : rhsFunctional f (hatH10 2 hn ⟨0, by decide⟩) = ε := by
      rw [← hu_sol (hatH10 2 hn ⟨0, by decide⟩), cdBilin_apply, hconv_u0_phi, add_zero]
      have hdi : dirichletInner u₀ (hatH10 2 hn ⟨0, by decide⟩) = 1 := by
        have hsub := dirichletInner_sub_p1InterpH10_eq_zero 2 hn u₀ hmem_hat0
        rw [dirichletInner_sub_left, sub_eq_zero] at hsub
        rw [hsub, ← show u_h = p1InterpH10 2 hn u₀ from rfl, hu_h_eq, dirichletInner_smul_left,
          dirichletInner_self_eq_sq, hphi_ds]
        norm_num
      rw [hdi, mul_one]
    have hrhs2 : ∫ x in (0 : ℝ)..1,
        f x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x = 1 := by
      have hcongr : ∫ x in (0 : ℝ)..1,
          f x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x =
          (-ε * ∫ x in (0 : ℝ)..1,
            h2SecondDeriv u x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x) +
          ∫ x in (0 : ℝ)..1,
            TauCeti.W1p.gradient (u₀ : H1Unit) x *
              TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x := by
        have hf_ae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
            fun x ↦ -ε * h2SecondDeriv u x + TauCeti.W1p.gradient (u₀ : H1Unit) x := by
          have hf_eq : f = -(ε • h2SecondDeriv u) + TauCeti.W1p.gradient (u₀ : H1Unit) := rfl
          filter_upwards
            [Lp.coeFn_add (-(ε • h2SecondDeriv u)) (TauCeti.W1p.gradient (u₀ : H1Unit)),
              Lp.coeFn_neg (ε • h2SecondDeriv u), Lp.coeFn_smul ε (h2SecondDeriv u)] with
                x ha hn' hs
          rw [hf_eq, ha, Pi.add_apply, hn', Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul]
          ring
        have hi1 : IntervalIntegrable
            (fun x ↦ -ε * (h2SecondDeriv u x *
              TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x)) volume 0 1 :=
          (err_intervalIntegrable_l2_mul (h2SecondDeriv u)
            (TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit))).const_mul (-ε)
        have hi2 : IntervalIntegrable
            (fun x ↦ TauCeti.W1p.gradient (u₀ : H1Unit) x *
              TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x) volume 0 1 :=
          err_intervalIntegrable_l2_mul (TauCeti.W1p.gradient (u₀ : H1Unit))
            (TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit))
        calc ∫ x in (0 : ℝ)..1,
              f x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x
            = ∫ x in (0 : ℝ)..1,
                (-ε * (h2SecondDeriv u x *
                    TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x) +
                  TauCeti.W1p.gradient (u₀ : H1Unit) x *
                    TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x) := by
              rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
                intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
              refine integral_congr_ae ?_
              filter_upwards [hf_ae] with x hx; rw [hx]; ring
          _ = _ := by
              rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
      have hsec : ∫ x in (0 : ℝ)..1,
          h2SecondDeriv u x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x = 0 := by
        have hc : ∫ x in (0 : ℝ)..1,
            h2SecondDeriv u x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x =
            (-2 : ℝ) * ∫ x in (0 : ℝ)..1,
              TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x := by
          rw [← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [h2SecondDeriv_ae u, hu_g2] with x hx1 hx2
          rw [hx1, hx2, hg_d2]
        rw [hc, integral_gradient_eq_zero, mul_zero]
      rw [hcongr]
      simp only [hsec, mul_zero, zero_add]
      exact hgrad_u0_phi
    rw [hlhs, hrhs1, hrhs2, meshStep_def]; norm_num
  have hsd_sol : ∀ w_h ∈ p1TrialSpace 2 hn,
      sdBilin 2 hn ε (fun _ ↦ 2 * meshStep 2 / 3) w_h u_h =
        sdRhs 2 hn (fun _ ↦ 2 * meshStep 2 / 3) f w_h := by
    intro w_h hw_h
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hw_h with ⟨cw, rfl⟩
    have hlin_w : p1Expand 2 hn cw = cw ⟨0, by decide⟩ • hatH10 2 hn ⟨0, by decide⟩ := by
      simp [p1Expand_def]
    rw [hlin_w, sdBilin_const_eq, sdRhs_const_eq, dirichletInner_smul_right,
      convectionInner_smul_right, map_smul, smul_eq_mul]
    have hgrad_smul : ∫ x in (0 : ℝ)..1,
        f x * TauCeti.W1p.gradient ((cw ⟨0, by decide⟩ • hatH10 2 hn ⟨0, by decide⟩ : H10Unit) :
          H1Unit) x =
        cw ⟨0, by decide⟩ * ∫ x in (0 : ℝ)..1,
          f x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x := by
      have hg : TauCeti.W1p.gradient
          ((cw ⟨0, by decide⟩ • hatH10 2 hn ⟨0, by decide⟩ : H10Unit) : H1Unit) =
          cw ⟨0, by decide⟩ • TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) := by
        rw [← TauCeti.W1p.gradientL_apply, Submodule.coe_smul, map_smul,
          TauCeti.W1p.gradientL_apply]
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hg ▸ Lp.coeFn_smul (cw ⟨0, by decide⟩)
        (TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit))] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [hgrad_smul]
    have h0 := hsd_phi
    rw [sdBilin_const_eq, sdRhs_const_eq] at h0
    have h1 : (ε + 2 * meshStep 2 / 3) * (cw ⟨0, by decide⟩ *
          dirichletInner u_h (hatH10 2 hn ⟨0, by decide⟩)) +
          cw ⟨0, by decide⟩ * convectionInner u_h (hatH10 2 hn ⟨0, by decide⟩) =
        cw ⟨0, by decide⟩ * ((ε + 2 * meshStep 2 / 3) *
          dirichletInner u_h (hatH10 2 hn ⟨0, by decide⟩) +
          convectionInner u_h (hatH10 2 hn ⟨0, by decide⟩)) := by ring
    have h2 : cw ⟨0, by decide⟩ * (rhsFunctional f (hatH10 2 hn ⟨0, by decide⟩) +
          2 * meshStep 2 / 3 * ∫ x in (0 : ℝ)..1,
            f x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x) =
        cw ⟨0, by decide⟩ * rhsFunctional f (hatH10 2 hn ⟨0, by decide⟩) +
          2 * meshStep 2 / 3 * (cw ⟨0, by decide⟩ * ∫ x in (0 : ℝ)..1,
            f x * TauCeti.W1p.gradient (hatH10 2 hn ⟨0, by decide⟩ : H1Unit) x) := by ring
    exact h1.trans ((congrArg (cw ⟨0, by decide⟩ * ·) h0).trans h2)
  have hsd_gt : c_sd * meshStep 2 ^ (3 / 2 : ℝ) * ‖h2SecondDeriv u‖ <
      sdNorm ε (2 * meshStep 2 / 3) (u₀ - u_h) := by
    have hrpow_le : meshStep 2 ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (meshStep_pos hn).le (by rw [meshStep_def]; norm_num) (by norm_num)
    have hrhs_le : c_sd * meshStep 2 ^ (3 / 2 : ℝ) * ‖h2SecondDeriv u‖ ≤ max c_sd 0 * 2 := by
      rw [hu2_norm]
      have h1 : c_sd * meshStep 2 ^ (3 / 2 : ℝ) ≤ max c_sd 0 * 1 :=
        mul_le_mul (le_max_left c_sd 0) hrpow_le (Real.rpow_nonneg (meshStep_pos hn).le _)
          (le_max_right c_sd 0)
      linarith
    have hsd_sq : (max c_sd 0 * 2) ^ 2 < sdNorm ε (2 * meshStep 2 / 3) (u₀ - u_h) ^ 2 := by
      rw [sdNorm_sq (by linarith [meshStep_pos hn]), herr_ds]
      dsimp [ε]
      linarith [meshStep_pos hn]
    have hsd_lt : max c_sd 0 * 2 < sdNorm ε (2 * meshStep 2 / 3) (u₀ - u_h) := by
      nlinarith [sdNorm_nonneg ε (2 * meshStep 2 / 3) (u₀ - u_h), le_max_right c_sd 0]
    exact lt_of_le_of_lt hrhs_le hsd_lt
  exact ⟨ε, hε, 2, hn, u, hu0, f, u_h, hu_h_mem, hu_sol, hsd_sol, hsd_gt⟩

end Papers.arxiv_2402_03314

end
