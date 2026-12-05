module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.SturmLiouvillePeriodic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Even-Sector Sturm–Liouville Oscillation and Sylvester Schur-Complement Inertia

Formalizes the even-sector Prüfer oscillation eigenvalue count for Lemma 5 (`lem-stab-1`, lines
650–703) and the $2 \times 2$ Schur-complement inertia trichotomy for Lemma 6 (`lem-stab-2`, lines
717–776) of Spencer Locke and Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a
local model for shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `Papers.arxiv_2406_06722.even_sector_zero_not_eigenvalue`,
  `Papers.arxiv_2406_06722.even_sector_two_negative_eigenvalues_and_gap`: Prüfer phase count
  giving trivial even kernel, two negative even eigenvalues $\mu_0 < \mu_1 < 0$, and coercivity
  on $\{e_0, e_1\}^\perp$.
- `Papers.arxiv_2406_06722.sylvester_inertia_pos_det_neg_trace`,
  `Papers.arxiv_2406_06722.sylvester_inertia_zero_det_neg_trace`,
  `Papers.arxiv_2406_06722.sylvester_inertia_neg_det`: Sylvester $2 \times 2$ Schur-complement
  inertia trichotomy for two linear constraints on a form with Morse index $2$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lem-stab-1` (line 651): `even_sector_zero_not_eigenvalue`,
    `even_sector_two_negative_eigenvalues_and_gap`.
  - `function-space` (line 642), `lem-stab-2` (line 718), lines 768–775:
    `sylvester_inertia_pos_det_neg_trace`, `sylvester_inertia_zero_det_neg_trace`,
    `sylvester_inertia_neg_det`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

private lemma cont_int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-! ### Even-Sector Sturm–Liouville Kernel, Prüfer Eigenvalue Count, and Spectral Gap -/

/-- **Trivial even kernel at zero.** Given $C^1$ $p > 0$, continuous $q$, and an even $C^2$ solution
$\psi_0$ of $-(p \psi_0')' + q \psi_0 = 0$ with $\psi_0'(0) = 0$ and $\psi_0'(\pi) > 0$, there is no
nontrivial even $2\pi$-periodic $C^2$ solution of $-(p y')' + q y = 0$. -/
theorem even_sector_zero_not_eigenvalue {p q ψ₀ : ℝ → ℝ} {p_min : ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x)
    (hψ_c2 : ContDiff ℝ 2 ψ₀)
    (hψ_eq : ∀ x, -deriv (fun t ↦ p t * deriv ψ₀ t) x + q x * ψ₀ x = 0)
    (hdψ0 : deriv ψ₀ 0 = 0) (hdψpi_pos : 0 < deriv ψ₀ Real.pi) :
    ∀ y : ℝ → ℝ, Function.Periodic y (2 * Real.pi) → (∀ x, y (-x) = y x) →
      ContDiff ℝ 2 y → (∀ x, -deriv (fun t ↦ p t * deriv y t) x + q x * y x = 0) →
      ∀ x, y x = 0 := by
  have hp_pos : ∀ x, 0 < p x := fun x ↦ lt_of_lt_of_le hp_min (hp_low x)
  have hsol_ψ := isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ -q t) (S := univ)
    (fun x _ ↦ hp_pos x) hp hψ_c2 (fun x _ ↦ by linarith [hψ_eq x])
  intro y hy_per hy_even hy_c2 hy_eq
  obtain ⟨hdy0, hdypi⟩ := deriv_eq_zero_at_zero_and_pi_of_even_periodic hy_per hy_even
    (hy_c2.differentiable (by norm_num))
  have hsol_y := isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ -q t) (S := univ)
    (fun x _ ↦ hp_pos x) hp hy_c2 (fun x _ ↦ by linarith [hy_eq x])
  by_cases hy0 : y 0 = 0
  · have hz := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp.continuous.continuousOn
      hq.neg.continuousOn (hsol_y.mono (subset_univ _)) (left_mem_Icc.2 Real.pi_pos.le)
      hy0 (by simp [hdy0])
    exact parity_periodic_eq_on_univ_of_eq_on_Icc 1 (one_pow 2) hy_per (fun x ↦ by simp [hy_even x])
      (fun _ ↦ rfl) (fun _ ↦ by simp) fun x hx ↦ (hz x hx).1
  · exfalso
    set c := ψ₀ 0 / y 0
    have hsol_cy : ODE.IsSturmLiouvilleSolOn p (fun t ↦ -q t) (fun t ↦ c * y t)
        (fun t ↦ p t * deriv (fun s ↦ c * y s) t) (Icc 0 Real.pi) := by
      refine isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ -q t) (fun t _ ↦ hp_pos t) hp
        (contDiff_const.mul hy_c2) fun t _ ↦ ?_
      have hcy : (fun s ↦ p s * deriv (fun r ↦ c * y r) s) = fun s ↦ c * (p s * deriv y s) :=
        funext fun s ↦ by
          rw [((hy_c2.differentiable (by norm_num) s).hasDerivAt.const_mul c).deriv]; ring
      have hpc : ContDiff ℝ 1 (fun s ↦ p s * deriv y s) :=
        hp.mul (contDiff_succ_iff_deriv.mp hy_c2).2.2
      rw [hcy, ((hpc.differentiable one_ne_zero t).hasDerivAt.const_mul c).deriv]
      linear_combination c * hy_eq t
    have huniq := ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hp.continuous.continuousOn
      hq.neg.continuousOn hsol_cy (hsol_ψ.mono (subset_univ _)) (left_mem_Icc.2 Real.pi_pos.le)
      (by dsimp [c]; exact div_mul_cancel₀ _ hy0)
      (by rw [((hy_c2.differentiable (by norm_num) 0).hasDerivAt.const_mul c).deriv,
        hdy0, mul_zero]; exact congrArg (p 0 * ·) hdψ0.symm)
      Real.pi (right_mem_Icc.2 Real.pi_pos.le)
    have hpi_eq := huniq.2
    rw [((hy_c2.differentiable (by norm_num) Real.pi).hasDerivAt.const_mul c).deriv,
      hdypi, mul_zero, mul_zero] at hpi_eq
    linarith [mul_pos (hp_pos Real.pi) hdψpi_pos]

private noncomputable def slOp (p q : ℝ → ℝ) (μ t : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (1 / p t) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight ![1, 0]) +
    (q t - μ) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight ![0, 1])

private noncomputable def shootU (p q : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  TauCeti.dysonSeriesLeft (slOp p q μ) t ![1, 0] 0

private noncomputable def shootV (p q : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  TauCeti.dysonSeriesLeft (slOp p q μ) t ![1, 0] 1

private noncomputable def shootR (p q : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  Real.sqrt (shootU p q μ t ^ 2 + shootV p q μ t ^ 2)

private noncomputable def shootTheta (p q : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  Real.pi / 2 + ∫ s in (0 : ℝ)..t,
    (shootV p q μ s ^ 2 / p s + (μ - q s) * shootU p q μ s ^ 2) /
      (shootU p q μ s ^ 2 + shootV p q μ s ^ 2)

private lemma continuous_slOp_uncurry {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp_pos : ∀ t, 0 < p t) : Continuous (Function.uncurry (slOp p q)) :=
  ((continuous_const.div (hp.comp continuous_snd) fun x ↦ (hp_pos x.2).ne').smul
    continuous_const).add (((hq.comp continuous_snd).sub continuous_fst).smul continuous_const)

private lemma shoot_hasDerivAt {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp_pos : ∀ t, 0 < p t) (μ t : ℝ) :
    HasDerivAt (shootU p q μ) (shootV p q μ t / p t) t ∧
      HasDerivAt (shootV p q μ) (-((μ - q t) * shootU p q μ t)) t := by
  have hM : Continuous (slOp p q μ) :=
    (continuous_slOp_uncurry hp hq hp_pos).comp (continuous_const.prodMk continuous_id)
  let X := TauCeti.dysonSeriesLeft (slOp p q μ)
  have hX := TauCeti.hasDerivAt_dysonSeriesLeft hM t
  let e (i : Fin 2) : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) ![1, 0])
  refine ⟨((e 0).hasFDerivAt.comp_hasDerivAt t hX).congr_deriv ?_,
    ((e 1).hasFDerivAt.comp_hasDerivAt t hX).congr_deriv ?_⟩
  · change (slOp p q μ t (X t ![1, 0])) 0 = X t ![1, 0] 1 / p t
    generalize X t ![1, 0] = v; dsimp [slOp]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
  · change (slOp p q μ t (X t ![1, 0])) 1 = -((μ - q t) * X t ![1, 0] 0)
    generalize X t ![1, 0] = v; dsimp [slOp]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma shoot_sl_props {p q : ℝ → ℝ}
    (hp_per : Function.Periodic p (2 * Real.pi)) (hq_per : Function.Periodic q (2 * Real.pi))
    (hp_even : ∀ x, p (-x) = p x) (hq_even : ∀ x, q (-x) = q x)
    (hp : ContDiff ℝ 1 p) (hq : Continuous q) (hp_pos : ∀ t, 0 < p t) (μ : ℝ) :
    ODE.IsSturmLiouvilleSolOn p (fun t ↦ μ - q t) (shootU p q μ) (shootV p q μ) univ ∧
      ContDiff ℝ 2 (shootU p q μ) ∧
      (∀ x, -deriv (fun t ↦ p t * deriv (shootU p q μ) t) x + q x * shootU p q μ x =
        μ * shootU p q μ x) ∧
      (∀ x, shootU p q μ (-x) = shootU p q μ x) ∧
      (shootV p q μ Real.pi = 0 → Function.Periodic (shootU p q μ) (2 * Real.pi)) := by
  have hd := shoot_hasDerivAt hp.continuous hq hp_pos μ
  have hsol : ODE.IsSturmLiouvilleSolOn p (fun t ↦ μ - q t)
      (shootU p q μ) (shootV p q μ) univ := ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦
    ⟨hp_pos t, (hd t).1.hasDerivWithinAt, (hd t).2.hasDerivWithinAt⟩
  have hV_c1 : ContDiff ℝ 1 (shootV p q μ) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd t).2.differentiableAt, by
      rw [show deriv (shootV p q μ) = fun t ↦ -((μ - q t) * shootU p q μ t) from
        funext fun t ↦ (hd t).2.deriv]
      exact ((continuous_const.sub hq).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hd t).1.continuousAt)).neg⟩
  have hU_der_eq : deriv (shootU p q μ) = fun t ↦ shootV p q μ t / p t :=
    funext fun t ↦ (hd t).1.deriv
  have hU_c2 : ContDiff ℝ 2 (shootU p q μ) :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t ↦ (hd t).1.differentiableAt, by simp,
      by rw [hU_der_eq]; exact hV_c1.div hp fun t ↦ (hp_pos t).ne'⟩
  have heig : ∀ x, -deriv (fun t ↦ p t * deriv (shootU p q μ) t) x + q x * shootU p q μ x =
      μ * shootU p q μ x := fun x ↦ by
    have hpu_eq : (fun t ↦ p t * deriv (shootU p q μ) t) = shootV p q μ := funext fun t ↦ by
      rw [hU_der_eq, mul_div_cancel₀ _ (hp_pos t).ne']
    rw [hpu_eq, (hd x).2.deriv]; ring
  have hinit0 : shootU p q μ 0 = 1 ∧ shootV p q μ 0 = 0 :=
    ⟨by dsimp [shootU]; rw [TauCeti.dysonSeriesLeft_zero]; rfl,
     by dsimp [shootV]; rw [TauCeti.dysonSeriesLeft_zero]; rfl⟩
  have hsol_neg : ODE.IsSturmLiouvilleSolOn p (fun t ↦ μ - q t)
      (fun t ↦ shootU p q μ (-t)) (fun t ↦ -shootV p q μ (-t)) univ :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦ ⟨hp_pos t,
      (((hd (-t)).1.comp t (hasDerivAt_neg t)).congr_deriv
        (by rw [hp_even t]; ring)).hasDerivWithinAt,
      (((hd (-t)).2.comp t (hasDerivAt_neg t)).neg.congr_deriv
        (by rw [hq_even t]; ring)).hasDerivWithinAt⟩
  have hsymm : ∀ x, shootU p q μ (-x) = shootU p q μ x ∧ -shootV p q μ (-x) = shootV p q μ x :=
    fun x ↦ ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hp.continuous.continuousOn
      (continuous_const.sub hq).continuousOn (hsol_neg.mono (subset_univ _))
      (hsol.mono (subset_univ _)) ⟨by linarith [abs_nonneg x], abs_nonneg x⟩
      (by simp [hinit0.1]) (by simp [hinit0.2]) x ⟨neg_abs_le x, le_abs_self x⟩
  refine ⟨hsol, hU_c2, heig, fun x ↦ (hsymm x).1, fun hVpi x ↦ ?_⟩
  have hsol_per : ODE.IsSturmLiouvilleSolOn p (fun t ↦ μ - q t)
      (fun t ↦ shootU p q μ (t + 2 * Real.pi)) (fun t ↦ shootV p q μ (t + 2 * Real.pi)) univ :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦ by
      have hd1 : HasDerivAt (fun s ↦ shootU p q μ (s + 2 * Real.pi))
          (shootV p q μ (t + 2 * Real.pi) / p t) t := by
        change HasDerivAt (shootU p q μ ∘ fun s ↦ s + 2 * Real.pi) _ t
        exact ((hd (t + 2 * Real.pi)).1.comp t
          ((hasDerivAt_id' t).add_const (2 * Real.pi))).congr_deriv (by rw [hp_per t]; ring)
      have hd2 : HasDerivAt (fun s ↦ shootV p q μ (s + 2 * Real.pi))
          (-((μ - q t) * shootU p q μ (t + 2 * Real.pi))) t := by
        change HasDerivAt (shootV p q μ ∘ fun s ↦ s + 2 * Real.pi) _ t
        exact ((hd (t + 2 * Real.pi)).2.comp t
          ((hasDerivAt_id' t).add_const (2 * Real.pi))).congr_deriv (by rw [hq_per t]; ring)
      exact ⟨hp_pos t, hd1.hasDerivWithinAt, hd2.hasDerivWithinAt⟩
  have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hV_neg_pi : shootV p q μ (-Real.pi) = 0 := by linarith [(hsymm Real.pi).2, hVpi]
  exact (ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hp.continuous.continuousOn
    (continuous_const.sub hq).continuousOn (hsol_per.mono (subset_univ _))
    (hsol.mono (subset_univ _))
    (ht₀ := (⟨by linarith [le_max_right |x| Real.pi],
      by linarith [Real.pi_pos, le_max_right |x| Real.pi]⟩ :
        -Real.pi ∈ Icc (-max |x| Real.pi) (max |x| Real.pi)))
    (by rw [hpi_eq]; exact (hsymm Real.pi).1.symm) (by rw [hpi_eq, hVpi, hV_neg_pi]) x
    ⟨by linarith [neg_abs_le x, le_max_left |x| Real.pi],
      (le_abs_self x).trans (le_max_left _ _)⟩).1

private lemma shoot_prufer_props {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp_pos : ∀ t, 0 < p t) (μ : ℝ) :
    ODE.IsPruferSolOn p (fun t ↦ μ - q t) (shootR p q μ) (shootTheta p q μ) univ ∧
      (∀ t, shootU p q μ t = shootR p q μ t * Real.sin (shootTheta p q μ t)) ∧
      (∀ t, shootV p q μ t = shootR p q μ t * Real.cos (shootTheta p q μ t)) ∧
      shootTheta p q μ 0 = Real.pi / 2 := by
  have hd := shoot_hasDerivAt hp hq hp_pos μ
  have hU_cont : Continuous (shootU p q μ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).1.continuousAt
  have hV_cont : Continuous (shootV p q μ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).2.continuousAt
  have hsol : ODE.IsSturmLiouvilleSolOn p (fun t ↦ μ - q t)
      (shootU p q μ) (shootV p q μ) univ := ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦
    ⟨hp_pos t, (hd t).1.hasDerivWithinAt, (hd t).2.hasDerivWithinAt⟩
  have hinit0 : shootU p q μ 0 = 1 ∧ shootV p q μ 0 = 0 :=
    ⟨by dsimp [shootU]; rw [TauCeti.dysonSeriesLeft_zero]; rfl,
     by dsimp [shootV]; rw [TauCeti.dysonSeriesLeft_zero]; rfl⟩
  have hsq_pos : ∀ t, 0 < shootU p q μ t ^ 2 + shootV p q μ t ^ 2 := fun t ↦ by
    by_contra hle; push Not at hle
    have hz := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn hp.continuousOn
      (continuous_const.sub hq).continuousOn (hsol.mono (subset_univ _))
      ⟨neg_abs_le t, le_abs_self t⟩
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (shootV p q μ t)]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (shootU p q μ t)]))
      0 ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
    linarith [hz.1, hinit0.1]
  let g : ℝ → ℝ := fun s ↦
    (shootV p q μ s ^ 2 / p s + (μ - q s) * shootU p q μ s ^ 2) /
      (shootU p q μ s ^ 2 + shootV p q μ s ^ 2)
  have hg_cont : Continuous g :=
    (((hV_cont.pow 2).div hp fun s ↦ (hp_pos s).ne').add
      ((continuous_const.sub hq).mul (hU_cont.pow 2))).div
      ((hU_cont.pow 2).add (hV_cont.pow 2)) fun s ↦ (hsq_pos s).ne'
  have hθ_deriv : ∀ t, HasDerivAt (shootTheta p q μ) (g t) t := fun t ↦
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (Real.pi / 2)
  let δ : ℝ → ℝ := fun t ↦
    shootU p q μ t * Real.cos (shootTheta p q μ t) - shootV p q μ t * Real.sin (shootTheta p q μ t)
  let K : ℝ → ℝ := fun t ↦
    shootU p q μ t * shootV p q μ t * ((p t)⁻¹ - (μ - q t)) /
      (shootU p q μ t ^ 2 + shootV p q μ t ^ 2)
  have hδ_deriv : ∀ t, HasDerivAt δ (K t * δ t) t := fun t ↦ by
    refine (((hd t).1.mul ((Real.hasDerivAt_cos _).comp t (hθ_deriv t))).sub
      ((hd t).2.mul ((Real.hasDerivAt_sin _).comp t (hθ_deriv t)))).congr_deriv ?_
    have hsq_ne := (hsq_pos t).ne'; have hp_ne := (hp_pos t).ne'
    dsimp [K, δ, g]; field_simp [hsq_ne, hp_ne]; ring
  have hK_cont : Continuous K :=
    (((hU_cont.mul hV_cont).mul ((hp.inv₀ fun t ↦ (hp_pos t).ne').sub
      (continuous_const.sub hq))).div ((hU_cont.pow 2).add (hV_cont.pow 2))
      fun t ↦ (hsq_pos t).ne')
  have hδ_zero : ∀ t, δ t = 0 := fun t ↦ by
    obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_isMaxOn
      ⟨0, ⟨by linarith [abs_nonneg t], abs_nonneg t⟩⟩ (continuous_abs.comp hK_cont).continuousOn
    refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := δ) (f' := fun s ↦ K s * δ s) (K := |K s₀|) (a := -|t|) (b := |t|) (c := (0 : ℝ))
      (fun s _ ↦ (hδ_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hs₀ hs) (abs_nonneg _))
      ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
      (by dsimp [δ, shootTheta]; simp [hinit0.1, hinit0.2]) t ⟨neg_abs_le t, le_abs_self t⟩
  let σ : ℝ → ℝ := fun t ↦
    shootU p q μ t * Real.sin (shootTheta p q μ t) + shootV p q μ t * Real.cos (shootTheta p q μ t)
  have hσ_sq : ∀ t, σ t ^ 2 = shootR p q μ t ^ 2 := fun t ↦ by
    have hδ0 := hδ_zero t; have hsc := Real.sin_sq_add_cos_sq (shootTheta p q μ t)
    dsimp [shootR]; rw [Real.sq_sqrt (hsq_pos t).le]; simp only [σ, δ] at hδ0 ⊢
    linear_combination (shootU p q μ t ^ 2 + shootV p q μ t ^ 2) * hsc - δ t * hδ0
  have hR_pos : ∀ t, 0 < shootR p q μ t := fun t ↦ Real.sqrt_pos.mpr (hsq_pos t)
  have hσ_eq_R : ∀ t, σ t = shootR p q μ t := fun t ↦ by
    have hθ_cont : Continuous (shootTheta p q μ) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hθ_deriv s).continuousAt
    have hσ_cont : Continuous σ :=
      (hU_cont.mul (Real.continuous_sin.comp hθ_cont)).add
        (hV_cont.mul (Real.continuous_cos.comp hθ_cont))
    by_contra hne
    have hneg : σ t = -shootR p q μ t :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hσ_sq t)).resolve_left hne
    have hσ0 : σ 0 = 1 := by simp [σ, shootTheta, hinit0.1, hinit0.2]
    have hex0 : ∃ s, σ s = 0 := by
      rcases le_total 0 t with ht | ht
      · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' ht hσ_cont.continuousOn
          (by rw [hσ0, hneg]; exact ⟨by linarith [hR_pos t], zero_le_one⟩)
        exact ⟨s, hs0⟩
      · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc ht hσ_cont.continuousOn
          (by rw [hσ0, hneg]; exact ⟨by linarith [hR_pos t], zero_le_one⟩)
        exact ⟨s, hs0⟩
    obtain ⟨s, hs0⟩ := hex0
    have hRs := hσ_sq s; rw [hs0] at hRs; nlinarith [hR_pos s]
  have hU_polar : ∀ t, shootU p q μ t = shootR p q μ t * Real.sin (shootTheta p q μ t) := fun t ↦ by
    have h1 := hσ_eq_R t; have h2 := hδ_zero t; simp only [σ, δ] at h1 h2
    set sn := Real.sin (shootTheta p q μ t); set cs := Real.cos (shootTheta p q μ t)
    have hsc : sn ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    linear_combination sn * h1 + cs * h2 - shootU p q μ t * hsc
  have hV_polar : ∀ t, shootV p q μ t = shootR p q μ t * Real.cos (shootTheta p q μ t) := fun t ↦ by
    have h1 := hσ_eq_R t; have h2 := hδ_zero t; simp only [σ, δ] at h1 h2
    set sn := Real.sin (shootTheta p q μ t); set cs := Real.cos (shootTheta p q μ t)
    have hsc : sn ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    linear_combination cs * h1 - sn * h2 - shootV p q μ t * hsc
  refine ⟨ODE.isPruferSolOn_iff.mpr fun t _ ↦ ⟨hp_pos t, hR_pos t, ?_, ?_⟩,
    hU_polar, hV_polar, by simp [shootTheta]⟩
  · refine (hθ_deriv t).hasDerivWithinAt.congr_deriv ?_
    have hR_ne := (hR_pos t).ne'; dsimp [g]; rw [hU_polar t, hV_polar t]
    field_simp [hR_ne]; rw [div_eq_mul_inv]
    linear_combination -(Real.cos (shootTheta p q μ t) ^ 2 * (p t)⁻¹ +
      (μ - q t) * Real.sin (shootTheta p q μ t) ^ 2) *
      Real.sin_sq_add_cos_sq (shootTheta p q μ t)
  · rw [show shootR p q μ = fun s ↦
        shootU p q μ s * Real.sin (shootTheta p q μ s) +
          shootV p q μ s * Real.cos (shootTheta p q μ s) from funext fun s ↦ (hσ_eq_R s).symm]
    refine (((hd t).1.mul ((Real.hasDerivAt_sin _).comp t (hθ_deriv t))).add
      ((hd t).2.mul ((Real.hasDerivAt_cos _).comp t (hθ_deriv t)))).congr_deriv
      ?_ |>.hasDerivWithinAt
    simp only [Function.comp_apply, g, hU_polar t, hV_polar t]
    set sn := Real.sin (shootTheta p q μ t); set cs := Real.cos (shootTheta p q μ t)
    have hsc : sn ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    field_simp [(hR_pos t).ne']; rw [hsc]; ring

private lemma shootTheta_continuous_in_mu {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp_pos : ∀ t, 0 < p t) : Continuous (fun μ ↦ shootTheta p q μ Real.pi) := by
  have hvec_cont :
      Continuous (fun q' : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (slOp p q q'.1) q'.2 ![1, 0]) :=
    (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) ![1, 0]).continuous.comp
      (TauCeti.continuous_parametric_dysonSeriesLeft (continuous_slOp_uncurry hp hq hp_pos))
  have hU_cont : Continuous (fun q' : ℝ × ℝ ↦ shootU p q q'.1 q'.2) :=
    (continuous_apply (0 : Fin 2)).comp hvec_cont
  have hV_cont : Continuous (fun q' : ℝ × ℝ ↦ shootV p q q'.1 q'.2) :=
    (continuous_apply (1 : Fin 2)).comp hvec_cont
  have hsq_pos :
      ∀ q' : ℝ × ℝ, 0 < shootU p q q'.1 q'.2 ^ 2 + shootV p q q'.1 q'.2 ^ 2 := fun q' ↦ by
    obtain ⟨hpruf, hUp, hVp, _⟩ := shoot_prufer_props hp hq hp_pos q'.1
    rw [hUp q'.2, hVp q'.2]
    exact (hpruf.sq_add_sq_eq_and_pos (mem_univ q'.2)).1 ▸
      (hpruf.sq_add_sq_eq_and_pos (mem_univ q'.2)).2
  exact continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((((hV_cont.pow 2).div (hp.comp continuous_snd) fun q' ↦ (hp_pos q'.2).ne').add
        ((continuous_fst.sub (hq.comp continuous_snd)).mul (hU_cont.pow 2))).div
        ((hU_cont.pow 2).add (hV_cont.pow 2)) fun q' ↦ (hsq_pos q').ne') 0 Real.pi)

private lemma pos_on_Ioc_of_barrier {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : Continuous f) (hfa : 0 < f a)
    (hbar : ∀ t ∈ Ioc a b, f t = 0 → ∃ d > 0, HasDerivWithinAt f d univ t) :
    0 < f b := by
  by_contra hle; push Not at hle
  have hS_ne : {t ∈ Icc a b | f t ≤ 0}.Nonempty := by
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hab.le hf_cont.continuousOn ⟨hle, hfa.le⟩
    exact ⟨t, ht, h0.le⟩
  obtain ⟨t₀, ht₀, ht₀_min⟩ :=
    (IsCompact.of_isClosed_subset isCompact_Icc
      (isClosed_Icc.inter (isClosed_le hf_cont continuous_const))
      fun _ h ↦ h.1).exists_isMinOn hS_ne continuousOn_id
  have hat₀ : a < t₀ := lt_of_le_of_ne ht₀.1.1 fun h ↦ by
    have ht₀_le : f t₀ ≤ 0 := ht₀.2; rw [← h] at ht₀_le; linarith
  have hft₀ : f t₀ = 0 := le_antisymm ht₀.2 (ge_of_tendsto
    (hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT hat₀] with s hs
        by_contra hneg; push Not at hneg
        have hle' : t₀ ≤ s := ht₀_min (⟨⟨hs.1.le, hs.2.le.trans ht₀.1.2⟩, hneg.le⟩ :
          s ∈ {t ∈ Icc a b | f t ≤ 0})
        linarith [hs.2]))
  obtain ⟨d, hd_pos, hder⟩ := hbar t₀ ⟨hat₀, ht₀.1.2⟩ hft₀
  obtain ⟨s, hs_lt, hs_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hat₀)
    (((hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
      (nhdsWithin_mono t₀ fun x (hx : x ∈ Iio t₀) ↦ ⟨mem_univ x, hx.ne⟩)).eventually
      (Ioi_mem_nhds hd_pos))).exists
  simp only [slope_def_field, hft₀, sub_zero] at hs_pos
  have hs_neg := ((div_pos_iff.mp hs_pos).resolve_left (fun h ↦ by linarith [h.2, hs_lt.2])).1
  have hle' : t₀ ≤ s := ht₀_min (⟨⟨hs_lt.1.le, hs_lt.2.le.trans ht₀.1.2⟩, hs_neg.le⟩ :
    s ∈ {t ∈ Icc a b | f t ≤ 0})
  linarith [hs_lt.2]

private lemma shootTheta_bounds {p q ψ₀ : ℝ → ℝ} {p_min q_max z₁ : ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x) (hq_bound : ∀ x, |q x| ≤ q_max)
    (hψ_c2 : ContDiff ℝ 2 ψ₀)
    (hψ_eq : ∀ x, -deriv (fun t ↦ p t * deriv ψ₀ t) x + q x * ψ₀ x = 0)
    (hψ0_pos : 0 < ψ₀ 0) (hdψ0 : deriv ψ₀ 0 = 0)
    (hz₁_mem : z₁ ∈ Ioo 0 Real.pi) (hz₁_zero : ψ₀ z₁ = 0)
    (hz₁_uniq : ∀ x ∈ Ioo 0 Real.pi, ψ₀ x = 0 → x = z₁)
    (hψpi_neg : ψ₀ Real.pi < 0) (hdψpi_pos : 0 < deriv ψ₀ Real.pi) :
    0 < shootTheta p q (-(q_max + 1)) Real.pi ∧
      shootTheta p q (-(q_max + 1)) Real.pi < Real.pi / 2 ∧
      3 * Real.pi / 2 < shootTheta p q 0 Real.pi ∧
      shootTheta p q 0 Real.pi < 2 * Real.pi := by
  have hp_pos : ∀ x, 0 < p x := fun x ↦ lt_of_lt_of_le hp_min (hp_low x)
  set μ_low := -(q_max + 1)
  obtain ⟨hpruf_low, _, _, hθlow0⟩ := shoot_prufer_props hp.continuous hq hp_pos μ_low
  have hθlow_cont : Continuous (shootTheta p q μ_low) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((hpruf_low.hasDerivWithinAt_phase (mem_univ t)).continuousWithinAt).continuousAt univ_mem
  have hlow_pos : 0 < shootTheta p q μ_low Real.pi :=
    pos_on_Ioc_of_barrier Real.pi_pos hθlow_cont (by rw [hθlow0]; positivity) fun t _ ht0 ↦ by
      obtain ⟨hder, hp_inv⟩ := hpruf_low.hasDerivWithinAt_phase_of_sin_eq_zero (mem_univ t)
        (by rw [ht0, Real.sin_zero])
      exact ⟨(p t)⁻¹, hp_inv, hder⟩
  have hlow_lt : shootTheta p q μ_low Real.pi < Real.pi / 2 := by
    have hder_pi2 : ∀ t, shootTheta p q μ_low t = Real.pi / 2 →
        HasDerivWithinAt (shootTheta p q μ_low) (μ_low - q t) univ t := fun t ht ↦ by
      have hd := hpruf_low.hasDerivWithinAt_phase (mem_univ t)
      rw [ht, Real.cos_pi_div_two, Real.sin_pi_div_two] at hd; simpa using hd
    have hneg_slope : ∀ t, μ_low - q t < 0 := fun t ↦ by
      have := neg_abs_le (q t); have := hq_bound t; dsimp [μ_low]; linarith
    obtain ⟨s₁, hs₁_ioo, hs₁_slope⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT Real.pi_pos)
      (((hasDerivWithinAt_iff_tendsto_slope.mp (hder_pi2 0 hθlow0)).mono_left
        (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ⟨mem_univ x, hx.ne'⟩)).eventually
        (Iio_mem_nhds (hneg_slope 0)))).exists
    simp only [slope_def_field, hθlow0, sub_zero] at hs₁_slope
    have hs₁_lt : shootTheta p q μ_low s₁ < Real.pi / 2 := by
      have := ((div_neg_iff.mp hs₁_slope).resolve_left (fun h ↦ by linarith [h.2, hs₁_ioo.1])).1
      linarith
    have hbar := pos_on_Ioc_of_barrier hs₁_ioo.2 (continuous_const.sub hθlow_cont)
      (sub_pos.mpr hs₁_lt) fun t _ ht0 ↦
        ⟨-(μ_low - q t), neg_pos.mpr (hneg_slope t),
          ((hasDerivWithinAt_const t univ (Real.pi / 2)).sub
            (hder_pi2 t (sub_eq_zero.mp ht0).symm)).congr_deriv (zero_sub _)⟩
    dsimp only [Pi.sub_apply] at hbar; linarith
  obtain ⟨hpruf0, hU0p, hV0p, hθ00⟩ := shoot_prufer_props hp.continuous hq hp_pos 0
  have hsol_ψ := isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ (0 : ℝ) - q t) (S := univ)
    (fun x _ ↦ hp_pos x) hp hψ_c2 (fun x _ ↦ by linarith [hψ_eq x])
  have hd0 := shoot_hasDerivAt hp.continuous hq hp_pos 0
  have hsol_0 : ODE.IsSturmLiouvilleSolOn p (fun t ↦ (0 : ℝ) - q t)
      (shootU p q 0) (shootV p q 0) (Icc 0 Real.pi) :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun t _ ↦
      ⟨hp_pos t, (hd0 t).1.hasDerivWithinAt, (hd0 t).2.hasDerivWithinAt⟩
  have hsol_ψ_scaled : ODE.IsSturmLiouvilleSolOn p (fun t ↦ (0 : ℝ) - q t)
      (fun t ↦ ψ₀ t / ψ₀ 0) (fun t ↦ p t * deriv ψ₀ t / ψ₀ 0) (Icc 0 Real.pi) :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun t ht ↦
      ⟨hp_pos t,
        (((hsol_ψ.mono (subset_univ _)).hasDerivWithinAt_left ht).div_const (ψ₀ 0)).congr_deriv
          (div_right_comm _ _ _),
        (((hsol_ψ.mono (subset_univ _)).hasDerivWithinAt_right ht).div_const (ψ₀ 0)).congr_deriv
          (by ring)⟩
  have h0_eq : ∀ t ∈ Icc 0 Real.pi,
      shootU p q 0 t = ψ₀ t / ψ₀ 0 ∧ shootV p q 0 t = p t * deriv ψ₀ t / ψ₀ 0 :=
    ODE.eq_on_Icc_of_isSturmLiouvilleSolOn hp.continuous.continuousOn
      (continuous_const.sub hq).continuousOn hsol_0 hsol_ψ_scaled
      (left_mem_Icc.2 Real.pi_pos.le)
      (by dsimp [shootU]; rw [TauCeti.dysonSeriesLeft_zero]; exact (div_self hψ0_pos.ne').symm)
      (by dsimp [shootV]; rw [TauCeti.dysonSeriesLeft_zero]; simp [hdψ0])
  have hθ0_int_iff : ∀ t ∈ Icc 0 Real.pi, (∃ k : ℤ, shootTheta p q 0 t = k * Real.pi) ↔ t = z₁ :=
    fun t ht ↦ by
      rw [← hpruf0.mul_sin_eq_zero_iff_exists_int_mul_pi (mem_univ t), ← hU0p t,
        (h0_eq t ht).1, div_eq_zero_iff, or_iff_left hψ0_pos.ne']
      refine ⟨fun hψt ↦ ?_, fun htz ↦ htz ▸ hz₁_zero⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h0t
      · linarith
      · rcases eq_or_lt_of_le ht.2 with rfl | htpi
        · linarith
        · exact hz₁_uniq t ⟨h0t, htpi⟩ hψt
  have hθ0_before : ∀ t ∈ Ico 0 z₁, shootTheta p q 0 t ∈ Ioo 0 Real.pi := by
    intro t ht; by_contra hnot
    simp only [mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
        (hpruf0.continuousOn_phase.mono (subset_univ _)) ⟨hle, by rw [hθ00]; positivity⟩
      have := (hθ0_int_iff s ⟨hs.1, hs.2.trans (ht.2.le.trans hz₁_mem.2.le)⟩).mp
        ⟨0, by simp [hs0]⟩
      linarith [hs.2, ht.2]
    · obtain ⟨s, hs, hspi⟩ := intermediate_value_Icc ht.1
        (hpruf0.continuousOn_phase.mono (subset_univ _))
        ⟨by rw [hθ00]; linarith [Real.pi_pos], hge⟩
      have := (hθ0_int_iff s ⟨hs.1, hs.2.trans (ht.2.le.trans hz₁_mem.2.le)⟩).mp
        ⟨1, by simp [hspi]⟩
      linarith [hs.2, ht.2]
  have hθ0_z₁ : shootTheta p q 0 z₁ = Real.pi := by
    obtain ⟨k, hk⟩ := (hθ0_int_iff z₁ (Ioo_subset_Icc_self hz₁_mem)).mpr rfl
    have hlim := ((hpruf0.hasDerivWithinAt_phase (mem_univ z₁)).continuousWithinAt).tendsto
    have hge0 : 0 ≤ shootTheta p q 0 z₁ :=
      ge_of_tendsto (hlim.mono_left (nhdsWithin_mono z₁ (subset_univ (Iio z₁))))
        (by filter_upwards [Ioo_mem_nhdsLT hz₁_mem.1] with s hs
            exact (hθ0_before s ⟨hs.1.le, hs.2⟩).1.le)
    have hlepi : shootTheta p q 0 z₁ ≤ Real.pi :=
      le_of_tendsto (hlim.mono_left (nhdsWithin_mono z₁ (subset_univ (Iio z₁))))
        (by filter_upwards [Ioo_mem_nhdsLT hz₁_mem.1] with s hs
            exact (hθ0_before s ⟨hs.1.le, hs.2⟩).2.le)
    rw [hk] at hge0 hlepi
    have hk0 : (0 : ℤ) ≤ k := by
      by_contra hlt; push Not at hlt; have : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
      nlinarith [Real.pi_pos]
    have hk1 : k ≤ (1 : ℤ) :=
      Int.cast_le.mp (by simpa using (mul_le_iff_le_one_left Real.pi_pos).mp hlepi)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exfalso; have h0 : shootTheta p q 0 z₁ = 0 := by simp [hk]
      obtain ⟨hder, hp_inv_pos⟩ := hpruf0.hasDerivWithinAt_phase_of_sin_eq_zero (mem_univ z₁)
        (by rw [h0, Real.sin_zero])
      obtain ⟨s, hs_lt, hs_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (a := 0) hz₁_mem.1)
        (((hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left
          (nhdsWithin_mono z₁ fun x (hx : x ∈ Iio z₁) ↦ ⟨mem_univ x, hx.ne⟩)).eventually
          (Ioi_mem_nhds hp_inv_pos))).exists
      simp only [slope_def_field, h0, sub_zero] at hs_pos
      have hs_neg := ((div_pos_iff.mp hs_pos).resolve_left (fun h ↦ by linarith [h.2, hs_lt.2])).1
      linarith [(hθ0_before s ⟨hs_lt.1.le, hs_lt.2⟩).1]
    · simpa using hk
  obtain ⟨hder_z₁, hp_inv_z₁⟩ := hpruf0.hasDerivWithinAt_phase_of_sin_eq_zero (mem_univ z₁)
    (by rw [hθ0_z₁, Real.sin_pi])
  obtain ⟨s₁, ⟨hs₁_gt, hs₁_lt_2pi⟩, hs₁_pos⟩ := (Filter.Eventually.and
    (Filter.Eventually.and (Ioo_mem_nhdsGT hz₁_mem.2)
      (((hpruf0.hasDerivWithinAt_phase (mem_univ z₁)).continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono z₁ (subset_univ (Ioi z₁)))).eventually
        (Iio_mem_nhds (by rw [hθ0_z₁]; linarith [Real.pi_pos] :
          shootTheta p q 0 z₁ < 2 * Real.pi))))
    (((hasDerivWithinAt_iff_tendsto_slope.mp hder_z₁).mono_left
      (nhdsWithin_mono z₁ fun x (hx : x ∈ Ioi z₁) ↦ ⟨mem_univ x, hx.ne'⟩)).eventually
      (Ioi_mem_nhds hp_inv_z₁))).exists
  simp only [slope_def_field, hθ0_z₁] at hs₁_pos
  have hs₁_gt_pi : Real.pi < shootTheta p q 0 s₁ := by
    have := ((div_pos_iff.mp hs₁_pos).resolve_right (fun h ↦ by linarith [h.2, hs₁_gt.1])).1
    linarith
  have hθ0_after : ∀ t ∈ Icc s₁ Real.pi, shootTheta p q 0 t ∈ Ioo Real.pi (2 * Real.pi) := by
    intro t ht; by_contra hnot
    simp only [mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · obtain ⟨s, hs, hspi⟩ := intermediate_value_Icc' ht.1
        (hpruf0.continuousOn_phase.mono (subset_univ _)) ⟨hle, hs₁_gt_pi.le⟩
      have := (hθ0_int_iff s ⟨hz₁_mem.1.le.trans (hs₁_gt.1.le.trans hs.1),
        hs.2.trans ht.2⟩).mp ⟨1, by simp [hspi]⟩
      linarith [hs₁_gt.1, hs.1]
    · obtain ⟨s, hs, hs2pi⟩ := intermediate_value_Icc ht.1
        (hpruf0.continuousOn_phase.mono (subset_univ _)) ⟨by linarith [Real.pi_pos, hs₁_gt_pi], hge⟩
      have := (hθ0_int_iff s ⟨hz₁_mem.1.le.trans (hs₁_gt.1.le.trans hs.1),
        hs.2.trans ht.2⟩).mp ⟨2, by push_cast; linarith⟩
      linarith [hs₁_gt.1, hs.1]
  have hθ0_pi_ioo := hθ0_after Real.pi ⟨hs₁_gt.2.le, le_rfl⟩
  have hcos_pos : 0 < Real.cos (shootTheta p q 0 Real.pi) := by
    have hVpi : 0 < shootV p q 0 Real.pi := by
      rw [(h0_eq Real.pi (right_mem_Icc.2 Real.pi_pos.le)).2]
      exact div_pos (mul_pos (hp_pos Real.pi) hdψpi_pos) hψ0_pos
    rw [hV0p Real.pi] at hVpi
    exact pos_of_mul_pos_right hVpi (hpruf0.pos_radius (mem_univ Real.pi)).le
  have hθ0_gt_3pi2 : 3 * Real.pi / 2 < shootTheta p q 0 Real.pi := by
    by_contra hle; push Not at hle
    have hcos_np : Real.cos (shootTheta p q 0 Real.pi) ≤ 0 := by
      rw [← Real.cos_two_pi_sub]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hθ0_pi_ioo.1])
    linarith
  exact ⟨hlow_pos, hlow_lt, hθ0_gt_3pi2, hθ0_pi_ioo.2⟩

private lemma neg_quad3_contradiction {a b d c₀ c₁ c₂ : ℝ}
    (ha : a < 0) (hb : b < 0) (hd : d < 0)
    (hnn : 0 ≤ c₀ ^ 2 * a + c₁ ^ 2 * b + c₂ ^ 2 * d)
    (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) : False := by
  rcases hne with h0 | h1 | h2
  · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg c₁, sq_nonneg c₂]
  · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg c₀, sq_nonneg c₂]
  · have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg c₀, sq_nonneg c₁]

private lemma halfBilinear_even_two_neg_semidef {p q ψ₀ u : ℝ → ℝ} {z₁ μ₀ μ₁ : ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q) (hp_pos : ∀ x, 0 < p x)
    (hψ_c2 : ContDiff ℝ 2 ψ₀)
    (hψ_eq : ∀ x, -deriv (fun t ↦ p t * deriv ψ₀ t) x + q x * ψ₀ x = 0)
    (hψ0_pos : 0 < ψ₀ 0) (hdψ0 : deriv ψ₀ 0 = 0)
    (hz₁_mem : z₁ ∈ Ioo 0 Real.pi) (hz₁_zero : ψ₀ z₁ = 0)
    (hψ_ioo_left : ∀ x ∈ Ioo 0 z₁, ψ₀ x ≠ 0) (hψ_ioo_right : ∀ x ∈ Ioo z₁ Real.pi, ψ₀ x ≠ 0)
    (hψpi_neg : ψ₀ Real.pi < 0)
    (hμ₀_neg : μ₀ < 0) (hμ₁_neg : μ₁ < 0)
    (he₀_c2 : ContDiff ℝ 2 (shootU p q μ₀)) (he₁_c2 : ContDiff ℝ 2 (shootU p q μ₁))
    (he₀_eig : ∀ x, -deriv (fun t ↦ p t * deriv (shootU p q μ₀) t) x +
      q x * shootU p q μ₀ x = μ₀ * shootU p q μ₀ x)
    (he₁_eig : ∀ x, -deriv (fun t ↦ p t * deriv (shootU p q μ₁) t) x +
      q x * shootU p q μ₁ x = μ₁ * shootU p q μ₁ x)
    (hde₀0 : deriv (shootU p q μ₀) 0 = 0) (hde₀pi : deriv (shootU p q μ₀) Real.pi = 0)
    (hde₁0 : deriv (shootU p q μ₁) 0 = 0) (hde₁pi : deriv (shootU p q μ₁) Real.pi = 0)
    (he_orth_half : ∫ x in (0 : ℝ)..Real.pi, shootU p q μ₀ x * shootU p q μ₁ x = 0)
    (hu : ContDiff ℝ 1 u)
    (hu_o0 : ∫ x in (0 : ℝ)..Real.pi, u x * shootU p q μ₀ x = 0)
    (hu_o1 : ∫ x in (0 : ℝ)..Real.pi, u x * shootU p q μ₁ x = 0) :
    0 ≤ halfBilinear p q u u := by
  set e₀ := shootU p q μ₀; set e₁ := shootU p q μ₁
  by_contra hneg; push Not at hneg
  set D := e₀ z₁ * e₁ Real.pi - e₀ Real.pi * e₁ z₁
  obtain ⟨c₀, c₁, c₂, hc_ne, hwc_z₁, hwc_pi⟩ : ∃ c₀ c₁ c₂ : ℝ,
      (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      c₀ * e₀ z₁ + c₁ * e₁ z₁ + c₂ * u z₁ = 0 ∧
      c₀ * e₀ Real.pi + c₁ * e₁ Real.pi + c₂ * u Real.pi = 0 := by
    by_cases hD : D = 0
    · by_cases hrow1 : e₀ z₁ ≠ 0 ∨ e₁ z₁ ≠ 0
      · exact ⟨e₁ z₁, -e₀ z₁, 0, hrow1.elim (fun h ↦ Or.inr (Or.inl (neg_ne_zero.mpr h)))
          Or.inl, by ring, by linear_combination -hD⟩
      · push Not at hrow1
        by_cases hrow2 : e₀ Real.pi ≠ 0 ∨ e₁ Real.pi ≠ 0
        · exact ⟨e₁ Real.pi, -e₀ Real.pi, 0, hrow2.elim
            (fun h ↦ Or.inr (Or.inl (neg_ne_zero.mpr h))) Or.inl,
            by simp [hrow1.1, hrow1.2], by ring⟩
        · push Not at hrow2
          exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hrow1.1], by simp [hrow2.1]⟩
    · refine ⟨(u Real.pi * e₁ z₁ - u z₁ * e₁ Real.pi) / D,
        (u z₁ * e₀ Real.pi - u Real.pi * e₀ z₁) / D, 1, Or.inr (Or.inr one_ne_zero), ?_, ?_⟩
      · field_simp [hD]; ring
      · field_simp [hD]; ring
  let w : ℝ → ℝ := fun x ↦ c₀ * e₀ x + c₁ * e₁ x + c₂ * u x
  have he₀_c1 : ContDiff ℝ 1 e₀ := he₀_c2.of_le (by norm_num)
  have he₁_c1 : ContDiff ℝ 1 e₁ := he₁_c2.of_le (by norm_num)
  have hw_c1 : ContDiff ℝ 1 w :=
    ((contDiff_const.mul he₀_c1).add (contDiff_const.mul he₁_c1)).add (contDiff_const.mul hu)
  have hpic1 := picone_subinterval_identity hz₁_mem.1 hp hq (fun x _ ↦ hp_pos x) hw_c1 hψ_c2
    (fun x _ ↦ hψ_eq x) hψ_ioo_left (fun h ↦ by linarith) (fun _ ↦ hwc_z₁)
  have hpic2 := picone_subinterval_identity hz₁_mem.2 hp hq (fun x _ ↦ hp_pos x) hw_c1 hψ_c2
    (fun x _ ↦ hψ_eq x) hψ_ioo_right (fun _ ↦ hwc_z₁) (fun h ↦ by linarith)
  have hwpi : w Real.pi = 0 := hwc_pi
  simp only [hz₁_zero, hψpi_neg.ne, hψ0_pos.ne', hdψ0, ↓reduceIte, zero_mul, zero_div,
    hwpi, zero_pow two_ne_zero, mul_zero, sub_self, zero_add] at hpic1 hpic2
  have hQ_nn : 0 ≤ halfBilinear p q w w := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (cont_int (f := fun x ↦ p x * deriv w x ^ 2 + q x * w x ^ 2)
        ((hp.continuous.mul ((hw_c1.continuous_deriv le_rfl).pow 2)).add
          (hq.mul (hw_c1.continuous.pow 2))) 0 z₁)
      (cont_int (f := fun x ↦ p x * deriv w x ^ 2 + q x * w x ^ 2)
        ((hp.continuous.mul ((hw_c1.continuous_deriv le_rfl).pow 2)).add
          (hq.mul (hw_c1.continuous.pow 2))) z₁ Real.pi)
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..z₁, (p x * deriv w x ^ 2 + q x * w x ^ 2) := by
      rw [hpic1]; exact intervalIntegral.integral_nonneg hz₁_mem.1.le fun x _ ↦
        mul_nonneg (mul_nonneg (hp_pos x).le (sq_nonneg _)) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ x in z₁..Real.pi, (p x * deriv w x ^ 2 + q x * w x ^ 2) := by
      rw [hpic2]; exact intervalIntegral.integral_nonneg hz₁_mem.2.le fun x _ ↦
        mul_nonneg (mul_nonneg (hp_pos x).le (sq_nonneg _)) (sq_nonneg _)
    have heq : halfBilinear p q w w =
        ∫ x in (0 : ℝ)..Real.pi, (p x * deriv w x ^ 2 + q x * w x ^ 2) :=
      integral_congr fun _ _ ↦ by ring
    linarith
  have hQe0 := halfBilinear_eq_mul_of_eigen hp hq he₀_c2 he₀_c1
    (by simp [hde₀0, hde₀pi]) he₀_eig
  have hQe1 := halfBilinear_eq_mul_of_eigen hp hq he₁_c2 he₁_c1
    (by simp [hde₁0, hde₁pi]) he₁_eig
  have hBe01 := halfBilinear_eq_mul_of_eigen hp hq he₀_c2 he₁_c1
    (by simp [hde₀0, hde₀pi]) he₀_eig
  have hBe0u := halfBilinear_eq_mul_of_eigen hp hq he₀_c2 hu
    (by simp [hde₀0, hde₀pi]) he₀_eig
  have hBe1u := halfBilinear_eq_mul_of_eigen hp hq he₁_c2 hu
    (by simp [hde₁0, hde₁pi]) he₁_eig
  rw [he_orth_half, mul_zero] at hBe01
  rw [show ∫ x in (0 : ℝ)..Real.pi, e₀ x * u x = 0 by
    rw [integral_congr fun _ _ ↦ mul_comm _ _]; exact hu_o0, mul_zero] at hBe0u
  rw [show ∫ x in (0 : ℝ)..Real.pi, e₁ x * u x = 0 by
    rw [integral_congr fun _ _ ↦ mul_comm _ _]; exact hu_o1, mul_zero] at hBe1u
  have hQ_exp : halfBilinear p q w w =
      c₀ ^ 2 * halfBilinear p q e₀ e₀ + c₁ ^ 2 * halfBilinear p q e₁ e₁ +
      c₂ ^ 2 * halfBilinear p q u u + 2 * c₀ * c₁ * halfBilinear p q e₀ e₁ +
      2 * c₀ * c₂ * halfBilinear p q e₀ u + 2 * c₁ * c₂ * halfBilinear p q e₁ u := by
    have h3 : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
        halfBilinear p q f w =
          c₀ * halfBilinear p q f e₀ + c₁ * halfBilinear p q f e₁ + c₂ * halfBilinear p q f u :=
      fun f hf ↦ by
        dsimp [w]
        rw [halfBilinear_add_right hp.continuous hq hf ((contDiff_const.mul he₀_c1).add
              (contDiff_const.mul he₁_c1)) (contDiff_const.mul hu),
          halfBilinear_add_right hp.continuous hq hf (contDiff_const.mul he₀_c1)
            (contDiff_const.mul he₁_c1),
          halfBilinear_smul_right he₀_c1 c₀, halfBilinear_smul_right he₁_c1 c₁,
          halfBilinear_smul_right hu c₂]
    dsimp [w]
    rw [halfBilinear_add_left hp.continuous hq ((contDiff_const.mul he₀_c1).add
          (contDiff_const.mul he₁_c1)) (contDiff_const.mul hu) hw_c1,
      halfBilinear_add_left hp.continuous hq (contDiff_const.mul he₀_c1)
        (contDiff_const.mul he₁_c1) hw_c1,
      halfBilinear_smul_left he₀_c1 c₀, halfBilinear_smul_left he₁_c1 c₁,
      halfBilinear_smul_left hu c₂, h3 e₀ he₀_c1, h3 e₁ he₁_c1, h3 u hu,
      halfBilinear_symm p q e₁ e₀, halfBilinear_symm p q u e₀, halfBilinear_symm p q u e₁]
    ring
  have hNe0 : 0 < ∫ x in (0 : ℝ)..Real.pi, e₀ x * e₀ x :=
    intervalIntegral.integral_pos Real.pi_pos
      (he₀_c2.continuous.mul he₀_c2.continuous).continuousOn
      (fun x _ ↦ mul_self_nonneg (e₀ x))
      ⟨0, left_mem_Icc.2 Real.pi_pos.le, by
        have h0 : e₀ 0 = 1 := by dsimp [e₀, shootU]; rw [TauCeti.dysonSeriesLeft_zero]; rfl
        rw [h0]; positivity⟩
  have hNe1 : 0 < ∫ x in (0 : ℝ)..Real.pi, e₁ x * e₁ x :=
    intervalIntegral.integral_pos Real.pi_pos
      (he₁_c2.continuous.mul he₁_c2.continuous).continuousOn
      (fun x _ ↦ mul_self_nonneg (e₁ x))
      ⟨0, left_mem_Icc.2 Real.pi_pos.le, by
        have h0 : e₁ 0 = 1 := by dsimp [e₁, shootU]; rw [TauCeti.dysonSeriesLeft_zero]; rfl
        rw [h0]; positivity⟩
  rw [hQ_exp, hQe0, hQe1, hBe01, hBe0u, hBe1u] at hQ_nn
  exact neg_quad3_contradiction (mul_neg_of_neg_of_pos hμ₀_neg hNe0)
    (mul_neg_of_neg_of_pos hμ₁_neg hNe1) hneg (by linarith) hc_ne

/-- **Even-sector 2-negative-eigenvalue count and coercive spectral gap.** Given even
$2\pi$-periodic $C^1$ $p > 0$ and continuous even $q$ with $|q(x)| \le q_{\max}$, and an even $C^2$
solution $\psi_0$ of $-(p \psi_0')' + q \psi_0 = 0$ with $\psi_0(0) > 0$, $\psi_0'(0) = 0$, a unique
zero $z_1 \in (0, \pi)$, $\psi_0(\pi) < 0$, and $\psi_0'(\pi) > 0$:
1. There exist even $2\pi$-periodic $C^2$ eigenfunctions $e_0, e_1$ with eigenvalues
   $\mu_0 < \mu_1 < 0$ satisfying $\int_{-\pi}^{\pi} e_0(x) e_1(x)\,dx = 0$;
2. There exists $\alpha_{\mathrm{even}} > 0$ such that every even $2\pi$-periodic $C^1$ function $w$
   orthogonal to both $e_0$ and $e_1$ on $[-\pi, \pi]$ satisfies
   $\alpha_{\mathrm{even}} \int_{-\pi}^{\pi} (w(x)^2 + w'(x)^2)\,dx \le \mathcal{Q}_{p,q}(w)$. -/
theorem even_sector_two_negative_eigenvalues_and_gap {p q ψ₀ : ℝ → ℝ} {p_min q_max z₁ : ℝ}
    (hp_per : Function.Periodic p (2 * Real.pi)) (hq_per : Function.Periodic q (2 * Real.pi))
    (hp_even : ∀ x, p (-x) = p x) (hq_even : ∀ x, q (-x) = q x)
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x) (hq_bound : ∀ x, |q x| ≤ q_max)
    (hψ_c2 : ContDiff ℝ 2 ψ₀)
    (hψ_eq : ∀ x, -deriv (fun t ↦ p t * deriv ψ₀ t) x + q x * ψ₀ x = 0)
    (hψ0_pos : 0 < ψ₀ 0) (hdψ0 : deriv ψ₀ 0 = 0)
    (hz₁_mem : z₁ ∈ Ioo 0 Real.pi) (hz₁_zero : ψ₀ z₁ = 0)
    (hz₁_uniq : ∀ x ∈ Ioo 0 Real.pi, ψ₀ x = 0 → x = z₁)
    (hψpi_neg : ψ₀ Real.pi < 0) (hdψpi_pos : 0 < deriv ψ₀ Real.pi) :
    ∃ (μ₀ μ₁ : ℝ) (e₀ e₁ : ℝ → ℝ),
      μ₀ < μ₁ ∧ μ₁ < 0 ∧
      e₀ 0 = 1 ∧ e₁ 0 = 1 ∧
      Function.Periodic e₀ (2 * Real.pi) ∧ (∀ x, e₀ (-x) = e₀ x) ∧ ContDiff ℝ 2 e₀ ∧
      (∀ x, -deriv (fun t ↦ p t * deriv e₀ t) x + q x * e₀ x = μ₀ * e₀ x) ∧
      Function.Periodic e₁ (2 * Real.pi) ∧ (∀ x, e₁ (-x) = e₁ x) ∧ ContDiff ℝ 2 e₁ ∧
      (∀ x, -deriv (fun t ↦ p t * deriv e₁ t) x + q x * e₁ x = μ₁ * e₁ x) ∧
      (∫ x in (-Real.pi)..Real.pi, e₀ x * e₁ x = 0) ∧
      ∃ α_even > 0, ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → (∀ x, w (-x) = w x) →
        ContDiff ℝ 1 w → (∫ x in (-Real.pi)..Real.pi, w x * e₀ x = 0) →
        (∫ x in (-Real.pi)..Real.pi, w x * e₁ x = 0) →
        α_even * ∫ x in (-Real.pi)..Real.pi, (w x ^ 2 + deriv w x ^ 2) ≤ slQuadForm p q w := by
  have hp_pos : ∀ x, 0 < p x := fun x ↦ lt_of_lt_of_le hp_min (hp_low x)
  set μ_low := -(q_max + 1)
  have hμ_low_neg : μ_low < 0 := by
    have := abs_nonneg (q 0); have := hq_bound 0; dsimp [μ_low]; linarith
  obtain ⟨hlow_pos, hlow_lt, h0_gt, h0_lt⟩ := shootTheta_bounds hp hq hp_min hp_low hq_bound
    hψ_c2 hψ_eq hψ0_pos hdψ0 hz₁_mem hz₁_zero hz₁_uniq hψpi_neg hdψpi_pos
  have hθ_cont : ContinuousOn (fun μ ↦ shootTheta p q μ Real.pi) (Icc μ_low 0) :=
    (shootTheta_continuous_in_mu hp.continuous hq hp_pos).continuousOn
  obtain ⟨μ₀, hμ₀_mem, hθμ₀⟩ := intermediate_value_Icc hμ_low_neg.le hθ_cont
    (show Real.pi / 2 ∈ Icc (shootTheta p q μ_low Real.pi) (shootTheta p q 0 Real.pi) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  obtain ⟨μ₁, hμ₁_mem, hθμ₁⟩ := intermediate_value_Icc hμ_low_neg.le hθ_cont
    (show 3 * Real.pi / 2 ∈ Icc (shootTheta p q μ_low Real.pi) (shootTheta p q 0 Real.pi) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  dsimp only at hθμ₀ hθμ₁
  have hθ_mono : ∀ {a b : ℝ}, a ≤ b → shootTheta p q a Real.pi ≤ shootTheta p q b Real.pi :=
    fun {a b} hab ↦ by
      obtain ⟨hpruf_a, _, _, hθa0⟩ := shoot_prufer_props hp.continuous hq hp_pos a
      obtain ⟨hpruf_b, _, _, hθb0⟩ := shoot_prufer_props hp.continuous hq hp_pos b
      exact ODE.prufer_phase_le hp.continuous.continuousOn
        (continuous_const.sub hq).continuousOn (fun t _ ↦ hp_pos t) (fun _ _ ↦ le_rfl)
        (fun t _ ↦ by dsimp; linarith) (hpruf_a.continuousOn_phase.mono (subset_univ _))
        (hpruf_b.continuousOn_phase.mono (subset_univ _))
        (fun t _ ↦ (hpruf_a.hasDerivWithinAt_phase (mem_univ t)).mono_of_mem_nhdsWithin univ_mem)
        (fun t _ ↦ (hpruf_b.hasDerivWithinAt_phase (mem_univ t)).mono_of_mem_nhdsWithin univ_mem)
        (by rw [hθa0, hθb0]) Real.pi (right_mem_Icc.2 Real.pi_pos.le)
  have hμ₀_lt_μ₁ : μ₀ < μ₁ := by
    by_contra hle; push Not at hle
    have := hθ_mono hle; rw [hθμ₀, hθμ₁] at this; linarith [Real.pi_pos]
  have hμ₁_lt_0 : μ₁ < 0 := lt_of_le_of_ne hμ₁_mem.2 fun h0 ↦ by
    rw [h0] at hθμ₁; linarith [Real.pi_pos]
  obtain ⟨_, he₀_c2, he₀_eig, he₀_even, he₀_per_imp⟩ :=
    shoot_sl_props hp_per hq_per hp_even hq_even hp hq hp_pos μ₀
  obtain ⟨_, he₁_c2, he₁_eig, he₁_even, he₁_per_imp⟩ :=
    shoot_sl_props hp_per hq_per hp_even hq_even hp hq hp_pos μ₁
  obtain ⟨_, _, hV0_polar, _⟩ := shoot_prufer_props hp.continuous hq hp_pos μ₀
  obtain ⟨_, _, hV1_polar, _⟩ := shoot_prufer_props hp.continuous hq hp_pos μ₁
  have hVμ₀ : shootV p q μ₀ Real.pi = 0 := by
    rw [hV0_polar Real.pi, hθμ₀, Real.cos_pi_div_two, mul_zero]
  have hVμ₁ : shootV p q μ₁ Real.pi = 0 := by
    rw [hV1_polar Real.pi, hθμ₁, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  set e₀ := shootU p q μ₀; set e₁ := shootU p q μ₁
  have he₀_per := he₀_per_imp hVμ₀; have he₁_per := he₁_per_imp hVμ₁
  have he_orth_full : ∫ x in (-Real.pi)..Real.pi, e₀ x * e₁ x = 0 := by
    have h01 := slBilinearForm_eq_mul_of_eigen hp_per he₀_per he₁_per hp hq he₀_c2
      (he₁_c2.of_le (by norm_num)) he₀_eig
    have h10 := slBilinearForm_eq_mul_of_eigen hp_per he₁_per he₀_per hp hq he₁_c2
      (he₀_c2.of_le (by norm_num)) he₁_eig
    have hsym := slBilinearForm_symm p q e₀ e₁
    rw [integral_congr (g := fun x ↦ e₀ x * e₁ x) fun _ _ ↦ mul_comm _ _] at h10
    have hdiff : (μ₀ - μ₁) * ∫ x in (-Real.pi)..Real.pi, e₀ x * e₁ x = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hμ₀_lt_μ₁.ne)
  have he_orth_half : ∫ x in (0 : ℝ)..Real.pi, e₀ x * e₁ x = 0 := by
    have h2 := integral_neg_pi_pi_eq_two_mul_of_even
      (show Continuous (fun x ↦ e₀ x * e₁ x) from he₀_c2.continuous.mul he₁_c2.continuous)
      fun x ↦ by rw [he₀_even x, he₁_even x]
    linarith
  obtain ⟨hde₀0, hde₀pi⟩ := deriv_eq_zero_at_zero_and_pi_of_even_periodic he₀_per he₀_even
    (he₀_c2.differentiable (by norm_num))
  obtain ⟨hde₁0, hde₁pi⟩ := deriv_eq_zero_at_zero_and_pi_of_even_periodic he₁_per he₁_even
    (he₁_c2.differentiable (by norm_num))
  have hno_zero := even_sector_zero_not_eigenvalue hp hq hp_min hp_low hψ_c2 hψ_eq
    hdψ0 hdψpi_pos
  have hV0_ne : shootV p q 0 Real.pi ≠ 0 := fun hV0 ↦ by
    obtain ⟨_, hU0_c2, hU0_eig, hU0_even, hU0_per⟩ :=
      shoot_sl_props hp_per hq_per hp_even hq_even hp hq hp_pos 0
    have := hno_zero (shootU p q 0) (hU0_per hV0) hU0_even hU0_c2
      (fun x ↦ by simpa using hU0_eig x) 0
    simp [shootU] at this
  have hψ_ioo_left : ∀ x ∈ Ioo 0 z₁, ψ₀ x ≠ 0 := fun x hx h0 ↦ by
    have := hz₁_uniq x ⟨hx.1, hx.2.trans hz₁_mem.2⟩ h0; linarith [hx.2]
  have hψ_ioo_right : ∀ x ∈ Ioo z₁ Real.pi, ψ₀ x ≠ 0 := fun x hx h0 ↦ by
    have := hz₁_uniq x ⟨hz₁_mem.1.trans hx.1, hx.2⟩ h0; linarith [hx.1]
  obtain ⟨C_ev, hC_ev_pos, hC_ev⟩ := l2_bound_of_quad_nonneg_on_orth (e₀ := e₀) (e₁ := e₁)
    (μ₀ := μ₀) (μ₁ := μ₁) hp hq hp_min hp_low hq_bound
    (fun u ↦ ContDiff ℝ 1 u ∧ deriv u 0 = 0 ∧ deriv u Real.pi = 0)
    (fun c u hu ↦ ⟨contDiff_const.mul hu.1,
      by rw [((hu.1.differentiable one_ne_zero 0).hasDerivAt.const_mul c).deriv, hu.2.1, mul_zero],
      by rw [((hu.1.differentiable one_ne_zero Real.pi).hasDerivAt.const_mul c).deriv,
        hu.2.2, mul_zero]⟩)
    (fun u v hu hv ↦ ⟨hu.1.sub hv.1,
      by rw [show deriv (fun x ↦ u x - v x) 0 = deriv u 0 - deriv v 0 from
          ((hu.1.differentiable one_ne_zero 0).hasDerivAt.sub
            (hv.1.differentiable one_ne_zero 0).hasDerivAt).deriv, hu.2.1, hv.2.1, sub_zero],
      by rw [show deriv (fun x ↦ u x - v x) Real.pi = deriv u Real.pi - deriv v Real.pi from
          ((hu.1.differentiable one_ne_zero Real.pi).hasDerivAt.sub
            (hv.1.differentiable one_ne_zero Real.pi).hasDerivAt).deriv,
        hu.2.2, hv.2.2, sub_zero]⟩)
    (fun u v _ _ hu hv ↦ by simp [hu.2.1, hu.2.2])
    he₀_c2 he₁_c2 ⟨he₀_c2.of_le (by norm_num), hde₀0, hde₀pi⟩
    ⟨he₁_c2.of_le (by norm_num), hde₁0, hde₁pi⟩ he₀_eig he₁_eig he_orth_half
    (fun u hu _ hu_o0 hu_o1 ↦ halfBilinear_even_two_neg_semidef hp hq hp_pos hψ_c2 hψ_eq
      hψ0_pos hdψ0 hz₁_mem hz₁_zero hψ_ioo_left hψ_ioo_right hψpi_neg
      (hμ₀_lt_μ₁.trans hμ₁_lt_0) hμ₁_lt_0 he₀_c2 he₁_c2 he₀_eig he₁_eig
      hde₀0 hde₀pi hde₁0 hde₁pi he_orth_half hu hu_o0 hu_o1)
    (fun f hf _ _ ↦ by
      obtain ⟨y₀, hy₀_c2, _, hpy₀0, hy₀_eq⟩ := ivp_inhom_sl_exists hp hq hf hp_pos 0 0
      obtain ⟨_, hU0_c2, hU0_eig, _, _⟩ :=
        shoot_sl_props hp_per hq_per hp_even hq_even hp hq hp_pos 0
      have hd0 := shoot_hasDerivAt hp.continuous hq hp_pos 0
      have hU0_der : ∀ t, p t * deriv (shootU p q 0) t = shootV p q 0 t := fun t ↦ by
        rw [(hd0 t).1.deriv, mul_div_cancel₀ _ (hp_pos t).ne']
      set c := -(p Real.pi * deriv y₀ Real.pi) / shootV p q 0 Real.pi
      let v : ℝ → ℝ := fun x ↦ y₀ x + c * shootU p q 0 x
      have hv_c2 : ContDiff ℝ 2 v := hy₀_c2.add (contDiff_const.mul hU0_c2)
      have hdv : ∀ x, deriv v x = deriv y₀ x + c * deriv (shootU p q 0) x := fun x ↦
        ((hy₀_c2.differentiable (by norm_num) x).hasDerivAt.add
          ((hU0_c2.differentiable (by norm_num) x).hasDerivAt.const_mul c)).deriv
      have hdv0 : deriv v 0 = 0 := by
        have hy0' : deriv y₀ 0 = 0 :=
          (mul_eq_zero.mp hpy₀0).resolve_left (hp_pos 0).ne'
        have hU0' : deriv (shootU p q 0) 0 = 0 := by
          have := hU0_der 0; simp [shootV] at this; exact this.resolve_left (hp_pos 0).ne'
        rw [hdv 0, hy0', hU0', mul_zero, add_zero]
      have hdvpi : deriv v Real.pi = 0 := by
        have h1 : p Real.pi * deriv v Real.pi = 0 := by
          rw [hdv Real.pi, mul_add, ← mul_assoc, mul_comm (p Real.pi) c, mul_assoc,
            hU0_der Real.pi]; dsimp [c]; field_simp [hV0_ne]; ring
        exact (mul_eq_zero.mp h1).resolve_left (hp_pos Real.pi).ne'
      have hv_eq : ∀ x, -deriv (fun t ↦ p t * deriv v t) x + q x * v x = f x := fun x ↦ by
        have hpv : (fun t ↦ p t * deriv v t) =
            fun t ↦ p t * deriv y₀ t + c * (p t * deriv (shootU p q 0) t) :=
          funext fun t ↦ by rw [hdv t]; ring
        have hpy_c1 : ContDiff ℝ 1 (fun t ↦ p t * deriv y₀ t) :=
          hp.mul (contDiff_succ_iff_deriv.mp hy₀_c2).2.2
        have hpU_c1 : ContDiff ℝ 1 (fun t ↦ p t * deriv (shootU p q 0) t) :=
          hp.mul (contDiff_succ_iff_deriv.mp hU0_c2).2.2
        have hsum_der : deriv (fun t ↦ p t * deriv y₀ t + c * (p t * deriv (shootU p q 0) t)) x =
            deriv (fun t ↦ p t * deriv y₀ t) x +
              c * deriv (fun t ↦ p t * deriv (shootU p q 0) t) x :=
          ((hpy_c1.differentiable one_ne_zero x).hasDerivAt.add
            ((hpU_c1.differentiable one_ne_zero x).hasDerivAt.const_mul c)).deriv
        rw [hpv, hsum_der]
        have hU0_0 := hU0_eig x; simp only [zero_mul] at hU0_0
        dsimp [v]; linear_combination hy₀_eq x + c * hU0_0
      exact ⟨v, hv_c2, ⟨hv_c2.of_le (by norm_num), hdv0, hdvpi⟩, hv_eq⟩)
  have hq_nn : 0 ≤ q_max := (abs_nonneg (q 0)).trans (hq_bound 0)
  refine ⟨μ₀, μ₁, e₀, e₁, hμ₀_lt_μ₁, hμ₁_lt_0, by simp [e₀, shootU], by simp [e₁, shootU],
    he₀_per, he₀_even, he₀_c2, he₀_eig,
    he₁_per, he₁_even, he₁_c2, he₁_eig, he_orth_full,
    1 / (C_ev + (1 + q_max * C_ev) / p_min), by positivity,
    fun w hw_per hw_even hw_c1 ho0 ho1 ↦ ?_⟩
  obtain ⟨hdw0, hdwpi⟩ := deriv_eq_zero_at_zero_and_pi_of_even_periodic hw_per hw_even
    (hw_c1.differentiable one_ne_zero)
  have ho0_half : ∫ x in (0 : ℝ)..Real.pi, w x * e₀ x = 0 := by
    have h2 := integral_neg_pi_pi_eq_two_mul_of_even
      (show Continuous (fun x ↦ w x * e₀ x) from hw_c1.continuous.mul he₀_c2.continuous)
      fun x ↦ by rw [hw_even x, he₀_even x]
    linarith
  have ho1_half : ∫ x in (0 : ℝ)..Real.pi, w x * e₁ x = 0 := by
    have h2 := integral_neg_pi_pi_eq_two_mul_of_even
      (show Continuous (fun x ↦ w x * e₁ x) from hw_c1.continuous.mul he₁_c2.continuous)
      fun x ↦ by rw [hw_even x, he₁_even x]
    linarith
  exact spectral_gap_from_half (s := 1) hp.continuous hq hw_c1 hp_min hp_low hq_bound hC_ev_pos
    (fun x ↦ by simp [hw_even x]) (one_pow 2)
    (slQuadForm_eq_two_mul_halfBilinear_of_parity (s := 1) hp_even hq_even hp.continuous hq hw_c1
      (fun x ↦ by simp [hw_even x]) (one_pow 2))
    (hC_ev w hw_c1 ⟨hw_c1, hdw0, hdwpi⟩ ho0_half ho1_half)

/-! ### Sylvester $2 \times 2$ Schur-Complement Inertia Lemmas -/

private lemma bilinear_lincomb2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a₁ a₂ b₁ b₂ : ℝ) (x₁ x₂ y₁ y₂ : E) :
    B (a₁ • x₁ + a₂ • x₂) (b₁ • y₁ + b₂ • y₂) =
      a₁ * b₁ * B x₁ y₁ + a₁ * b₂ * B x₁ y₂ + a₂ * b₁ * B x₂ y₁ + a₂ * b₂ * B x₂ y₂ := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

private lemma bilinear_quad_orth3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    {e₀ e₁ u : E} (he₀₁ : B e₀ e₁ = 0) (he₀u : B e₀ u = 0) (he₁u : B e₁ u = 0)
    (a₀ a₁ : ℝ) :
    B (a₀ • e₀ + a₁ • e₁ + u) (a₀ • e₀ + a₁ • e₁ + u) =
      a₀ ^ 2 * B e₀ e₀ + a₁ ^ 2 * B e₁ e₁ + B u u := by
  have h10 : B e₁ e₀ = 0 := by rw [hB_symm, he₀₁]
  have hu0 : B u e₀ = 0 := by rw [hB_symm, he₀u]
  have hu1 : B u e₁ = 0 := by rw [hB_symm, he₁u]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    he₀₁, he₀u, he₁u, h10, hu0, hu1]; ring

private lemma orth2_proj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    {e₀ e₁ : E} {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ≠ 0) (hμ₁ : μ₁ ≠ 0)
    (he₀_norm : B e₀ e₀ = μ₀) (he₁_norm : B e₁ e₁ = μ₁) (he₀₁ : B e₀ e₁ = 0) (x : E) :
    B e₀ (x - ((B e₀ x / μ₀) • e₀ + (B e₁ x / μ₁) • e₁)) = 0 ∧
    B e₁ (x - ((B e₀ x / μ₀) • e₀ + (B e₁ x / μ₁) • e₁)) = 0 ∧
    x = (B e₀ x / μ₀) • e₀ + (B e₁ x / μ₁) • e₁ +
      (x - ((B e₀ x / μ₀) • e₀ + (B e₁ x / μ₁) • e₁)) := by
  have he10 : B e₁ e₀ = 0 := by rw [hB_symm, he₀₁]
  refine ⟨?_, ?_, by abel⟩
  · simp only [map_sub, map_add, map_smul, he₀_norm, he₀₁, smul_eq_mul, div_mul_cancel₀ _ hμ₀]
    ring
  · simp only [map_sub, map_add, map_smul, he₁_norm, he10, smul_eq_mul, div_mul_cancel₀ _ hμ₁]
    ring

private lemma bilinear_cs_orth {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    {e₀ e₁ : E} (hsemi : ∀ u : E, B e₀ u = 0 → B e₁ u = 0 → 0 ≤ B u u)
    {w u : E} (hw0 : B e₀ w = 0) (hw1 : B e₁ w = 0) (hu0 : B e₀ u = 0) (hu1 : B e₁ u = 0) :
    B w u ^ 2 ≤ B w w * B u u :=
  cauchy_schwarz_of_quad_nonneg (hsemi u hu0 hu1) fun t ↦ by
    have h := hsemi (w - t • u)
      (by simp only [map_sub, map_smul, hu0, hw0, smul_eq_mul, mul_zero, sub_zero])
      (by simp only [map_sub, map_smul, hu1, hw1, smul_eq_mul, mul_zero, sub_zero])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB_symm u w] at h
    linarith

private lemma schur_cross_bound {δ BuWu BuWu_u Buu : ℝ}
    (hcross_nn : 0 ≤ BuWu) (hδ_lt1 : δ < 1)
    (hBuW_le : BuWu_u ≤ (1 - δ) * BuWu) (hcs : BuWu ^ 2 ≤ BuWu_u * Buu) (hBuu_nn : 0 ≤ Buu) :
    BuWu ≤ (1 - δ) * Buu ∧ δ * Buu ≤ Buu - BuWu := by
  have h1 : BuWu ≤ (1 - δ) * Buu := by
    rcases eq_or_lt_of_le hcross_nn with hc_0 | hc_pos'
    · rw [← hc_0]; exact mul_nonneg (sub_nonneg.mpr hδ_lt1.le) hBuu_nn
    · have hcs' : BuWu * BuWu ≤ BuWu_u * Buu := by rw [← sq]; exact hcs
      have h2 : BuWu * BuWu ≤ BuWu * ((1 - δ) * Buu) :=
        hcs'.trans ((mul_le_mul_of_nonneg_right hBuW_le hBuu_nn).trans_eq (by ring))
      exact le_of_mul_le_mul_left h2 hc_pos'
  refine ⟨h1, ?_⟩
  have h2 : Buu - (1 - δ) * Buu ≤ Buu - BuWu := sub_le_sub_left h1 Buu
  have h3 : Buu - (1 - δ) * Buu = δ * Buu := by ring
  rwa [h3] at h2

private lemma schur_norm_bound {μ₀ μ₁ c_pos δ C_N a₀ a₁ BuWu Buu Ne₀ Ne₁ Nu : ℝ}
    (hμ₀ : μ₀ < 0) (hμ₁ : μ₁ < 0) (hc_pos : 0 < c_pos) (hδ_pos : 0 < δ)
    (hCN_pos : 0 < C_N) (hCN_def : C_N = 4 * (Ne₀ / (-μ₀) + Ne₁ / (-μ₁)) + 2 / c_pos)
    (hcross' : BuWu = (-μ₀) * a₀ ^ 2 + (-μ₁) * a₁ ^ 2)
    (hBuWu_le : BuWu ≤ Buu) (hBvv_low : δ * Buu ≤ Buu - BuWu)
    (hNe₀ : 0 ≤ Ne₀) (hNe₁ : 0 ≤ Ne₁) (hNu_le : c_pos * Nu ≤ Buu) :
    δ / C_N * (2 * (2 * (a₀ ^ 2 * Ne₀ + a₁ ^ 2 * Ne₁) + Nu)) ≤ Buu - BuWu := by
  have hmu0 : 0 ≤ -μ₀ := by linarith
  have hmu1 : 0 ≤ -μ₁ := by linarith
  have ha0_le_Buu : a₀ ^ 2 * (-μ₀) ≤ Buu := by
    have h1 : a₀ ^ 2 * (-μ₀) ≤ BuWu := by
      rw [hcross', mul_comm (a₀ ^ 2) (-μ₀)]
      exact le_add_of_nonneg_right (mul_nonneg hmu1 (sq_nonneg a₁))
    exact h1.trans hBuWu_le
  have ha1_le_Buu : a₁ ^ 2 * (-μ₁) ≤ Buu := by
    have h1 : a₁ ^ 2 * (-μ₁) ≤ BuWu := by
      rw [hcross', mul_comm (a₁ ^ 2) (-μ₁)]
      exact le_add_of_nonneg_left (mul_nonneg hmu0 (sq_nonneg a₀))
    exact h1.trans hBuWu_le
  have ha0_sq : a₀ ^ 2 * Ne₀ ≤ (Ne₀ / (-μ₀)) * Buu := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (neg_pos.mpr hμ₀)]
    calc a₀ ^ 2 * Ne₀ * (-μ₀) = (a₀ ^ 2 * (-μ₀)) * Ne₀ := by ring
      _ ≤ Buu * Ne₀ := mul_le_mul_of_nonneg_right ha0_le_Buu hNe₀
      _ = Ne₀ * Buu := mul_comm _ _
  have ha1_sq : a₁ ^ 2 * Ne₁ ≤ (Ne₁ / (-μ₁)) * Buu := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (neg_pos.mpr hμ₁)]
    calc a₁ ^ 2 * Ne₁ * (-μ₁) = (a₁ ^ 2 * (-μ₁)) * Ne₁ := by ring
      _ ≤ Buu * Ne₁ := mul_le_mul_of_nonneg_right ha1_le_Buu hNe₁
      _ = Ne₁ * Buu := mul_comm _ _
  have hNu : Nu ≤ (1 / c_pos) * Buu := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc_pos]; exact (mul_comm Nu c_pos).le.trans hNu_le
  have hNv_le : 2 * (2 * (a₀ ^ 2 * Ne₀ + a₁ ^ 2 * Ne₁) + Nu) ≤ C_N * Buu := by
    calc 2 * (2 * (a₀ ^ 2 * Ne₀ + a₁ ^ 2 * Ne₁) + Nu)
        ≤ 2 * (2 * ((Ne₀ / (-μ₀)) * Buu + (Ne₁ / (-μ₁)) * Buu) + (1 / c_pos) * Buu) := by gcongr
      _ = (4 * (Ne₀ / (-μ₀) + Ne₁ / (-μ₁)) + 2 / c_pos) * Buu := by ring
      _ = C_N * Buu := by rw [← hCN_def]
  calc δ / C_N * (2 * (2 * (a₀ ^ 2 * Ne₀ + a₁ ^ 2 * Ne₁) + Nu))
      ≤ δ / C_N * (C_N * Buu) := mul_le_mul_of_nonneg_left hNv_le (div_nonneg hδ_pos.le hCN_pos.le)
    _ = δ * Buu := by rw [← mul_assoc, div_mul_cancel₀ _ hCN_pos.ne']
    _ ≤ Buu - BuWu := hBvv_low

private lemma schur_pos_det_real_bounds
    {μ₀ μ₁ c_pos m_w K_w γ δ C_N a₀ a₁ α β w₀ z₀ w₁ z₁ Bww Bzz BuWu BuWu_u Buu Ne₀ Ne₁ Nu : ℝ}
    (hμ₀ : μ₀ < 0) (hμ₁ : μ₁ < 0) (hc_pos : 0 < c_pos)
    (hm1 : m_w ≤ -Bww) (hm2 : m_w ≤ -Bzz)
    (hK_pos : 0 < K_w) (hK_def : K_w = w₀ ^ 2 + z₀ ^ 2 + w₁ ^ 2 + z₁ ^ 2 + 1)
    (hγ_def : γ = m_w / K_w) (hγ_pos : 0 < γ)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hδ_le : δ ≤ γ / (|μ₀| + |μ₁| + 1))
    (hCN_pos : 0 < C_N) (hCN_def : C_N = 4 * (Ne₀ / (-μ₀) + Ne₁ / (-μ₁)) + 2 / c_pos)
    (ha0_eq : α * w₀ + β * z₀ = a₀) (ha1_eq : α * w₁ + β * z₁ = a₁)
    (hcross : BuWu = -(μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2))
    (hBWW_eq : α ^ 2 * Bww + β ^ 2 * Bzz = μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2 + BuWu_u)
    (hcs : BuWu ^ 2 ≤ BuWu_u * Buu) (hBuu_nn : 0 ≤ Buu)
    (hNe₀ : 0 ≤ Ne₀) (hNe₁ : 0 ≤ Ne₁) (hNu_le : c_pos * Nu ≤ Buu) :
    δ / C_N * (2 * (2 * (a₀ ^ 2 * Ne₀ + a₁ ^ 2 * Ne₁) + Nu)) ≤ Buu - BuWu := by
  have hcross' : BuWu = (-μ₀) * a₀ ^ 2 + (-μ₁) * a₁ ^ 2 := by linear_combination hcross
  have hcross_nn : 0 ≤ BuWu := by
    rw [hcross']
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg a₀))
      (mul_nonneg (by linarith) (sq_nonneg a₁))
  have ha_sq_le : a₀ ^ 2 + a₁ ^ 2 ≤ K_w * (α ^ 2 + β ^ 2) := by
    rw [← ha0_eq, ← ha1_eq, hK_def]
    nlinarith [sq_nonneg (α * z₀ - β * w₀), sq_nonneg (α * z₁ - β * w₁), sq_nonneg α, sq_nonneg β]
  have hBWW_le : α ^ 2 * Bww + β ^ 2 * Bzz ≤ -γ * (a₀ ^ 2 + a₁ ^ 2) := by
    have h2 : α ^ 2 * Bww + β ^ 2 * Bzz ≤ -m_w * (α ^ 2 + β ^ 2) := by
      nlinarith [sq_nonneg α, sq_nonneg β]
    have h3 : γ * (a₀ ^ 2 + a₁ ^ 2) ≤ m_w * (α ^ 2 + β ^ 2) :=
      (mul_le_mul_of_nonneg_left ha_sq_le hγ_pos.le).trans_eq
        (by rw [hγ_def, ← mul_assoc, div_mul_cancel₀ _ hK_pos.ne'])
    linarith
  have hBuW_le : BuWu_u ≤ (1 - δ) * BuWu := by
    have hbu_le : BuWu ≤ (|μ₀| + |μ₁| + 1) * (a₀ ^ 2 + a₁ ^ 2) := by
      nlinarith [neg_abs_le μ₀, abs_nonneg μ₁, neg_abs_le μ₁, abs_nonneg μ₀,
        sq_nonneg a₀, sq_nonneg a₁]
    have h1 : δ * BuWu ≤ γ * (a₀ ^ 2 + a₁ ^ 2) :=
      (mul_le_mul hδ_le hbu_le hcross_nn (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)])
    linarith
  obtain ⟨hBuW_le_Buu, hBvv_low⟩ :=
    schur_cross_bound hcross_nn hδ_lt1 hBuW_le hcs hBuu_nn
  exact schur_norm_bound hμ₀ hμ₁ hc_pos hδ_pos hCN_pos hCN_def hcross'
    (hBuW_le_Buu.trans (mul_le_of_le_one_left hBuu_nn (sub_le_self 1 hδ_pos.le)))
    hBvv_low hNe₀ hNe₁ hNu_le

/-- **Sylvester $2 \times 2$ Schur-complement coercivity ($\det A > 0, \mathrm{tr}\,A < 0$).**
If $B$ has a $2$-dimensional negative subspace $\mathrm{span}\{e_0, e_1\}$ ($B(e_i, e_j) =
\mu_i \delta_{ij}$, $\mu_0, \mu_1 < 0$) and is coercive on $\{e_0, e_1\}^\perp$, and the Gram
matrix $A_{ij} = B(\psi_i, \psi_j)$ satisfies $\det A > 0$ and $\mathrm{tr}\,A < 0$, then $B$ is
strictly coercive on $\{v \in E : B(\psi_1, v) = 0 \wedge B(\psi_2, v) = 0\}$. -/
theorem sylvester_inertia_pos_det_neg_trace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    (N : E → ℝ) (hN_nonneg : ∀ x, 0 ≤ N x)
    (hN_smul : ∀ (c : ℝ) (x : E), N (c • x) = c ^ 2 * N x)
    (hN_triangle : ∀ x y, N (x + y) ≤ 2 * (N x + N y))
    {e₀ e₁ ψ₁ ψ₂ : E} {μ₀ μ₁ c_pos : ℝ}
    (hμ₀ : μ₀ < 0) (hμ₁ : μ₁ < 0) (hc_pos : 0 < c_pos)
    (he₀_norm : B e₀ e₀ = μ₀) (he₁_norm : B e₁ e₁ = μ₁) (he₀₁ : B e₀ e₁ = 0)
    (hcoerc : ∀ u : E, B e₀ u = 0 → B e₁ u = 0 → c_pos * N u ≤ B u u)
    (hdet : 0 < B ψ₁ ψ₁ * B ψ₂ ψ₂ - B ψ₁ ψ₂ ^ 2)
    (htr : B ψ₁ ψ₁ + B ψ₂ ψ₂ < 0) :
    ∃ α > 0, ∀ v : E, B ψ₁ v = 0 → B ψ₂ v = 0 → α * N v ≤ B v v := by
  set A₁₁ := B ψ₁ ψ₁; set A₁₂ := B ψ₁ ψ₂; set A₂₂ := B ψ₂ ψ₂
  have hA₁₁_neg : A₁₁ < 0 := by nlinarith [sq_nonneg A₁₂]
  let w : E := ψ₁; let z : E := (-A₁₂) • ψ₁ + A₁₁ • ψ₂
  have hBwz : B w z = 0 := by
    have : w = (1 : ℝ) • ψ₁ + (0 : ℝ) • ψ₂ := by simp [w]
    rw [this]; dsimp [z]; rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [A₁₁, A₁₂]; ring
  have hBzz : B z z = A₁₁ * (A₁₁ * A₂₂ - A₁₂ ^ 2) := by
    dsimp [z]; rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [A₁₁, A₁₂, A₂₂]; ring
  have hBzz_neg : B z z < 0 := by rw [hBzz]; exact mul_neg_of_neg_of_pos hA₁₁_neg hdet
  have hsemi : ∀ u : E, B e₀ u = 0 → B e₁ u = 0 → 0 ≤ B u u := fun u h0 h1 ↦
    (mul_nonneg hc_pos.le (hN_nonneg u)).trans (hcoerc u h0 h1)
  have he10 : B e₁ e₀ = 0 := by rw [hB_symm, he₀₁]
  set w₀ := B e₀ w / μ₀; set w₁ := B e₁ w / μ₁
  set z₀ := B e₀ z / μ₀; set z₁ := B e₁ z / μ₁
  let u_w : E := w - (w₀ • e₀ + w₁ • e₁)
  let u_z : E := z - (z₀ • e₀ + z₁ • e₁)
  have huw0 : B e₀ u_w = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ w).1
  have huw1 : B e₁ u_w = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ w).2.1
  have hw_dec : w = w₀ • e₀ + w₁ • e₁ + u_w :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ w).2.2
  have huz0 : B e₀ u_z = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ z).1
  have huz1 : B e₁ u_z = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ z).2.1
  have hz_dec : z = z₀ • e₀ + z₁ • e₁ + u_z :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ z).2.2
  set Δ := w₀ * z₁ - w₁ * z₀
  have hΔ_ne : Δ ≠ 0 := fun hΔ0 ↦ by
    have hw_nz : w₀ ≠ 0 ∨ w₁ ≠ 0 := by
      by_contra hall; push Not at hall
      have hq := bilinear_quad_orth3 B hB_symm he₀₁ huw0 huw1 w₀ w₁
      rw [← hw_dec, hall.1, hall.2] at hq; linarith [hsemi u_w huw0 huw1]
    obtain ⟨α₀, β₀, hαβ_nz, hc0, hc1⟩ : ∃ α₀ β₀ : ℝ, (α₀ ≠ 0 ∨ β₀ ≠ 0) ∧
        α₀ * w₀ + β₀ * z₀ = 0 ∧ α₀ * w₁ + β₀ * z₁ = 0 := by
      by_cases hw0 : w₀ ≠ 0
      · exact ⟨z₀, -w₀, Or.inr (neg_ne_zero.mpr hw0), by ring, by linear_combination -hΔ0⟩
      · push Not at hw0; have hw1 : w₁ ≠ 0 := hw_nz.resolve_left (not_not.mpr hw0)
        exact ⟨z₁, -w₁, Or.inr (neg_ne_zero.mpr hw1),
          by rw [hw0]; dsimp [Δ] at hΔ0; rw [hw0] at hΔ0; linear_combination hΔ0, by ring⟩
    have hcomb_eq : α₀ • w + β₀ • z = α₀ • u_w + β₀ • u_z := by
      calc α₀ • w + β₀ • z = α₀ • (w₀ • e₀ + w₁ • e₁ + u_w) + β₀ • (z₀ • e₀ + z₁ • e₁ + u_z) := by
            rw [← hw_dec, ← hz_dec]
        _ = (α₀ * w₀ + β₀ * z₀) • e₀ + (α₀ * w₁ + β₀ * z₁) • e₁ + (α₀ • u_w + β₀ • u_z) := by
            module
        _ = α₀ • u_w + β₀ • u_z := by rw [hc0, hc1]; simp
    have hnn : 0 ≤ B (α₀ • w + β₀ • z) (α₀ • w + β₀ • z) := by
      rw [hcomb_eq]; exact hsemi _
        (by simp only [map_add, map_smul, smul_eq_mul, huw0, huz0, mul_zero, add_zero])
        (by simp only [map_add, map_smul, smul_eq_mul, huw1, huz1, mul_zero, add_zero])
    rw [bilinear_lincomb2, hBwz, hB_symm z w, hBwz] at hnn
    rcases hαβ_nz with hα | hβ
    · nlinarith [sq_pos_of_ne_zero hα, sq_nonneg β₀]
    · nlinarith [sq_pos_of_ne_zero hβ, sq_nonneg α₀]
  set m_w := min (-B w w) (-B z z); set K_w := w₀ ^ 2 + z₀ ^ 2 + w₁ ^ 2 + z₁ ^ 2 + 1
  set γ := m_w / K_w; set δ := min (1 / 2) (γ / (|μ₀| + |μ₁| + 1))
  set C_N := 4 * (N e₀ / (-μ₀) + N e₁ / (-μ₁)) + 2 / c_pos
  have hm_pos : 0 < m_w := lt_min (by linarith) (by linarith)
  have hK_pos : 0 < K_w := by positivity
  have hγ_pos : 0 < γ := div_pos hm_pos hK_pos
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hCN_pos : 0 < C_N := by
    have : 0 ≤ N e₀ / (-μ₀) := div_nonneg (hN_nonneg e₀) (by linarith)
    have : 0 ≤ N e₁ / (-μ₁) := div_nonneg (hN_nonneg e₁) (by linarith); positivity
  refine ⟨δ / C_N, div_pos hδ_pos hCN_pos, fun v hψ₁v hψ₂v ↦ ?_⟩
  have hzv : B z v = 0 := by
    dsimp [z]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hψ₁v, hψ₂v, mul_zero, add_zero]
  set a₀ := B e₀ v / μ₀; set a₁ := B e₁ v / μ₁
  let u : E := v - (a₀ • e₀ + a₁ • e₁)
  have hu0 : B e₀ u = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ v).1
  have hu1 : B e₁ u = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ v).2.1
  have hv_dec : v = a₀ • e₀ + a₁ • e₁ + u :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ v).2.2
  set α := (a₀ * z₁ - a₁ * z₀) / Δ; set β := (w₀ * a₁ - w₁ * a₀) / Δ
  have hc0 : α * w₀ + β * z₀ = a₀ := by dsimp [α, β]; field_simp [hΔ_ne]; dsimp [Δ]; ring
  have hc1 : α * w₁ + β * z₁ = a₁ := by dsimp [α, β]; field_simp [hΔ_ne]; dsimp [Δ]; ring
  let W : E := α • w + β • z; let u_W : E := α • u_w + β • u_z
  have hW_dec : W = a₀ • e₀ + a₁ • e₁ + u_W := by
    calc α • w + β • z = α • (w₀ • e₀ + w₁ • e₁ + u_w) + β • (z₀ • e₀ + z₁ • e₁ + u_z) := by
          rw [← hw_dec, ← hz_dec]
      _ = (α * w₀ + β * z₀) • e₀ + (α * w₁ + β * z₁) • e₁ + (α • u_w + β • u_z) := by module
      _ = a₀ • e₀ + a₁ • e₁ + u_W := by rw [hc0, hc1]
  have huW0 : B e₀ u_W = 0 := by
    dsimp [u_W]; simp only [map_add, map_smul, smul_eq_mul, huw0, huz0, mul_zero, add_zero]
  have huW1 : B e₁ u_W = 0 := by
    dsimp [u_W]; simp only [map_add, map_smul, smul_eq_mul, huw1, huz1, mul_zero, add_zero]
  have hBWv : B W v = 0 := by
    dsimp [W, w]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hψ₁v, hzv, mul_zero, add_zero]
  have hcross : B u_W u = -(μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2) := by
    have h1 : B W v = a₀ ^ 2 * μ₀ + a₁ ^ 2 * μ₁ + B u_W u := by
      rw [hW_dec, hv_dec]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        he₀_norm, he₁_norm, he₀₁, he10, hu0, hu1, huW0, huW1, hB_symm u_W e₀, hB_symm u_W e₁]
      ring
    linear_combination hBWv - h1
  have hBWW_eq : α ^ 2 * B w w + β ^ 2 * B z z = μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2 + B u_W u_W := by
    have h1 : B W W = α ^ 2 * B w w + β ^ 2 * B z z := by
      dsimp [W]; rw [bilinear_lincomb2, hBwz, hB_symm z w, hBwz]; ring
    have h2 : B W W = μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2 + B u_W u_W := by
      rw [hW_dec, bilinear_quad_orth3 B hB_symm he₀₁ huW0 huW1 a₀ a₁, he₀_norm, he₁_norm]; ring
    exact h1.symm.trans h2
  have hBvv_eq : B v v = B u u - B u_W u := by
    have h1 := bilinear_quad_orth3 B hB_symm he₀₁ hu0 hu1 a₀ a₁
    rw [← hv_dec, he₀_norm, he₁_norm] at h1; linear_combination h1 + hcross
  have hNv_bound : N v ≤ 2 * (2 * (a₀ ^ 2 * N e₀ + a₁ ^ 2 * N e₁) + N u) := by
    have h1 := hN_triangle (a₀ • e₀ + a₁ • e₁) u; have h2 := hN_triangle (a₀ • e₀) (a₁ • e₁)
    rw [hN_smul a₀ e₀, hN_smul a₁ e₁] at h2; rw [hv_dec]; linarith
  exact (mul_le_mul_of_nonneg_left hNv_bound (div_pos hδ_pos hCN_pos).le).trans
    (hBvv_eq ▸ schur_pos_det_real_bounds hμ₀ hμ₁ hc_pos (min_le_left _ _) (min_le_right _ _)
      hK_pos rfl rfl hγ_pos hδ_pos ((min_le_left _ _).trans_lt (by norm_num)) (min_le_right _ _)
      hCN_pos rfl hc0 hc1 hcross hBWW_eq
      (bilinear_cs_orth B hB_symm hsemi huW0 huW1 hu0 hu1) (hsemi u hu0 hu1)
      (hN_nonneg e₀) (hN_nonneg e₁) (hcoerc u hu0 hu1))

/-- **Sylvester $2 \times 2$ Schur-complement degeneracy ($\det A = 0, \mathrm{tr}\,A < 0$).**
When $A_{ij} = B(\psi_i, \psi_j)$ satisfies $\det A = 0$ and $\mathrm{tr}\,A < 0$ for linearly
independent $\psi_1, \psi_2$, there exists a nonzero vector $v_0 \in \{\psi_1, \psi_2\}^\perp$
satisfying $B(v_0, v_0) = 0$. -/
theorem sylvester_inertia_zero_det_neg_trace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    {ψ₁ ψ₂ : E} (hlin_indep : ∀ c₁ c₂ : ℝ, c₁ • ψ₁ + c₂ • ψ₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hdet : B ψ₁ ψ₁ * B ψ₂ ψ₂ - B ψ₁ ψ₂ ^ 2 = 0)
    (htr : B ψ₁ ψ₁ + B ψ₂ ψ₂ < 0) :
    ∃ v₀ : E, v₀ ≠ 0 ∧ B ψ₁ v₀ = 0 ∧ B ψ₂ v₀ = 0 ∧ B v₀ v₀ = 0 := by
  set A₁₁ := B ψ₁ ψ₁; set A₁₂ := B ψ₁ ψ₂; set A₂₂ := B ψ₂ ψ₂
  by_cases hA11 : A₁₁ < 0
  · refine ⟨(-A₁₂) • ψ₁ + A₁₁ • ψ₂,
      fun h0 ↦ by have := (hlin_indep (-A₁₂) A₁₁ h0).2; linarith,
      by simp only [map_add, map_smul, smul_eq_mul]; dsimp [A₁₁, A₁₂]; ring,
      by simp only [map_add, map_smul, smul_eq_mul, hB_symm ψ₂ ψ₁]; exact hdet.symm ▸ by ring, ?_⟩
    rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [A₁₁, A₁₂, A₂₂] at hdet ⊢
    linear_combination (B ψ₁ ψ₁) * hdet
  · have hA22 : A₂₂ < 0 := by linarith
    refine ⟨A₂₂ • ψ₁ + (-A₁₂) • ψ₂,
      fun h0 ↦ by have := (hlin_indep A₂₂ (-A₁₂) h0).1; linarith,
      by simp only [map_add, map_smul, smul_eq_mul]; exact hdet ▸ by ring,
      by simp only [map_add, map_smul, smul_eq_mul, hB_symm ψ₂ ψ₁]; dsimp [A₁₂, A₂₂]; ring, ?_⟩
    rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [A₁₁, A₁₂, A₂₂] at hdet ⊢
    linear_combination (B ψ₂ ψ₂) * hdet

/-- **Sylvester $2 \times 2$ Schur-complement instability ($\det A < 0$).**
If $B$ has a $2$-dimensional negative subspace $\mathrm{span}\{e_0, e_1\}$ ($B(e_i, e_j) =
\mu_i \delta_{ij}$, $\mu_0, \mu_1 < 0$) and is positive semidefinite on $\{e_0, e_1\}^\perp$, and
the Gram matrix $A_{ij} = B(\psi_i, \psi_j)$ satisfies $\det A < 0$, then there exists
$v_0 \in \{\psi_1, \psi_2\}^\perp$ with $B(v_0, v_0) < 0$. -/
theorem sylvester_inertia_neg_det {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ x y, B x y = B y x)
    {e₀ e₁ ψ₁ ψ₂ : E} {μ₀ μ₁ : ℝ}
    (hμ₀ : μ₀ < 0) (hμ₁ : μ₁ < 0)
    (he₀_norm : B e₀ e₀ = μ₀) (he₁_norm : B e₁ e₁ = μ₁) (he₀₁ : B e₀ e₁ = 0)
    (hsemi : ∀ u : E, B e₀ u = 0 → B e₁ u = 0 → 0 ≤ B u u)
    (hdet : B ψ₁ ψ₁ * B ψ₂ ψ₂ - B ψ₁ ψ₂ ^ 2 < 0) :
    ∃ v₀ : E, B ψ₁ v₀ = 0 ∧ B ψ₂ v₀ = 0 ∧ B v₀ v₀ < 0 := by
  set A₁₁ := B ψ₁ ψ₁; set A₁₂ := B ψ₁ ψ₂; set A₂₂ := B ψ₂ ψ₂
  obtain ⟨b₁, b₂, hb_neg⟩ : ∃ b₁ b₂ : ℝ,
      b₁ ^ 2 * A₁₁ + 2 * b₁ * b₂ * A₁₂ + b₂ ^ 2 * A₂₂ < 0 := by
    by_cases h1 : A₁₁ < 0
    · exact ⟨1, 0, by linarith⟩
    · by_cases h2 : A₂₂ < 0
      · exact ⟨0, 1, by linarith⟩
      · push Not at h1 h2
        have h12_ne : A₁₂ ≠ 0 := fun h0 ↦ by rw [h0] at hdet; nlinarith
        rcases eq_or_lt_of_le h1 with h1_eq | h1_pos
        · refine ⟨A₂₂ + 1, -A₁₂, ?_⟩; rw [← h1_eq]; nlinarith [sq_pos_of_ne_zero h12_ne]
        · refine ⟨1, -A₁₁ / A₁₂, ?_⟩
          have : 1 ^ 2 * A₁₁ + 2 * 1 * (-A₁₁ / A₁₂) * A₁₂ + (-A₁₁ / A₁₂) ^ 2 * A₂₂ =
              (A₁₁ / A₁₂ ^ 2) * (A₁₁ * A₂₂ - A₁₂ ^ 2) := by field_simp [h12_ne]; ring
          rw [this]; exact mul_neg_of_pos_of_neg (div_pos h1_pos (sq_pos_of_ne_zero h12_ne)) hdet
  let w : E := b₁ • ψ₁ + b₂ • ψ₂
  set c₁ := -(b₁ * A₁₂ + b₂ * A₂₂); set c₂ := b₁ * A₁₁ + b₂ * A₁₂
  let z : E := c₁ • ψ₁ + c₂ • ψ₂
  have hBww : B w w = b₁ ^ 2 * A₁₁ + 2 * b₁ * b₂ * A₁₂ + b₂ ^ 2 * A₂₂ := by
    dsimp [w]; rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [A₁₁, A₁₂, A₂₂]; ring
  have hBwz : B w z = 0 := by
    dsimp [w, z]; rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [c₁, c₂, A₁₁, A₁₂, A₂₂]; ring
  have hBzz : B z z = (A₁₁ * A₂₂ - A₁₂ ^ 2) * B w w := by
    rw [hBww]; dsimp [z]; rw [bilinear_lincomb2, hB_symm ψ₂ ψ₁]; dsimp [c₁, c₂, A₁₁, A₁₂, A₂₂]; ring
  have hBzz_pos : 0 < B z z := by rw [hBzz, hBww]; exact mul_pos_of_neg_of_neg hdet hb_neg
  set a₀ := B e₀ w / μ₀; set a₁ := B e₁ w / μ₁
  let u_w : E := w - (a₀ • e₀ + a₁ • e₁)
  have huw0 : B e₀ u_w = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ w).1
  have huw1 : B e₁ u_w = 0 :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ w).2.1
  have hw_dec : w = a₀ • e₀ + a₁ • e₁ + u_w :=
    (orth2_proj B hB_symm hμ₀.ne hμ₁.ne he₀_norm he₁_norm he₀₁ w).2.2
  have he10 : B e₁ e₀ = 0 := by rw [hB_symm, he₀₁]
  have hquad_neg : μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2 < 0 := by
    have h1 := bilinear_quad_orth3 B hB_symm he₀₁ huw0 huw1 a₀ a₁
    rw [← hw_dec, he₀_norm, he₁_norm, hBww] at h1; linarith [hsemi u_w huw0 huw1]
  let e' : E := (-μ₁ * a₁) • e₀ + (μ₀ * a₀) • e₁
  have hBwe' : B w e' = 0 := by
    rw [hw_dec]; dsimp [e']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      he₀_norm, he₁_norm, he₀₁, he10, huw0, huw1, hB_symm u_w e₀, hB_symm u_w e₁]; ring
  have hBe'e'_neg : B e' e' < 0 := by
    have h1 : B e' e' = μ₀ * μ₁ * (μ₀ * a₀ ^ 2 + μ₁ * a₁ ^ 2) := by
      dsimp [e']; rw [bilinear_lincomb2, he₀_norm, he₁_norm, he₀₁, he10]; ring
    rw [h1]; exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hμ₀ hμ₁) hquad_neg
  let v₀ : E := (B z z) • e' - (B z e') • z
  have hBwv₀ : B w v₀ = 0 := by
    dsimp [v₀]; simp only [map_sub, map_smul, smul_eq_mul, hBwe', hBwz, mul_zero, sub_self]
  have hBzv₀ : B z v₀ = 0 := by dsimp [v₀]; simp only [map_sub, map_smul, smul_eq_mul]; ring
  have hdet_bc_ne : b₁ * c₂ - b₂ * c₁ ≠ 0 := by
    have : b₁ * c₂ - b₂ * c₁ = B w w := by rw [hBww]; dsimp [c₁, c₂]; ring
    rw [this, hBww]; exact hb_neg.ne
  refine ⟨v₀, ?_, ?_, ?_⟩
  · have hlin : c₂ * B w v₀ - b₂ * B z v₀ = (b₁ * c₂ - b₂ * c₁) * B ψ₁ v₀ := by
      dsimp [w, z]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]; ring
    rw [hBwv₀, hBzv₀, mul_zero, mul_zero, sub_self] at hlin
    exact (mul_eq_zero.mp hlin.symm).resolve_left hdet_bc_ne
  · have hlin : -c₁ * B w v₀ + b₁ * B z v₀ = (b₁ * c₂ - b₂ * c₁) * B ψ₂ v₀ := by
      dsimp [w, z]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]; ring
    rw [hBwv₀, hBzv₀, mul_zero, mul_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin.symm).resolve_left hdet_bc_ne
  · have hval : B v₀ v₀ = B z z * (B z z * B e' e' - B z e' ^ 2) := by
      dsimp [v₀]; simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hB_symm e' z]; ring
    rw [hval]; exact mul_neg_of_pos_of_neg hBzz_pos
      (by nlinarith [mul_neg_of_pos_of_neg hBzz_pos hBe'e'_neg, sq_nonneg (B z e')])

end Papers.arxiv_2406_06722
