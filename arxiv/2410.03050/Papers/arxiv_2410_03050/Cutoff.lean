module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03050.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Smooth Objective and Constraint Cutoff Transformations

Twice continuously differentiable bounded-below objective transformation $\tilde{f}(x) = e^{f(x)}$
and coordinatewise hyperbolic-tangent constraint cutoff $\tilde{h}(x)$ under standard Lean axioms,
preserving feasible sets and global minimizers while guaranteeing the boundedness hypotheses used
for inexact stationarity existence and infeasibility-stationarity analysis.

## Main declarations

- `Papers.arxiv_2410_03050.expObj`, `Papers.arxiv_2410_03050.bddBelow_range_expObj`,
  `Papers.arxiv_2410_03050.contDiff_expObj`, `Papers.arxiv_2410_03050.isMinOn_expObj_iff`.
- `Papers.arxiv_2410_03050.tanhCutoff`, `Papers.arxiv_2410_03050.abs_tanhCutoff_le`,
  `Papers.arxiv_2410_03050.tanhCutoff_eq_zero_iff`,
  `Papers.arxiv_2410_03050.contDiff_tanhCutoff`.
- `Papers.arxiv_2410_03050.cutoffCon`, `Papers.arxiv_2410_03050.isBounded_range_cutoffCon`,
  `Papers.arxiv_2410_03050.contDiff_cutoffCon`, `Papers.arxiv_2410_03050.cutoffCon_eq_zero_iff`,
  `Papers.arxiv_2410_03050.nlpFeasibleSet_cutoffCon`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`):
Section 3 (Remark 1).
-/

public section

namespace Papers.arxiv_2410_03050

open Filter Set
open scoped Topology BigOperators ContDiff

section Cutoff
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Exponentially transformed objective $\tilde{f}(x) = \exp(f(x))$, bounded below by `0`. -/
noncomputable def expObj (f : Rn → ℝ) (x : Rn) : ℝ := Real.exp (f x)

/-- Definitional unfolding of `expObj`. -/
theorem expObj_def (f : Rn → ℝ) : expObj f = fun x ↦ Real.exp (f x) := by rfl

@[simp, grind =] theorem expObj_apply (f : Rn → ℝ) (x : Rn) : expObj f x = Real.exp (f x) := by rfl

/-- Scalar $C^2$ hyperbolic-tangent cutoff
$\max(-M + \tanh(u + M), \min(u, M + \tanh(u - M)))$. -/
noncomputable def tanhCutoff (M u : ℝ) : ℝ :=
  max (-M + Real.tanh (u + M)) (min u (M + Real.tanh (u - M)))

/-- Definitional unfolding of `tanhCutoff`. -/
theorem tanhCutoff_def (M : ℝ) :
    tanhCutoff M = fun u ↦ max (-M + Real.tanh (u + M)) (min u (M + Real.tanh (u - M))) := by rfl

@[simp, grind =] theorem tanhCutoff_apply (M u : ℝ) :
    tanhCutoff M u = max (-M + Real.tanh (u + M)) (min u (M + Real.tanh (u - M))) := by rfl

/-- Coordinatewise $C^2$ bounded cutoff transformation $\tilde{h}$ of constraint map $h$. -/
noncomputable def cutoffCon (M : ℝ) (h : Rn → Rm) (x : Rn) : Rm :=
  WithLp.toLp 2 (fun i ↦ tanhCutoff M (h x i))

/-- Definitional unfolding of `cutoffCon`. -/
theorem cutoffCon_def (M : ℝ) (h : Rn → Rm) :
    cutoffCon M h = fun x ↦ WithLp.toLp 2 (fun i ↦ tanhCutoff M (h x i)) := by rfl

@[simp, grind =] theorem cutoffCon_apply (M : ℝ) (h : Rn → Rm) (x : Rn) (i : Fin m) :
    cutoffCon M h x i = tanhCutoff M (h x i) := by rfl

/-- `expObj f` is bounded below by `0`. -/
theorem bddBelow_range_expObj (f : Rn → ℝ) : BddBelow (Set.range (expObj f)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact (Real.exp_pos (f x)).le⟩

/-- If $f$ is $C^2$, then `expObj f` is $C^2$. -/
theorem contDiff_expObj {f : Rn → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (expObj f) :=
  Real.contDiff_exp.comp hf

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hdiv using 1
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'; field_simp; linarith

private lemma sub_tanh_monotone : Monotone (fun z : ℝ ↦ z - Real.tanh z) := by
  refine monotone_of_deriv_nonneg
    (differentiable_id.sub fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  have hd : HasDerivAt (fun z : ℝ ↦ z - Real.tanh z) (1 - (Real.cosh x)⁻¹ ^ 2) x :=
    (hasDerivAt_id x).fun_sub (hasDerivAt_tanh x)
  rw [hd.deriv]
  have h1 : 1 ≤ Real.cosh x := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x, sq_nonneg (Real.sinh x), Real.cosh_pos x]
  have hinv_sq : (Real.cosh x)⁻¹ ^ 2 ≤ 1 := by
    have := inv_le_one_of_one_le₀ h1; nlinarith [inv_nonneg.2 (Real.cosh_pos x).le]
  linarith

private lemma tanh_le_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) : Real.tanh z ≤ z := by
  have hm := sub_tanh_monotone hz; simp only [Real.tanh_zero, sub_zero] at hm; linarith

private lemma self_le_tanh_of_nonpos {z : ℝ} (hz : z ≤ 0) : z ≤ Real.tanh z := by
  have hm := sub_tanh_monotone hz; simp only [Real.tanh_zero, sub_zero] at hm; linarith

/-- Left branch: for $M > 0$ and $u \le -M$, $\mathrm{tanhCutoff}\; M\; u = -M + \tanh(u + M)$. -/
theorem tanhCutoff_of_le_neg {M u : ℝ} (_hM : 0 < M) (hu : u ≤ -M) :
    tanhCutoff M u = -M + Real.tanh (u + M) := by
  have h1 : u ≤ -M + Real.tanh (u + M) := by
    linarith [self_le_tanh_of_nonpos (by linarith : u + M ≤ 0)]
  have h2 : u ≤ M + Real.tanh (u - M) := by
    linarith [self_le_tanh_of_nonpos (by linarith : u - M ≤ 0)]
  simp only [tanhCutoff_apply, min_eq_left h2, max_eq_left h1]

/-- Middle branch: for $M > 0$ and $-M \le u \le M$, $\mathrm{tanhCutoff}\; M\; u = u$. -/
theorem tanhCutoff_of_mem_Icc {M u : ℝ} (_hM : 0 < M) (hu₁ : -M ≤ u) (hu₂ : u ≤ M) :
    tanhCutoff M u = u := by
  have h1 : -M + Real.tanh (u + M) ≤ u := by
    linarith [tanh_le_self_of_nonneg (by linarith : 0 ≤ u + M)]
  have h2 : u ≤ M + Real.tanh (u - M) := by
    linarith [self_le_tanh_of_nonpos (by linarith : u - M ≤ 0)]
  simp only [tanhCutoff_apply, min_eq_left h2, max_eq_right h1]

/-- Right branch: for $M > 0$ and $M \le u$, $\mathrm{tanhCutoff}\; M\; u = M + \tanh(u - M)$. -/
theorem tanhCutoff_of_ge {M u : ℝ} (_hM : 0 < M) (hu : M ≤ u) :
    tanhCutoff M u = M + Real.tanh (u - M) := by
  have h1 : M + Real.tanh (u - M) ≤ u := by
    linarith [tanh_le_self_of_nonneg (by linarith : 0 ≤ u - M)]
  have h2 : -M + Real.tanh (u + M) ≤ M + Real.tanh (u - M) := by
    linarith [sub_tanh_monotone (by linarith : u - M ≤ u + M)]
  simp only [tanhCutoff_apply, min_eq_right h1, max_eq_right h2]

/-- Uniform bound $|\mathrm{tanhCutoff}\; M\; u| \le M + 1$ for $M > 0$. -/
theorem abs_tanhCutoff_le {M : ℝ} (hM : 0 < M) (u : ℝ) : |tanhCutoff M u| ≤ M + 1 := by
  rcases le_total u (-M) with hu1 | hu1
  · rw [tanhCutoff_of_le_neg hM hu1, abs_le]
    have hlt := abs_lt.1 (Real.abs_tanh_lt_one (u + M)); constructor <;> linarith
  · rcases le_total u M with hu2 | hu2
    · rw [tanhCutoff_of_mem_Icc hM hu1 hu2, abs_le]; constructor <;> linarith
    · rw [tanhCutoff_of_ge hM hu2, abs_le]
      have hlt := abs_lt.1 (Real.abs_tanh_lt_one (u - M)); constructor <;> linarith

/-- Zero-preservation of `tanhCutoff` for $M > 0$: $\mathrm{tanhCutoff}\; M\; u = 0 \iff u = 0$. -/
theorem tanhCutoff_eq_zero_iff {M : ℝ} (hM : 0 < M) (u : ℝ) : tanhCutoff M u = 0 ↔ u = 0 := by
  refine ⟨fun hz ↦ ?_, fun hu ↦ ?_⟩
  · rcases le_total u (-M) with hu1 | hu1
    · rw [tanhCutoff_of_le_neg hM hu1] at hz
      have hnonpos : Real.tanh (u + M) ≤ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 (by linarith))
          (Real.cosh_pos _).le
      linarith
    · rcases le_total u M with hu2 | hu2
      · rwa [tanhCutoff_of_mem_Icc hM hu1 hu2] at hz
      · rw [tanhCutoff_of_ge hM hu2] at hz
        have hnonneg : 0 ≤ Real.tanh (u - M) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) (Real.cosh_pos _).le
        linarith
  · subst hu; exact tanhCutoff_of_mem_Icc hM (by linarith) hM.le

private noncomputable def tanhCutoffDeriv (M u : ℝ) : ℝ :=
  if u ≤ -M then (Real.cosh (u + M))⁻¹ ^ 2 else if u ≤ M then 1 else (Real.cosh (u - M))⁻¹ ^ 2

private noncomputable def tanhCutoffDeriv2 (M u : ℝ) : ℝ :=
  if u ≤ -M then -2 * Real.tanh (u + M) * (Real.cosh (u + M))⁻¹ ^ 2
  else if u ≤ M then 0 else -2 * Real.tanh (u - M) * (Real.cosh (u - M))⁻¹ ^ 2

private lemma hasDerivAt_inv_cosh_sq (a : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (Real.cosh z)⁻¹ ^ 2) (-2 * Real.tanh a * (Real.cosh a)⁻¹ ^ 2) a := by
  have hc : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have h1 : HasDerivAt (fun z : ℝ ↦ (Real.cosh z)⁻¹) (-(Real.sinh a / Real.cosh a ^ 2)) a := by
    convert (Real.hasDerivAt_cosh a).inv hc using 1; rw [neg_div]
  have h2 := h1.pow 2; push_cast at h2; convert h2 using 1
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

private lemma continuous_piecewise_cutoff {M : ℝ} (hM : 0 < M)
    {g₁ g₂ g₃ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃)
    (h12 : g₁ (-M) = g₂ (-M)) (h23 : g₂ M = g₃ M) :
    Continuous (fun u : ℝ ↦ if u ≤ -M then g₁ u else if u ≤ M then g₂ u else g₃ u) := by
  have hright : Continuous (fun u : ℝ ↦ if u ≤ M then g₂ u else g₃ u) :=
    hg₂.if_le hg₃ continuous_id continuous_const fun x hx ↦ by rw [hx]; exact h23
  refine hg₁.if_le hright continuous_id continuous_const fun x hx ↦ ?_
  rw [hx]; split_ifs with hle; exacts [h12, absurd (by linarith : (-M : ℝ) ≤ M) hle]

private lemma hasDerivAt_piecewise_cutoff {M : ℝ} (hM : 0 < M) {F G : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (h1 : ∀ x < -M, HasDerivAt F (G x) x)
    (h2 : ∀ x ∈ Ioo (-M) M, HasDerivAt F (G x) x) (h3 : ∀ x > M, HasDerivAt F (G x) x)
    (u : ℝ) : HasDerivAt F (G u) u := by
  have hAt : ∀ a ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → (∀ x ∈ Ioo (a - ε₁) a, HasDerivAt F (G x) x) →
      (∀ x ∈ Ioo a (a + ε₂), HasDerivAt F (G x) x) → HasDerivAt F (G a) a :=
    fun a _ _ h₁ h₂ L R ↦ by
      have A : HasDerivWithinAt F (G a) (Ici a) a :=
        hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a _)
          (fun x hx ↦ (R x hx).differentiableAt.differentiableWithinAt) hF.continuousWithinAt
          (Ioo_mem_nhdsGT (by linarith)) ((tendsto_inf_left hG.continuousAt).congr'
            (mem_of_superset (Ioo_mem_nhdsGT (by linarith)) fun x hx ↦ (R x hx).deriv.symm))
      have B : HasDerivWithinAt F (G a) (Iic a) a :=
        hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo _ a)
          (fun x hx ↦ (L x hx).differentiableAt.differentiableWithinAt) hF.continuousWithinAt
          (Ioo_mem_nhdsLT (by linarith)) ((tendsto_inf_left hG.continuousAt).congr'
            (mem_of_superset (Ioo_mem_nhdsLT (by linarith)) fun x hx ↦ (L x hx).deriv.symm))
      simpa using B.union A
  rcases lt_trichotomy u (-M) with hu1 | hu1 | hu1
  · exact h1 u hu1
  · rw [hu1]; exact hAt (-M) 1 (2 * M) one_pos (by linarith)
      (fun x hx ↦ h1 x hx.2) (fun x hx ↦ h2 x ⟨hx.1, by linarith [hx.2]⟩)
  · rcases lt_trichotomy u M with hu2 | hu2 | hu2
    · exact h2 u ⟨hu1, hu2⟩
    · rw [hu2]; exact hAt M (2 * M) 1 (by linarith) one_pos
        (fun x hx ↦ h2 x ⟨by linarith [hx.1], hx.2⟩) (fun x hx ↦ h3 x hx.1)
    · exact h3 u hu2

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun z ↦ Real.sinh z / Real.cosh z from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun z ↦ (Real.cosh_pos z).ne'

private lemma continuous_tanhCutoffDeriv {M : ℝ} (hM : 0 < M) : Continuous (tanhCutoffDeriv M) :=
  continuous_piecewise_cutoff hM (((Real.continuous_cosh.comp
    (continuous_id.add continuous_const)).inv₀ fun _ ↦ (Real.cosh_pos _).ne').pow 2)
    continuous_const (((Real.continuous_cosh.comp
    (continuous_id.sub continuous_const)).inv₀ fun _ ↦ (Real.cosh_pos _).ne').pow 2)
    (by simp) (by simp)

private lemma continuous_tanhCutoffDeriv2 {M : ℝ} (hM : 0 < M) :
    Continuous (tanhCutoffDeriv2 M) :=
  continuous_piecewise_cutoff hM
    ((continuous_const.mul (continuous_tanh.comp (continuous_id.add continuous_const))).mul
      (((Real.continuous_cosh.comp (continuous_id.add continuous_const)).inv₀
        fun _ ↦ (Real.cosh_pos _).ne').pow 2)) continuous_const
    ((continuous_const.mul (continuous_tanh.comp (continuous_id.sub continuous_const))).mul
      (((Real.continuous_cosh.comp (continuous_id.sub continuous_const)).inv₀
        fun _ ↦ (Real.cosh_pos _).ne').pow 2)) (by simp) (by simp)

private lemma hasDerivAt_tanhCutoff {M : ℝ} (hM : 0 < M) (u : ℝ) :
    HasDerivAt (tanhCutoff M) (tanhCutoffDeriv M u) u := by
  have hcont : Continuous (tanhCutoff M) :=
    (continuous_const.add (continuous_tanh.comp (continuous_id.add continuous_const))).max
      (continuous_id.min
        (continuous_const.add (continuous_tanh.comp (continuous_id.sub continuous_const))))
  refine hasDerivAt_piecewise_cutoff hM hcont (continuous_tanhCutoffDeriv hM) ?_ ?_ ?_ u
  · intro x hx
    rw [show tanhCutoffDeriv M x = (Real.cosh (x + M))⁻¹ ^ 2 by simp [tanhCutoffDeriv, hx.le]]
    exact (by simpa using ((hasDerivAt_tanh (x + M)).comp x
      ((hasDerivAt_id x).add_const M)).const_add (-M) :
      HasDerivAt (fun v ↦ -M + Real.tanh (v + M)) _ x).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Iio.mem_nhds hx) fun v hv ↦ tanhCutoff_of_le_neg hM hv.le)
  · intro x hx
    rw [show tanhCutoffDeriv M x = 1 by simp [tanhCutoffDeriv, hx.1.not_ge, hx.2.le]]
    exact (hasDerivAt_id x).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hx) fun v hv ↦ tanhCutoff_of_mem_Icc hM hv.1.le hv.2.le)
  · intro x hx
    rw [show tanhCutoffDeriv M x = (Real.cosh (x - M))⁻¹ ^ 2 by
      simp [tanhCutoffDeriv, (by linarith : ¬ x ≤ -M), hx.not_ge]]
    exact (by simpa using ((hasDerivAt_tanh (x - M)).comp x
      ((hasDerivAt_id x).sub_const M)).const_add M :
      HasDerivAt (fun v ↦ M + Real.tanh (v - M)) _ x).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioi.mem_nhds hx) fun v hv ↦ tanhCutoff_of_ge hM hv.le)

private lemma hasDerivAt_tanhCutoffDeriv {M : ℝ} (hM : 0 < M) (u : ℝ) :
    HasDerivAt (tanhCutoffDeriv M) (tanhCutoffDeriv2 M u) u := by
  refine hasDerivAt_piecewise_cutoff hM (continuous_tanhCutoffDeriv hM)
    (continuous_tanhCutoffDeriv2 hM) ?_ ?_ ?_ u
  · intro x hx
    rw [show tanhCutoffDeriv2 M x = -2 * Real.tanh (x + M) * (Real.cosh (x + M))⁻¹ ^ 2 by
      simp [tanhCutoffDeriv2, hx.le]]
    exact (by simpa only [mul_one, Function.comp_def, id_eq] using
      (hasDerivAt_inv_cosh_sq (x + M)).comp x ((hasDerivAt_id x).add_const M) :
      HasDerivAt (fun v ↦ (Real.cosh (v + M))⁻¹ ^ 2) _ x).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Iio.mem_nhds hx) fun v hv ↦ by simp [tanhCutoffDeriv, hv.le])
  · intro x hx
    rw [show tanhCutoffDeriv2 M x = 0 by simp [tanhCutoffDeriv2, hx.1.not_ge, hx.2.le]]
    exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (Eventually.mono
      (isOpen_Ioo.mem_nhds hx) fun v hv ↦ by simp [tanhCutoffDeriv, hv.1.not_ge, hv.2.le])
  · intro x hx
    rw [show tanhCutoffDeriv2 M x = -2 * Real.tanh (x - M) * (Real.cosh (x - M))⁻¹ ^ 2 by
      simp [tanhCutoffDeriv2, (by linarith : ¬ x ≤ -M), hx.not_ge]]
    exact (by simpa only [mul_one, Function.comp_def, id_eq] using
      (hasDerivAt_inv_cosh_sq (x - M)).comp x ((hasDerivAt_id x).sub_const M) :
      HasDerivAt (fun v ↦ (Real.cosh (v - M))⁻¹ ^ 2) _ x).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioi.mem_nhds hx) fun v hv ↦ by
        have hv' : M < v := hv; simp [tanhCutoffDeriv, (by linarith : ¬ v ≤ -M), hv'.not_ge])

/-- Smoothness ($C^2$) of `tanhCutoff M` for $M > 0$. -/
theorem contDiff_tanhCutoff {M : ℝ} (hM : 0 < M) : ContDiff ℝ 2 (tanhCutoff M) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_tanhCutoff hM u).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv (tanhCutoff M) = tanhCutoffDeriv M from funext fun u ↦
    (hasDerivAt_tanhCutoff hM u).deriv, show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_tanhCutoffDeriv hM u).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv (tanhCutoffDeriv M) = tanhCutoffDeriv2 M from funext fun u ↦
    (hasDerivAt_tanhCutoffDeriv hM u).deriv, contDiff_zero]
  exact continuous_tanhCutoffDeriv2 hM

/-- Boundedness of `Set.range (cutoffCon M h)` for $M > 0$. -/
theorem isBounded_range_cutoffCon {M : ℝ} (hM : 0 < M) (h : Rn → Rm) :
    Bornology.IsBounded (Set.range (cutoffCon M h)) := by
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (m * (M + 1) ^ 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin m, ‖cutoffCon M h x i‖ ^ 2 ≤ ∑ _i : Fin m, (M + 1) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [cutoffCon_apply, Real.norm_eq_abs, sq_abs]
    have habs := abs_tanhCutoff_le hM (h x i)
    exact sq_le_sq' (by linarith [(abs_le.1 habs).1]) ((abs_le.1 habs).2)
  simpa using hsum

/-- If $h$ is $C^2$ and $M > 0$, then `cutoffCon M h` is $C^2$. -/
theorem contDiff_cutoffCon {M : ℝ} (hM : 0 < M) {h : Rn → Rm} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 (cutoffCon M h) := by
  rw [cutoffCon_def, contDiff_euclidean]; intro i
  exact (contDiff_tanhCutoff hM).comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hh)

/-- Zero-preservation of `cutoffCon M h` for $M > 0$: `cutoffCon M h x = 0 ↔ h x = 0`. -/
theorem cutoffCon_eq_zero_iff {M : ℝ} (hM : 0 < M) (h : Rn → Rm) (x : Rn) :
    cutoffCon M h x = 0 ↔ h x = 0 := by
  simp only [PiLp.ext_iff, cutoffCon_apply, PiLp.zero_apply]
  exact forall_congr' fun i ↦ tanhCutoff_eq_zero_iff hM (h x i)

/-- The feasible set of `cutoffCon M h` equals `nlpFeasibleSet h` for $M > 0$. -/
theorem nlpFeasibleSet_cutoffCon {M : ℝ} (hM : 0 < M) (h : Rn → Rm) :
    nlpFeasibleSet (cutoffCon M h) = nlpFeasibleSet h := by
  ext x; simp [cutoffCon_eq_zero_iff hM h x]

/-- Minimizer equivalence for `expObj f`: $x$ minimizes $\exp(f)$ on $S$ iff $x$ minimizes $f$
on $S$. -/
theorem isMinOn_expObj_iff (f : Rn → ℝ) (S : Set Rn) (x : Rn) :
    IsMinOn (expObj f) S x ↔ IsMinOn f S x := forall₂_congr fun _ _ ↦ by simp [expObj_apply]

end Cutoff

end Papers.arxiv_2410_03050
