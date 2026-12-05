module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Nonlinear integral
   extension of PID control with improved convergence of perturbed second-order dynamic
   systems", arXiv:2404.02502 (v3), https://arxiv.org/abs/2404.02502. Original paper copyright
   (c) 2025 Michael Ruderman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02502.Basic

import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Absolute Stability of the Nonlinear-Integral PID Controller

This module formalizes Section 3.1 and the unperturbed controller equations (8)–(9) of Michael
Ruderman, *Nonlinear integral extension of PID control with improved convergence of perturbed
second-order dynamic systems* (`arXiv:2404.02502v3`):

1. **Nonlinear integral gain and closed-loop vector field** (eqs. (8)–(9), properties (i)–(iii)):
   `nlPidGain`, `nlPidGain_zero_d`, `nlPidGain_mem_Icc`, `nlPidGain_antitone_abs`,
   `tendsto_nlPidGain_cobounded`, `nlPidControl`, and `nlPidField`.
2. **Lur'e feedback decomposition and sector condition** (eqs. (10)–(11)):
   `nlPidSectorNonlinearity`, `nlPidField_eq_lure`, and `nlPidSectorNonlinearity_inSector`.
3. **Frequency-domain circle condition** (eq. (12)): `nlPidCircleLHS` and
   `circleCond_nlPid_iff`.
4. **Absolute stability and global forward trajectories** (Theorem 2):
   `nlPid_globally_asymptotically_stable` and `exists_global_nlPid_trajectory`.
5. **Boundary frequencies** (Remark 1): `nlPidCircleLHS_zero`,
   `neg_one_lt_nlPidCircleLHS_zero`, and `tendsto_nlPidCircleLHS_cobounded`.

## Main declarations

- `nlPidGain`, `nlPidGain_def`, `nlPidGain_zero_d`, `nlPidGain_mem_Icc`,
  `nlPidGain_antitone_abs`, `tendsto_nlPidGain_cobounded`.
- `nlPidControl`, `nlPidControl_def`, `nlPidField`, `nlPidField_def`, `nlPidField_zero_d`.
- `nlPidSectorNonlinearity`, `nlPidField_eq_lure`, `nlPidSectorNonlinearity_inSector`.
- `nlPidCircleLHS`, `circleCond_nlPid_iff`.
- `nlPid_globally_asymptotically_stable`, `exists_global_nlPid_trajectory`.
- `nlPidCircleLHS_zero`, `neg_one_lt_nlPidCircleLHS_zero`, `tendsto_nlPidCircleLHS_cobounded`.

## Source correspondence

- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3, eqs. (8)–(9), properties (i)–(iii):
  `nlPidGain`, `nlPidGain_zero_d`, `nlPidGain_mem_Icc`, `nlPidGain_antitone_abs`,
  `tendsto_nlPidGain_cobounded`, `nlPidControl`, `nlPidField`.
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3.1, eqs. (10)–(13), Theorem 2:
  `nlPidSectorNonlinearity`, `nlPidField_eq_lure`, `nlPidSectorNonlinearity_inSector`,
  `nlPidCircleLHS`, `circleCond_nlPid_iff`, `nlPid_globally_asymptotically_stable`,
  `exists_global_nlPid_trajectory`.
- `ADJ_paper_ACCEPTED_for_Arxiv.tex` Section 3.1, Remark 1:
  `nlPidCircleLHS_zero`, `neg_one_lt_nlPidCircleLHS_zero`, `tendsto_nlPidCircleLHS_cobounded`.
-/

public section

namespace Papers.arxiv_2404_02502

open Bornology Filter Matrix Topology
open scoped NNReal

/-! ### 1. Nonlinear Integral Gain and Closed-Loop Vector Field -/

section NonlinearPidDefinitions

/-- Nonlinear integral gain $\Omega(y) = c \bigl(1 + d \exp(e |y|)\bigr)$ of the nl-PID
controller for linear integral gain $c > 0$, nonlinear gain factor $d \ge 0$, and decay
rate $e < 0$ (eq. (3.2)). -/
noncomputable def nlPidGain (c d e y : ℝ) : ℝ :=
  c * (1 + d * Real.exp (e * |y|))

/-- Definitional expansion of `nlPidGain`. -/
theorem nlPidGain_def (c d e y : ℝ) :
    nlPidGain c d e y = c * (1 + d * Real.exp (e * |y|)) := by
  delta nlPidGain; rfl

/-- When $d = 0$, the nonlinear integral gain reduces to the constant linear gain $c$
(Section 3, property (iii)). -/
@[simp, grind =]
theorem nlPidGain_zero_d (c e y : ℝ) :
    nlPidGain c 0 e y = c := by
  simp [nlPidGain_def]

/-- At zero control error $y = 0$, the nonlinear integral gain equals $c(1 + d)$. -/
@[simp, grind =]
theorem nlPidGain_zero (c d e : ℝ) :
    nlPidGain c d e 0 = c * (1 + d) := by
  simp [nlPidGain_def]

/-- For $c > 0$, $d \ge 0$, and $e < 0$, the nonlinear integral gain satisfies
$c \le \Omega(y) \le c + c d$ for all $y \in \mathbb{R}$ (Section 3, property (i)). -/
theorem nlPidGain_mem_Icc {c d e : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (he : e < 0) (y : ℝ) :
    c ≤ nlPidGain c d e y ∧ nlPidGain c d e y ≤ c + c * d := by
  have hexp_pos : 0 < Real.exp (e * |y|) := Real.exp_pos _
  have hexp_le : Real.exp (e * |y|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg he.le (abs_nonneg y))
  have h1 : 0 ≤ d * Real.exp (e * |y|) := mul_nonneg hd hexp_pos.le
  have h2 : d * Real.exp (e * |y|) ≤ d := by
    simpa using mul_le_mul_of_nonneg_left hexp_le hd
  rw [nlPidGain_def]
  constructor
  · nlinarith
  · nlinarith

/-- For $c > 0$, $d \ge 0$, and $e < 0$, `nlPidGain c d e y` is monotonically nonincreasing in
the error magnitude $|y|$ (Section 3). -/
theorem nlPidGain_antitone_abs {c d e y₁ y₂ : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (he : e < 0)
    (hy : |y₁| ≤ |y₂|) :
    nlPidGain c d e y₂ ≤ nlPidGain c d e y₁ := by
  have hmul : e * |y₂| ≤ e * |y₁| := mul_le_mul_of_nonpos_left hy he.le
  have hexp : Real.exp (e * |y₂|) ≤ Real.exp (e * |y₁|) := Real.exp_le_exp.mpr hmul
  rw [nlPidGain_def, nlPidGain_def]
  have hd_le : d * Real.exp (e * |y₂|) ≤ d * Real.exp (e * |y₁|) :=
    mul_le_mul_of_nonneg_left hexp hd
  nlinarith

/-- As $|y| \to \infty$, the nonlinear integral gain converges to the linear gain $c$ whenever
$e < 0$ (Section 3, property (ii)). -/
theorem tendsto_nlPidGain_cobounded (c d : ℝ) {e : ℝ} (he : e < 0) :
    Tendsto (nlPidGain c d e) (cobounded ℝ) (𝓝 c) := by
  have habs : Tendsto (fun y : ℝ ↦ |y|) (cobounded ℝ) atTop :=
    (tendsto_norm_cobounded_atTop (E := ℝ)).congr fun y ↦ Real.norm_eq_abs y
  have hlin : Tendsto (fun y : ℝ ↦ e * |y|) (cobounded ℝ) atBot := by
    have hpos : Tendsto (fun y : ℝ ↦ (-e) * |y|) (cobounded ℝ) atTop :=
      Tendsto.const_mul_atTop (neg_pos.mpr he) habs
    exact (tendsto_neg_atTop_atBot.comp hpos).congr fun y ↦ by simp
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (e * |y|)) (cobounded ℝ) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hlim : Tendsto (fun y : ℝ ↦ c * (1 + d * Real.exp (e * |y|)))
      (cobounded ℝ) (𝓝 (c * (1 + d * 0))) :=
    ((hexp.const_mul d).const_add 1).const_mul c
  simp only [mul_zero, add_zero, mul_one] at hlim
  exact hlim.congr fun y ↦ (nlPidGain_def c d e y).symm

/-- Nonlinear-integral PID feedback control law
$u(x) = -a x_2 - b x_1 - \Omega(x_1) x_0$ on the state $x = (\int y\,dt, y, \dot{y})^\top$
(eq. (3.1)). -/
noncomputable def nlPidControl (a b c d e : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -a * x 2 - b * x 1 - nlPidGain c d e (x 1) * x 0

/-- Definitional expansion of `nlPidControl`. -/
theorem nlPidControl_def (a b c d e : ℝ) (x : Fin 3 → ℝ) :
    nlPidControl a b c d e x = -a * x 2 - b * x 1 - nlPidGain c d e (x 1) * x 0 := by
  delta nlPidControl; rfl

/-- Closed-loop vector field $\dot{x} = (x_1, x_2, u(x))^\top$ of the unperturbed double
integrator controlled by the nl-PID law (eqs. (2.1), (3.1)). -/
noncomputable def nlPidField (a b c d e : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, x 2, nlPidControl a b c d e x]

/-- Definitional expansion of `nlPidField`. -/
theorem nlPidField_def (a b c d e : ℝ) (x : Fin 3 → ℝ) :
    nlPidField a b c d e x = ![x 1, x 2, nlPidControl a b c d e x] := by
  delta nlPidField; rfl

/-- For $d = 0$, the nl-PID closed-loop vector field recovers the linear PID vector field
$A x$ (Section 3, property (iii)). -/
@[simp]
theorem nlPidField_zero_d (a b c e : ℝ) (x : Fin 3 → ℝ) :
    nlPidField a b c 0 e x = pidMatrix a b c *ᵥ x := by
  ext i
  fin_cases i
  · simp [nlPidField_def]
  · simp [nlPidField_def]
  · simp [nlPidField_def, nlPidControl_def]; ring

end NonlinearPidDefinitions

/-! ### 2. Lur'e Decomposition and Circle-Criterion Frequency Condition -/

section LureAndCircleCondition

/-- Feedback sector nonlinearity $\phi(z, t) = c d \exp(e |x_2|)\, z$ in the Lur'e
decomposition of the unperturbed nl-PID closed-loop system (eq. (3.1.2)). -/
noncomputable def nlPidSectorNonlinearity (c d e x₂ z : ℝ) : ℝ :=
  c * d * Real.exp (e * |x₂|) * z

/-- Definitional expansion of `nlPidSectorNonlinearity`. -/
theorem nlPidSectorNonlinearity_def (c d e x₂ z : ℝ) :
    nlPidSectorNonlinearity c d e x₂ z = c * d * Real.exp (e * |x₂|) * z := by
  delta nlPidSectorNonlinearity; rfl

/-- Lur'e decomposition of the unperturbed nl-PID closed-loop vector field:
$\dot{x} = A x - \phi(C x, t) B$ with $A = \mathrm{pidMatrix}(a, b, c)$,
$B = \mathrm{pidInputVec}$, and $C^\top = \mathrm{pidOutputVec}$ (eqs. (2.5), (3.1.1)–(3.1.2)). -/
theorem nlPidField_eq_lure (a b c d e : ℝ) (x : Fin 3 → ℝ) :
    nlPidField a b c d e x =
      pidMatrix a b c *ᵥ x -
        nlPidSectorNonlinearity c d e (x 1) (dotProduct pidOutputVec x) • pidInputVec := by
  ext i
  fin_cases i
  · simp [nlPidField_def]
  · simp [nlPidField_def]
  · simp [nlPidField_def, nlPidControl_def, nlPidGain_def, nlPidSectorNonlinearity_def]; ring

/-- For $c > 0$, $d \ge 0$, $e < 0$, and any trajectory $x_2 : \mathbb{R} \to \mathbb{R}$,
the time-varying nonlinearity $(z, t) \mapsto c d \exp(e |x_2(t)|)\, z$ belongs to the sector
$[0, c d]$ (Section 3.1, assumption (iii)). -/
theorem nlPidSectorNonlinearity_inSector {c d e : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (he : e < 0)
    (x₂ : ℝ → ℝ) :
    InSectorZeroK (c * d) (fun z t ↦ nlPidSectorNonlinearity c d e (x₂ t) z) := by
  rw [inSectorZeroK_def]
  intro z t
  have hexp_pos : 0 < Real.exp (e * |x₂ t|) := Real.exp_pos _
  have hexp_le : Real.exp (e * |x₂ t|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg he.le (abs_nonneg _))
  have hα_nonneg : 0 ≤ c * d * Real.exp (e * |x₂ t|) := by positivity
  have hα_le : c * d * Real.exp (e * |x₂ t|) ≤ c * d := by
    simpa using mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hc.le hd)
  rw [nlPidSectorNonlinearity_def]
  constructor
  · intro hz
    exact ⟨mul_nonneg hα_nonneg hz, mul_le_mul_of_nonneg_right hα_le hz⟩
  · intro hz
    exact ⟨mul_le_mul_of_nonpos_right hα_le hz, mul_nonpos_of_nonneg_of_nonpos hα_nonneg hz⟩

/-- Left-hand side of the nl-PID circle-criterion frequency condition (eq. (3.1.3)):
$$\frac{c^2 d - a c d \omega^2}{(b \omega - \omega^3)^2 + (c - a \omega^2)^2}.$$ -/
noncomputable def nlPidCircleLHS (a b c d ω : ℝ) : ℝ :=
  (c ^ 2 * d - a * c * d * ω ^ 2) / ((b * ω - ω ^ 3) ^ 2 + (c - a * ω ^ 2) ^ 2)

/-- Definitional expansion of `nlPidCircleLHS`. -/
theorem nlPidCircleLHS_def (a b c d ω : ℝ) :
    nlPidCircleLHS a b c d ω =
      (c ^ 2 * d - a * c * d * ω ^ 2) / ((b * ω - ω ^ 3) ^ 2 + (c - a * ω ^ 2) ^ 2) := by
  delta nlPidCircleLHS; rfl

/-- Explicit real part
$\mathrm{Re}\bigl[1 + c d\, H(j\omega)\bigr] = 1 + \mathrm{nlPidCircleLHS}(a,b,c,d,\omega)$
for Hurwitz PID gains $a, b, c > 0$, $c < a b$ (eqs. (2.7), (3.1.3)–(3.1.4)). -/
theorem re_one_add_mul_sisoFreqResp_pidMatrix {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : c < a * b) (d ω : ℝ) :
    (1 + ((c * d : ℝ) : ℂ) *
      Matrix.sisoFreqResp (pidMatrix a b c) pidInputVec pidOutputVec ω).re =
      1 + nlPidCircleLHS a b c d ω := by
  have hre : (1 + ((c * d : ℝ) : ℂ) *
      Matrix.sisoFreqResp (pidMatrix a b c) pidInputVec pidOutputVec ω).re =
      1 + (c * d) * (Matrix.sisoFreqResp (pidMatrix a b c) pidInputVec pidOutputVec ω).re := by
    simp
  rw [hre, re_sisoFreqResp_pidMatrix ha hb hc habc ω, nlPidCircleLHS_def]
  congr 1
  rw [mul_div_assoc']
  congr 1
  ring

/-- Equivalence between the circle-criterion frequency inequality
$\mathrm{Re}\bigl[1 + c d\, H(j\omega)\bigr] > 0$ and the explicit rational condition
$\mathrm{nlPidCircleLHS}(a, b, c, d, \omega) > -1$ for all $\omega \in \mathbb{R}$
(eqs. (2.7), (3.1.3)). -/
theorem circleCond_nlPid_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : c < a * b) :
    (∀ ω : ℝ, 0 < (1 + ((c * d : ℝ) : ℂ) *
      Matrix.sisoFreqResp (pidMatrix a b c) pidInputVec pidOutputVec ω).re) ↔
      ∀ ω : ℝ, -1 < nlPidCircleLHS a b c d ω := by
  refine forall_congr' fun ω ↦ ?_
  rw [re_one_add_mul_sisoFreqResp_pidMatrix ha hb hc habc d ω]
  constructor <;> intro h <;> linarith

end LureAndCircleCondition

/-! ### 3. Theorem 2: Global Asymptotic Stability and Global Forward Trajectories -/

section AbsoluteStabilityTheorem

private lemma quadratic_bounds_fin3 {P : Matrix (Fin 3) (Fin 3) ℝ} (hP_pos : P.PosDef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : Fin 3 → ℝ, c₁ * ‖x‖ ^ 2 ≤ dotProduct x (P *ᵥ x) := by
  obtain ⟨c₁, _, hc₁, _, hab⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ P) continuous_const (fun _ ↦ hP_pos)
  let e : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  refine ⟨c₁, hc₁, fun x ↦ ?_⟩
  have h1 : ‖x‖ ≤ ‖e x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg (e x))).mpr fun i ↦ by
      simpa [e] using PiLp.norm_apply_le (e x) i
  have hsq : ‖x‖ ^ 2 ≤ ‖e x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h1 2
  have hquad := (hab () (e x)).1
  have hquad_eq : Matrix.toQuadraticForm' P (e x) = dotProduct x (P *ᵥ x) := by
    simp only [e, Matrix.toQuadraticForm'_apply]
    rfl
  rw [hquad_eq] at hquad
  exact (mul_le_mul_of_nonneg_left hsq hc₁.le).trans hquad

private def clampBound (R u : ℝ) : ℝ :=
  max (-R) (min R u)

private lemma abs_clampBound_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    |clampBound R u| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left R u)⟩

private lemma clampBound_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) :
    clampBound R u = u := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  simp [clampBound, min_eq_right h2, max_eq_right h1]

private lemma clampBound_zero {R : ℝ} (hR : 0 ≤ R) :
    clampBound R 0 = 0 :=
  clampBound_eq_of_abs_le (by simpa using hR)

private lemma abs_clampBound_sub_le (R u v : ℝ) :
    |clampBound R u - clampBound R v| ≤ |u - v| := by
  simpa [Real.dist_eq, clampBound] using
    ((LipschitzWith.id.const_min R).const_max (-R)).dist_le_mul u v

private lemma clampBound_div_mem_Icc {R u : ℝ} (hR : 0 < R) (hu : u ≠ 0) :
    0 ≤ clampBound R u / u ∧ clampBound R u / u ≤ 1 := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hmin : min R u = u := min_eq_right (hneg.le.trans hR.le)
    have hmax_nonpos : max (-R) u ≤ 0 := max_le (by linarith) hneg.le
    have hle_u : u ≤ max (-R) u := le_max_right (-R) u
    simp only [clampBound, hmin]
    exact ⟨div_nonneg_of_nonpos hmax_nonpos hneg.le, (div_le_one_of_neg hneg).mpr hle_u⟩
  · have hmin_pos : 0 < min R u := lt_min hR hpos
    have hmin_le : min R u ≤ u := min_le_right R u
    have hmax : max (-R) (min R u) = min R u := max_eq_right (by linarith)
    simp only [clampBound, hmax]
    exact ⟨div_nonneg hmin_pos.le hpos.le, (div_le_one hpos).mpr hmin_le⟩

private lemma abs_exp_sub_exp_le_of_nonpos {s₁ s₂ : ℝ} (hs₁ : s₁ ≤ 0) (hs₂ : s₂ ≤ 0) :
    |Real.exp s₁ - Real.exp s₂| ≤ |s₁ - s₂| := by
  suffices h : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a by
    rcases le_total s₁ s₂ with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h s₁ s₂ hle hs₂
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h s₂ s₁ hle hs₁
  intro a b hab hb
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hexp_le : Real.exp ξ ≤ 1 := Real.exp_le_one_iff.mpr (hξ.2.le.trans hb)
    have hsub_pos : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hsub_pos.ne'] at hslope
    nlinarith

private noncomputable def clampedNlPidField (a b c d e R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  pidMatrix a b c *ᵥ x -
    (c * d * Real.exp (e * |x 1|) * clampBound R (x 0)) • pidInputVec

private lemma lipschitzWith_clampedNlPidField (a b c d e R : ℝ)
    (hc : 0 < c) (hd : 0 ≤ d) (he : e < 0) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedNlPidField a b c d e R) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin (pidMatrix a b c)
  let K₁ : ℝ≥0 := ‖L.toContinuousLinearMap‖₊
  have hL : LipschitzWith K₁ L.toContinuousLinearMap := L.toContinuousLinearMap.lipschitzWith
  let M : ℝ := c * d * (1 + |e| * R) * ‖pidInputVec‖
  have hM_nonneg : 0 ≤ M := by positivity
  let K₂ : ℝ≥0 := ⟨M, hM_nonneg⟩
  refine ⟨K₁ + K₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hlin : dist (pidMatrix a b c *ᵥ x) (pidMatrix a b c *ᵥ y) ≤ K₁ * dist x y := by
    simpa [L, Matrix.mulVecLin_apply] using hL.dist_le_mul x y
  let g : (Fin 3 → ℝ) → ℝ := fun z ↦ c * d * Real.exp (e * |z 1|) * clampBound R (z 0)
  have hg_lip : |g x - g y| ≤ c * d * (1 + |e| * R) * dist x y := by
    have hsplit : g x - g y = (c * d) *
        (Real.exp (e * |x 1|) * (clampBound R (x 0) - clampBound R (y 0)) +
          (Real.exp (e * |x 1|) - Real.exp (e * |y 1|)) * clampBound R (y 0)) := by
      dsimp only [g]
      ring
    rw [hsplit, abs_mul, abs_of_nonneg (mul_nonneg hc.le hd)]
    have hexp_le : |Real.exp (e * |x 1|)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg he.le (abs_nonneg _))
    have hclamp_diff : |clampBound R (x 0) - clampBound R (y 0)| ≤ dist x y := by
      refine (abs_clampBound_sub_le R (x 0) (y 0)).trans ?_
      rw [dist_eq_norm]
      exact norm_le_pi_norm (x - y) 0
    have hexp_diff : |Real.exp (e * |x 1|) - Real.exp (e * |y 1|)| ≤ |e| * dist x y := by
      have hs1 : e * |x 1| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he.le (abs_nonneg _)
      have hs2 : e * |y 1| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he.le (abs_nonneg _)
      calc |Real.exp (e * |x 1|) - Real.exp (e * |y 1|)|
        _ ≤ abs (e * |x 1| - e * |y 1|) := abs_exp_sub_exp_le_of_nonpos hs1 hs2
        _ = |e| * abs (|x 1| - |y 1|) := by rw [← mul_sub, abs_mul]
        _ ≤ |e| * |x 1 - y 1| :=
            mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)
        _ ≤ |e| * dist x y := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) 1) (abs_nonneg _)
    have hterm1 : |Real.exp (e * |x 1|) * (clampBound R (x 0) - clampBound R (y 0))| ≤
        1 * dist x y := by
      rw [abs_mul]
      exact mul_le_mul hexp_le hclamp_diff (abs_nonneg _) zero_le_one
    have hterm2 : |(Real.exp (e * |x 1|) - Real.exp (e * |y 1|)) * clampBound R (y 0)| ≤
        (|e| * dist x y) * R := by
      rw [abs_mul]
      exact mul_le_mul hexp_diff (abs_clampBound_le hR (y 0)) (abs_nonneg _) (by positivity)
    have habs_add := abs_add_le
      (Real.exp (e * |x 1|) * (clampBound R (x 0) - clampBound R (y 0)))
      ((Real.exp (e * |x 1|) - Real.exp (e * |y 1|)) * clampBound R (y 0))
    have hcd : 0 ≤ c * d := mul_nonneg hc.le hd
    nlinarith
  have hnonlin : dist (g x • pidInputVec) (g y • pidInputVec) ≤ K₂ * dist x y := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    change |g x - g y| * ‖pidInputVec‖ ≤ M * dist x y
    dsimp only [M]
    have h := mul_le_mul_of_nonneg_right hg_lip (norm_nonneg pidInputVec)
    linarith
  have hsub_dist : dist (pidMatrix a b c *ᵥ x - g x • pidInputVec)
      (pidMatrix a b c *ᵥ y - g y • pidInputVec) ≤
      dist (pidMatrix a b c *ᵥ x) (pidMatrix a b c *ᵥ y) +
        dist (g x • pidInputVec) (g y • pidInputVec) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_sub_sub_comm]
    exact norm_sub_le _ _
  change dist (pidMatrix a b c *ᵥ x - g x • pidInputVec)
    (pidMatrix a b c *ᵥ y - g y • pidInputVec) ≤ ((K₁ + K₂ : ℝ≥0) : ℝ) * dist x y
  push_cast
  linarith

/-- **Global asymptotic stability of the unperturbed nl-PID closed-loop system
(Section 3.1, Theorem 2)**:
for linear gains $a, b, c > 0$ with $c < a b$, nonlinear parameters $d \ge 0$ and $e < 0$, and
frequency-domain circle condition
$$\frac{c^2 d - a c d \omega^2}{(b \omega - \omega^3)^2 + (c - a \omega^2)^2} > -1
\quad \forall \omega \in \mathbb{R}$$
(eq. (12)), there exist a symmetric positive definite Lyapunov matrix
$P \in \mathbb{R}^{3 \times 3}$ and uniform constants $\varepsilon, C_1 > 0$ such that:
1. Uniform Lyapunov stability of the origin:
   $\forall \delta_{\mathrm{out}} > 0, \exists \delta_{\mathrm{in}} > 0$ (independent of $x$)
   such that every forward trajectory $x : \mathbb{R} \to \mathbb{R}^3$ of
   $\dot{x} = \mathrm{nlPidField}(a, b, c, d, e)(x)$ on $t \ge 0$ satisfies
   $\|x(0)\| < \delta_{\mathrm{in}} \implies \forall t \ge 0, \|x(t)\| < \delta_{\mathrm{out}}$;
2. Every forward trajectory $x : \mathbb{R} \to \mathbb{R}^3$ of
   $\dot{x} = \mathrm{nlPidField}(a, b, c, d, e)(x)$ ($t \ge 0$) satisfies:
   - Quadratic Lyapunov decay:
     $x(t_1)^\top P x(t_1) \le e^{-\varepsilon(t_1 - t_0)} x(t_0)^\top P x(t_0)$
     for all $0 \le t_0 \le t_1$;
   - Global exponential norm decay:
     $\|x(t_1)\| \le C_1 e^{-(\varepsilon / 2)(t_1 - t_0)} \|x(t_0)\|$ for all $0 \le t_0 \le t_1$;
   - Global attractivity: $x(t) \to 0$ as $t \to \infty$. -/
theorem nlPid_globally_asymptotically_stable {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : c < a * b) (hd : 0 ≤ d) (he : e < 0)
    (hcircle : ∀ ω : ℝ, -1 < nlPidCircleLHS a b c d ω) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ε C₁ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧
      (∀ δ_out : ℝ, 0 < δ_out → ∃ δ_in : ℝ, 0 < δ_in ∧
        ∀ x : ℝ → Fin 3 → ℝ,
          (∀ t : ℝ, 0 ≤ t → HasDerivAt x (nlPidField a b c d e (x t)) t) →
          ‖x 0‖ < δ_in → ∀ t : ℝ, 0 ≤ t → ‖x t‖ < δ_out) ∧
      (∀ x : ℝ → Fin 3 → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (nlPidField a b c d e (x t)) t) →
        (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
          dotProduct (x t₁) (P *ᵥ x t₁) ≤
            Real.exp (-ε * (t₁ - t₀)) * dotProduct (x t₀) (P *ᵥ x t₀)) ∧
        (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ →
          ‖x t₁‖ ≤ C₁ * Real.exp (-(ε / 2) * (t₁ - t₀)) * ‖x t₀‖) ∧
        Tendsto x atTop (𝓝 0)) := by
  have hhurw : (pidMatrix a b c).IsHurwitzStable :=
    (isHurwitzStable_pidMatrix_iff ha hb hc).mpr habc
  rcases hd.eq_or_lt with rfl | hd_pos
  · have hfreq0 : ∀ ω : ℝ, 0 < (1 + (1 : ℂ) *
        Matrix.sisoFreqResp (pidMatrix a b c) (0 : Fin 3 → ℝ) pidOutputVec ω).re := by
      intro ω
      have hzero : Matrix.sisoFreqResp (pidMatrix a b c) (0 : Fin 3 → ℝ) pidOutputVec ω = 0 := by
        rw [Matrix.sisoFreqResp_def]
        have hcomp : (Complex.ofReal ∘ (0 : Fin 3 → ℝ)) = 0 := by
          ext i; simp
        rw [hcomp, Matrix.mulVec_zero, dotProduct_zero]
      rw [hzero]
      norm_num
    obtain ⟨P, ε, C₁, hP_symm, hP_pos, hε, hC₁, hstab, hcc⟩ :=
      circle_criterion_timeVarying_sector hhurw (0 : Fin 3 → ℝ) pidOutputVec zero_lt_one hfreq0
    let ϕ₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    have hϕ₀ : InSectorZeroK 1 ϕ₀ := by
      rw [inSectorZeroK_def]
      intro z _
      exact ⟨fun hz ↦ ⟨le_rfl, mul_nonneg zero_le_one hz⟩,
        fun hz ↦ ⟨mul_nonpos_of_nonneg_of_nonpos zero_le_one hz, le_rfl⟩⟩
    refine ⟨P, ε, C₁, hP_symm, hP_pos, hε, hC₁, ?_, ?_⟩
    · intro δ_out hδ_out
      obtain ⟨δ_in, hδ_in, h⟩ := hstab δ_out hδ_out
      refine ⟨δ_in, hδ_in, fun x hx hx0 t ht ↦ h ϕ₀ x hϕ₀ (fun s hs ↦ ?_) hx0 t ht⟩
      simpa [ϕ₀, nlPidField_zero_d] using hx s hs
    · intro x hx
      refine hcc ϕ₀ x hϕ₀ fun s hs ↦ ?_
      simpa [ϕ₀, nlPidField_zero_d] using hx s hs
  · have hk : 0 < c * d := mul_pos hc hd_pos
    have hfreq := (circleCond_nlPid_iff ha hb hc habc).mpr hcircle
    obtain ⟨P, ε, C₁, hP_symm, hP_pos, hε, hC₁, hstab, hcc⟩ :=
      circle_criterion_timeVarying_sector hhurw pidInputVec pidOutputVec hk hfreq
    refine ⟨P, ε, C₁, hP_symm, hP_pos, hε, hC₁, ?_, ?_⟩
    · intro δ_out hδ_out
      obtain ⟨δ_in, hδ_in, h⟩ := hstab δ_out hδ_out
      refine ⟨δ_in, hδ_in, fun x hx hx0 t ht ↦ ?_⟩
      let ϕ : ℝ → ℝ → ℝ := fun z t ↦ nlPidSectorNonlinearity c d e (x t 1) z
      have hϕ : InSectorZeroK (c * d) ϕ :=
        nlPidSectorNonlinearity_inSector hc hd_pos.le he fun t ↦ x t 1
      refine h ϕ x hϕ (fun s hs ↦ ?_) hx0 t ht
      simpa [ϕ, nlPidField_eq_lure] using hx s hs
    · intro x hx
      let ϕ : ℝ → ℝ → ℝ := fun z t ↦ nlPidSectorNonlinearity c d e (x t 1) z
      have hϕ : InSectorZeroK (c * d) ϕ :=
        nlPidSectorNonlinearity_inSector hc hd_pos.le he fun t ↦ x t 1
      refine hcc ϕ x hϕ fun s hs ↦ ?_
      simpa [ϕ, nlPidField_eq_lure] using hx s hs

/-- **Global forward trajectory existence for the unperturbed nl-PID closed-loop system
(Section 3.1, Theorem 2)**:
for linear gains $a, b, c > 0$ with $c < a b$, nonlinear parameters $d \ge 0$ and $e < 0$, and
frequency-domain circle condition $\mathrm{nlPidCircleLHS}(a, b, c, d, \omega) > -1$ for all
$\omega \in \mathbb{R}$, every initial state $x_0 \in \mathbb{R}^3$ admits a forward trajectory
$x : \mathbb{R} \to \mathbb{R}^3$ with $x(0) = x_0$ solving
$\dot{x}(t) = \mathrm{nlPidField}(a, b, c, d, e)(x(t))$ for all $t \ge 0$. -/
theorem exists_global_nlPid_trajectory {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : c < a * b) (hd : 0 ≤ d) (he : e < 0)
    (hcircle : ∀ ω : ℝ, -1 < nlPidCircleLHS a b c d ω) (x₀ : Fin 3 → ℝ) :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = x₀ ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt x (nlPidField a b c d e (x t)) t) := by
  have hhurw : (pidMatrix a b c).IsHurwitzStable :=
    (isHurwitzStable_pidMatrix_iff ha hb hc).mpr habc
  rcases hd.eq_or_lt with rfl | hd_pos
  · let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin (pidMatrix a b c)
    let K : ℝ≥0 := ‖L.toContinuousLinearMap‖₊
    have hL : LipschitzWith K L.toContinuousLinearMap := L.toContinuousLinearMap.lipschitzWith
    have hlip : LipschitzWith K (fun z : Fin 3 → ℝ ↦ pidMatrix a b c *ᵥ z) := hL
    refine ⟨ODE.globalSolution (fun z ↦ pidMatrix a b c *ᵥ z) hlip x₀,
      ODE.globalSolution_zero _ hlip x₀, fun t _ ↦ ?_⟩
    simpa [nlPidField_zero_d] using ODE.hasDerivAt_globalSolution _ hlip x₀ t
  · have hk : 0 < c * d := mul_pos hc hd_pos
    have hfreq := (circleCond_nlPid_iff ha hb hc habc).mpr hcircle
    obtain ⟨P, ε, _, _, hP_pos, hε, _, _, hcc⟩ :=
      circle_criterion_timeVarying_sector hhurw pidInputVec pidOutputVec hk hfreq
    obtain ⟨c₁, hc₁, hcoerc⟩ := quadratic_bounds_fin3 hP_pos
    let V₀ : ℝ := dotProduct x₀ (P *ᵥ x₀)
    have hV₀_nonneg : 0 ≤ V₀ := by
      have := hcoerc x₀
      nlinarith [sq_nonneg ‖x₀‖]
    let R : ℝ := Real.sqrt (V₀ / c₁) + 1
    have hR_pos : 0 < R := by positivity
    obtain ⟨K, hlip⟩ := lipschitzWith_clampedNlPidField a b c d e R hc hd_pos.le he hR_pos.le
    set x : ℝ → Fin 3 → ℝ := ODE.globalSolution (clampedNlPidField a b c d e R) hlip x₀
    have hx₀ : x 0 = x₀ := ODE.globalSolution_zero _ hlip x₀
    let ϕ : ℝ → ℝ → ℝ := fun z t ↦
      if x t 0 = 0 then 0 else
        c * d * Real.exp (e * |x t 1|) * (clampBound R (x t 0) / x t 0) * z
    have hϕ : InSectorZeroK (c * d) ϕ := by
      rw [inSectorZeroK_def]
      intro z t
      dsimp only [ϕ]
      split_ifs with h0
      · constructor
        · intro hz; exact ⟨le_rfl, mul_nonneg hk.le hz⟩
        · intro hz; exact ⟨mul_nonpos_of_nonneg_of_nonpos hk.le hz, le_rfl⟩
      · obtain ⟨hq0, hq1⟩ := clampBound_div_mem_Icc hR_pos h0
        have hexp_pos : 0 < Real.exp (e * |x t 1|) := Real.exp_pos _
        have hexp_le : Real.exp (e * |x t 1|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg he.le (abs_nonneg _))
        have hα_nonneg : 0 ≤ c * d * Real.exp (e * |x t 1|) * (clampBound R (x t 0) / x t 0) :=
          mul_nonneg (mul_nonneg hk.le hexp_pos.le) hq0
        have hα_le : c * d * Real.exp (e * |x t 1|) * (clampBound R (x t 0) / x t 0) ≤ c * d := by
          calc c * d * Real.exp (e * |x t 1|) * (clampBound R (x t 0) / x t 0)
              ≤ (c * d * 1) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hk.le) hq1 hq0
                  (mul_nonneg hk.le zero_le_one)
            _ = c * d := by ring
        constructor
        · intro hz; exact ⟨mul_nonneg hα_nonneg hz, mul_le_mul_of_nonneg_right hα_le hz⟩
        · intro hz
          exact ⟨mul_le_mul_of_nonpos_right hα_le hz, mul_nonpos_of_nonneg_of_nonpos hα_nonneg hz⟩
    have hx_lure : ∀ t : ℝ, HasDerivAt x
        (pidMatrix a b c *ᵥ x t - ϕ (dotProduct pidOutputVec (x t)) t • pidInputVec) t := by
      intro t
      refine (ODE.hasDerivAt_globalSolution _ hlip x₀ t).congr_deriv ?_
      change clampedNlPidField a b c d e R (x t) = _
      dsimp only [clampedNlPidField, ϕ]
      rw [dotProduct_pidOutputVec]
      split_ifs with h0
      · rw [h0, clampBound_zero hR_pos.le]
        simp
      · congr 2
        field_simp [h0]
    have hlyap := (hcc ϕ x hϕ fun s _ ↦ hx_lure s).1
    refine ⟨x, hx₀, fun t ht ↦ ?_⟩
    have hexp_le : Real.exp (-ε * (t - 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hVt : dotProduct (x t) (P *ᵥ x t) ≤ V₀ := by
      have h1 := hlyap 0 t le_rfl ht
      rw [hx₀] at h1
      change dotProduct (x t) (P *ᵥ x t) ≤ Real.exp (-ε * (t - 0)) * V₀ at h1
      nlinarith
    have hnorm_sq : ‖x t‖ ^ 2 ≤ V₀ / c₁ := by
      rw [le_div_iff₀' hc₁]
      exact (hcoerc (x t)).trans hVt
    have hnorm_lt : ‖x t‖ < R := by
      have hsqrt : ‖x t‖ ≤ Real.sqrt (V₀ / c₁) := by
        simpa [Real.sqrt_sq (norm_nonneg (x t))] using Real.sqrt_le_sqrt hnorm_sq
      dsimp only [R]
      linarith
    have habs0 : |x t 0| ≤ R :=
      (norm_le_pi_norm (x t) 0).trans hnorm_lt.le
    refine (ODE.hasDerivAt_globalSolution _ hlip x₀ t).congr_deriv ?_
    change clampedNlPidField a b c d e R (x t) = nlPidField a b c d e (x t)
    rw [nlPidField_eq_lure, dotProduct_pidOutputVec, nlPidSectorNonlinearity_def]
    dsimp only [clampedNlPidField]
    rw [clampBound_eq_of_abs_le habs0]

end AbsoluteStabilityTheorem

/-! ### 4. Remark 1: Boundary Frequencies -/

section BoundaryFrequencies

/-- At zero frequency $\omega = 0$, the circle-criterion expression evaluates to $d$ whenever
$c \ne 0$ (Section 3.1, Remark 1, `\label{rem:1}`). -/
@[simp]
theorem nlPidCircleLHS_zero (a b c d : ℝ) (hc : c ≠ 0) :
    nlPidCircleLHS a b c d 0 = d := by
  simp only [nlPidCircleLHS_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, zero_add]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]

/-- For $c \ne 0$ and $d \ge 0$, the circle-criterion inequality
$-1 < \mathrm{nlPidCircleLHS}(a, b, c, d, 0)$ holds unconditionally at $\omega = 0$
(Section 3.1, Remark 1, `\label{rem:1}`). -/
theorem neg_one_lt_nlPidCircleLHS_zero (a b c d : ℝ) (hc : c ≠ 0) (hd : 0 ≤ d) :
    -1 < nlPidCircleLHS a b c d 0 := by
  rw [nlPidCircleLHS_zero a b c d hc]
  linarith

/-- In the high-frequency limit $|\omega| \to \infty$, the circle-criterion expression converges
to $0 > -1$ (Section 3.1, Remark 1, `\label{rem:1}`). -/
theorem tendsto_nlPidCircleLHS_cobounded (a b c d : ℝ) :
    Tendsto (nlPidCircleLHS a b c d) (cobounded ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun ω : ℝ ↦ ‖ω‖) (cobounded ℝ) atTop :=
    tendsto_norm_cobounded_atTop
  have hinv_norm : Tendsto (fun ω : ℝ ↦ (‖ω‖)⁻¹) (cobounded ℝ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm
  have hinv : Tendsto (fun ω : ℝ ↦ ω⁻¹) (cobounded ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_inv] using hinv_norm
  have hnum : Tendsto (fun ω : ℝ ↦ c ^ 2 * d * ω⁻¹ ^ 6 - a * c * d * ω⁻¹ ^ 4)
      (cobounded ℝ) (𝓝 (c ^ 2 * d * 0 ^ 6 - a * c * d * 0 ^ 4)) :=
    ((hinv.pow 6).const_mul (c ^ 2 * d)).sub ((hinv.pow 4).const_mul (a * c * d))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hnum
  have hden : Tendsto
      (fun ω : ℝ ↦ (b * ω⁻¹ ^ 2 - 1) ^ 2 + (c * ω⁻¹ ^ 3 - a * ω⁻¹) ^ 2)
      (cobounded ℝ)
      (𝓝 ((b * 0 ^ 2 - 1) ^ 2 + (c * 0 ^ 3 - a * 0) ^ 2)) :=
    ((((hinv.pow 2).const_mul b).sub_const 1).pow 2).add
      ((((hinv.pow 3).const_mul c).sub (hinv.const_mul a)).pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
    even_two, Even.neg_pow, one_pow, sub_self, add_zero] at hden
  have hquot : Tendsto
      (fun ω : ℝ ↦ (c ^ 2 * d * ω⁻¹ ^ 6 - a * c * d * ω⁻¹ ^ 4) /
        ((b * ω⁻¹ ^ 2 - 1) ^ 2 + (c * ω⁻¹ ^ 3 - a * ω⁻¹) ^ 2))
      (cobounded ℝ) (𝓝 (0 / 1)) :=
    hnum.div hden one_ne_zero
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  have hne0 : ∀ᶠ ω : ℝ in cobounded ℝ, ω ≠ 0 := by
    filter_upwards [hnorm.eventually (eventually_ge_atTop (1 : ℝ))] with ω hω h0
    simp [h0] at hω
    linarith
  filter_upwards [hne0] with ω hω
  rw [nlPidCircleLHS_def]
  field_simp [hω]

end BoundaryFrequencies

end Papers.arxiv_2404_02502
