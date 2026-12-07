module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter H. Nickeler, Michaela Kraus, "Rings,
   shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear
   hydrodynamics", arXiv:2401.08416 (v1), https://arxiv.org/abs/2401.08416v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Papers.arxiv_2401_08416.Incompressible3D
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tubular Potential Existence for 1D Equilibria and Incompressible Modulation Blow-Up

Formalization of Section 2.2.2 (equations (22)–(26)) and Section 2.2.3
(equations (27)–(31)) of Nickeler and Kraus, *Rings, shells, and arc structures around B[e]
supergiants: I. Classical tools of non-linear hydrodynamics* (`arXiv:2401.08416v1`).

## Main declarations

* `tubularBump`, `tubularBump_zero`, `tubularBump_eq_zero_of_abs_ge`, `contDiff_tubularBump`,
  `hasDerivAt_tubularBump_zero`: smooth radial cutoff $\exp(-\varepsilon^2/(\varepsilon_0^2 -
  \varepsilon^2))$ supported on $(-\varepsilon_0, \varepsilon_0)$.
* `tubularPotential`, `hornig_fleischer_tubular_potential`: Hornig–Fleischer tubular potential
  (eq. (26)) $\Pi(\varepsilon, s) = (\int_0^s V_s(\tilde{s})\,d\tilde{s} + \varepsilon
  V_\varepsilon(s))\,\exp(-\varepsilon^2/(\varepsilon_0^2 - \varepsilon^2))$ and its partial
  derivatives along $\varepsilon = 0$.
* `tubularChart`, `hornig_fleischer_curve_gradient_extension`, `exists_tubular_curve_potential_at`,
  `exists_tubular_curve_potential`:
  existence and gradient reconstruction $\nabla \Pi|_L = (-\Omega_w, -\rho)$ (eqs. (22)–(26)) along
  a regular curve $L$ in the $(\psi, \phi)$ plane via tubular coordinates (both point-locally at
  a single parameter $s$ and globally on $\mathbb{R}^2$ across a non-overlapping
  $\varepsilon_0$-tube).
* `time_dependent_incompressible_euler`, `time_dependent_incompressible_euler_iff`:
  time-dependent 3D incompressible Euler momentum equation in streaming-vector variables (eq. (27)),
  $\nabla \Pi = \mathbf{w} \times (\nabla \times \mathbf{w}) - \sqrt{\rho}\,\partial_t \mathbf{w}$.
* `incompressible_separable_momentum_expansion`, `incompressible_separable_modulation_ode`,
  `incompressible_modulation_blowup_solution`, `incompressible_modulation_ode_unique`:
  separable amplitude modulation $\mathbf{w}(t, x) = w_1(t)\,\mathbf{w}_0(x)$,
  $\Pi(t, x) = \Pi_1(t)\,\Pi_0(x)$ (eqs. (28)–(30)), finite-time singularity
  $w_1(t) = w_{10}/(t_0 - t)$ as $t \to t_0^-$, and decay as $t \to -\infty$.
* `incompressible_modulation_with_gravity`, `incompressible_modulation_gravity_mass_evolution`:
  separable modulation with time-dependent central mass $M_*(t) = M_0\,w_1(t)^2$ (eq. (31)).
* `exists_nontrivial_tubular_and_modulation_witness`, `exists_nontrivial_global_tubular_potential`:
  joint and global non-vacuity witnesses on a circular curve in $\mathbb{R}^2$ and linearly
  independent 3D flow/gravity vectors in $\mathbb{R}^3$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08416

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Set
open PaperLib.PDE TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Private helper lemmas -/

private lemma vecCurl_const_smul_aux (c : ℝ) (f : Vec3 → Vec3) (x : Vec3) :
    vecCurl (fun y ↦ c • f y) x = c • vecCurl f x := by
  ext m
  simp only [vecCurl_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (fun y ↦ c * f y (curlIndexPair m).2) = c • (fun y ↦ f y (curlIndexPair m).2) := rfl
  have h2 : (fun y ↦ c * f y (curlIndexPair m).1) = c • (fun y ↦ f y (curlIndexPair m).1) := rfl
  rw [h1, h2, fderiv_const_smul_field, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

private lemma crossProduct3D_smul_smul_aux (a b : ℝ) (u v : Vec3) :
    crossProduct3D (a • u) (b • v) = (a * b) • crossProduct3D u v := by
  ext i
  fin_cases i <;> simp <;> ring

private lemma ortho2_basis_expansion_aux {e₁ e₂ v : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) :
    v = ⟪v, e₁⟫_ℝ • e₁ + ⟪v, e₂⟫_ℝ • e₂ := by
  have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
  have hsq1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := congr_arg (fun r : ℝ ↦ r ^ 2) h1
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsq2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have h := congr_arg (fun r : ℝ ↦ r ^ 2) h2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hdot : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using horth
  have hdet_sq : (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 = 1 := by
    calc (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2
        = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) -
            (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 := by ring
      _ = 1 * 1 - 0 ^ 2 := by rw [hsq1, hsq2, hdot]
      _ = 1 := by norm_num
  have hdet_ne : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 ≠ 0 := by
    intro h0
    rw [h0] at hdet_sq
    norm_num at hdet_sq
  let r : EuclideanSpace ℝ (Fin 2) := v - ⟪v, e₁⟫_ℝ • e₁ - ⟪v, e₂⟫_ℝ • e₂
  have hr1 : ⟪r, e₁⟫_ℝ = 0 := by
    dsimp only [r]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h1, horth']
    ring
  have hr2 : ⟪r, e₂⟫_ℝ = 0 := by
    dsimp only [r]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, h2, horth]
    ring
  have heq1 : r 0 * e₁ 0 + r 1 * e₁ 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hr1
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hr1
  have heq2 : r 0 * e₂ 0 + r 1 * e₂ 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hr2
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hr2
  have hr0 : r 0 = 0 := by
    apply mul_left_cancel₀ hdet_ne
    calc (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * r 0
        = e₂ 1 * (r 0 * e₁ 0 + r 1 * e₁ 1) - e₁ 1 * (r 0 * e₂ 0 + r 1 * e₂ 1) := by ring
      _ = e₂ 1 * 0 - e₁ 1 * 0 := by rw [heq1, heq2]
      _ = (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * 0 := by ring
  have hr1_coord : r 1 = 0 := by
    apply mul_left_cancel₀ hdet_ne
    calc (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * r 1
        = e₁ 0 * (r 0 * e₂ 0 + r 1 * e₂ 1) - e₂ 0 * (r 0 * e₁ 0 + r 1 * e₁ 1) := by ring
      _ = e₁ 0 * 0 - e₂ 0 * 0 := by rw [heq2, heq1]
      _ = (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * 0 := by ring
  have hr_zero : r = 0 := by
    ext i; fin_cases i <;> simp [hr0, hr1_coord]
  exact sub_eq_zero.mp (by simpa [r, sub_sub] using hr_zero)

private def ortho2CLE {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℝ = 0) :
    (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := p.1 • e₁ + p.2 • e₂
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c p := by
    ext i; simp [smul_smul]
  invFun q := (⟪q, e₁⟫_ℝ, ⟪q, e₂⟫_ℝ)
  left_inv p := by
    have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
    ext <;> simp [inner_add_left, real_inner_smul_left, h1, h2, horth, horth']
  right_inv q := (ortho2_basis_expansion_aux h1 h2 horth).symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-! ### 1. Tubular bump function and Hornig–Fleischer potential (Section 2.2.2, eqs. (22)–(26)) -/

/-- Smooth radial tubular bump cutoff $\exp(-\varepsilon^2 / (\varepsilon_0^2 - \varepsilon^2))$
for $|\varepsilon| < \varepsilon_0$ and $0$ for $|\varepsilon| \ge \varepsilon_0$ (eq. (26)). -/
def tubularBump (ε₀ ε : ℝ) : ℝ :=
  if |ε| < ε₀ then Real.exp (-(ε ^ 2 / (ε₀ ^ 2 - ε ^ 2))) else 0

/-- Definitional unfolding of `tubularBump`. -/
theorem tubularBump_def (ε₀ ε : ℝ) :
    tubularBump ε₀ ε =
      if |ε| < ε₀ then Real.exp (-(ε ^ 2 / (ε₀ ^ 2 - ε ^ 2))) else 0 := by
  unfold tubularBump; rfl

/-- Evaluation formula for `tubularBump`. -/
@[simp, grind =]
theorem tubularBump_apply (ε₀ ε : ℝ) :
    tubularBump ε₀ ε =
      if |ε| < ε₀ then Real.exp (-(ε ^ 2 / (ε₀ ^ 2 - ε ^ 2))) else 0 := by
  unfold tubularBump; rfl

/-- At the centerline $\varepsilon = 0$, the tubular bump equals $1$ whenever
$\varepsilon_0 > 0$. -/
theorem tubularBump_zero {ε₀ : ℝ} (hε₀ : 0 < ε₀) : tubularBump ε₀ 0 = 1 := by
  simp [tubularBump_apply, hε₀]

/-- Outside the $\varepsilon_0$-tube ($|\varepsilon| \ge \varepsilon_0$), the tubular bump vanishes
identically. -/
theorem tubularBump_eq_zero_of_abs_ge {ε₀ ε : ℝ} (hε : ε₀ ≤ |ε|) :
    tubularBump ε₀ ε = 0 := by
  simp [tubularBump_apply, not_lt.mpr hε]

private lemma tubularBump_eq_expNegInvGlue_aux {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ε : ℝ) :
    tubularBump ε₀ ε = Real.exp 1 * expNegInvGlue (1 - (ε / ε₀) ^ 2) := by
  have hε₀_ne : ε₀ ≠ 0 := hε₀.ne'
  have hiff : |ε| < ε₀ ↔ 0 < 1 - (ε / ε₀) ^ 2 := by
    rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hε₀, div_lt_one hε₀]
  by_cases hlt : |ε| < ε₀
  · have hu : 0 < 1 - (ε / ε₀) ^ 2 := hiff.mp hlt
    have hu_ne : 1 - (ε / ε₀) ^ 2 ≠ 0 := hu.ne'
    have hden_ne : ε₀ ^ 2 - ε ^ 2 ≠ 0 := by
      intro h0
      apply hu_ne
      calc 1 - (ε / ε₀) ^ 2 = (ε₀ ^ 2 - ε ^ 2) / ε₀ ^ 2 := by field_simp
        _ = 0 := by rw [h0, zero_div]
    simp only [tubularBump_apply, hlt, ↓reduceIte, expNegInvGlue, not_le.mpr hu,
      ← Real.exp_add]
    congr 1
    have h1 : 1 - (ε / ε₀) ^ 2 = (ε₀ ^ 2 - ε ^ 2) / ε₀ ^ 2 := by field_simp
    rw [h1, inv_div]
    field_simp
    ring
  · have hu : 1 - (ε / ε₀) ^ 2 ≤ 0 := not_lt.mp (fun h ↦ hlt (hiff.mpr h))
    simp only [tubularBump_apply, hlt, ↓reduceIte, expNegInvGlue.zero_of_nonpos hu, mul_zero]

/-- Smoothness ($C^\infty$) of the tubular bump function on $\mathbb{R}$ for $\varepsilon_0 > 0$. -/
theorem contDiff_tubularBump {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContDiff ℝ ∞ (tubularBump ε₀) := by
  have heq : tubularBump ε₀ = fun ε ↦ Real.exp 1 * expNegInvGlue (1 - (ε / ε₀) ^ 2) :=
    funext (tubularBump_eq_expNegInvGlue_aux hε₀)
  rw [heq]
  exact contDiff_const.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const ε₀).pow 2)))

/-- The derivative of `tubularBump ε₀` vanishes at the centerline $\varepsilon = 0$. -/
theorem hasDerivAt_tubularBump_zero {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    HasDerivAt (tubularBump ε₀) 0 0 := by
  have hdiff : DifferentiableAt ℝ (tubularBump ε₀) 0 :=
    (contDiff_tubularBump hε₀).differentiable (by simp) 0
  have heven : ∀ ε : ℝ, tubularBump ε₀ (-ε) = tubularBump ε₀ ε := fun ε ↦ by
    simp [tubularBump_apply]
  have hdiff_neg0 : HasDerivAt (tubularBump ε₀) (deriv (tubularBump ε₀) 0) (-0) := by
    simpa using hdiff.hasDerivAt
  have hcomp : HasDerivAt (fun ε ↦ tubularBump ε₀ (-ε)) (-(deriv (tubularBump ε₀) 0)) 0 := by
    have hcomp' := hdiff_neg0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    change HasDerivAt (fun ε ↦ tubularBump ε₀ (-ε)) (deriv (tubularBump ε₀) 0 * -1) 0 at hcomp'
    convert hcomp' using 1
    ring
  have heq_deriv : -(deriv (tubularBump ε₀) 0) = deriv (tubularBump ε₀) 0 := by
    have hfun : (fun ε ↦ tubularBump ε₀ (-ε)) = tubularBump ε₀ := funext heven
    rw [hfun] at hcomp
    exact hcomp.unique hdiff.hasDerivAt
  have hzero : deriv (tubularBump ε₀) 0 = 0 := by linarith
  simpa [hzero] using hdiff.hasDerivAt

/-- Hornig–Fleischer tubular potential in local arc-length and normal-distance coordinates
$(\varepsilon, s)$ (eq. (26)):
$\Pi(\varepsilon, s) = \left[\int_0^s V_s(\tilde{s})\,d\tilde{s} + \varepsilon V_\varepsilon(s)
\right] \exp\!\left(-\frac{\varepsilon^2}{\varepsilon_0^2 - \varepsilon^2}\right)$
inside the $\varepsilon_0$-tube and $0$ outside. -/
def tubularPotential (ε₀ : ℝ) (Vs Vε : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  ((∫ u in (0 : ℝ)..s, Vs u) + ε * Vε s) * tubularBump ε₀ ε

/-- Definitional unfolding of `tubularPotential`. -/
theorem tubularPotential_def (ε₀ : ℝ) (Vs Vε : ℝ → ℝ) (ε s : ℝ) :
    tubularPotential ε₀ Vs Vε ε s =
      ((∫ u in (0 : ℝ)..s, Vs u) + ε * Vε s) * tubularBump ε₀ ε := by
  unfold tubularPotential; rfl

/-- Evaluation formula for `tubularPotential`. -/
@[simp, grind =]
theorem tubularPotential_apply (ε₀ : ℝ) (Vs Vε : ℝ → ℝ) (ε s : ℝ) :
    tubularPotential ε₀ Vs Vε ε s =
      ((∫ u in (0 : ℝ)..s, Vs u) + ε * Vε s) * tubularBump ε₀ ε := by
  unfold tubularPotential; rfl

/-- **Hornig–Fleischer tubular potential properties (Section 2.2.2, eq. (26)).**
For $\varepsilon_0 > 0$ and continuous tangential component $V_s$:
1. $\Pi(\varepsilon, s) = 0$ for $|\varepsilon| \ge \varepsilon_0$,
2. $\partial_s \Pi(0, s) = V_s(s)$,
3. $\partial_\varepsilon \Pi(0, s) = V_\varepsilon(s)$. -/
theorem hornig_fleischer_tubular_potential {ε₀ : ℝ} {Vs : ℝ → ℝ} (Vε : ℝ → ℝ) {s : ℝ}
    (hε₀ : 0 < ε₀) (hVs : Continuous Vs) :
    (∀ ε : ℝ, ε₀ ≤ |ε| → tubularPotential ε₀ Vs Vε ε s = 0) ∧
    HasDerivAt (fun s' ↦ tubularPotential ε₀ Vs Vε 0 s') (Vs s) s ∧
    HasDerivAt (fun ε' ↦ tubularPotential ε₀ Vs Vε ε' s) (Vε s) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    rw [tubularPotential_apply, tubularBump_eq_zero_of_abs_ge hε, mul_zero]
  · have heq : (fun s' ↦ tubularPotential ε₀ Vs Vε 0 s') =
        fun s' ↦ ∫ u in (0 : ℝ)..s', Vs u := funext fun s' ↦ by
      rw [tubularPotential_apply, tubularBump_zero hε₀, mul_one, zero_mul, add_zero]
    rw [heq]
    exact intervalIntegral.integral_hasDerivAt_right
      (hVs.intervalIntegrable 0 s) (hVs.stronglyMeasurableAtFilter _ _) hVs.continuousAt
  · have hlin : HasDerivAt (fun ε' ↦ (∫ u in (0 : ℝ)..s, Vs u) + ε' * Vε s) (Vε s) 0 := by
      have h1 :
          HasDerivAt (fun ε' : ℝ ↦ (∫ u in (0 : ℝ)..s, Vs u) + ε' * Vε s) (0 + 1 * Vε s) 0 :=
        (hasDerivAt_const (0 : ℝ) (∫ u in (0 : ℝ)..s, Vs u)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (Vε s))
      simpa using h1
    have hprod := hlin.mul (hasDerivAt_tubularBump_zero hε₀)
    rw [mul_zero, add_zero, tubularBump_zero hε₀, mul_one] at hprod
    exact hprod

/-- Tubular coordinate parametrization $(\varepsilon, s) \mapsto \gamma(s) + \varepsilon\,
\mathbf{e}_\varepsilon(s)$ around a plane curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ with unit
normal $\mathbf{e}_\varepsilon$. -/
def tubularChart (γ e_ε : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  γ p.2 + p.1 • e_ε p.2

/-- Definitional unfolding of `tubularChart`. -/
theorem tubularChart_def (γ e_ε : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    tubularChart γ e_ε p = γ p.2 + p.1 • e_ε p.2 := by
  unfold tubularChart; rfl

/-- Evaluation formula for `tubularChart`. -/
@[simp, grind =]
theorem tubularChart_apply (γ e_ε : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    tubularChart γ e_ε p = γ p.2 + p.1 • e_ε p.2 := by
  unfold tubularChart; rfl

/-- **Gradient reconstruction on a 1D equilibrium curve (Section 2.2.2, eqs. (22)–(26)).**
Along a regular unit-speed curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ with unit tangent
$\mathbf{e}_s(s)$ and orthogonal unit normal $\mathbf{e}_\varepsilon(s)$, any potential $\Pi$
differentiable at $\gamma(s)$ that agrees with the Hornig–Fleischer tubular potential
`tubularPotential ε₀ Vs Vε` along the normal and tangential slices at $(0, s)$ satisfies
$\nabla \Pi(\gamma(s)) = (-\Omega_w(s), -\rho(s))$, i.e.
$\partial_\psi \Pi(\gamma(s)) = -\Omega_w(s)$ and $\partial_\phi \Pi(\gamma(s)) = -\rho(s)$. -/
theorem hornig_fleischer_curve_gradient_extension {ε₀ : ℝ}
    {γ e_s e_ε : ℝ → EuclideanSpace ℝ (Fin 2)} {Ω_w ρ : ℝ → ℝ}
    {PiPot : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ}
    (hε₀ : 0 < ε₀)
    (hγ : HasDerivAt γ (e_s s) s)
    (horth : ⟪e_s s, e_ε s⟫_ℝ = 0)
    (hs_unit : ‖e_s s‖ = 1)
    (hε_unit : ‖e_ε s‖ = 1)
    (hVs_cont : Continuous (fun s' ↦
      ⟪(WithLp.toLp 2 ![-Ω_w s', -ρ s'] : EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ))
    (hPi_diff : DifferentiableAt ℝ PiPot (γ s))
    (hPi_tub_s : (fun s' ↦ PiPot (γ s')) =ᶠ[𝓝 s] fun s' ↦
      tubularPotential ε₀
        (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_s u⟫_ℝ)
        (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_ε u⟫_ℝ)
        0 s')
    (hPi_tub_ε : (fun ε' ↦ PiPot (γ s + ε' • e_ε s)) =ᶠ[𝓝 0] fun ε' ↦
      tubularPotential ε₀
        (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_s u⟫_ℝ)
        (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_ε u⟫_ℝ)
        ε' s) :
    ∇ PiPot (γ s) = WithLp.toLp 2 ![-Ω_w s, -ρ s] ∧
    ∇ PiPot (γ s) 0 = -Ω_w s ∧
    ∇ PiPot (γ s) 1 = -ρ s := by
  let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![-Ω_w u, -ρ u]
  let Vs : ℝ → ℝ := fun u ↦ ⟪V u, e_s u⟫_ℝ
  let Vε : ℝ → ℝ := fun u ↦ ⟪V u, e_ε u⟫_ℝ
  obtain ⟨_, hds, hdε⟩ := hornig_fleischer_tubular_potential Vε hε₀ hVs_cont
  have hds_chain : HasDerivAt (fun s' ↦ PiPot (γ s')) ⟪∇ PiPot (γ s), e_s s⟫_ℝ s := by
    have hc := hPi_diff.hasFDerivAt.comp_hasDerivAt s hγ
    rwa [← inner_gradient_left] at hc
  have hcurve_ε : HasDerivAt (fun ε' : ℝ ↦ γ s + ε' • e_ε s) (e_ε s) 0 := by
    have hc := (hasDerivAt_const (0 : ℝ) (γ s)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (e_ε s))
    rwa [zero_add, one_smul] at hc
  have hdε_chain :
      HasDerivAt (fun ε' : ℝ ↦ PiPot (γ s + ε' • e_ε s)) ⟪∇ PiPot (γ s), e_ε s⟫_ℝ 0 := by
    have hPi0 : HasFDerivAt PiPot (fderiv ℝ PiPot (γ s)) (γ s + (0 : ℝ) • e_ε s) := by
      simpa using hPi_diff.hasFDerivAt
    have hc := hPi0.comp_hasDerivAt (0 : ℝ) hcurve_ε
    rwa [← inner_gradient_left] at hc
  have hgrad_s : ⟪∇ PiPot (γ s), e_s s⟫_ℝ = Vs s :=
    (hds_chain.congr_of_eventuallyEq hPi_tub_s.symm).unique hds
  have hgrad_ε : ⟪∇ PiPot (γ s), e_ε s⟫_ℝ = Vε s :=
    (hdε_chain.congr_of_eventuallyEq hPi_tub_ε.symm).unique hdε
  have hgrad_eq : ∇ PiPot (γ s) = V s := by
    calc ∇ PiPot (γ s)
        = ⟪∇ PiPot (γ s), e_s s⟫_ℝ • e_s s + ⟪∇ PiPot (γ s), e_ε s⟫_ℝ • e_ε s :=
          ortho2_basis_expansion_aux hs_unit hε_unit horth
      _ = ⟪V s, e_s s⟫_ℝ • e_s s + ⟪V s, e_ε s⟫_ℝ • e_ε s := by rw [hgrad_s, hgrad_ε]
      _ = V s := (ortho2_basis_expansion_aux hs_unit hε_unit horth).symm
  refine ⟨hgrad_eq, ?_, ?_⟩
  · simp [hgrad_eq, V]
  · simp [hgrad_eq, V]

/-- **Existence of a Cartesian potential $\Pi(\psi, \phi)$ near a $C^1$ curve $L$
(Section 2.2.2, eqs. (22)–(26)).**
If $\gamma, \mathbf{e}_\varepsilon$ are $C^1$ at $s$, then the tubular coordinate map
$(\varepsilon', s') \mapsto \gamma(s') + \varepsilon'\,\mathbf{e}_\varepsilon(s')$ is locally
invertible around $(0, s)$, and pulling back `tubularPotential ε₀ Vs Vε` along its local inverse
produces a function $\Pi : \mathbb{R}^2 \to \mathbb{R}$ differentiable at $\gamma(s)$ with
$\nabla \Pi(\gamma(s)) = (-\Omega_w(s), -\rho(s))$. -/
theorem exists_tubular_curve_potential_at {ε₀ : ℝ}
    {γ e_s e_ε : ℝ → EuclideanSpace ℝ (Fin 2)} {Ω_w ρ : ℝ → ℝ} {s : ℝ}
    (hε₀ : 0 < ε₀)
    (hγ_c1 : ContDiffAt ℝ 1 γ s)
    (he_ε_c1 : ContDiffAt ℝ 1 e_ε s)
    (hγ : HasDerivAt γ (e_s s) s)
    (horth : ⟪e_s s, e_ε s⟫_ℝ = 0)
    (hs_unit : ‖e_s s‖ = 1)
    (hε_unit : ‖e_ε s‖ = 1)
    (hVs_cont : Continuous (fun s' ↦
      ⟪(WithLp.toLp 2 ![-Ω_w s', -ρ s'] : EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ))
    (hVε_diff : DifferentiableAt ℝ (fun s' ↦
      ⟪(WithLp.toLp 2 ![-Ω_w s', -ρ s'] : EuclideanSpace ℝ (Fin 2)), e_ε s'⟫_ℝ) s) :
    ∃ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ,
      DifferentiableAt ℝ PiPot (γ s) ∧
      ((fun p ↦ PiPot (tubularChart γ e_ε p)) =ᶠ[𝓝 (0, s)] fun p ↦
        tubularPotential ε₀
          (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_s u⟫_ℝ)
          (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_ε u⟫_ℝ)
          p.1 p.2) ∧
      ∇ PiPot (γ s) = WithLp.toLp 2 ![-Ω_w s, -ρ s] ∧
      ∇ PiPot (γ s) 0 = -Ω_w s ∧
      ∇ PiPot (γ s) 1 = -ρ s := by
  let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![-Ω_w u, -ρ u]
  let Vs : ℝ → ℝ := fun u ↦ ⟪V u, e_s u⟫_ℝ
  let Vε : ℝ → ℝ := fun u ↦ ⟪V u, e_ε u⟫_ℝ
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ortho2CLE hε_unit hs_unit
    (by rw [real_inner_comm]; exact horth)
  have hchart_c1 : ContDiffAt ℝ 1 (tubularChart γ e_ε) ((0 : ℝ), s) := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ γ p.2) ((0 : ℝ), s) :=
      hγ_c1.comp ((0 : ℝ), s) contDiffAt_snd
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1 • e_ε p.2) ((0 : ℝ), s) :=
      contDiffAt_fst.smul (he_ε_c1.comp ((0 : ℝ), s) contDiffAt_snd)
    exact h1.add h2
  have hderiv_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ γ p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (e_s s)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), s) :=
    hγ.hasFDerivAt.comp ((0 : ℝ), s)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s)))
  have hderiv_fst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 • e_ε p.2)
      ((0 : ℝ) • ((fderiv ℝ e_ε s).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e_ε s)) ((0 : ℝ), s) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s))).smul
      ((he_ε_c1.differentiableAt (by norm_num)).hasFDerivAt.comp ((0 : ℝ), s)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s))))
  have hchart_fderiv : HasFDerivAt (tubularChart γ e_ε)
      (e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ((0 : ℝ), s) := by
    have hsum : HasFDerivAt (tubularChart γ e_ε)
        (((ContinuousLinearMap.toSpanSingleton ℝ (e_s s)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          ((0 : ℝ) • ((fderiv ℝ e_ε s).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e_ε s))) ((0 : ℝ), s) :=
      hderiv_snd.add hderiv_fst
    refine hsum.congr_fderiv ?_
    ext ⟨dε, ds⟩
    · simp [e, ortho2CLE]
    · simp [e, ortho2CLE]
  have hstrict : HasStrictFDerivAt (tubularChart γ e_ε)
      (e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ((0 : ℝ), s) :=
    hchart_c1.hasStrictFDerivAt hchart_fderiv (by norm_num)
  let locInv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    hstrict.localInverse (tubularChart γ e_ε) e ((0 : ℝ), s)
  have hchart0 : tubularChart γ e_ε ((0 : ℝ), s) = γ s := by simp [tubularChart_apply]
  have hinv_strict : HasStrictFDerivAt locInv
      (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (γ s) := by
    simpa [locInv, hchart0] using hstrict.to_localInverse
  let PiPot : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ tubularPotential ε₀ Vs Vε (locInv q).1 (locInv q).2
  have htub_diff :
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ tubularPotential ε₀ Vs Vε p.1 p.2) ((0 : ℝ), s) := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (∫ u in (0 : ℝ)..p.2, Vs u) + p.1 * Vε p.2)
        ((0 : ℝ), s) := by
      have hint : HasDerivAt (fun s' ↦ ∫ u in (0 : ℝ)..s', Vs u) (Vs s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (hVs_cont.intervalIntegrable 0 s) (hVs_cont.stronglyMeasurableAtFilter _ _)
          hVs_cont.continuousAt
      exact (hint.differentiableAt.comp ((0 : ℝ), s)
          (differentiableAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), s)))).add
        ((differentiableAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), s))).mul
          (hVε_diff.comp ((0 : ℝ), s) (differentiableAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), s)))))
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ tubularBump ε₀ p.1) ((0 : ℝ), s) := by
      change DifferentiableAt ℝ ((tubularBump ε₀) ∘ Prod.fst) ((0 : ℝ), s)
      exact ((contDiff_tubularBump hε₀).differentiable (by simp) 0).comp (((0 : ℝ), s) : ℝ × ℝ)
        (differentiableAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), s)))
    exact h1.mul h2
  have hsymm_at : locInv (γ s) = ((0 : ℝ), s) := by
    rw [← hchart0]
    exact hstrict.localInverse_apply_image
  have hPi_diff : DifferentiableAt ℝ PiPot (γ s) := by
    change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ tubularPotential ε₀ Vs Vε p.1 p.2) ∘ locInv) (γ s)
    exact (hsymm_at ▸ htub_diff).comp (γ s) hinv_strict.differentiableAt
  have hleft_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), s), locInv (tubularChart γ e_ε p) = p :=
    hstrict.eventually_left_inverse
  have hPi_chart_ev : (fun p ↦ PiPot (tubularChart γ e_ε p)) =ᶠ[𝓝 ((0 : ℝ), s)]
      fun p ↦ tubularPotential ε₀ Vs Vε p.1 p.2 := by
    filter_upwards [hleft_ev] with p hp
    dsimp only [PiPot]
    rw [hp]
  have hPi_tub_s : (fun s' ↦ PiPot (γ s')) =ᶠ[𝓝 s] fun s' ↦ tubularPotential ε₀ Vs Vε 0 s' := by
    have hcont : ContinuousAt (fun s' : ℝ ↦ ((0 : ℝ), s')) s :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hPi_chart_ev] with s' hs'
    simpa [tubularChart_apply] using hs'
  have hPi_tub_ε : (fun ε' ↦ PiPot (γ s + ε' • e_ε s)) =ᶠ[𝓝 0]
      fun ε' ↦ tubularPotential ε₀ Vs Vε ε' s := by
    have hcont : ContinuousAt (fun ε' : ℝ ↦ (ε', s)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hPi_chart_ev] with ε' hε'
    simpa [tubularChart_apply] using hε'
  obtain ⟨hgrad, hgrad0, hgrad1⟩ := hornig_fleischer_curve_gradient_extension
    hε₀ hγ horth hs_unit hε_unit hVs_cont hPi_diff hPi_tub_s hPi_tub_ε
  exact ⟨PiPot, hPi_diff, hPi_chart_ev, hgrad, hgrad0, hgrad1⟩

/-- **Global Hornig–Fleischer potential along a non-overlapping $\varepsilon_0$-tube around $L$
(Section 2.2.2, eqs. (22)–(26)).**
Given an open parameter domain $I \subseteq \mathbb{R}$, a $C^1$ unit-speed curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ on $I$ with unit tangent $\mathbf{e}_s$ and $C^1$
orthogonal unit normal $\mathbf{e}_\varepsilon$, continuous tangential component $V_s$, and normal
component $V_\varepsilon$ differentiable on $I$, assume that the $\varepsilon_0$-tube
`tubularChart γ e_ε` is injective on $\{(\varepsilon, s) \mid |\varepsilon| < \varepsilon_0,\,
s \in I\}$ (the non-overlapping $\varepsilon_0$-hose assumption). Then there exists a single
global potential $\Pi : \mathbb{R}^2 \to \mathbb{R}$ such that:
1. $\Pi \equiv 0$ identically outside the $\varepsilon_0$-tube,
2. inside the $\varepsilon_0$-tube, $\Pi(\gamma(s) + \varepsilon\,\mathbf{e}_\varepsilon(s)) =
   \mathrm{tubularPotential}\,\varepsilon_0\,V_s\,V_\varepsilon\,\varepsilon\,s$,
3. at every point $\gamma(s)$ ($s \in I$) along the curve $L$, $\Pi$ is differentiable with
   $\nabla \Pi(\gamma(s)) = (-\Omega_w(s), -\rho(s))$. -/
theorem exists_tubular_curve_potential {ε₀ : ℝ} {I : Set ℝ}
    {γ e_s e_ε : ℝ → EuclideanSpace ℝ (Fin 2)} {Ω_w ρ : ℝ → ℝ}
    (hε₀ : 0 < ε₀)
    (hI : IsOpen I)
    (hγ_c1 : ∀ s ∈ I, ContDiffAt ℝ 1 γ s)
    (he_ε_c1 : ∀ s ∈ I, ContDiffAt ℝ 1 e_ε s)
    (hγ : ∀ s ∈ I, HasDerivAt γ (e_s s) s)
    (horth : ∀ s ∈ I, ⟪e_s s, e_ε s⟫_ℝ = 0)
    (hs_unit : ∀ s ∈ I, ‖e_s s‖ = 1)
    (hε_unit : ∀ s ∈ I, ‖e_ε s‖ = 1)
    (hVs_cont : Continuous (fun s' ↦
      ⟪(WithLp.toLp 2 ![-Ω_w s', -ρ s'] : EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ))
    (hVε_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun s' ↦
      ⟪(WithLp.toLp 2 ![-Ω_w s', -ρ s'] : EuclideanSpace ℝ (Fin 2)), e_ε s'⟫_ℝ) s)
    (hInj : Set.InjOn (tubularChart γ e_ε)
      {p : ℝ × ℝ | |p.1| < ε₀ ∧ p.2 ∈ I}) :
    ∃ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ q ∉ tubularChart γ e_ε '' {p : ℝ × ℝ | |p.1| < ε₀ ∧ p.2 ∈ I}, PiPot q = 0) ∧
      (∀ p : ℝ × ℝ, |p.1| < ε₀ → p.2 ∈ I →
        PiPot (tubularChart γ e_ε p) =
          tubularPotential ε₀
            (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_s u⟫_ℝ)
            (fun u ↦ ⟪(WithLp.toLp 2 ![-Ω_w u, -ρ u] : EuclideanSpace ℝ (Fin 2)), e_ε u⟫_ℝ)
            p.1 p.2) ∧
      (∀ s ∈ I,
        DifferentiableAt ℝ PiPot (γ s) ∧
        ∇ PiPot (γ s) = WithLp.toLp 2 ![-Ω_w s, -ρ s] ∧
        ∇ PiPot (γ s) 0 = -Ω_w s ∧
        ∇ PiPot (γ s) 1 = -ρ s) := by
  classical
  let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![-Ω_w u, -ρ u]
  let Vs : ℝ → ℝ := fun u ↦ ⟪V u, e_s u⟫_ℝ
  let Vε : ℝ → ℝ := fun u ↦ ⟪V u, e_ε u⟫_ℝ
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < ε₀ ∧ p.2 ∈ I}
  let PiPot : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    if h : ∃ p ∈ T, tubularChart γ e_ε p = q then
      let p := Classical.choose h
      tubularPotential ε₀ Vs Vε p.1 p.2
    else 0
  have hT_eq : T = Set.Ioo (-ε₀) ε₀ ×ˢ I := by
    ext p
    simp [T, abs_lt, Set.mem_prod, Set.mem_Ioo]
  have hT_open : IsOpen T := by
    rw [hT_eq]
    exact isOpen_Ioo.prod hI
  have hPi_out : ∀ q ∉ tubularChart γ e_ε '' T, PiPot q = 0 := by
    intro q hq
    have hnot : ¬ ∃ p ∈ T, tubularChart γ e_ε p = q := fun ⟨p, hp, hpq⟩ ↦ hq ⟨p, hp, hpq⟩
    simp only [PiPot, hnot, ↓reduceDIte]
  have hPi_tube : ∀ p ∈ T, PiPot (tubularChart γ e_ε p) = tubularPotential ε₀ Vs Vε p.1 p.2 := by
    intro p hp
    have hex : ∃ p' ∈ T, tubularChart γ e_ε p' = tubularChart γ e_ε p := ⟨p, hp, rfl⟩
    dsimp only [PiPot]
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have heq_p : Classical.choose hex = p := hInj hspec.1 hp hspec.2
    rw [heq_p]
  refine ⟨PiPot, hPi_out, fun p hp1 hp2 ↦ hPi_tube p ⟨hp1, hp2⟩, ?_⟩
  intro s hs
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ortho2CLE (hε_unit s hs) (hs_unit s hs)
    (by rw [real_inner_comm]; exact horth s hs)
  have hchart_c1 : ContDiffAt ℝ 1 (tubularChart γ e_ε) ((0 : ℝ), s) := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ γ p.2) ((0 : ℝ), s) :=
      (hγ_c1 s hs).comp ((0 : ℝ), s) contDiffAt_snd
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1 • e_ε p.2) ((0 : ℝ), s) :=
      contDiffAt_fst.smul ((he_ε_c1 s hs).comp ((0 : ℝ), s) contDiffAt_snd)
    exact h1.add h2
  have hderiv_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ γ p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (e_s s)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), s) :=
    (hγ s hs).hasFDerivAt.comp ((0 : ℝ), s)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s)))
  have hderiv_fst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 • e_ε p.2)
      ((0 : ℝ) • ((fderiv ℝ e_ε s).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e_ε s)) ((0 : ℝ), s) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s))).smul
      (((he_ε_c1 s hs).differentiableAt (by norm_num)).hasFDerivAt.comp ((0 : ℝ), s)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s))))
  have hchart_fderiv : HasFDerivAt (tubularChart γ e_ε)
      (e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ((0 : ℝ), s) := by
    have hsum : HasFDerivAt (tubularChart γ e_ε)
        (((ContinuousLinearMap.toSpanSingleton ℝ (e_s s)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          ((0 : ℝ) • ((fderiv ℝ e_ε s).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e_ε s))) ((0 : ℝ), s) :=
      hderiv_snd.add hderiv_fst
    refine hsum.congr_fderiv ?_
    ext ⟨dε, ds⟩
    · simp [e, ortho2CLE]
    · simp [e, ortho2CLE]
  have hstrict : HasStrictFDerivAt (tubularChart γ e_ε)
      (e : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ((0 : ℝ), s) :=
    hchart_c1.hasStrictFDerivAt hchart_fderiv (by norm_num)
  let locInv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    hstrict.localInverse (tubularChart γ e_ε) e ((0 : ℝ), s)
  have hchart0 : tubularChart γ e_ε ((0 : ℝ), s) = γ s := by simp [tubularChart_apply]
  have hinv_strict : HasStrictFDerivAt locInv
      (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) (γ s) := by
    simpa [locInv, hchart0] using hstrict.to_localInverse
  have htub_diff :
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ tubularPotential ε₀ Vs Vε p.1 p.2) ((0 : ℝ), s) := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (∫ u in (0 : ℝ)..p.2, Vs u) + p.1 * Vε p.2)
        ((0 : ℝ), s) := by
      have hint : HasDerivAt (fun s' ↦ ∫ u in (0 : ℝ)..s', Vs u) (Vs s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (hVs_cont.intervalIntegrable 0 s) (hVs_cont.stronglyMeasurableAtFilter _ _)
          hVs_cont.continuousAt
      exact (hint.differentiableAt.comp ((0 : ℝ), s)
          (differentiableAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), s)))).add
        ((differentiableAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), s))).mul
          ((hVε_diff s hs).comp ((0 : ℝ), s)
            (differentiableAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), s)))))
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ tubularBump ε₀ p.1) ((0 : ℝ), s) := by
      change DifferentiableAt ℝ ((tubularBump ε₀) ∘ Prod.fst) ((0 : ℝ), s)
      exact ((contDiff_tubularBump hε₀).differentiable (by simp) 0).comp (((0 : ℝ), s) : ℝ × ℝ)
        (differentiableAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), s)))
    exact h1.mul h2
  have hsymm_at : locInv (γ s) = ((0 : ℝ), s) := by
    rw [← hchart0]
    exact hstrict.localInverse_apply_image
  have hcomp_diff :
      DifferentiableAt ℝ (fun q ↦ tubularPotential ε₀ Vs Vε (locInv q).1 (locInv q).2) (γ s) := by
    change DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ tubularPotential ε₀ Vs Vε p.1 p.2) ∘ locInv) (γ s)
    exact (hsymm_at ▸ htub_diff).comp (γ s) hinv_strict.differentiableAt
  have hlocInv_in_T : ∀ᶠ q in 𝓝 (γ s), locInv q ∈ T := by
    have h0s : ((0 : ℝ), s) ∈ T := ⟨by simpa using hε₀, hs⟩
    have hnhds : T ∈ 𝓝 ((0 : ℝ), s) := hT_open.mem_nhds h0s
    rw [← hsymm_at] at hnhds
    exact hinv_strict.continuousAt.preimage_mem_nhds hnhds
  have hright_ev : ∀ᶠ q in 𝓝 (γ s), tubularChart γ e_ε (locInv q) = q := by
    simpa [locInv, hchart0] using hstrict.eventually_right_inverse
  have hPi_ev :
      PiPot =ᶠ[𝓝 (γ s)] fun q ↦ tubularPotential ε₀ Vs Vε (locInv q).1 (locInv q).2 := by
    filter_upwards [hlocInv_in_T, hright_ev] with q hqT hq_eq
    calc PiPot q = PiPot (tubularChart γ e_ε (locInv q)) := by rw [hq_eq]
      _ = tubularPotential ε₀ Vs Vε (locInv q).1 (locInv q).2 := hPi_tube (locInv q) hqT
  have hPi_diff : DifferentiableAt ℝ PiPot (γ s) :=
    hcomp_diff.congr_of_eventuallyEq hPi_ev
  have hPi_chart_ev : (fun p ↦ PiPot (tubularChart γ e_ε p)) =ᶠ[𝓝 ((0 : ℝ), s)]
      fun p ↦ tubularPotential ε₀ Vs Vε p.1 p.2 := by
    have h0s : ((0 : ℝ), s) ∈ T := ⟨by simpa using hε₀, hs⟩
    filter_upwards [hT_open.mem_nhds h0s] with p hp
    exact hPi_tube p hp
  have hPi_tub_s : (fun s' ↦ PiPot (γ s')) =ᶠ[𝓝 s] fun s' ↦ tubularPotential ε₀ Vs Vε 0 s' := by
    have hcont : ContinuousAt (fun s' : ℝ ↦ ((0 : ℝ), s')) s :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hPi_chart_ev] with s' hs'
    simpa [tubularChart_apply] using hs'
  have hPi_tub_ε : (fun ε' ↦ PiPot (γ s + ε' • e_ε s)) =ᶠ[𝓝 0]
      fun ε' ↦ tubularPotential ε₀ Vs Vε ε' s := by
    have hcont : ContinuousAt (fun ε' : ℝ ↦ (ε', s)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hPi_chart_ev] with ε' hε'
    simpa [tubularChart_apply] using hε'
  obtain ⟨hgrad, hgrad0, hgrad1⟩ := hornig_fleischer_curve_gradient_extension
    hε₀ (hγ s hs) (horth s hs) (hs_unit s hs) (hε_unit s hs) hVs_cont hPi_diff hPi_tub_s hPi_tub_ε
  exact ⟨hPi_diff, hgrad, hgrad0, hgrad1⟩

/-! ### 2. Time-dependent incompressible amplitude modulation and blow-up (Section 2.2.3) -/

/-- **Time-dependent 3D incompressible Euler equation in streaming-vector form (Section 2.2.3,
eq. (27), forward direction).**
For stationary density $\rho(x) > 0$ ($\partial_t \rho = 0$), vanishing external force, velocity
$\mathbf{v}(t, x) = \rho(x)^{-1/2}\,\mathbf{w}(t, x)$ satisfying $\langle \mathbf{w}(t, x),
\nabla \rho(x) \rangle = 0$, the ideal Euler momentum equation yields
$\nabla \Pi(t, x) = \mathbf{w}(t, x) \times (\nabla \times \mathbf{w})(t, x) -
\sqrt{\rho(x)}\,\partial_t \mathbf{w}(t, x)$ where $\Pi = p + \frac{1}{2}\|\mathbf{w}\|^2$. -/
theorem time_dependent_incompressible_euler {ρ : Vec3 → ℝ} {p : ℝ → Vec3 → ℝ}
    {w : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hρpos : 0 < ρ x)
    (hρ : DifferentiableAt ℝ ρ x)
    (hw_x : DifferentiableAt ℝ (w t) x)
    (hw_t : DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hp : DifferentiableAt ℝ (p t) x)
    (horth : ⟪w t x, ∇ ρ x⟫_ℝ = 0)
    (heuler : IsIdealEulerMomentum (fun _ ↦ ρ) p (fun _ _ ↦ 0)
      (fun s y ↦ (Real.sqrt (ρ y))⁻¹ • w s y) t x) :
    ∇ (fun y ↦ p t y + (1 / 2 : ℝ) * ‖w t y‖ ^ 2) x =
      crossProduct3D (w t x) (vecCurl (w t) x) - Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by
  let v : ℝ → Vec3 → Vec3 := fun s y ↦ (Real.sqrt (ρ y))⁻¹ • w s y
  have hsqrt_pos : 0 < Real.sqrt (ρ x) := Real.sqrt_pos.mpr hρpos
  have hsqrt_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ y)) x := hρ.sqrt hρpos.ne'
  have hv_x : DifferentiableAt ℝ (v t) x := (hsqrt_diff.inv hsqrt_pos.ne').smul hw_x
  have hstream_ev : streamingVector ρ (v t) =ᶠ[𝓝 x] w t := by
    have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < ρ y := hρ.continuousAt.eventually (Ioi_mem_nhds hρpos)
    filter_upwards [hpos_ev] with y hy
    have hsq : Real.sqrt (ρ y) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    simp [streamingVector_apply, v, smul_smul, mul_inv_cancel₀ hsq]
  have hstream_at : streamingVector ρ (v t) x = w t x := hstream_ev.eq_of_nhds
  have horth_stream : ⟪streamingVector ρ (v t) x, ∇ ρ x⟫_ℝ = 0 := by
    rw [hstream_at]; exact horth
  have hconv_w :
      directionalConvection (w t) (w t) x = ρ x • directionalConvection (v t) (v t) x := by
    have h1 := directionalConvection_streamingVector_eq hρpos hρ hv_x horth_stream
    have hfderiv : fderiv ℝ (streamingVector ρ (v t)) x = fderiv ℝ (w t) x := hstream_ev.fderiv_eq
    rw [directionalConvection_apply, ← hstream_at, ← hfderiv, ← directionalConvection_apply]
    exact h1
  have hdt : ρ x • deriv (fun s ↦ v s x) t = Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by
    have hd_v : HasDerivAt (fun s ↦ v s x) ((Real.sqrt (ρ x))⁻¹ • deriv (fun s ↦ w s x) t) t :=
      hw_t.hasDerivAt.const_smul (Real.sqrt (ρ x))⁻¹
    rw [hd_v.deriv]
    calc ρ x • ((Real.sqrt (ρ x))⁻¹ • deriv (fun s ↦ w s x) t)
        = (ρ x * (Real.sqrt (ρ x))⁻¹) • deriv (fun s ↦ w s x) t := smul_smul _ _ _
      _ = ((Real.sqrt (ρ x) * Real.sqrt (ρ x)) * (Real.sqrt (ρ x))⁻¹) •
            deriv (fun s ↦ w s x) t := by rw [Real.mul_self_sqrt hρpos.le]
      _ = Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by
            rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  have hgrad_zero : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  have heuler' : ρ x • deriv (fun s ↦ v s x) t + ρ x • directionalConvection (v t) (v t) x =
      -∇ (p t) x := by
    rw [isIdealEulerMomentum_iff, smul_add, hgrad_zero, smul_zero, add_zero] at heuler
    exact heuler
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖w t y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖w t y‖ ^ 2) = fun y ↦ ∑ k : Fin 3, (w t y k) ^ 2 := funext fun y ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hw_x).pow 2
  have hgrad_pi : ∇ (fun y ↦ p t y + (1 / 2 : ℝ) * ‖w t y‖ ^ 2) x =
      ∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x := by
    change ∇ (p t + (1 / 2 : ℝ) • fun y ↦ ‖w t y‖ ^ 2) x = _
    rw [TauCeti.gradient_add hp (hnorm_diff.const_smul (1 / 2 : ℝ)),
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hweber := weber_convection_identity hw_x
  rw [hgrad_pi]
  have hsum : ∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x +
      Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t = crossProduct3D (w t x) (vecCurl (w t) x) := by
    calc ∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x +
          Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t
        = ∇ (p t) x +
            (directionalConvection (w t) (w t) x + crossProduct3D (w t x) (vecCurl (w t) x)) +
            Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by rw [hweber]; abel
      _ = (∇ (p t) x +
            (ρ x • deriv (fun s ↦ v s x) t + ρ x • directionalConvection (v t) (v t) x)) +
            crossProduct3D (w t x) (vecCurl (w t) x) := by rw [hconv_w, hdt]; abel
      _ = crossProduct3D (w t x) (vecCurl (w t) x) := by rw [heuler', add_neg_cancel, zero_add]
  calc ∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x
      = (∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x +
          Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t) -
          Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by abel
    _ = crossProduct3D (w t x) (vecCurl (w t) x) -
          Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by rw [hsum]

/-- **Equivalence form of the time-dependent incompressible Euler equation (Section 2.2.3,
eq. (27), $\Leftrightarrow$).** -/
theorem time_dependent_incompressible_euler_iff {ρ : Vec3 → ℝ} {p : ℝ → Vec3 → ℝ}
    {w : ℝ → Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hρpos : 0 < ρ x)
    (hρ : DifferentiableAt ℝ ρ x)
    (hw_x : DifferentiableAt ℝ (w t) x)
    (hw_t : DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hp : DifferentiableAt ℝ (p t) x)
    (horth : ⟪w t x, ∇ ρ x⟫_ℝ = 0) :
    IsIdealEulerMomentum (fun _ ↦ ρ) p (fun _ _ ↦ 0)
      (fun s y ↦ (Real.sqrt (ρ y))⁻¹ • w s y) t x ↔
    ∇ (fun y ↦ p t y + (1 / 2 : ℝ) * ‖w t y‖ ^ 2) x =
      crossProduct3D (w t x) (vecCurl (w t) x) - Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by
  refine ⟨time_dependent_incompressible_euler hρpos hρ hw_x hw_t hp horth, fun hpi ↦ ?_⟩
  let v : ℝ → Vec3 → Vec3 := fun s y ↦ (Real.sqrt (ρ y))⁻¹ • w s y
  have hsqrt_pos : 0 < Real.sqrt (ρ x) := Real.sqrt_pos.mpr hρpos
  have hsqrt_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ y)) x := hρ.sqrt hρpos.ne'
  have hv_x : DifferentiableAt ℝ (v t) x := (hsqrt_diff.inv hsqrt_pos.ne').smul hw_x
  have hstream_ev : streamingVector ρ (v t) =ᶠ[𝓝 x] w t := by
    have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < ρ y := hρ.continuousAt.eventually (Ioi_mem_nhds hρpos)
    filter_upwards [hpos_ev] with y hy
    have hsq : Real.sqrt (ρ y) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    simp [streamingVector_apply, v, smul_smul, mul_inv_cancel₀ hsq]
  have hstream_at : streamingVector ρ (v t) x = w t x := hstream_ev.eq_of_nhds
  have horth_stream : ⟪streamingVector ρ (v t) x, ∇ ρ x⟫_ℝ = 0 := by
    rw [hstream_at]; exact horth
  have hconv_w :
      directionalConvection (w t) (w t) x = ρ x • directionalConvection (v t) (v t) x := by
    have h1 := directionalConvection_streamingVector_eq hρpos hρ hv_x horth_stream
    have hfderiv : fderiv ℝ (streamingVector ρ (v t)) x = fderiv ℝ (w t) x := hstream_ev.fderiv_eq
    rw [directionalConvection_apply, ← hstream_at, ← hfderiv, ← directionalConvection_apply]
    exact h1
  have hdt : ρ x • deriv (fun s ↦ v s x) t = Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by
    have hd_v : HasDerivAt (fun s ↦ v s x) ((Real.sqrt (ρ x))⁻¹ • deriv (fun s ↦ w s x) t) t :=
      hw_t.hasDerivAt.const_smul (Real.sqrt (ρ x))⁻¹
    rw [hd_v.deriv]
    calc ρ x • ((Real.sqrt (ρ x))⁻¹ • deriv (fun s ↦ w s x) t)
        = (ρ x * (Real.sqrt (ρ x))⁻¹) • deriv (fun s ↦ w s x) t := smul_smul _ _ _
      _ = ((Real.sqrt (ρ x) * Real.sqrt (ρ x)) * (Real.sqrt (ρ x))⁻¹) •
            deriv (fun s ↦ w s x) t := by rw [Real.mul_self_sqrt hρpos.le]
      _ = Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t := by
            rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖w t y‖ ^ 2) x := by
    have heq : (fun y ↦ ‖w t y‖ ^ 2) = fun y ↦ ∑ k : Fin 3, (w t y k) ^ 2 := funext fun y ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hw_x).pow 2
  have hgrad_pi : ∇ (fun y ↦ p t y + (1 / 2 : ℝ) * ‖w t y‖ ^ 2) x =
      ∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x := by
    change ∇ (p t + (1 / 2 : ℝ) • fun y ↦ ‖w t y‖ ^ 2) x = _
    rw [TauCeti.gradient_add hp (hnorm_diff.const_smul (1 / 2 : ℝ)),
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  have hweber := weber_convection_identity hw_x
  have hgrad_zero : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  rw [isIdealEulerMomentum_iff, hgrad_zero, smul_zero, add_zero, smul_add, hdt, ← hconv_w]
  calc Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t + directionalConvection (w t) (w t) x
      = Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t +
          ((1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x - crossProduct3D (w t x) (vecCurl (w t) x)) := by
        rw [hweber]
    _ = -∇ (p t) x := by
        rw [hgrad_pi] at hpi
        calc Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t +
              ((1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x - crossProduct3D (w t x) (vecCurl (w t) x))
            = (∇ (p t) x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖w t y‖ ^ 2) x) -
                (crossProduct3D (w t x) (vecCurl (w t) x) -
                  Real.sqrt (ρ x) • deriv (fun s ↦ w s x) t) - ∇ (p t) x := by abel
          _ = -∇ (p t) x := by rw [hpi, sub_self, zero_sub]

/-- Separable ansatz expansion (Section 2.2.3, eq. (28)): for $\mathbf{w}(t, x) =
w_1(t)\,\mathbf{w}_0(x)$ and $\Pi(t, x) = \Pi_1(t)\,\Pi_0(x)$,
$\nabla \Pi(t, x) = \Pi_1(t)\,\nabla \Pi_0(x)$ and
$\mathbf{w} \times (\nabla \times \mathbf{w}) - \sqrt{\rho}\,\partial_t \mathbf{w} =
w_1(t)^2\,\mathbf{w}_0 \times (\nabla \times \mathbf{w}_0) -
\dot{w}_1(t)\,\sqrt{\rho}\,\mathbf{w}_0$. -/
theorem incompressible_separable_momentum_expansion (ρ : Vec3 → ℝ) (w₀ : Vec3 → Vec3)
    (Pi₀ : Vec3 → ℝ) {w₁ : ℝ → ℝ} (Pi₁ : ℝ → ℝ) {t : ℝ} {x : Vec3}
    (hw₁ : DifferentiableAt ℝ w₁ t) :
    ∇ (fun y ↦ Pi₁ t * Pi₀ y) x = Pi₁ t • ∇ Pi₀ x ∧
    crossProduct3D (w₁ t • w₀ x) (vecCurl (fun y ↦ w₁ t • w₀ y) x) -
      Real.sqrt (ρ x) • deriv (fun s ↦ w₁ s • w₀ x) t =
      (w₁ t) ^ 2 • crossProduct3D (w₀ x) (vecCurl w₀ x) -
        deriv w₁ t • (Real.sqrt (ρ x) • w₀ x) := by
  refine ⟨?_, ?_⟩
  · change ∇ (Pi₁ t • Pi₀) x = Pi₁ t • ∇ Pi₀ x
    rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  · have hdt : HasDerivAt (fun s ↦ w₁ s • w₀ x) (deriv w₁ t • w₀ x) t :=
      hw₁.hasDerivAt.smul_const (w₀ x)
    rw [vecCurl_const_smul_aux, crossProduct3D_smul_smul_aux, ← sq, hdt.deriv, smul_comm]

/-- **Separable incompressible amplitude modulation ODE (Section 2.2.3, eqs. (28)–(30)).**
Under the separable ansatz $\mathbf{w}(t, x) = w_1(t)\,\mathbf{w}_0(x)$,
$\Pi(t, x) = \Pi_1(t)\,\Pi_0(x)$ and the spatial profile compatibility equation
$\nabla \Pi_0(x) = \mathbf{w}_0(x) \times (\nabla \times \mathbf{w}_0)(x) -
\sqrt{\rho(x)}\,\mathbf{w}_0(x)$ (eq. (29)), linear independence of
$\mathbf{w}_0(x) \times (\nabla \times \mathbf{w}_0)(x)$ and $\sqrt{\rho(x)}\,\mathbf{w}_0(x)$
forces $\Pi_1(t) = w_1(t)^2$ and $\dot{w}_1(t) = w_1(t)^2$ (eq. (30)). -/
theorem incompressible_separable_modulation_ode {ρ : Vec3 → ℝ} {w₀ : Vec3 → Vec3}
    {Pi₀ : Vec3 → ℝ} {w₁ Pi₁ : ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hw₁ : DifferentiableAt ℝ w₁ t)
    (hmom : ∇ (fun y ↦ Pi₁ t * Pi₀ y) x =
      crossProduct3D (w₁ t • w₀ x) (vecCurl (fun y ↦ w₁ t • w₀ y) x) -
        Real.sqrt (ρ x) • deriv (fun s ↦ w₁ s • w₀ x) t)
    (hspatial : ∇ Pi₀ x = crossProduct3D (w₀ x) (vecCurl w₀ x) - Real.sqrt (ρ x) • w₀ x)
    (hlindep : LinearIndependent ℝ
      ![crossProduct3D (w₀ x) (vecCurl w₀ x), Real.sqrt (ρ x) • w₀ x]) :
    Pi₁ t = (w₁ t) ^ 2 ∧ deriv w₁ t = (w₁ t) ^ 2 := by
  obtain ⟨hgrad_exp, hrhs_exp⟩ := incompressible_separable_momentum_expansion ρ w₀ Pi₀ Pi₁ hw₁
  rw [hgrad_exp, hrhs_exp, hspatial, smul_sub] at hmom
  let u₁ : Vec3 := crossProduct3D (w₀ x) (vecCurl w₀ x)
  let u₂ : Vec3 := Real.sqrt (ρ x) • w₀ x
  have hcomb : (Pi₁ t - (w₁ t) ^ 2) • u₁ + (deriv w₁ t - Pi₁ t) • u₂ = 0 := by
    change Pi₁ t • u₁ - Pi₁ t • u₂ = (w₁ t) ^ 2 • u₁ - deriv w₁ t • u₂ at hmom
    calc (Pi₁ t - (w₁ t) ^ 2) • u₁ + (deriv w₁ t - Pi₁ t) • u₂
        = (Pi₁ t • u₁ - Pi₁ t • u₂) - ((w₁ t) ^ 2 • u₁ - deriv w₁ t • u₂) := by
          simp only [sub_smul]; abel
      _ = 0 := sub_eq_zero.mpr hmom
  have hzero := (Fintype.linearIndependent_iff.mp hlindep)
    ![Pi₁ t - (w₁ t) ^ 2, deriv w₁ t - Pi₁ t]
    (by simpa [Fin.sum_univ_two, u₁, u₂] using hcomb)
  have h0 : Pi₁ t - (w₁ t) ^ 2 = 0 := by simpa using hzero 0
  have h1 : deriv w₁ t - Pi₁ t = 0 := by simpa using hzero 1
  exact ⟨sub_eq_zero.mp h0, by linarith⟩

/-- **Finite-time blow-up and asymptotic decay of the modulation amplitude (Section 2.2.3,
eq. (30)).**
For $w_{10} \ne 0$, the exact solution $w_1(t) = w_{10} / (t_0 - t)$ satisfies
$\dot{w}_1(t) = w_{10}^{-1}\,w_1(t)^2$ (so $w_1(t)^2 = w_{10}\,\dot{w}_1(t)$), develops a
finite-time singularity $w_1(t) \to +\infty$ and $\Pi_1(t) = w_1(t)^2 \to +\infty$ as
$t \to t_0^-$ when $w_{10} > 0$, and decays to $0$ as $t \to -\infty$. -/
theorem incompressible_modulation_blowup_solution {w₁₀ t₀ : ℝ} (hw₁₀ : w₁₀ ≠ 0) :
    (∀ t : ℝ, t ≠ t₀ →
      HasDerivAt (fun s ↦ w₁₀ / (t₀ - s)) (w₁₀ / (t₀ - t) ^ 2) t ∧
      deriv (fun s ↦ w₁₀ / (t₀ - s)) t = w₁₀⁻¹ * (w₁₀ / (t₀ - t)) ^ 2 ∧
      w₁₀ * deriv (fun s ↦ w₁₀ / (t₀ - s)) t = (w₁₀ / (t₀ - t)) ^ 2) ∧
    (0 < w₁₀ →
      Tendsto (fun t ↦ w₁₀ / (t₀ - t)) (𝓝[<] t₀) atTop ∧
      Tendsto (fun t ↦ (w₁₀ / (t₀ - t)) ^ 2) (𝓝[<] t₀) atTop) ∧
    Tendsto (fun t ↦ w₁₀ / (t₀ - t)) atBot (𝓝 0) ∧
    Tendsto (fun t ↦ (w₁₀ / (t₀ - t)) ^ 2) atBot (𝓝 0) := by
  have hsub_atBot : Tendsto (fun t : ℝ ↦ t₀ - t) atBot atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ t₀ + -t) atBot atTop :=
      tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
    simpa [sub_eq_add_neg] using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hsub : t₀ - t ≠ 0 := sub_ne_zero.mpr ht.symm
    have hden : HasDerivAt (fun s ↦ t₀ - s) (-1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t₀ - s) (0 - 1) t :=
        (hasDerivAt_const t t₀).sub (hasDerivAt_id t)
      simpa using h1
    have hd : HasDerivAt (fun s ↦ w₁₀ / (t₀ - s)) (w₁₀ / (t₀ - t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ w₁₀ * (t₀ - s)⁻¹) (w₁₀ * (-(-1) / (t₀ - t) ^ 2)) t :=
        (hden.inv hsub).const_mul w₁₀
      have hval : w₁₀ * (-(-1) / (t₀ - t) ^ 2) = w₁₀ / (t₀ - t) ^ 2 := by ring
      simpa [div_eq_mul_inv, hval] using h1
    have hderiv_val : deriv (fun s ↦ w₁₀ / (t₀ - s)) t = w₁₀ / (t₀ - t) ^ 2 := hd.deriv
    refine ⟨hd, ?_, ?_⟩
    · rw [hderiv_val]
      field_simp
    · rw [hderiv_val]
      field_simp
  · intro hw_pos
    have hsub_tendsto : Tendsto (fun t ↦ t₀ - t) (𝓝[<] t₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝 t₀) (𝓝 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := t₀)).sub (tendsto_id (x := 𝓝 t₀))
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    have hinv_tendsto : Tendsto (fun t ↦ (t₀ - t)⁻¹) (𝓝[<] t₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_tendsto
    have hw_tendsto : Tendsto (fun t ↦ w₁₀ / (t₀ - t)) (𝓝[<] t₀) atTop := by
      simpa [div_eq_mul_inv] using hinv_tendsto.const_mul_atTop hw_pos
    refine ⟨hw_tendsto, ?_⟩
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hw_tendsto
  · have hinv_atBot : Tendsto (fun t ↦ (t₀ - t)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub_atBot
    simpa [div_eq_mul_inv] using hinv_atBot.const_mul w₁₀
  · have hinv_atBot : Tendsto (fun t ↦ (t₀ - t)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub_atBot
    have hw_atBot : Tendsto (fun t ↦ w₁₀ / (t₀ - t)) atBot (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_atBot.const_mul w₁₀
    simpa using hw_atBot.pow 2

/-- Uniqueness of the separable Riccati blow-up solution (eq. (30)): on any open interval $I$
where $w_1$ is differentiable, nonvanishing, and satisfies $\dot{w}_1 = c\,w_1^2$ ($c \ne 0$),
$w_1(t) = c^{-1} / (t_0 - t)$ with blow-up time $t_0 = t_1 + (c\,w_1(t_1))^{-1}$ for every
$t_1, t \in I$. -/
theorem incompressible_modulation_ode_unique {w₁ : ℝ → ℝ} {I : Set ℝ} {c t₁ : ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I) (ht₁ : t₁ ∈ I) (hc : c ≠ 0)
    (hdiff : ∀ t ∈ I, DifferentiableAt ℝ w₁ t)
    (hne : ∀ t ∈ I, w₁ t ≠ 0)
    (hode : ∀ t ∈ I, deriv w₁ t = c * (w₁ t) ^ 2) :
    ∀ t ∈ I, w₁ t = c⁻¹ / ((t₁ + (c * w₁ t₁)⁻¹) - t) := by
  let g : ℝ → ℝ := fun t ↦ (w₁ t)⁻¹ + c * t
  have hg_deriv : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s ↦ (w₁ s)⁻¹) (-deriv w₁ t / (w₁ t) ^ 2) t :=
      (hdiff t ht).hasDerivAt.inv (hne t ht)
    have hd2 : HasDerivAt (fun s ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hsum : HasDerivAt g (-deriv w₁ t / (w₁ t) ^ 2 + c) t := hd1.add hd2
    have hzero : -deriv w₁ t / (w₁ t) ^ 2 + c = 0 := by
      rw [hode t ht]
      have hw := hne t ht
      field_simp
      ring
    rwa [hzero] at hsum
  have hg_loc_const : IsLocallyConstant (fun z : I ↦ g z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨y, hy⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI y hy
    have hball_eq : ∀ z ∈ Metric.ball y r, g z = g y := fun z hz ↦ by
      have hconv : Convex ℝ (Metric.ball y r) := convex_ball y r
      have hbound : ‖g z - g y‖ ≤ (0 : ℝ) * ‖z - y‖ :=
        hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw ↦ (hg_deriv w (hr_sub hw)).hasDerivWithinAt)
          (fun _ _ ↦ by simp) (Metric.mem_ball_self hr_pos) hz
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
      exact hbound
    have hpre : {z : I | (z : ℝ) ∈ Metric.ball y r} ∈ 𝓝 (⟨y, hy⟩ : I) :=
      continuousAt_subtype_val.preimage_mem_nhds (Metric.ball_mem_nhds y hr_pos)
    filter_upwards [hpre] with ⟨z, hzI⟩ hz
    exact hball_eq z hz
  have hpreconn_I : PreconnectedSpace I := Subtype.preconnectedSpace hconn
  have hg_const : ∀ t ∈ I, g t = g t₁ := fun t ht ↦
    hg_loc_const.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (⟨t, ht⟩ : I)) (Set.mem_univ (⟨t₁, ht₁⟩ : I))
  intro t ht
  have heq := hg_const t ht
  dsimp only [g] at heq
  have hwt : w₁ t ≠ 0 := hne t ht
  have hwt₁ : w₁ t₁ ≠ 0 := hne t₁ ht₁
  have hinv_eq : (w₁ t)⁻¹ = c * ((t₁ + (c * w₁ t₁)⁻¹) - t) := by
    calc (w₁ t)⁻¹ = (w₁ t₁)⁻¹ + c * t₁ - c * t := by linarith
      _ = c * ((t₁ + (c * w₁ t₁)⁻¹) - t) := by field_simp; ring
  have hden_ne : (t₁ + (c * w₁ t₁)⁻¹) - t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinv_eq
    exact inv_ne_zero hwt hinv_eq
  calc w₁ t = ((w₁ t)⁻¹)⁻¹ := (inv_inv (w₁ t)).symm
    _ = (c * ((t₁ + (c * w₁ t₁)⁻¹) - t))⁻¹ := by rw [hinv_eq]
    _ = c⁻¹ / ((t₁ + (c * w₁ t₁)⁻¹) - t) := by rw [mul_inv, div_eq_mul_inv]

/-- **Separable amplitude modulation with time-dependent central mass $M_*(t)$ (Section 2.2.3,
eq. (31)).**
Including the radial gravitational force $-\frac{G M_*(t)\,\rho(x)}{\|x\|^2}\,\mathbf{e}_r$ with
spatial profile compatibility equation
$\nabla \Pi_0(x) = \mathbf{w}_0(x) \times (\nabla \times \mathbf{w}_0)(x) -
\sqrt{\rho(x)}\,\mathbf{w}_0(x) - \frac{G M_0\,\rho(x)}{\|x\|^2}\,\mathbf{e}_r$ (eq. (31)),
linear independence of the three spatial force/vorticity vectors ($M_0 \ne 0$) forces
$\Pi_1(t) = w_1(t)^2$, $\dot{w}_1(t) = w_1(t)^2$, and $M_*(t) = M_0\,w_1(t)^2$ (eq. (31)). -/
theorem incompressible_modulation_with_gravity {ρ : Vec3 → ℝ} {w₀ : Vec3 → Vec3}
    {Pi₀ : Vec3 → ℝ} {w₁ Pi₁ M_star : ℝ → ℝ} {e_r : Vec3} {G M₀ : ℝ} {t : ℝ} {x : Vec3}
    (hw₁ : DifferentiableAt ℝ w₁ t)
    (hM₀ : M₀ ≠ 0)
    (hmom : ∇ (fun y ↦ Pi₁ t * Pi₀ y) x =
      crossProduct3D (w₁ t • w₀ x) (vecCurl (fun y ↦ w₁ t • w₀ y) x) -
        Real.sqrt (ρ x) • deriv (fun s ↦ w₁ s • w₀ x) t -
        ((G * M_star t * ρ x / ‖x‖ ^ 2) • e_r))
    (hspatial : ∇ Pi₀ x =
      crossProduct3D (w₀ x) (vecCurl w₀ x) - Real.sqrt (ρ x) • w₀ x -
        ((G * M₀ * ρ x / ‖x‖ ^ 2) • e_r))
    (hlindep : LinearIndependent ℝ
      ![crossProduct3D (w₀ x) (vecCurl w₀ x),
        Real.sqrt (ρ x) • w₀ x,
        ((G * M₀ * ρ x / ‖x‖ ^ 2) • e_r)]) :
    Pi₁ t = (w₁ t) ^ 2 ∧ deriv w₁ t = (w₁ t) ^ 2 ∧ M_star t = M₀ * (w₁ t) ^ 2 := by
  obtain ⟨hgrad_exp, hrhs_exp⟩ := incompressible_separable_momentum_expansion ρ w₀ Pi₀ Pi₁ hw₁
  rw [hgrad_exp, hrhs_exp, hspatial, smul_sub, smul_sub] at hmom
  let u₁ : Vec3 := crossProduct3D (w₀ x) (vecCurl w₀ x)
  let u₂ : Vec3 := Real.sqrt (ρ x) • w₀ x
  let u₃ : Vec3 := (G * M₀ * ρ x / ‖x‖ ^ 2) • e_r
  have hgrav_scale : (G * M_star t * ρ x / ‖x‖ ^ 2) • e_r = (M_star t * M₀⁻¹) • u₃ := by
    dsimp only [u₃]
    rw [smul_smul]
    congr 1
    field_simp
  have hcomb : (Pi₁ t - (w₁ t) ^ 2) • u₁ + (deriv w₁ t - Pi₁ t) • u₂ +
      (M_star t * M₀⁻¹ - Pi₁ t) • u₃ = 0 := by
    rw [hgrav_scale] at hmom
    change Pi₁ t • u₁ - Pi₁ t • u₂ - Pi₁ t • u₃ =
      (w₁ t) ^ 2 • u₁ - deriv w₁ t • u₂ - (M_star t * M₀⁻¹) • u₃ at hmom
    calc (Pi₁ t - (w₁ t) ^ 2) • u₁ + (deriv w₁ t - Pi₁ t) • u₂ +
          (M_star t * M₀⁻¹ - Pi₁ t) • u₃
        = (Pi₁ t • u₁ - Pi₁ t • u₂ - Pi₁ t • u₃) -
            ((w₁ t) ^ 2 • u₁ - deriv w₁ t • u₂ - (M_star t * M₀⁻¹) • u₃) := by
          simp only [sub_smul]; abel
      _ = 0 := sub_eq_zero.mpr hmom
  have hzero := (Fintype.linearIndependent_iff.mp hlindep)
    ![Pi₁ t - (w₁ t) ^ 2, deriv w₁ t - Pi₁ t, M_star t * M₀⁻¹ - Pi₁ t]
    (by simpa [Fin.sum_univ_three, u₁, u₂, u₃, add_assoc] using hcomb)
  have h0 : Pi₁ t - (w₁ t) ^ 2 = 0 := by simpa using hzero 0
  have h1 : deriv w₁ t - Pi₁ t = 0 := by simpa using hzero 1
  have h2 : M_star t * M₀⁻¹ - Pi₁ t = 0 := by simpa using hzero 2
  have hPi : Pi₁ t = (w₁ t) ^ 2 := sub_eq_zero.mp h0
  have hM : M_star t = M₀ * (w₁ t) ^ 2 := by
    have hmul : M_star t * M₀⁻¹ = (w₁ t) ^ 2 := by linarith
    calc M_star t = (M_star t * M₀⁻¹) * M₀ := by field_simp
      _ = M₀ * (w₁ t) ^ 2 := by rw [hmul, mul_comm]
  exact ⟨hPi, by linarith, hM⟩

/-- **Time-dependent stellar mass evolution $M_*(t) = M_0\,\dot{w}_1(t)$ (Section 2.2.3,
eq. (31)).**
For $w_1(t) = w_{10} / (t_0 - t)$ ($t_0 \ne 0$) and $M_*(t) = M_0\,\dot{w}_1(t)$:
1. $M_*(t) = M_0\,w_{10} / (t_0 - t)^2$ for $t \ne t_0$,
2. When $w_{10} / t_0^2 = 1$ (e.g., $w_{10} = 1$ and $t_0^2 = 1$), $M_*(0) = M_0$,
3. As $t \to +\infty$ (mass-loss regime, $t_0 < 0$), $M_*(t) \to 0$,
4. As $t \to t_0^-$ (accretion/eruptive regime, $t_0 > 0$, $M_0 w_{10} > 0$),
   $M_*(t) \to +\infty$. -/
theorem incompressible_modulation_gravity_mass_evolution {M₀ w₁₀ t₀ : ℝ}
    {M_star : ℝ → ℝ} (ht₀ : t₀ ≠ 0)
    (hM : ∀ t : ℝ, t ≠ t₀ → M_star t = M₀ * deriv (fun s ↦ w₁₀ / (t₀ - s)) t) :
    (∀ t : ℝ, t ≠ t₀ → M_star t = M₀ * (w₁₀ / (t₀ - t) ^ 2)) ∧
    (w₁₀ / t₀ ^ 2 = 1 → M_star 0 = M₀) ∧
    Tendsto M_star atTop (𝓝 0) ∧
    (0 < M₀ * w₁₀ → Tendsto M_star (𝓝[<] t₀) atTop) := by
  have hderiv_formula : ∀ t : ℝ, t ≠ t₀ →
      deriv (fun s ↦ w₁₀ / (t₀ - s)) t = w₁₀ / (t₀ - t) ^ 2 := fun t ht ↦ by
    have hsub : t₀ - t ≠ 0 := sub_ne_zero.mpr ht.symm
    have hden : HasDerivAt (fun s ↦ t₀ - s) (-1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ t₀ - s) (0 - 1) t :=
        (hasDerivAt_const t t₀).sub (hasDerivAt_id t)
      simpa using h1
    have hd : HasDerivAt (fun s ↦ w₁₀ / (t₀ - s)) (w₁₀ / (t₀ - t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ w₁₀ * (t₀ - s)⁻¹) (w₁₀ * (-(-1) / (t₀ - t) ^ 2)) t :=
        (hden.inv hsub).const_mul w₁₀
      have hval : w₁₀ * (-(-1) / (t₀ - t) ^ 2) = w₁₀ / (t₀ - t) ^ 2 := by ring
      simpa [div_eq_mul_inv, hval] using h1
    exact hd.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hM t ht, hderiv_formula t ht]
  · intro hnorm
    rw [hM 0 ht₀.symm, hderiv_formula 0 ht₀.symm, sub_zero, hnorm, mul_one]
  · have hsub_atTop : Tendsto (fun t : ℝ ↦ t₀ - t) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ t₀ + -t) atTop atBot :=
        tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
      simpa [sub_eq_add_neg] using h1
    have hsq_atBot : Tendsto (fun u : ℝ ↦ u ^ 2) atBot atTop := by
      have h1 : Tendsto (fun u : ℝ ↦ (-u) ^ 2) atBot atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
      simpa [neg_sq] using h1
    have hsq_atTop : Tendsto (fun t ↦ (t₀ - t) ^ 2) atTop atTop :=
      hsq_atBot.comp hsub_atTop
    have hinv_atTop : Tendsto (fun t ↦ ((t₀ - t) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsq_atTop
    have hmodel : Tendsto (fun t ↦ M₀ * (w₁₀ / (t₀ - t) ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (hinv_atTop.const_mul w₁₀).const_mul M₀
    refine hmodel.congr' ?_
    filter_upwards [eventually_ne_atTop t₀] with t ht
    rw [hM t ht, hderiv_formula t ht]
  · intro hpos
    have hsub_tendsto : Tendsto (fun t ↦ t₀ - t) (𝓝[<] t₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝 t₀) (𝓝 0) := by
          simpa [sub_self] using (tendsto_const_nhds (x := t₀)).sub (tendsto_id (x := 𝓝 t₀))
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    have hsq_tendsto : Tendsto (fun t ↦ (t₀ - t) ^ 2) (𝓝[<] t₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ (t₀ - t) ^ 2) (𝓝 t₀) (𝓝 0) := by
          have h0' : Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝 t₀) (𝓝 0) := by
            simpa [sub_self] using
              (tendsto_const_nhds (x := t₀)).sub (tendsto_id (x := 𝓝 t₀))
          simpa using h0'.pow 2
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sq_pos_of_pos (sub_pos.mpr ht)
    have hinv_tendsto : Tendsto (fun t ↦ ((t₀ - t) ^ 2)⁻¹) (𝓝[<] t₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsq_tendsto
    have hmodel : Tendsto (fun t ↦ M₀ * (w₁₀ / (t₀ - t) ^ 2)) (𝓝[<] t₀) atTop := by
      have h1 : Tendsto (fun t ↦ (M₀ * w₁₀) * ((t₀ - t) ^ 2)⁻¹) (𝓝[<] t₀) atTop :=
        hinv_tendsto.const_mul_atTop hpos
      refine h1.congr fun t ↦ ?_
      ring
    refine hmodel.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hM t ht.ne, hderiv_formula t ht.ne]

/-! ### 3. Joint non-vacuity witness for Sections 2.2.2 and 2.2.3 -/

/-- **Non-vacuity witness for Sections 2.2.2 and 2.2.3.**
1. On the unit circle $\gamma(s) = (\cos s, \sin s)$ in $\mathbb{R}^2$ with $\Omega_w(s) = 2$ and
   $\rho(s) = 3$, there exists a differentiable Cartesian potential $\Pi : \mathbb{R}^2 \to
   \mathbb{R}$ (built from `tubularPotential 1`) whose gradient at $\gamma(0) = (1, 0)$ equals
   $(-2, -3) \ne 0$.
2. In $\mathbb{R}^3$, there exist concrete smooth fields $\mathbf{w}_0$, $\rho = 1$, and radial
   direction $\mathbf{e}_r$ at $x = (1, 0, 0)$ for which the three vectors
   $\mathbf{w}_0(x) \times (\nabla \times \mathbf{w}_0)(x)$, $\sqrt{\rho(x)}\,\mathbf{w}_0(x)$,
   and $\frac{G M_0 \rho(x)}{\|x\|^2}\,\mathbf{e}_r$ ($G = M_0 = 1$) are linearly independent in
   `Vec3`. -/
theorem exists_nontrivial_tubular_and_modulation_witness :
    (∃ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ,
      DifferentiableAt ℝ PiPot (WithLp.toLp 2 ![Real.cos 0, Real.sin 0]) ∧
      ∇ PiPot (WithLp.toLp 2 ![Real.cos 0, Real.sin 0]) = WithLp.toLp 2 ![(-2 : ℝ), -3] ∧
      ∇ PiPot (WithLp.toLp 2 ![Real.cos 0, Real.sin 0]) ≠ 0) ∧
    (∃ (w₀ : Vec3 → Vec3) (x e_r : Vec3),
      LinearIndependent ℝ
        ![crossProduct3D (w₀ x) (vecCurl w₀ x),
          Real.sqrt (1 : ℝ) • w₀ x,
          ((1 * 1 * 1 / ‖x‖ ^ 2) • e_r)]) := by
  refine ⟨?_, ?_⟩
  · let e0 : EuclideanSpace ℝ (Fin 2) := single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := single 1 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    let e_s : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s]
    let e_ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![-Real.cos s, -Real.sin s]
    have hγ_eq : γ = fun s ↦ Real.cos s • e0 + Real.sin s • e1 := by
      ext s i; fin_cases i <;> simp [γ, e0, e1]
    have he_ε_eq : e_ε = fun s ↦ (-Real.cos s) • e0 + (-Real.sin s) • e1 := by
      ext s i; fin_cases i <;> simp [e_ε, e0, e1]
    have hγ_c1 : ContDiffAt ℝ 1 γ 0 := by
      rw [hγ_eq]
      exact (Real.contDiff_cos.contDiffAt.smul contDiffAt_const).add
        (Real.contDiff_sin.contDiffAt.smul contDiffAt_const)
    have he_ε_c1 : ContDiffAt ℝ 1 e_ε 0 := by
      rw [he_ε_eq]
      exact (Real.contDiff_cos.contDiffAt.neg.smul contDiffAt_const).add
        (Real.contDiff_sin.contDiffAt.neg.smul contDiffAt_const)
    have hγ_deriv : HasDerivAt γ (e_s 0) 0 := by
      rw [hγ_eq]
      have hd := ((Real.hasDerivAt_cos 0).smul_const e0).add
        ((Real.hasDerivAt_sin 0).smul_const e1)
      convert hd using 2
      ext i; fin_cases i <;> simp [e_s, e0, e1]
    have horth : ⟪e_s 0, e_ε 0⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e_s, e_ε]
    have hs_unit : ‖e_s 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [e_s]
    have hε_unit : ‖e_ε 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [e_ε]
    have hVs_cont : Continuous (fun s' ↦
        ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s', -(fun _ : ℝ ↦ (3 : ℝ)) s'] :
          EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ) := by
      have heq : (fun s' ↦ ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s',
          -(fun _ : ℝ ↦ (3 : ℝ)) s'] : EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ) =
          fun s' ↦ (-2 : ℝ) * (-Real.sin s') + (-3 : ℝ) * Real.cos s' := funext fun s' ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e_s, mul_comm]
      rw [heq]
      fun_prop
    have hVε_diff : DifferentiableAt ℝ (fun s' ↦
        ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s', -(fun _ : ℝ ↦ (3 : ℝ)) s'] :
          EuclideanSpace ℝ (Fin 2)), e_ε s'⟫_ℝ) 0 := by
      have heq : (fun s' ↦ ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s',
          -(fun _ : ℝ ↦ (3 : ℝ)) s'] : EuclideanSpace ℝ (Fin 2)), e_ε s'⟫_ℝ) =
          fun s' ↦ (-2 : ℝ) * (-Real.cos s') + (-3 : ℝ) * (-Real.sin s') := funext fun s' ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e_ε, mul_comm]
      rw [heq]
      fun_prop
    obtain ⟨PiPot, hPi_diff, _, hgrad, _, _⟩ := exists_tubular_curve_potential_at
      zero_lt_one hγ_c1 he_ε_c1 hγ_deriv horth hs_unit hε_unit hVs_cont hVε_diff
    refine ⟨PiPot, hPi_diff, hgrad, ?_⟩
    intro h0
    have hc := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    rw [hgrad] at hc
    simp at hc
  · let w₀ : Vec3 → Vec3 := fun y ↦ (1 + y 2) • single 0 1
    let x : Vec3 := single 0 1
    have hd_coord : HasFDerivAt (fun y : Vec3 ↦ 1 + y 2) (proj 2 : Vec3 →L[ℝ] ℝ) x :=
      ((hasFDerivAt_const (1 : ℝ) x).add (proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
        (zero_add _)
    have hcurl_val : vecCurl w₀ x = single 1 1 := by
      ext m
      fin_cases m
      · have hm : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        have hf1 : (fun y : Vec3 ↦ w₀ y (curlIndexPair 0).2) = fun _ ↦ 0 := funext fun y ↦ by
          rw [curlIndexPair_zero]; simp [w₀]
        have hf2 : (fun y : Vec3 ↦ w₀ y (curlIndexPair 0).1) = fun _ ↦ 0 := funext fun y ↦ by
          rw [curlIndexPair_zero]; simp [w₀]
        rw [hm, vecCurl_apply, hf1, hf2]
        simp
      · have hm : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        have hf1 : (fun y : Vec3 ↦ w₀ y (curlIndexPair 1).2) = fun y ↦ 1 + y 2 :=
          funext fun y ↦ by rw [curlIndexPair_one]; simp [w₀]
        have hf2 : (fun y : Vec3 ↦ w₀ y (curlIndexPair 1).1) = fun _ ↦ 0 := funext fun y ↦ by
          rw [curlIndexPair_one]; simp [w₀]
        rw [hm, vecCurl_apply, hf1, hf2, hd_coord.fderiv, curlIndexPair_one]
        simp
      · have hm : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        have hf1 : (fun y : Vec3 ↦ w₀ y (curlIndexPair 2).2) = fun _ ↦ 0 := funext fun y ↦ by
          rw [curlIndexPair_two]; simp [w₀]
        have hf2 : (fun y : Vec3 ↦ w₀ y (curlIndexPair 2).1) = fun y ↦ 1 + y 2 :=
          funext fun y ↦ by rw [curlIndexPair_two]; simp [w₀]
        rw [hm, vecCurl_apply, hf1, hf2, hd_coord.fderiv, curlIndexPair_two]
        simp
    have hw₀_val : w₀ x = single 0 1 := by simp [w₀, x]
    have hcross_val : crossProduct3D (w₀ x) (vecCurl w₀ x) = single 2 1 := by
      rw [hw₀_val, hcurl_val]
      ext i; fin_cases i <;> simp
    have hx_norm : ‖x‖ = 1 := by simp [x]
    refine ⟨w₀, x, single 1 1, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
    rw [hcross_val, hw₀_val, hx_norm] at hc
    simp only [Real.sqrt_one, one_smul, one_pow, div_one, mul_one] at hc
    intro i
    fin_cases i
    · have h2 := congr_arg (fun u : Vec3 ↦ u 2) hc
      simpa using h2
    · have h0 := congr_arg (fun u : Vec3 ↦ u 0) hc
      simpa using h0
    · have h1 := congr_arg (fun u : Vec3 ↦ u 1) hc
      simpa using h1

/-- **Global non-vacuity witness for Section 2.2.2 (`exists_tubular_curve_potential`).**
On the open unit-circle arc $\gamma(s) = (\cos s, \sin s)$, $s \in (-\pi, \pi)$, with radial
width $\varepsilon_0 = 1/2$, $\Omega_w = 2$, and $\rho = 3$, the $\varepsilon_0$-tube is
non-overlapping and admits a single global potential $\Pi : \mathbb{R}^2 \to \mathbb{R}$ vanishing
outside the tube, matching `tubularPotential` inside the tube, and satisfying
$\nabla \Pi(\gamma(s)) = (-2, -3)$ at every point along the arc. -/
theorem exists_nontrivial_global_tubular_potential :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
    let e_s : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s]
    let e_ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![-Real.cos s, -Real.sin s]
    let I : Set ℝ := Set.Ioo (-Real.pi) Real.pi
    let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < (1 / 2 : ℝ) ∧ p.2 ∈ I}
    ∃ PiPot : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ q ∉ tubularChart γ e_ε '' T, PiPot q = 0) ∧
      (∀ p : ℝ × ℝ, |p.1| < (1 / 2 : ℝ) → p.2 ∈ I →
        PiPot (tubularChart γ e_ε p) =
          tubularPotential (1 / 2 : ℝ)
            (fun u ↦ ⟪(WithLp.toLp 2 ![(-2 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)), e_s u⟫_ℝ)
            (fun u ↦ ⟪(WithLp.toLp 2 ![(-2 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)), e_ε u⟫_ℝ)
            p.1 p.2) ∧
      (∀ s ∈ I,
        DifferentiableAt ℝ PiPot (γ s) ∧
        ∇ PiPot (γ s) = WithLp.toLp 2 ![(-2 : ℝ), -3] ∧
        ∇ PiPot (γ s) ≠ 0) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := single 1 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
  let e_s : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s]
  let e_ε : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![-Real.cos s, -Real.sin s]
  let I : Set ℝ := Set.Ioo (-Real.pi) Real.pi
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < (1 / 2 : ℝ) ∧ p.2 ∈ I}
  have hγ_eq : γ = fun s ↦ Real.cos s • e0 + Real.sin s • e1 := by
    ext s i; fin_cases i <;> simp [γ, e0, e1]
  have he_ε_eq : e_ε = fun s ↦ (-Real.cos s) • e0 + (-Real.sin s) • e1 := by
    ext s i; fin_cases i <;> simp [e_ε, e0, e1]
  have hε₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hI : IsOpen I := isOpen_Ioo
  have hγ_c1 : ∀ s ∈ I, ContDiffAt ℝ 1 γ s := fun s _ ↦ by
    rw [hγ_eq]
    exact (Real.contDiff_cos.contDiffAt.smul contDiffAt_const).add
      (Real.contDiff_sin.contDiffAt.smul contDiffAt_const)
  have he_ε_c1 : ∀ s ∈ I, ContDiffAt ℝ 1 e_ε s := fun s _ ↦ by
    rw [he_ε_eq]
    exact (Real.contDiff_cos.contDiffAt.neg.smul contDiffAt_const).add
      (Real.contDiff_sin.contDiffAt.neg.smul contDiffAt_const)
  have hγ_deriv : ∀ s ∈ I, HasDerivAt γ (e_s s) s := fun s _ ↦ by
    rw [hγ_eq]
    have hd := ((Real.hasDerivAt_cos s).smul_const e0).add
      ((Real.hasDerivAt_sin s).smul_const e1)
    convert hd using 2
    ext i; fin_cases i <;> simp [e_s, e0, e1]
  have horth : ∀ s ∈ I, ⟪e_s s, e_ε s⟫_ℝ = 0 := fun s _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e_s, e_ε, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hs_unit : ∀ s ∈ I, ‖e_s s‖ = 1 := fun s _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e_s]
  have hε_unit : ∀ s ∈ I, ‖e_ε s‖ = 1 := fun s _ ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e_ε]
  have hVs_cont : Continuous (fun s' ↦
      ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s', -(fun _ : ℝ ↦ (3 : ℝ)) s'] :
        EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ) := by
    have heq : (fun s' ↦ ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s',
        -(fun _ : ℝ ↦ (3 : ℝ)) s'] : EuclideanSpace ℝ (Fin 2)), e_s s'⟫_ℝ) =
        fun s' ↦ (-2 : ℝ) * (-Real.sin s') + (-3 : ℝ) * Real.cos s' := funext fun s' ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e_s, mul_comm]
    rw [heq]
    fun_prop
  have hVε_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun s' ↦
      ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s', -(fun _ : ℝ ↦ (3 : ℝ)) s'] :
        EuclideanSpace ℝ (Fin 2)), e_ε s'⟫_ℝ) s := fun s _ ↦ by
    have heq : (fun s' ↦ ⟪(WithLp.toLp 2 ![-(fun _ : ℝ ↦ (2 : ℝ)) s',
        -(fun _ : ℝ ↦ (3 : ℝ)) s'] : EuclideanSpace ℝ (Fin 2)), e_ε s'⟫_ℝ) =
        fun s' ↦ (-2 : ℝ) * (-Real.cos s') + (-3 : ℝ) * (-Real.sin s') := funext fun s' ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e_ε, mul_comm]
    rw [heq]
    fun_prop
  have hnorm_chart : ∀ p : ℝ × ℝ, |p.1| < (1 / 2 : ℝ) →
      ‖tubularChart γ e_ε p‖ = 1 - p.1 := fun p hp ↦ by
    have hpos : 0 < 1 - p.1 := by linarith [(abs_lt.mp hp).2]
    have hsq : ‖tubularChart γ e_ε p‖ ^ 2 = (1 - p.1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : tubularChart γ e_ε p 0 = (1 - p.1) * Real.cos p.2 := by
        simp [tubularChart_apply, γ, e_ε]; ring
      have h1 : tubularChart γ e_ε p 1 = (1 - p.1) * Real.sin p.2 := by
        simp [tubularChart_apply, γ, e_ε]; ring
      rw [h0, h1]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    nlinarith [norm_nonneg (tubularChart γ e_ε p)]
  have hInj : Set.InjOn (tubularChart γ e_ε) T := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : 1 - p₁.1 = 1 - p₂.1 := by
      rw [← hnorm_chart p₁ hp₁.1, ← hnorm_chart p₂ hp₂.1, heq]
    have hε_eq : p₁.1 = p₂.1 := by linarith
    have hpos : 1 - p₁.1 ≠ 0 := by linarith [(abs_lt.mp hp₁.1).2]
    have hc0 : Real.cos p₁.2 = Real.cos p₂.2 := by
      have h := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
      have ha : tubularChart γ e_ε p₁ 0 = (1 - p₁.1) * Real.cos p₁.2 := by
        simp [tubularChart_apply, γ, e_ε]; ring
      have hb : tubularChart γ e_ε p₂ 0 = (1 - p₁.1) * Real.cos p₂.2 := by
        simp [tubularChart_apply, γ, e_ε, hε_eq]; ring
      rw [ha, hb] at h
      exact mul_left_cancel₀ hpos h
    have hs0 : Real.sin p₁.2 = Real.sin p₂.2 := by
      have h := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) heq
      have ha : tubularChart γ e_ε p₁ 1 = (1 - p₁.1) * Real.sin p₁.2 := by
        simp [tubularChart_apply, γ, e_ε]; ring
      have hb : tubularChart γ e_ε p₂ 1 = (1 - p₁.1) * Real.sin p₂.2 := by
        simp [tubularChart_apply, γ, e_ε, hε_eq]; ring
      rw [ha, hb] at h
      exact mul_left_cancel₀ hpos h
    have habs_eq : |p₁.2| = |p₂.2| := by
      apply Real.strictAntiOn_cos.injOn
      · exact ⟨abs_nonneg _, (abs_lt.mpr hp₁.2).le⟩
      · exact ⟨abs_nonneg _, (abs_lt.mpr hp₂.2).le⟩
      · simp [Real.cos_abs, hc0]
    have hs_eq : p₁.2 = p₂.2 := by
      rcases abs_eq_abs.mp habs_eq with h | h
      · exact h
      · have hsin0 : Real.sin p₁.2 = 0 := by
          have hneg : Real.sin p₁.2 = -Real.sin p₁.2 := by
            calc Real.sin p₁.2 = Real.sin p₂.2 := hs0
              _ = Real.sin (-p₁.2) := by rw [h, neg_neg]
              _ = -Real.sin p₁.2 := Real.sin_neg p₁.2
          linarith
        have hp10 : p₁.2 = 0 := by
          rcases lt_trichotomy p₁.2 0 with hlt | heq0 | hgt
          · have hpos_neg : 0 < Real.sin (-p₁.2) :=
              Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hp₁.2.1])
            rw [Real.sin_neg, hsin0, neg_zero] at hpos_neg
            exact absurd hpos_neg (lt_irrefl 0)
          · exact heq0
          · have hpos_s : 0 < Real.sin p₁.2 := Real.sin_pos_of_pos_of_lt_pi hgt hp₁.2.2
            rw [hsin0] at hpos_s
            exact absurd hpos_s (lt_irrefl 0)
        linarith
    exact Prod.ext hε_eq hs_eq
  obtain ⟨PiPot, hOut, hIn, hGrad⟩ := exists_tubular_curve_potential hε₀ hI hγ_c1 he_ε_c1
    hγ_deriv horth hs_unit hε_unit hVs_cont hVε_diff hInj
  refine ⟨PiPot, hOut, fun p hp1 hp2 ↦ ?_, fun s hs ↦ ?_⟩
  · simpa using hIn p hp1 hp2
  · obtain ⟨hd, hg, _, _⟩ := hGrad s hs
    refine ⟨hd, by simpa using hg, ?_⟩
    intro h0
    have hc := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    rw [hg] at hc
    simp at hc

end Papers.arxiv_2401_08416
