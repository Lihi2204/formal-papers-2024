module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.Derivatives
public import Papers.arxiv_2407_21722.EigenSzasz
public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Eigenstructure of $\mathcal{D}_j^2$ and Connection to Bessel Functions

Formalization of `main.tex` Section 5 (L709–830):
kernel of $\mathcal{D}_j^2$ on $(0, \infty)$ for $j \ne 0$ and $j = 0$ (with Case-1 disproof of
the L735–738 span claim at $j = 0$), Theorem 5 on
complex and real Bessel ODE transforms, the Remark (L757–774) linking $J_j(2iz)$, $I_j(2z)$, and
`eigenSzasz`, smoothness `contDiff_eigenSzasz`, and $\mathcal{D}_j^2 g_{j,p} = p g_{j,p}$.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-! ### 1. Kernel of $\mathcal{D}_j^2$ on $(0, \infty)$ (L735–739) -/

section Kernel

private lemma deriv_eq_mul_zpow_of_ker_diffOp2 (j : ℤ) {h : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Ioi 0)) (hker : ∀ x > 0, diffOp2 j h x = 0) :
    ∃ c : ℝ, ∀ x > 0, deriv h x = c * x ^ (j - 1) := by
  have hd_diff := (hc2.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
    (by norm_num)
  have hz_diff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ (1 - j)) (Ioi 0) := fun t ht ↦
    (hasDerivAt_zpow (1 - j) t (Or.inl ht.ne')).differentiableAt.differentiableWithinAt
  have hw_deriv : (Ioi (0 : ℝ)).EqOn (deriv fun t ↦ t ^ (1 - j) * deriv h t) 0 := fun x hx ↦
    (mul_eq_zero.mp (by rw [← diffOp2_eq_zpow_deriv_of_pos j hx
      ((hd_diff x hx).differentiableAt (Ioi_mem_nhds hx))]; exact hker x hx)).resolve_left
      (zpow_ne_zero j hx.ne')
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (hz_diff.mul hd_diff) hw_deriv
  refine ⟨c, fun x hx ↦ ?_⟩
  have hw : x ^ (1 - j) * deriv h x = c := hc x hx
  rw [← hw, mul_comm, ← mul_assoc, ← zpow_add₀ hx.ne', show j - 1 + (1 - j) = 0 by omega,
    zpow_zero, one_mul]

private lemma mem_ker_diffOp2_of_eqOn_zpow (j : ℤ) {h : ℝ → ℝ} {c : ℝ}
    (hd : ∀ x > 0, deriv h x = c * x ^ (j - 1)) : ∀ x > 0, diffOp2 j h x = 0 := fun x hx ↦ by
  have hd_diff := (((hasDerivAt_zpow (j - 1) x (Or.inl hx.ne')).const_mul c).differentiableAt
    ).congr_of_eventuallyEq ((eventually_gt_nhds hx).mono hd)
  have hev_w : (fun t ↦ t ^ (1 - j) * deriv h t) =ᶠ[𝓝 x] fun _ ↦ c :=
    (eventually_gt_nhds hx).mono fun t ht ↦ by
      dsimp only; rw [hd t ht, mul_left_comm, ← zpow_add₀ ht.ne',
        show 1 - j + (j - 1) = 0 by omega, zpow_zero, mul_one]
  rw [diffOp2_eq_zpow_deriv_of_pos j hx hd_diff, hev_w.deriv_eq, deriv_const, mul_zero]

private lemma exists_add_const_of_deriv_eqOn {h g : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 h (Ioi 0))
    (hg : DifferentiableOn ℝ g (Ioi 0)) (hd : ∀ x > 0, deriv h x = deriv g x) :
    ∃ c₁ : ℝ, ∀ x > 0, h x = c₁ + g x := by
  have hderiv : (Ioi (0 : ℝ)).EqOn (deriv fun t ↦ h t - g t) 0 := fun x hx ↦ by
    have hh := (hc2.differentiableOn (by norm_num) x hx).differentiableAt (Ioi_mem_nhds hx)
    rw [(hh.hasDerivAt.fun_sub ((hg x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt).deriv,
      hd x hx, sub_self]; rfl
  obtain ⟨c₁, hc₁⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    ((hc2.differentiableOn (by norm_num)).sub hg) hderiv
  exact ⟨c₁, fun x hx ↦ eq_add_of_sub_eq (hc₁ x hx)⟩

/-- Characterization of $\ker(\mathcal{D}_j^2)$ on $(0, \infty)$ for $j \ne 0$: a $C^2(0,\infty)$
function satisfies $\mathcal{D}_j^2 h = 0$ on $(0, \infty)$ if and only if $h(x) = c_1 + c_2 x^j$
on $(0, \infty)$ for some $c_1, c_2 \in \mathbb{R}$. -/
theorem mem_ker_diffOp2_iff_of_ne_zero (j : ℤ) (hj : j ≠ 0) {h : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Ioi 0)) :
    (∀ x > 0, diffOp2 j h x = 0) ↔ ∃ c₁ c₂ : ℝ, ∀ x > 0, h x = c₁ + c₂ * x ^ j := by
  constructor
  · intro hker
    obtain ⟨c, hc⟩ := deriv_eq_mul_zpow_of_ker_diffOp2 j hc2 hker
    obtain ⟨c₁, hc₁⟩ := exists_add_const_of_deriv_eqOn (g := fun t ↦ c / j * t ^ j) hc2
      (fun t ht ↦ ((hasDerivAt_zpow j t (Or.inl ht.ne')).const_mul (c / j)
        ).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [hc x hx, ((hasDerivAt_zpow j x (Or.inl hx.ne')).const_mul (c / j)).deriv]
      field_simp [Int.cast_ne_zero.mpr hj]
    exact ⟨c₁, c / j, hc₁⟩
  · rintro ⟨c₁, c₂, hcb⟩
    refine mem_ker_diffOp2_of_eqOn_zpow j (c := c₂ * j) fun x hx ↦ ?_
    rw [Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds hx).mono hcb),
      (((hasDerivAt_zpow j x (Or.inl hx.ne')).const_mul c₂).const_add c₁).deriv]; ring

/-- The logarithm satisfies $\mathcal{D}_0^2(\ln)(x) = 0$ for all $x > 0$. -/
theorem diffOp2_zero_log {x : ℝ} (hx : 0 < x) : diffOp2 0 Real.log x = 0 :=
  mem_ker_diffOp2_of_eqOn_zpow 0 (c := 1) (fun t ht ↦ by
    rw [(Real.hasDerivAt_log ht.ne').deriv, zero_sub, zpow_neg_one, one_mul]) x hx

/-- Characterization of $\ker(\mathcal{D}_0^2)$ on $(0, \infty)$: a $C^2(0,\infty)$ function
satisfies $\mathcal{D}_0^2 h = 0$ on $(0, \infty)$ if and only if
$h(x) = c_1 + c_2 \ln x$ on $(0, \infty)$ for some $c_1, c_2 \in \mathbb{R}$. -/
theorem mem_ker_diffOp2_zero_iff {h : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 h (Ioi 0)) :
    (∀ x > 0, diffOp2 0 h x = 0) ↔ ∃ c₁ c₂ : ℝ, ∀ x > 0, h x = c₁ + c₂ * Real.log x := by
  constructor
  · intro hker
    obtain ⟨c₂, hc₂⟩ := deriv_eq_mul_zpow_of_ker_diffOp2 0 hc2 hker
    obtain ⟨c₁, hc₁⟩ := exists_add_const_of_deriv_eqOn (g := fun t ↦ c₂ * Real.log t) hc2
      (fun t ht ↦ ((Real.hasDerivAt_log ht.ne').const_mul
        c₂).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [hc₂ x hx, ((Real.hasDerivAt_log hx.ne').const_mul c₂).deriv, zero_sub, zpow_neg_one]
    exact ⟨c₁, c₂, hc₁⟩
  · rintro ⟨c₁, c₂, hcb⟩
    refine mem_ker_diffOp2_of_eqOn_zpow 0 (c := c₂) fun x hx ↦ ?_
    rw [Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds hx).mono hcb),
      (((Real.hasDerivAt_log hx.ne').const_mul c₂).const_add c₁).deriv, zero_sub, zpow_neg_one]

/-- **Case-1 counterexample to Section 5 prose (L735–738) at $j = 0$**: `Real.log` lies in
$\ker(\mathcal{D}_0^2)$ on $(0, \infty)$, yet cannot lie in $\mathrm{span}\{e_0, e_0\}$ on
$(0, \infty)$. -/
theorem log_not_in_span_e0_disproof :
    (∀ x > 0, diffOp2 0 Real.log x = 0) ∧
      ¬ ∃ c₁ c₂ : ℝ, ∀ x > 0, Real.log x = c₁ * 1 + c₂ * x ^ (0 : ℤ) := by
  refine ⟨fun x hx ↦ diffOp2_zero_log hx, ?_⟩
  rintro ⟨c₁, c₂, hspan⟩
  have h1 := hspan 1 one_pos; have he := hspan (Real.exp 1) (Real.exp_pos 1)
  simp only [Real.log_one, zpow_zero, mul_one, Real.log_exp] at h1 he; linarith

end Kernel

/-! ### 2. Bessel ODE Eigenfunction Transforms (Theorem 5, L741–829) -/

section Theorem5

private lemma bessel_pullback_ode {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [CharZero 𝕜] (j : ℤ) {p : ℝ} (hp : p ≠ 0) {U : Set 𝕜} (hU : IsOpen U) {y : 𝕜 → 𝕜}
    (hy1 : DifferentiableOn 𝕜 y U) (hy2 : DifferentiableOn 𝕜 (deriv y) U)
    (hode : ∀ w ∈ U, w ^ 2 * deriv (deriv y) w + w * deriv y w + (w ^ 2 - (j : 𝕜) ^ 2) * y w = 0)
    {u : ℝ → 𝕜} {x : ℝ} (hx : 0 < x) (hu_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ u t)
    (hu_sq : ∀ᶠ t in 𝓝 x, u t ^ 2 = t • algebraMap ℝ 𝕜 (-4 * p)) (huU : u x ∈ U) :
    let G : ℝ → 𝕜 := fun t ↦ u t ^ j * y (u t)
    (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ G t) ∧ DifferentiableAt ℝ (deriv G) x ∧
      (1 - (j : 𝕜)) * deriv G x + x • deriv (deriv G) x = p • G x := by
  intro G
  let a : 𝕜 := algebraMap ℝ 𝕜 (-2 * p)
  have ha0 : a ≠ 0 := (map_ne_zero (algebraMap ℝ 𝕜)).mpr (mul_ne_zero (by norm_num) hp)
  have h2a : (2 * a : 𝕜) = algebraMap ℝ 𝕜 (-4 * p) := by
    dsimp [a]; simp only [map_mul, map_neg, map_ofNat]; ring
  have hux0 : u x ≠ 0 := fun h0 ↦ by
    have hsq := hu_sq.self_of_nhds; rw [h0, zero_pow two_ne_zero, ← h2a, Algebra.smul_def] at hsq
    exact mul_ne_zero ((map_ne_zero _).mpr hx.ne') (mul_ne_zero two_ne_zero ha0) hsq.symm
  let F₁ : 𝕜 → 𝕜 := fun w ↦ (j : 𝕜) * w ^ (j - 1) * y w + w ^ j * deriv y w
  let F₂ : 𝕜 → 𝕜 := fun w ↦ (j : 𝕜) * ((j : 𝕜) - 1) * w ^ (j - 2) * y w +
    2 * (j : 𝕜) * w ^ (j - 1) * deriv y w + w ^ j * deriv (deriv y) w
  have hF1 : ∀ᶠ w in 𝓝 (u x), HasDerivAt (fun z ↦ z ^ j * y z) (F₁ w) w :=
    ((eventually_ne_nhds hux0).and (hU.mem_nhds huU)).mono fun w ⟨hw, hwU⟩ ↦
      ((hasDerivAt_zpow j w (Or.inl hw)).mul
        ((hy1 w hwU).differentiableAt (hU.mem_nhds hwU)).hasDerivAt).congr_deriv (by dsimp [F₁])
  have hF2 : HasDerivAt F₁ (F₂ (u x)) (u x) := by
    refine (((hasDerivAt_zpow (j - 1) (u x) (Or.inl hux0)).const_mul (j : 𝕜)).mul
      ((hy1 _ huU).differentiableAt (hU.mem_nhds huU)).hasDerivAt |>.add
      ((hasDerivAt_zpow j (u x) (Or.inl hux0)).mul
        ((hy2 _ huU).differentiableAt (hU.mem_nhds huU)).hasDerivAt)).congr_deriv ?_
    dsimp [F₂]; push_cast; rw [show (j : ℤ) - 1 - 1 = j - 2 by omega]; ring
  have hF_ode : F₂ (u x) + (1 - 2 * (j : 𝕜)) / u x * F₁ (u x) = -(u x ^ j * y (u x)) := by
    have hm1 : u x ^ (j - 1) = u x ^ (j - 2) * u x := by rw [← zpow_add_one₀ hux0]; congr 1; omega
    have hm0 : u x ^ j = u x ^ (j - 2) * u x ^ 2 := by
      rw [← zpow_natCast (u x) 2, ← zpow_add₀ hux0, show j - 2 + ((2 : ℕ) : ℤ) = j by omega]
    rw [show (1 - 2 * (j : 𝕜)) / u x * F₁ (u x) = (1 - 2 * (j : 𝕜)) *
      ((j : 𝕜) * u x ^ (j - 2) * y (u x) + u x ^ (j - 1) * deriv y (u x)) by
      dsimp [F₁]; rw [hm1, hm0]; field_simp [hux0]]
    dsimp [F₂]; rw [hm1, hm0]; linear_combination u x ^ (j - 2) * hode (u x) huU
  let u' : ℝ → 𝕜 := fun t ↦ a * (u t)⁻¹
  have ht_nhds : ∀ᶠ t in 𝓝 x, 0 < t ∧ DifferentiableAt ℝ u t ∧
      u t ^ 2 = t • algebraMap ℝ 𝕜 (-4 * p) ∧
      HasDerivAt (fun z ↦ z ^ j * y z) (F₁ (u t)) (u t) :=
    (eventually_gt_nhds hx).and
      (hu_diff.and (hu_sq.and ((hu_diff.self_of_nhds).continuousAt.eventually hF1)))
  have hu_deriv : ∀ᶠ t in 𝓝 x, HasDerivAt u (u' t) t := by
    refine (ht_nhds.and (eventually_eventually_nhds.mpr hu_sq)).mono
      fun t ⟨⟨ht0, hdt, hsq, _⟩, hev⟩ ↦ ?_
    have hne : u t ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, ← h2a, Algebra.smul_def] at hsq
      exact mul_ne_zero ((map_ne_zero _).mpr ht0.ne') (mul_ne_zero two_ne_zero ha0) hsq.symm
    have hsq_d : HasDerivAt (fun s : ℝ ↦ u s ^ 2) (2 * u t * deriv u t) t :=
      ((hdt.hasDerivAt).fun_mul hdt.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ sq (u s)) |>.congr_deriv (by ring)
    have h2 : 2 * u t * deriv u t = 2 * a :=
      (hsq_d.congr_of_eventuallyEq (hev.mono fun _ hs ↦ hs.symm)).unique
        (((hasDerivAt_id t).smul_const (algebraMap ℝ 𝕜 (-4 * p))).congr_deriv
          (by rw [one_smul, h2a]))
    exact (show deriv u t = u' t by
      dsimp [u']; rw [← div_eq_mul_inv, eq_div_iff hne]; linear_combination h2 / 2)
      ▸ hdt.hasDerivAt
  have hG_d : ∀ᶠ t in 𝓝 x, HasDerivAt G (u' t * F₁ (u t)) t :=
    (ht_nhds.and hu_deriv).mono fun t ⟨⟨_, _, _, hFt⟩, hdt⟩ ↦
      ((hFt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hdt).congr_deriv (smul_eq_mul _ _)
  have hu'_d : HasDerivAt u' (-a * u' x / u x ^ 2) x :=
    ((hu_deriv.self_of_nhds.inv hux0).const_mul a).congr_deriv (by dsimp [u']; field_simp [hux0])
  have hd_G : HasDerivAt (deriv G) ((-a * u' x / u x ^ 2) * F₁ (u x) + u' x ^ 2 * F₂ (u x)) x :=
    (hu'_d.fun_mul (((hF2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      hu_deriv.self_of_nhds).congr_deriv (smul_eq_mul _ _))).congr_of_eventuallyEq
      (hG_d.mono fun _ ht ↦ ht.deriv) |>.congr_deriv (by dsimp [u']; ring)
  refine ⟨hG_d.mono fun _ ht ↦ ht.differentiableAt, hd_G.differentiableAt, ?_⟩
  rw [hG_d.self_of_nhds.deriv, hd_G.deriv, Algebra.smul_def, Algebra.smul_def,
    show algebraMap ℝ 𝕜 x = u x ^ 2 / (2 * a) from by
      rw [eq_div_iff (mul_ne_zero two_ne_zero ha0), hu_sq.self_of_nhds, Algebra.smul_def, h2a]]
  dsimp [u']
  calc (1 - (j : 𝕜)) * (a * (u x)⁻¹ * F₁ (u x)) + u x ^ 2 / (2 * a) *
        (-a * (a * (u x)⁻¹) / u x ^ 2 * F₁ (u x) + (a * (u x)⁻¹) ^ 2 * F₂ (u x))
    _ = (a / 2) * (F₂ (u x) + (1 - 2 * (j : 𝕜)) / u x * F₁ (u x)) := by
        field_simp [ha0, hux0]; ring
    _ = algebraMap ℝ 𝕜 p * G x := by
        rw [hF_ode]; dsimp [G, a]; simp only [map_mul, map_neg, map_ofNat]; ring

private lemma diffOp2_complex_bessel_eigen_aux (j : ℤ) {p : ℝ} (hp : p ≠ 0) {U : Set ℂ}
    (hU : IsOpen U)
    {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U) (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {s : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (hs_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ s t)
    (hs_sq : ∀ᶠ t in 𝓝 x, s t ^ 2 = ((p * t : ℝ) : ℂ)) (hsU : 2 * Complex.I * s x ∈ U) :
    let hℂ : ℝ → ℂ := fun t ↦ s t ^ j * y (2 * Complex.I * s t)
    (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ hℂ t) ∧ DifferentiableAt ℝ (deriv hℂ) x ∧
      (1 - (j : ℂ)) * deriv hℂ x + (x : ℂ) * deriv (deriv hℂ) x = (p : ℂ) * hℂ x := by
  intro hℂ
  let c : ℂ := (2 * Complex.I) ^ (-j)
  let u : ℝ → ℂ := fun t ↦ 2 * Complex.I * s t
  have hu_sq : ∀ᶠ t in 𝓝 x, u t ^ 2 = t • algebraMap ℝ ℂ (-4 * p) :=
    hs_sq.mono fun t ht ↦ by
      dsimp [u]; rw [mul_pow, mul_pow, Complex.I_sq, ht]; push_cast; ring
  obtain ⟨hG1, hG2, hGode⟩ := bessel_pullback_ode j hp hU hy1 hy2 hode hx
    (hs_diff.mono fun _ ht ↦ ht.const_mul _) hu_sq hsU
  have hh_eq : hℂ = fun t ↦ c * (u t ^ j * y (u t)) := funext fun t ↦ by
    dsimp [hℂ, u]; rw [mul_zpow, ← mul_assoc, ← mul_assoc]; dsimp [c]
    rw [← zpow_add₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), neg_add_cancel, zpow_zero,
      one_mul]
  have hd_eq : deriv hℂ = fun t ↦ c * deriv (fun r ↦ u r ^ j * y (u r)) t := by
    rw [hh_eq]; exact funext fun t ↦ deriv_const_mul_field c
  refine ⟨hG1.mono fun t ht ↦ hh_eq ▸ ht.const_mul c, hd_eq ▸ hG2.const_mul c, ?_⟩
  rw [hd_eq, deriv_const_mul_field, hh_eq]
  rw [Algebra.smul_def, Algebra.smul_def, Complex.coe_algebraMap] at hGode
  dsimp only; linear_combination c * hGode

/-- **Theorem 5** (`\label{theorem-Bessel-ODE-EF-Dj2}`, general complex branch): for any
$j \in \mathbb{Z}$, $p \ne 0$, open $U \subseteq \mathbb{C}$, twice complex-differentiable
solution $y$ of Bessel's equation on $U$, and local square-root branch $s$ with
$s(t)^2 = p t$ near $x > 0$ and $2 i s(x) \in U$, $h_{\mathbb{C}}(t) = s(t)^j y(2 i s(t))$
satisfies $(1 - j) h_{\mathbb{C}}'(x) + x h_{\mathbb{C}}''(x) = p h_{\mathbb{C}}(x)$. -/
theorem diffOp2_complex_bessel_eigen (j : ℤ) {p : ℝ} (hp : p ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U) (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {s : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (hs_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ s t)
    (hs_sq : ∀ᶠ t in 𝓝 x, s t ^ 2 = ((p * t : ℝ) : ℂ)) (hsU : 2 * Complex.I * s x ∈ U) :
    (1 - (j : ℂ)) * deriv (fun t ↦ s t ^ j * y (2 * Complex.I * s t)) x +
        (x : ℂ) * deriv (deriv (fun t ↦ s t ^ j * y (2 * Complex.I * s t))) x =
      (p : ℂ) * (s x ^ j * y (2 * Complex.I * s x)) :=
  (diffOp2_complex_bessel_eigen_aux j hp hU hy1 hy2 hode hx hs_diff hs_sq hsU).2.2

private lemma diffOp2_clm_of_complex_ode (L : ℂ →L[ℝ] ℝ) (j : ℤ) {p x : ℝ} (hx : 0 < x)
    {hℂ : ℝ → ℂ} (h1 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ hℂ t)
    (h2 : DifferentiableAt ℝ (deriv hℂ) x)
    (hode : (1 - (j : ℂ)) * deriv hℂ x + (x : ℂ) * deriv (deriv hℂ) x = (p : ℂ) * hℂ x) :
    diffOp2 j (fun t ↦ L (hℂ t)) x = p * L (hℂ x) := by
  have hL1 : deriv (fun u ↦ L (hℂ u)) =ᶠ[𝓝 x] fun u ↦ L (deriv hℂ u) :=
    h1.mono fun t ht ↦ (L.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hL2 : deriv (fun u ↦ L (deriv hℂ u)) x = L (deriv (deriv hℂ) x) :=
    (L.hasFDerivAt.comp_hasDerivAt x h2.hasDerivAt).deriv
  rw [diffOp2_eq_deriv_of_pos j _ hx, hL1.self_of_nhds, iteratedDeriv_succ, iteratedDeriv_one,
    hL1.deriv_eq, hL2]
  have hL_smul (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
    rw [← Complex.real_smul, L.map_smul, smul_eq_mul]
  have hL := congrArg L (show ((1 - (j : ℝ) : ℝ) : ℂ) * deriv hℂ x +
    (x : ℂ) * deriv (deriv hℂ) x = (p : ℂ) * hℂ x by push_cast; exact hode)
  rwa [L.map_add, hL_smul, hL_smul, hL_smul] at hL

private lemma diffOp2_eigen_congr_nhds (j : ℤ) {p : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (h : f =ᶠ[𝓝 x] g) :
    (diffOp2 j f x = p * f x) ↔ (diffOp2 j g x = p * g x) := by
  rw [diffOp2_eq_deriv_of_pos j _ hx, diffOp2_eq_deriv_of_pos j _ hx,
    h.deriv_eq, h.iteratedDeriv_eq 2, h.self_of_nhds]

private lemma complex_ode_congr_nhds (j : ℤ) {p x : ℝ} {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 x] g) :
    ((1 - (j : ℂ)) * deriv f x + (x : ℂ) * deriv (deriv f) x = (p : ℂ) * f x) ↔
    ((1 - (j : ℂ)) * deriv g x + (x : ℂ) * deriv (deriv g) x = (p : ℂ) * g x) := by
  have hd : deriv f =ᶠ[𝓝 x] deriv g :=
    (eventually_eventually_nhds.mpr h).mono fun _ ht ↦ Filter.EventuallyEq.deriv_eq ht
  rw [h.deriv_eq, hd.deriv_eq, h.self_of_nhds]

/-- Real-part projection of Theorem 5:
$\mathcal{D}_j^2(\mathrm{Re}\, h_{\mathbb{C}})(x) = p\,\mathrm{Re}\, h_{\mathbb{C}}(x)$. -/
theorem diffOp2_complex_bessel_eigen_re (j : ℤ) {p : ℝ} (hp : p ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U) (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {s : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (hs_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ s t)
    (hs_sq : ∀ᶠ t in 𝓝 x, s t ^ 2 = ((p * t : ℝ) : ℂ)) (hsU : 2 * Complex.I * s x ∈ U) :
    diffOp2 j (fun t ↦ (s t ^ j * y (2 * Complex.I * s t)).re) x =
      p * (s x ^ j * y (2 * Complex.I * s x)).re :=
  let ⟨h1, h2, ho⟩ := diffOp2_complex_bessel_eigen_aux j hp hU hy1 hy2 hode hx hs_diff hs_sq hsU
  diffOp2_clm_of_complex_ode Complex.reCLM j hx h1 h2 ho

/-- Imaginary-part projection of Theorem 5:
$\mathcal{D}_j^2(\mathrm{Im}\, h_{\mathbb{C}})(x) = p\,\mathrm{Im}\, h_{\mathbb{C}}(x)$. -/
theorem diffOp2_complex_bessel_eigen_im (j : ℤ) {p : ℝ} (hp : p ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U) (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {s : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (hs_diff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ s t)
    (hs_sq : ∀ᶠ t in 𝓝 x, s t ^ 2 = ((p * t : ℝ) : ℂ)) (hsU : 2 * Complex.I * s x ∈ U) :
    diffOp2 j (fun t ↦ (s t ^ j * y (2 * Complex.I * s t)).im) x =
      p * (s x ^ j * y (2 * Complex.I * s x)).im :=
  let ⟨h1, h2, ho⟩ := diffOp2_complex_bessel_eigen_aux j hp hU hy1 hy2 hode hx hs_diff hs_sq hsU
  diffOp2_clm_of_complex_ode Complex.imCLM j hx h1 h2 ho

private lemma real_rpow_half_eq_sqrt_zpow (j : ℤ) {a : ℝ} (ha : 0 < a) :
    a ^ ((j : ℝ) / 2) = Real.sqrt a ^ j := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (a ^ (1 / 2 : ℝ)) j, ← Real.rpow_mul ha.le]
  congr 1; ring

private lemma ofReal_rpow_half_eq_sqrt_zpow (j : ℤ) {a : ℝ} (ha : 0 < a) :
    ((a : ℂ) ^ ((j : ℂ) / 2)) = (Real.sqrt a : ℂ) ^ j := by
  rw [show (j : ℂ) / 2 = (((j : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow ha.le, real_rpow_half_eq_sqrt_zpow j ha, Complex.ofReal_zpow]

private lemma diffOp2_complex_bessel_eigen_sqrt_aux (j : ℤ) {a p : ℝ} (hp : p ≠ 0) (ha : 0 < a)
    {U : Set ℂ} (hU : IsOpen U) {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U)
    (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) (c : ℂ) (hc : c ^ 2 * (a : ℂ) = (p : ℂ))
    (hzU : 2 * Complex.I * (c * (Real.sqrt (a * x) : ℂ)) ∈ U) :
    let hℂ : ℝ → ℂ := fun t ↦ (c * (Real.sqrt (a * t) : ℂ)) ^ j *
      y (2 * Complex.I * (c * (Real.sqrt (a * t) : ℂ)))
    (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ hℂ t) ∧ DifferentiableAt ℝ (deriv hℂ) x ∧
      (1 - (j : ℂ)) * deriv hℂ x + (x : ℂ) * deriv (deriv hℂ) x = (p : ℂ) * hℂ x :=
  diffOp2_complex_bessel_eigen_aux j hp hU hy1 hy2 hode hx
    ((eventually_gt_nhds hx).mono fun t ht ↦ (((Real.hasDerivAt_sqrt
      (mul_pos ha ht).ne').comp t ((hasDerivAt_id t).const_mul a)).ofReal_comp.differentiableAt
      ).const_mul c)
    ((eventually_gt_nhds hx).mono fun t ht ↦ by
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (mul_pos ha ht).le]; push_cast
      rw [← mul_assoc, hc]) hzU

/-- **Theorem 5** ($p > 0$ branch): for $p > 0$ and $x > 0$ with $2i\sqrt{px} \in U$ (e.g. when
`Complex.slitPlane ⊆ U`), $h_{\mathbb{C}}(t) = (pt)^{j/2} y(2i\sqrt{pt})$ satisfies
$(1 - j) h_{\mathbb{C}}'(x) + x h_{\mathbb{C}}''(x) = p h_{\mathbb{C}}(x)$. -/
theorem diffOp2_complex_bessel_eigen_pos (j : ℤ) {p : ℝ} (hp : 0 < p) {U : Set ℂ} (hU : IsOpen U)
    {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U) (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) (hzU : 2 * Complex.I * (Real.sqrt (p * x) : ℂ) ∈ U) :
    (1 - (j : ℂ)) * deriv (fun t : ℝ ↦
        ((p * t : ℝ) : ℂ) ^ ((j : ℂ) / 2) * y (2 * Complex.I * (Real.sqrt (p * t) : ℂ))) x +
      (x : ℂ) * deriv (deriv (fun t : ℝ ↦
        ((p * t : ℝ) : ℂ) ^ ((j : ℂ) / 2) * y (2 * Complex.I * (Real.sqrt (p * t) : ℂ)))) x =
      (p : ℂ) * (((p * x : ℝ) : ℂ) ^ ((j : ℂ) / 2) *
        y (2 * Complex.I * (Real.sqrt (p * x) : ℂ))) := by
  refine (complex_ode_congr_nhds j ((eventually_gt_nhds hx).mono fun t ht ↦ ?_)).mpr
    (diffOp2_complex_bessel_eigen_sqrt_aux j hp.ne' hp hU hy1 hy2 hode hx 1
      (by simp) (by simpa using hzU)).2.2
  rw [one_mul, ofReal_rpow_half_eq_sqrt_zpow j (mul_pos hp ht)]

/-- Specialization of `diffOp2_complex_bessel_eigen_pos` when `Complex.slitPlane ⊆ U`. -/
theorem diffOp2_complex_bessel_eigen_pos_slitPlane (j : ℤ) {p : ℝ} (hp : 0 < p) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Complex.slitPlane ⊆ U) {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U)
    (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) :
    (1 - (j : ℂ)) * deriv (fun t : ℝ ↦
        ((p * t : ℝ) : ℂ) ^ ((j : ℂ) / 2) * y (2 * Complex.I * (Real.sqrt (p * t) : ℂ))) x +
      (x : ℂ) * deriv (deriv (fun t : ℝ ↦
        ((p * t : ℝ) : ℂ) ^ ((j : ℂ) / 2) * y (2 * Complex.I * (Real.sqrt (p * t) : ℂ)))) x =
      (p : ℂ) * (((p * x : ℝ) : ℂ) ^ ((j : ℂ) / 2) *
        y (2 * Complex.I * (Real.sqrt (p * x) : ℂ))) :=
  diffOp2_complex_bessel_eigen_pos j hp hU hy1 hy2 hode hx <| hsub <|
    Complex.mem_slitPlane_iff.mpr <| Or.inr <| by simp [(Real.sqrt_pos.mpr (mul_pos hp hx)).ne']

/-- Real-part eigenfunction projection of `diffOp2_complex_bessel_eigen_pos` for $p > 0$. -/
theorem diffOp2_complex_bessel_eigen_pos_re (j : ℤ) {p : ℝ} (hp : 0 < p) {U : Set ℂ}
    (hU : IsOpen U) {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U)
    (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) (hzU : 2 * Complex.I * (Real.sqrt (p * x) : ℂ) ∈ U) :
    diffOp2 j (fun t ↦ (p * t) ^ ((j : ℝ) / 2) *
        (y (2 * Complex.I * (Real.sqrt (p * t) : ℂ))).re) x =
      p * ((p * x) ^ ((j : ℝ) / 2) * (y (2 * Complex.I * (Real.sqrt (p * x) : ℂ))).re) := by
  let ⟨h1, h2, ho⟩ := diffOp2_complex_bessel_eigen_sqrt_aux j hp.ne' hp hU hy1 hy2 hode hx 1
    (by simp) (by simpa using hzU)
  refine (diffOp2_eigen_congr_nhds j hx ((eventually_gt_nhds hx).mono fun t ht ↦ ?_)).mpr
    (diffOp2_clm_of_complex_ode Complex.reCLM j hx h1 h2 ho)
  rw [one_mul, real_rpow_half_eq_sqrt_zpow j (mul_pos hp ht),
    ← Complex.ofReal_zpow, Complex.reCLM_apply, Complex.re_ofReal_mul]

private lemma two_I_mul_neg_I (z : ℂ) : 2 * Complex.I * (-Complex.I * z) = 2 * z := by
  rw [mul_assoc, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- **Theorem 5** ($p < 0$, positive-real branch $s = -i\sqrt{-px}$ avoiding the negative real
branch cut): for $p < 0$ and $x > 0$ with $2\sqrt{-px} \in U$ (e.g. `Complex.slitPlane ⊆ U`),
$h_{\mathbb{C}}(t) = (-i\sqrt{-pt})^j y(2\sqrt{-pt})$ solves
$(1 - j) h_{\mathbb{C}}'(x) + x h_{\mathbb{C}}''(x) = p h_{\mathbb{C}}(x)$. -/
theorem diffOp2_complex_bessel_eigen_neg (j : ℤ) {p : ℝ} (hp : p < 0) {U : Set ℂ} (hU : IsOpen U)
    {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U) (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) (hzU : 2 * (Real.sqrt (-p * x) : ℂ) ∈ U) :
    (1 - (j : ℂ)) * deriv (fun t : ℝ ↦
        (-Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j * y (2 * (Real.sqrt (-p * t) : ℂ))) x +
      (x : ℂ) * deriv (deriv (fun t : ℝ ↦
        (-Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j * y (2 * (Real.sqrt (-p * t) : ℂ)))) x =
      (p : ℂ) * ((-Complex.I * (Real.sqrt (-p * x) : ℂ)) ^ j *
        y (2 * (Real.sqrt (-p * x) : ℂ))) := by
  simpa only [two_I_mul_neg_I] using (diffOp2_complex_bessel_eigen_sqrt_aux j hp.ne
    (neg_pos.mpr hp) hU hy1 hy2 hode hx (-Complex.I)
    (by rw [neg_sq, Complex.I_sq]; push_cast; ring) (by rw [two_I_mul_neg_I]; exact hzU)).2.2

/-- Specialization of `diffOp2_complex_bessel_eigen_neg` when `Complex.slitPlane ⊆ U`. -/
theorem diffOp2_complex_bessel_eigen_neg_slitPlane (j : ℤ) {p : ℝ} (hp : p < 0) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Complex.slitPlane ⊆ U) {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U)
    (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) :
    (1 - (j : ℂ)) * deriv (fun t : ℝ ↦
        (-Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j * y (2 * (Real.sqrt (-p * t) : ℂ))) x +
      (x : ℂ) * deriv (deriv (fun t : ℝ ↦
        (-Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j * y (2 * (Real.sqrt (-p * t) : ℂ)))) x =
      (p : ℂ) * ((-Complex.I * (Real.sqrt (-p * x) : ℂ)) ^ j *
        y (2 * (Real.sqrt (-p * x) : ℂ))) :=
  diffOp2_complex_bessel_eigen_neg j hp hU hy1 hy2 hode hx <| hsub <|
    Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
      simpa using mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hp) hx))

/-- Real-part eigenfunction projection of `diffOp2_complex_bessel_eigen_neg` for $p < 0$. -/
theorem diffOp2_complex_bessel_eigen_neg_re (j : ℤ) {p : ℝ} (hp : p < 0) {U : Set ℂ}
    (hU : IsOpen U) {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U)
    (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) (hzU : 2 * (Real.sqrt (-p * x) : ℂ) ∈ U) :
    diffOp2 j (fun t ↦ ((-Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j *
        y (2 * (Real.sqrt (-p * t) : ℂ))).re) x =
      p * ((-Complex.I * (Real.sqrt (-p * x) : ℂ)) ^ j *
        y (2 * (Real.sqrt (-p * x) : ℂ))).re := by
  obtain ⟨h1, h2, ho⟩ := diffOp2_complex_bessel_eigen_sqrt_aux j hp.ne (neg_pos.mpr hp) hU hy1 hy2
    hode hx (-Complex.I) (by rw [neg_sq, Complex.I_sq]; push_cast; ring)
    (by rw [two_I_mul_neg_I]; exact hzU)
  simpa only [two_I_mul_neg_I, Complex.reCLM_apply] using
    diffOp2_clm_of_complex_ode Complex.reCLM j hx h1 h2 ho

/-- **Theorem 5** ($p < 0$, conjugate branch $s = i\sqrt{-px}$ when $-2\sqrt{-px} \in U$, e.g. for
entire solutions $y$): $h_{\mathbb{C}}(t) = (i\sqrt{-pt})^j y(-2\sqrt{-pt})$ solves
$(1 - j) h_{\mathbb{C}}'(x) + x h_{\mathbb{C}}''(x) = p h_{\mathbb{C}}(x)$. -/
theorem diffOp2_complex_bessel_eigen_neg_conj (j : ℤ) {p : ℝ} (hp : p < 0) {U : Set ℂ}
    (hU : IsOpen U) {y : ℂ → ℂ} (hy1 : DifferentiableOn ℂ y U)
    (hy2 : DifferentiableOn ℂ (deriv y) U)
    (hode : ∀ z ∈ U, z ^ 2 * deriv (deriv y) z + z * deriv y z + (z ^ 2 - (j : ℂ) ^ 2) * y z = 0)
    {x : ℝ} (hx : 0 < x) (hzU : -(2 * (Real.sqrt (-p * x) : ℂ)) ∈ U) :
    (1 - (j : ℂ)) * deriv (fun t : ℝ ↦
        (Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j * y (-(2 * (Real.sqrt (-p * t) : ℂ)))) x +
      (x : ℂ) * deriv (deriv (fun t : ℝ ↦
        (Complex.I * (Real.sqrt (-p * t) : ℂ)) ^ j * y (-(2 * (Real.sqrt (-p * t) : ℂ))))) x =
      (p : ℂ) * ((Complex.I * (Real.sqrt (-p * x) : ℂ)) ^ j *
        y (-(2 * (Real.sqrt (-p * x) : ℂ)))) := by
  have hmul : ∀ t : ℝ, 2 * Complex.I * (Complex.I * (Real.sqrt (-p * t) : ℂ)) =
      -(2 * (Real.sqrt (-p * t) : ℂ)) := fun t ↦ by
    rw [mul_assoc, ← mul_assoc Complex.I, Complex.I_mul_I]; ring
  simpa only [hmul] using (diffOp2_complex_bessel_eigen_sqrt_aux j hp.ne (neg_pos.mpr hp) hU
    hy1 hy2 hode hx Complex.I (by rw [Complex.I_sq]; push_cast; ring)
    (by rw [hmul]; exact hzU)).2.2

/-- **Theorem 5** (Real Bessel ODE transform for $p < 0$, Remark L770–771): if
$y \in C^2(0,\infty)$ solves $t^2 y''(t) + t y'(t) + (t^2 - j^2) y(t) = 0$ on $(0, \infty)$,
then $h(x) = (-px)^{j/2} y(2\sqrt{-px})$ satisfies $\mathcal{D}_j^2 h(x) = p h(x)$ for
$x > 0$. -/
theorem diffOp2_real_bessel_eigen_of_neg (j : ℤ) {p : ℝ} (hp : p < 0) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Ioi 0))
    (hode : ∀ t > 0, t ^ 2 * deriv (deriv y) t + t * deriv y t + (t ^ 2 - (j : ℝ) ^ 2) * y t = 0)
    {x : ℝ} (hx : 0 < x) :
    diffOp2 j (fun t ↦ (-p * t) ^ ((j : ℝ) / 2) * y (2 * Real.sqrt (-p * t))) x =
      p * ((-p * x) ^ ((j : ℝ) / 2) * y (2 * Real.sqrt (-p * x))) := by
  let u : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (-p * t)
  obtain ⟨hG1, _, hGode⟩ := bessel_pullback_ode j hp.ne isOpen_Ioi
    (hy.differentiableOn (by norm_num))
    ((hy.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn (by norm_num))
    hode (u := u) hx ((eventually_gt_nhds hx).mono fun t ht ↦ (((Real.hasDerivAt_sqrt
      (mul_pos (neg_pos.mpr hp) ht).ne').comp t
      ((hasDerivAt_id t).const_mul (-p))).const_mul 2).differentiableAt)
    ((eventually_gt_nhds hx).mono fun t ht ↦ by
      dsimp [u]; rw [mul_pow, Real.sq_sqrt (mul_pos (neg_pos.mpr hp) ht).le]; ring)
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hp) hx)))
  refine (diffOp2_eigen_congr_nhds j (g := fun t ↦ (2 : ℝ) ^ (-j) * (u t ^ j * y (u t))) hx
    ((eventually_gt_nhds hx).mono fun t ht ↦ ?_)).mpr ?_
  · dsimp [u]; rw [real_rpow_half_eq_sqrt_zpow j (mul_pos (neg_pos.mpr hp) ht), mul_zpow,
      ← mul_assoc _ _ (y _), ← mul_assoc ((2 : ℝ) ^ (-j)), ← zpow_add₀ two_ne_zero,
      neg_add_cancel, zpow_zero, one_mul]
  · rw [diffOp2_eq_deriv_of_pos j _ hx, deriv_const_mul _ hG1.self_of_nhds,
      iteratedDeriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [smul_eq_mul] using by linear_combination (2 : ℝ) ^ (-j) * hGode

end Theorem5

/-! ### 3. Remark (L757–774), $J_j$–$g_{j,p}$ Link, and $\mathcal{D}_j^2 g_{j,p} = p g_{j,p}$ -/

section RemarkAndEigenSzasz

/-- Link between `Complex.besselJ` at purely imaginary scaled arguments and `Complex.besselI`:
$J_j(2iz) = i^j I_j(2z)$ for all $j \in \mathbb{Z}$ and $z \in \mathbb{C}$. -/
theorem besselJ_two_mul_I_mul (j : ℤ) (z : ℂ) :
    Complex.besselJ j (2 * Complex.I * z) = Complex.I ^ j * Complex.besselI j (2 * z) := by
  wlog! hj : 0 ≤ j
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hm
    rw [Int.cast_neg, Complex.besselJ_neg_int, Complex.besselI_neg_int,
      this (m : ℤ) z (Int.natCast_nonneg m), zpow_neg, zpow_natCast, zpow_natCast,
      ← mul_assoc, ← mul_pow, show (-1 : ℂ) * Complex.I = Complex.I⁻¹ by simp, inv_pow]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  refine (Complex.hasSum_besselJ_natCast n (2 * Complex.I * z)).unique
    (((Complex.hasSum_besselI_natCast n (2 * z)).mul_left (Complex.I ^ (n : ℤ))).congr_fun
      fun k ↦ ?_)
  rw [show 2 * Complex.I * z / 2 = Complex.I * z by ring, show 2 * z / 2 = z by ring,
    mul_pow, pow_add Complex.I (2 * k) n, pow_mul Complex.I 2 k, Complex.I_sq, zpow_natCast,
    mul_div_assoc', ← mul_assoc ((-1 : ℂ) ^ k), ← mul_assoc ((-1 : ℂ) ^ k), ← mul_pow]; simp

/-- **Remark (L757–774)** in general complex form: for $j \in \mathbb{Z}$, $p \ne 0$,
$j \ge 0$ or $x \ne 0$, and any $z \in \mathbb{C}$ with $z^2 = px$,
$$z^j J_j(2 i z) = (i p)^j g_{j,p}(x).$$ -/
theorem besselJ_eigen_eq_eigenSzasz (j : ℤ) {p x : ℝ} (hp : p ≠ 0) (hx : 0 ≤ j ∨ x ≠ 0)
    {z : ℂ} (hz : z ^ 2 = ((p * x : ℝ) : ℂ)) :
    z ^ j * Complex.besselJ j (2 * Complex.I * z) =
      (Complex.I * (p : ℂ)) ^ j * (eigenSzasz j p x : ℂ) := by
  rw [besselJ_two_mul_I_mul, eigenSzasz_eq_complex_besselI j hp hx hz, mul_zpow, zpow_neg]
  field_simp [zpow_ne_zero j (Complex.ofReal_ne_zero.mpr hp)]

/-- **Remark (L757–768)** for $0 < p$ and $0 < x$ (for all $j \in \mathbb{Z}$):
$$(px)^{j/2} J_j(2 i \sqrt{px}) = (i p)^j g_{j,p}(x).$$ -/
theorem besselJ_eigen_eq_eigenSzasz_pos (j : ℤ) {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    ((p * x : ℝ) : ℂ) ^ ((j : ℂ) / 2) *
        Complex.besselJ j (2 * Complex.I * (Real.sqrt (p * x) : ℂ)) =
      (Complex.I * (p : ℂ)) ^ j * (eigenSzasz j p x : ℂ) := by
  rw [ofReal_rpow_half_eq_sqrt_zpow j (mul_pos hp hx)]
  exact besselJ_eigen_eq_eigenSzasz j hp.ne' (Or.inr hx.ne')
    (by rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hp hx).le])

/-- **Remark (L757–768)** for $0 \le j$, $0 < p$, and $0 \le x$:
$\sqrt{px}^{\,j} J_j(2 i \sqrt{px}) = (i p)^j g_{j,p}(x)$. -/
theorem besselJ_eigen_eq_eigenSzasz_nonneg {j : ℤ} (hj : 0 ≤ j) {p x : ℝ} (hp : 0 < p)
    (hx : 0 ≤ x) :
    (Real.sqrt (p * x) : ℂ) ^ j * Complex.besselJ j (2 * Complex.I * (Real.sqrt (p * x) : ℂ)) =
      (Complex.I * (p : ℂ)) ^ j * (eigenSzasz j p x : ℂ) :=
  besselJ_eigen_eq_eigenSzasz j hp.ne' (Or.inl hj)
    (by rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hp.le hx)])

/-- **Remark (L770–771)** real form for $p < 0$ and $x > 0$:
$$(-p x)^{j/2} J_j(2\sqrt{-px}) = (-p)^j g_{j,p}(x).$$ -/
theorem besselJ_eigen_eq_eigenSzasz_neg (j : ℤ) {p x : ℝ} (hp : p < 0) (hx : 0 < x) :
    (-p * x) ^ ((j : ℝ) / 2) * Real.besselJ j (2 * Real.sqrt (-p * x)) =
      (-p) ^ j * eigenSzasz j p x := by
  let z : ℂ := -Complex.I * (Real.sqrt (-p * x) : ℂ)
  have hC := besselJ_eigen_eq_eigenSzasz j hp.ne (Or.inr hx.ne') (z := z) (by
    dsimp [z]; rw [mul_pow, neg_sq, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt (mul_pos (neg_pos.mpr hp) hx).le]; push_cast; ring)
  rw [show 2 * Complex.I * z = ((2 * Real.sqrt (-p * x) : ℝ) : ℂ) from by
    dsimp [z]; rw [two_I_mul_neg_I]; push_cast; ring, ← Real.ofReal_besselJ_intCast] at hC
  dsimp [z] at hC
  rw [mul_zpow, ← Complex.ofReal_zpow,
    ← real_rpow_half_eq_sqrt_zpow j (mul_pos (neg_pos.mpr hp) hx), mul_assoc,
    show (Complex.I * (p : ℂ)) ^ j = (-Complex.I) ^ j * (-(p : ℂ)) ^ j from by
      rw [← mul_zpow]; congr 1; ring, mul_assoc ((-Complex.I) ^ j)] at hC
  exact Complex.ofReal_injective (by
    push_cast; exact mul_left_cancel₀ (zpow_ne_zero j (neg_ne_zero.mpr Complex.I_ne_zero)) hC)

/-- Negative-integer reflection link via `Complex.besselJ_neg_int` (Remark L771–773):
$z^{-j} J_{-j}(2iz) = (-1)^j z^{-j} J_j(2iz)$. -/
theorem besselJ_neg_int_eigen_eq (j : ℤ) (z : ℂ) :
    z ^ (-j) * Complex.besselJ (-j : ℤ) (2 * Complex.I * z) =
      (-1 : ℂ) ^ j * z ^ (-j) * Complex.besselJ j (2 * Complex.I * z) := by
  rw [Int.cast_neg, Complex.besselJ_neg_int]; ring

/-- Real negative-integer reflection link via `Real.besselJ_neg_int` (Remark L771–773). -/
theorem real_besselJ_neg_int_eigen_eq (j : ℤ) (p x : ℝ) :
    (-p * x) ^ ((-j : ℝ) / 2) * Real.besselJ (-j : ℤ) (2 * Real.sqrt (-p * x)) =
      (-1 : ℝ) ^ j * (-p * x) ^ ((-j : ℝ) / 2) * Real.besselJ j (2 * Real.sqrt (-p * x)) := by
  rw [Real.besselJ_neg_int]; ring

private lemma eigenSzasz_eq_regHGFun_re (j : ℤ) (p x : ℝ) :
    eigenSzasz j p x = (if 0 ≤ j then x ^ j.toNat else p ^ (-j).toNat) *
      (Complex.regularizedHGFun 0 {((max j (-j)).toNat : ℂ) + 1} ((p : ℂ) * (x : ℂ))).re := by
  let n : ℕ := (max j (-j)).toNat
  let c : ℝ := if 0 ≤ j then x ^ j.toNat else p ^ (-j).toNat
  have hs := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re ((n : ℝ) + 1)
    (p * x)).mul_left c
  simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_mul] at hs
  refine (hasSum_eigenSzasz j p x).unique (hs.congr_fun fun k ↦ ?_)
  have hgam : Real.Gamma ((n : ℝ) + 1 + (k : ℝ)) = ((n + k).factorial : ℝ) := by
    rw [show (n : ℝ) + 1 + (k : ℝ) = ((n + k : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  by_cases hj : 0 ≤ j
  · simp only [c, hj, ↓reduceIte, show (max 0 (-j)).toNat = 0 by omega,
      show (max 0 j).toNat = n by dsimp [n]; omega, show j.toNat = n by dsimp [n]; omega,
      zero_add, hgam, mul_pow, pow_add]; ring
  · simp only [c, hj, ↓reduceIte, show (max 0 (-j)).toNat = n by dsimp [n]; omega,
      show (max 0 j).toNat = 0 by omega, show (-j).toNat = n by dsimp [n]; omega,
      zero_add, hgam, mul_pow, pow_add]; ring

/-- Every eigenfunction $g_{j,p}$ is $C^\infty$-smooth on all of $\mathbb{R}$. -/
theorem contDiff_eigenSzasz (j : ℤ) (p : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (eigenSzasz j p) := by
  let b : ℂ := ((max j (-j)).toNat : ℂ) + 1
  have hre : ContDiff ℝ (⊤ : ℕ∞)
      fun x : ℝ ↦ Complex.reCLM (Complex.regularizedHGFun 0 {b} (Complex.ofRealCLM (p * x))) :=
    Complex.reCLM.contDiff.comp ((((Complex.analyticOnNhd_regularizedHGFun_zero.contDiff.of_le
      le_top).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff).comp
      (contDiff_const.mul contDiff_id))
  rw [show eigenSzasz j p = fun x : ℝ ↦ (if 0 ≤ j then x ^ j.toNat else p ^ (-j).toNat) *
      Complex.reCLM (Complex.regularizedHGFun 0 {b} (Complex.ofRealCLM (p * x))) from
    funext fun x ↦ by simpa [Complex.ofReal_mul] using eigenSzasz_eq_regHGFun_re j p x]
  by_cases hj : 0 ≤ j <;> simp only [hj, ↓reduceIte]
  · exact (contDiff_id.pow j.toNat).mul hre
  · exact contDiff_const.mul hre

private lemma diffOp2_eigenSzasz_pos_branch (j : ℤ) {a p x : ℝ} (hp : p ≠ 0) (ha : 0 < a)
    (hx : 0 < x) (c₀ : ℂ) (hc₀ : c₀ ^ 2 * (a : ℂ) = (p : ℂ)) :
    diffOp2 j (eigenSzasz j p) x = p * eigenSzasz j p x := by
  obtain ⟨h1, h2, hC_ode⟩ := diffOp2_complex_bessel_eigen_sqrt_aux j hp ha isOpen_univ
    (fun z _ ↦ (Complex.analyticAt_besselJ_int j z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦
      (Complex.analyticAt_besselJ_int j z).deriv.differentiableAt.differentiableWithinAt)
    (fun z _ ↦ Complex.sq_mul_deriv_deriv_besselJ_int_add j z) hx c₀ hc₀ (mem_univ _)
  let c : ℂ := ((Complex.I * (p : ℂ)) ^ j)⁻¹
  let L : ℂ →L[ℝ] ℝ :=
    { toFun := fun z ↦ (c * z).re, map_add' := fun a b ↦ by simp [mul_add]
      map_smul' := fun r a ↦ by simp [Complex.real_smul]; ring }
  refine (diffOp2_eigen_congr_nhds j hx ((eventually_gt_nhds hx).mono fun t ht ↦ ?_)).mpr
    (diffOp2_clm_of_complex_ode L j hx h1 h2 hC_ode)
  have hsq : (c₀ * (Real.sqrt (a * t) : ℂ)) ^ 2 = ((p * t : ℝ) : ℂ) := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (mul_pos ha ht).le]; push_cast
    rw [← mul_assoc, hc₀]
  dsimp [L, c]
  rw [besselJ_eigen_eq_eigenSzasz j hp (Or.inr ht.ne') hsq, ← mul_assoc, inv_mul_cancel₀
    (zpow_ne_zero j (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp))),
    one_mul, Complex.ofReal_re]

private lemma diffOp2_eq_deriv_of_contDiff (j : ℤ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : ℝ} (hx : 0 ≤ x) :
    diffOp2 j f x = (1 - (j : ℝ)) * deriv f x + x * iteratedDeriv 2 f x := by
  have hAt : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [diffOp2_apply, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hAt hx,
    ← iteratedDerivWithin_one,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (hAt.of_le (by norm_num)) hx,
    iteratedDeriv_one]

/-- Eigenfunction equation for `eigenSzasz` under $\mathcal{D}_j^2$: for all
$j \in \mathbb{Z}$, $p \in \mathbb{R}$, and $x \ge 0$,
$$\mathcal{D}_j^2 g_{j,p}(x) = p\, g_{j,p}(x).$$ -/
theorem diffOp2_eigenSzasz (j : ℤ) (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    diffOp2 j (eigenSzasz j p) x = p * eigenSzasz j p x := by
  by_cases hp : p = 0
  · subst hp; rw [zero_mul]
    by_cases hj : 0 ≤ j
    · have heq : eigenSzasz j 0 = fun t ↦ (j.toNat.factorial : ℝ)⁻¹ * t ^ j.toNat := by
        ext t
        rw [eigenSzasz_zero_left, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), inv_mul_eq_div]
      have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t ^ j.toNat) := contDiff_id.pow j.toNat
      rw [heq, diffOp2_eq_deriv_of_contDiff j (contDiff_const.mul hpoly) hx,
        iteratedDeriv_const_mul_field, deriv_const_mul _ (hpoly.differentiable (by simp) x)]
      have hmon := diffOp2_monomial_self hj x
      rw [diffOp2_eq_deriv_of_contDiff j hpoly hx] at hmon
      linear_combination (j.toNat.factorial : ℝ)⁻¹ * hmon
    · rw [eigenSzasz_eq_zero_of_neg_zero (not_le.mp hj), diffOp2_apply]; simp
  · have hs := contDiff_eigenSzasz j p
    have hcontL : ContinuousOn (diffOp2 j (eigenSzasz j p)) (Ici 0) := ContinuousOn.congr
      ((continuousOn_const.mul (hs.continuous_deriv (by simp)).continuousOn).add
        (continuousOn_id.mul (hs.continuous_iteratedDeriv (m := 2) (by simp)).continuousOn))
      fun t ht ↦ diffOp2_eq_deriv_of_contDiff j hs ht
    refine EqOn.of_subset_closure (fun t ht ↦ (lt_or_gt_of_ne hp).elim
      (fun h ↦ diffOp2_eigenSzasz_pos_branch j hp (neg_pos.mpr h) ht (-Complex.I)
        (by rw [neg_sq, Complex.I_sq]; push_cast; ring))
      (fun h ↦ diffOp2_eigenSzasz_pos_branch j hp h ht 1 (by simp))) hcontL
      (continuous_const.mul (continuous_eigenSzasz j p)).continuousOn
      Ioi_subset_Ici_self (by rw [closure_Ioi]) hx

end RemarkAndEigenSzasz

end Papers.arxiv_2407_21722
