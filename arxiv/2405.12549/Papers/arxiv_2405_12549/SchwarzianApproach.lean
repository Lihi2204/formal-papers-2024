module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nektarios Vlahakis, "The Schwarzian
   Approach in Sturm-Liouville Problems", arXiv:2405.12549 (v1),
   https://arxiv.org/abs/2405.12549v1, DOI: https://doi.org/10.3390/sym16060648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12549.Minimalist
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Schwarzian Approach in Sturm–Liouville Problems (Sections 3.1 & 3.2)

Formalizes **Section 3.1** (Eqs. 6–12, line 309 Möbius gauge invariance, lines 349–351 quadratic
$g'$ Riccati identity) and **Section 3.2** (Eqs. 13–17, Endnote 1 on $\sqrt{F_2}$ branches, lines
344–346 trigonometric and complex-exponential gauges, lines 347–349 phase-independence of Eq. 5) of
Vlahakis, *"The Schwarzian Approach in Sturm-Liouville Problems"* (`arXiv:2405.12549v1`,
`paper_schwarzian.tex`, lines 268–352). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_12549
open Filter Topology Set
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-! ### 1. Section 3.1: Liouville Normal Form & The Schwarzian-$g$ Approach (Eqs. 6–12) -/

/-- **Section 3.1, Eqs. 6–7**: $(pf')'+qf = 0 \iff (fs)''+\kappa^2(fs) = 0$. -/
theorem sturmLiouville_iff_liouville_oscillator_at [CharZero A] {p q s f : 𝕜 → A} {x : 𝕜}
    (hp_sq : p =ᶠ[𝓝 x] fun y ↦ s y ^ 2) (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x) (hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y)
    (hdf : DifferentiableAt 𝕜 (deriv f) x) (hs_ne : s x ≠ 0) :
    deriv (fun y ↦ p y * deriv f y) x + q x * f x = 0 ↔
      deriv (deriv (fun y ↦ f y * s y)) x + ODE.liouvilleInvariant p q x * (f x * s x) = 0 := by
  rw [ODE.liouville_normal_form_identity hp_sq hs_ev hds hf_ev hdf hs_ne]
  exact mul_eq_zero_iff_left hs_ne
private theorem hasDerivAt_cexp_const_mul [NormedAlgebra 𝕜 ℂ] (c : ℂ) {u : 𝕜 → ℂ} {du : ℂ} {x : 𝕜}
    (hu : HasDerivAt u du x) :
    HasDerivAt (fun y ↦ Complex.exp (c * u y)) (c * du * Complex.exp (c * u x)) x := by
  have hc := HasDerivAt.scomp x (Complex.hasDerivAt_exp (c * u x)) (hu.const_mul c)
  change HasDerivAt (fun y ↦ Complex.exp (c * u y)) _ x at hc; convert hc using 1
private theorem hasDerivAt_cexp_neg [NormedAlgebra 𝕜 ℂ] {u : 𝕜 → ℂ} {du : ℂ} {x : 𝕜}
    (hu : HasDerivAt u du x) : HasDerivAt (fun y ↦ (-u y).exp) (-du * (-u x).exp) x := by
  simpa [neg_one_mul] using hasDerivAt_cexp_const_mul (-1) hu
private theorem hasDerivAt_rexp_const_mul (c : ℝ) {u : ℝ → ℝ} {du x : ℝ} (hu : HasDerivAt u du x) :
    HasDerivAt (fun y ↦ Real.exp (c * u y)) (c * du * Real.exp (c * u x)) x := by
  have hc := (Real.hasDerivAt_exp (c * u x)).comp x (hu.const_mul c)
  change HasDerivAt (fun y ↦ Real.exp (c * u y)) _ x at hc; convert hc using 1; ring
private theorem add_div_ne_zero_aux {F : Type*} [Field F] {c₁ c₂ g : F} (hc₁ : c₁ ≠ 0)
    (h : c₁ * g + c₂ ≠ 0) : g + c₂ / c₁ ≠ 0 := fun h0 ↦
  h <| by rw [← (by field_simp : c₁ * (g + c₂ / c₁) = c₁ * g + c₂), h0, mul_zero]
private theorem diffAt_of_on {f : 𝕜 → A} {S : Set 𝕜} (hS : IsOpen S) (hf : DifferentiableOn 𝕜 f S) :
    ∀ x ∈ S, DifferentiableAt 𝕜 f x := fun x hx ↦ (hf x hx).differentiableAt (hS.mem_nhds hx)
private theorem diffAt_of_deriv_ne {f : 𝕜 → A} {x : 𝕜} (h : deriv f x ≠ 0) :
    DifferentiableAt 𝕜 f x := by by_contra hd; exact h (deriv_zero_of_not_differentiableAt hd)
/-- **Section 3.1, Eqs. 8–9 & line 288**: if $\{g, x\} =
2\kappa^2(x)$ with $p = s_p^2, g' = s_g^2$, then $f = (C_1 g + C_2)/(s_p s_g)$ solves Eq. 1. -/
theorem schwarzianG_sturmLiouville_and_minimalistRatio [CharZero A] (C₁ C₂ : A)
    {p q g s_p s_g : 𝕜 → A} {x : 𝕜} (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hp_sq : p =ᶠ[𝓝 x] fun y ↦ s_p y ^ 2) (hsp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s_p y)
    (hdsp : DifferentiableAt 𝕜 (deriv s_p) x) (hsp_ne : s_p x ≠ 0)
    (hsg_sq : (fun y ↦ s_g y ^ 2) =ᶠ[𝓝 x] deriv g) (hsg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s_g y)
    (hdsg : DifferentiableAt 𝕜 (deriv s_g) x) (hsg_ne : s_g x ≠ 0)
    (hsch : ODE.curveSchwarzian g x = 2 * ODE.liouvilleInvariant p q x) :
    let f : 𝕜 → A := fun y ↦ (C₁ * g y + C₂) / (s_p y * s_g y)
    HasDerivAt (fun y ↦ p y * deriv f y) (-(q x * f x)) x ∧ (C₁ ≠ 0 → C₁ * g x + C₂ ≠ 0 →
      minimalistRatio p f x = -p x * deriv (deriv g) x / (2 * deriv g x) - deriv p x / 2 +
        p x * deriv g x / (g x + C₂ / C₁)) := by
  intro f; set u : 𝕜 → A := fun y ↦ (C₁ * g y + C₂) / s_g y
  have hg_x := hg_ev.self_of_nhds; have hsp_x := hsp_ev.self_of_nhds
  have hsg_x := hsg_ev.self_of_nhds; have hsp_ne_ev := hsp_x.continuousAt.eventually_ne hsp_ne
  have hsg_ne_ev := hsg_x.continuousAt.eventually_ne hsg_ne
  have hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 u y := (hg_ev.and (hsg_ev.and hsg_ne_ev)).mono
    fun _ h ↦ ((h.1.const_mul C₁).add_const C₂).fun_div h.2.1 h.2.2
  have hdu_ev : deriv u =ᶠ[𝓝 x] fun y ↦ C₁ * s_g y - (C₁ * g y + C₂) * deriv s_g y / s_g y ^ 2 := by
    filter_upwards [hg_ev, hsg_ev, hsg_ne_ev, hsg_sq] with y hgy hsgy hne hgsq
    rw [(((hgy.hasDerivAt.const_mul C₁).add_const C₂).fun_div hsgy.hasDerivAt hne).deriv, ← hgsq]
    field_simp
  have hdu_x := ((hsg_x.const_mul C₁).fun_sub ((((hg_x.const_mul C₁).add_const C₂).fun_mul
    hdsg).fun_div (hsg_x.fun_pow 2) (pow_ne_zero 2 hsg_ne))).congr_of_eventuallyEq hdu_ev
  have hfe : f = fun y ↦ u y / s_p y := by ext y; dsimp only [f, u]; rw [div_div, mul_comm (s_p y)]
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
    hfe ▸ (hu_ev.and (hsp_ev.and hsp_ne_ev)).mono fun _ h ↦ h.1.fun_div h.2.1 h.2.2
  have hdf_ev : deriv f =ᶠ[𝓝 x] fun y ↦ (deriv u y * s_p y - u y * deriv s_p y) / s_p y ^ 2 :=
    hfe ▸ (hu_ev.and (hsp_ev.and hsp_ne_ev)).mono fun _ h ↦
      (h.1.hasDerivAt.fun_div h.2.1.hasDerivAt h.2.2).deriv
  have hdf_x := (((hdu_x.fun_mul hsp_x).fun_sub (hu_ev.self_of_nhds.fun_mul hdsp)).fun_div
    (hsp_x.fun_pow 2) (pow_ne_zero 2 hsp_ne)).congr_of_eventuallyEq hdf_ev
  have hfs_ev : (fun y ↦ f y * s_p y) =ᶠ[𝓝 x] u := hfe ▸ hsp_ne_ev.mono fun _ ↦ div_mul_cancel₀ _
  have hsl := (sturmLiouville_iff_liouville_oscillator_at hp_sq hsp_ev hdsp hf_ev hdf_x hsp_ne).mpr
    (by rw [hfs_ev.deriv.deriv_eq, hfs_ev.eq_of_nhds]
        exact ODE.hill_linear_comb_of_curveSchwarzian C₁ C₂ hg_ev hsg_sq hsg_ev hdsg hsg_ne hsch)
  refine ⟨(by linear_combination hsl : deriv (fun y ↦ p y * deriv f y) x = -(q x * f x)) ▸
    (((hsp_x.fun_pow 2).fun_mul hdf_x).congr_of_eventuallyEq (hp_sq.fun_mul .rfl)).hasDerivAt,
    fun hC₁ hlin_ne ↦ ?_⟩
  have hgr_ne := add_div_ne_zero_aux hC₁ hlin_ne
  rw [minimalistRatio_apply, hdf_ev.eq_of_nhds, hdu_ev.eq_of_nhds, hp_sq.eq_of_nhds, hp_sq.deriv_eq,
    (HasDerivAt.fun_pow hsp_x.hasDerivAt 2).deriv, hsg_sq.symm.deriv_eq,
    (HasDerivAt.fun_pow hsg_x.hasDerivAt 2).deriv, hsg_sq.symm.eq_of_nhds]
  dsimp only [f, u]; push_cast; field_simp; ring
private theorem hasDerivAt_riccati_split_aux {p q F_p E_Λ g : 𝕜 → A} {r : A} {x : 𝕜} (hp : p x ≠ 0)
    (hgr : g x + r ≠ 0) (hdFp : HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x)
    (hdE : HasDerivAt E_Λ (-2 * (F_p x / p x) * E_Λ x) x) (hdg : HasDerivAt g (E_Λ x / p x) x) :
    HasDerivAt (fun y ↦ F_p y + E_Λ y / (g y + r))
      (-((F_p x + E_Λ x / (g x + r)) ^ 2 / p x) - q x) x := by
  convert hdFp.fun_add (hdE.fun_div (hdg.add_const r) hgr) using 1; field_simp; ring
private theorem isGenSturmLiouvilleOn_of_quasi_split_aux {p q F₁ M B f : 𝕜 → A} {S : Set 𝕜}
    (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0)
    (hdf : ∀ x ∈ S, HasDerivAt f ((B x + F₁ x * f x) / p x) x)
    (hdB : ∀ x ∈ S, HasDerivAt B (-(F₁ x / p x) * B x - M x / p x * f x) x)
    (hdF₁ : ∀ x ∈ S, HasDerivAt F₁ (M x / p x - F₁ x ^ 2 / p x - q x) x) :
    IsGenSturmLiouvilleOn p q f S :=
  isGenSturmLiouvilleOn_iff.mpr fun x hx ↦ ⟨hp x hx, (hdf x hx).differentiableAt, by
    have hpf : (fun y ↦ p y * deriv f y) =ᶠ[𝓝 x] fun y ↦ B y + F₁ y * f y :=
      eventually_of_mem (hS.mem_nhds hx) fun y hy ↦ by
        have hpy := hp y hy; dsimp only; rw [(hdf y hy).deriv]; field_simp
    refine (?_ : HasDerivAt (fun y ↦ B y + F₁ y * f y) (-(q x * f x)) x).congr_of_eventuallyEq hpf
    have := hp x hx; convert (hdB x hx).fun_add ((hdF₁ x hx).fun_mul (hdf x hx)) using 1
    field_simp; ring⟩
private theorem isGenSturmLiouvilleOn_of_exp_split_aux {exp_fn : A → A}
    (hexp_add : ∀ a b, exp_fn (a + b) = exp_fn a * exp_fn b) (hexp_ne : ∀ a, exp_fn a ≠ 0)
    {p q F_p Λ g : 𝕜 → A} {S : Set 𝕜} (C₁ C₂ : A) (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0)
    (hdFp : ∀ x ∈ S, HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x)
    (hdE₁ : ∀ x ∈ S, HasDerivAt (fun y ↦ exp_fn (-Λ y)) ((-1) * (F_p x / p x) * exp_fn (-Λ x)) x)
    (hdg : ∀ x ∈ S, HasDerivAt g (exp_fn (-2 * Λ x) / p x) x) :
    let f : 𝕜 → A := fun y ↦ (C₁ * g y + C₂) / exp_fn (-Λ y)
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, C₁ ≠ 0 → C₁ * g x + C₂ ≠ 0 →
      minimalistRatio p f x = F_p x + exp_fn (-2 * Λ x) / (g x + C₂ / C₁) := by
  intro f; have hsq (z) : exp_fn (-Λ z) ^ 2 = exp_fn (-2 * Λ z) := by
    rw [sq, ← hexp_add]; congr 1; ring
  have hdf_at (y) (hy : y ∈ S) : HasDerivAt f ((C₁ * exp_fn (-Λ y) + F_p y * f y) / p y) y := by
    have hpy := hp y hy; have hEy := hexp_ne (-Λ y)
    convert ((((hsq y ▸ hdg y hy).const_mul C₁).add_const C₂).fun_div (hdE₁ y hy) hEy :
      HasDerivAt f _ y) using 1; dsimp only [f]; field_simp; ring
  refine ⟨isGenSturmLiouvilleOn_of_quasi_split_aux (M := fun _ ↦ 0) hS hp hdf_at
    (fun x hx ↦ by convert (hdE₁ x hx).const_mul C₁ using 1; ring)
    (fun x hx ↦ by simpa [zero_div, zero_sub] using hdFp x hx), fun x hx hC₁ hlin ↦ ?_⟩
  have hpx := hp x hx; have hEx := hexp_ne (-Λ x); have hgr := add_div_ne_zero_aux hC₁ hlin
  rw [minimalistRatio_apply, (hdf_at x hx).deriv, ← hsq x]; dsimp only [f]; field_simp; ring
/-- **Section 3.1, Eqs. 10–11 (complex)**. -/
theorem isMinimalistRiccatiOn_schwarzianGSplitComplex [NormedAlgebra 𝕜 ℂ] {p q F_p Λ g : 𝕜 → ℂ}
    {S : Set 𝕜} (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g S) (r : ℂ) :
    IsMinimalistRiccatiOn p q (schwarzianGSplitComplex F_p Λ g r) {x ∈ S | g x + r ≠ 0} := by
  rw [isMinimalistRiccatiOn_iff, schwarzianGSplitComplex_def]; exact fun x ⟨hx, hgr⟩ ↦
    let ⟨hp, hdFp, hdΛ, hdg⟩ := isSchwarzianGSystemComplexOn_iff.mp hsys x hx
    ⟨hp, hasDerivAt_riccati_split_aux hp hgr hdFp (hasDerivAt_cexp_const_mul (-2) hdΛ) hdg⟩
/-- **Section 3.1, Eqs. 10–11 (real)**: `schwarzianGSplitReal` solves `IsMinimalistRiccatiOn`. -/
theorem isMinimalistRiccatiOn_schwarzianGSplitReal {p q F_p Λ g : ℝ → ℝ} {S : Set ℝ}
    (hsys : IsSchwarzianGSystemRealOn p q F_p Λ g S) (r : ℝ) :
    IsMinimalistRiccatiOn p q (schwarzianGSplitReal F_p Λ g r) {x ∈ S | g x + r ≠ 0} := by
  rw [isMinimalistRiccatiOn_iff, schwarzianGSplitReal_def]; exact fun x ⟨hx, hgr⟩ ↦
    let ⟨hp, hdFp, hdΛ, hdg⟩ := isSchwarzianGSystemRealOn_iff.mp hsys x hx
    ⟨hp, hasDerivAt_riccati_split_aux hp hgr hdFp (hasDerivAt_rexp_const_mul (-2) hdΛ) hdg⟩
/-- **Section 3.1, Eq. 12 (complex)**: $f = (C_1 g + C_2)/e^{-\Lambda}$. -/
theorem isGenSturmLiouvilleOn_of_isSchwarzianGSystemComplexOn [NormedAlgebra 𝕜 ℂ]
    {p q F_p Λ g : 𝕜 → ℂ} {S : Set 𝕜} (C₁ C₂ : ℂ) (hS : IsOpen S)
    (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g S) :
    let f : 𝕜 → ℂ := fun x ↦ (C₁ * g x + C₂) / Complex.exp (-Λ x)
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, C₁ ≠ 0 → C₁ * g x + C₂ ≠ 0 →
      minimalistRatio p f x = schwarzianGSplitComplex F_p Λ g (C₂ / C₁) x := by
  have h := isSchwarzianGSystemComplexOn_iff.mp hsys; simpa [schwarzianGSplitComplex_apply] using
    isGenSturmLiouvilleOn_of_exp_split_aux Complex.exp_add Complex.exp_ne_zero C₁ C₂ hS
      (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h x hx).2.1)
      (fun x hx ↦ by simpa [neg_one_mul] using hasDerivAt_cexp_const_mul (-1) (h x hx).2.2.1)
      fun x hx ↦ (h x hx).2.2.2
/-- **Section 3.1, Eq. 12 (real)**: real counterpart on open $S$. -/
theorem isGenSturmLiouvilleOn_of_isSchwarzianGSystemRealOn {p q F_p Λ g : ℝ → ℝ} {S : Set ℝ}
    (C₁ C₂ : ℝ) (hS : IsOpen S) (hsys : IsSchwarzianGSystemRealOn p q F_p Λ g S) :
    let f : ℝ → ℝ := fun x ↦ (C₁ * g x + C₂) / Real.exp (-Λ x)
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, C₁ ≠ 0 → C₁ * g x + C₂ ≠ 0 →
      minimalistRatio p f x = schwarzianGSplitReal F_p Λ g (C₂ / C₁) x := by
  have h := isSchwarzianGSystemRealOn_iff.mp hsys; simpa [schwarzianGSplitReal_apply] using
    isGenSturmLiouvilleOn_of_exp_split_aux Real.exp_add Real.exp_ne_zero C₁ C₂ hS
      (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h x hx).2.1)
      (fun x hx ↦ by simpa [neg_one_mul] using hasDerivAt_rexp_const_mul (-1) (h x hx).2.2.1)
      fun x hx ↦ (h x hx).2.2.2
private theorem hasDerivAt_fp_iff_curveSchwarzian_aux [CharZero A] {p q ψ F₁ : 𝕜 → A} {R : A}
    {x : 𝕜} (hF₁ : F₁ = fun y ↦ -p y * deriv (deriv ψ) y / (2 * deriv ψ y) - deriv p y / 2)
    (hp : p x ≠ 0) (hdψ_ne : deriv ψ x ≠ 0) (hp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 p y)
    (hdp : DifferentiableAt 𝕜 (deriv p) x) (hdψ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv ψ) y)
    (hddψ : DifferentiableAt 𝕜 (deriv (deriv ψ)) x) :
    ODE.curveSchwarzian ψ x + 2 * R / p x ^ 2 = 2 * ODE.liouvilleInvariant p q x ↔
      HasDerivAt F₁ (R / p x - F₁ x ^ 2 / p x - q x) x := by
  have hp_x := hp_ev.self_of_nhds; have hdψ_x := hdψ_ev.self_of_nhds
  have hdF₁ : DifferentiableAt 𝕜 F₁ x := hF₁ ▸ (((hp_x.fun_neg.fun_mul hddψ).fun_div
    (hdψ_x.const_mul 2) (mul_ne_zero two_ne_zero hdψ_ne))).fun_sub (hdp.div_const 2)
  have hq_ev : (fun y ↦ deriv (deriv ψ) y / deriv ψ y) =ᶠ[𝓝 x]
      fun y ↦ -(2 * F₁ y / p y) - 2 * (deriv p y / (2 * p y)) := by
    filter_upwards [hp_x.continuousAt.eventually_ne hp, hdψ_x.continuousAt.eventually_ne hdψ_ne]
      with y hpy hdψy; rw [hF₁]; dsimp only; field_simp; ring
  have hd_u := hdp.fun_div (hp_x.const_mul 2) (mul_ne_zero two_ne_zero hp)
  rw [ODE.curveSchwarzian_eq_preSchwarzian hdψ_x hddψ hdψ_ne, hq_ev.deriv_eq, hq_ev.eq_of_nhds,
    ODE.liouvilleInvariant_apply, (((hdF₁.hasDerivAt.const_mul 2).fun_div hp_x.hasDerivAt
      hp).fun_neg.fun_sub (hd_u.hasDerivAt.const_mul 2)).deriv]
  exact ⟨fun h ↦ (by field_simp [hp] at h ⊢; linear_combination -h / 4 :
      deriv F₁ x = R / p x - F₁ x ^ 2 / p x - q x) ▸ hdF₁.hasDerivAt,
    fun h ↦ by rw [h.deriv]; field_simp [hp]; ring⟩
private theorem curveSchwarzian_of_first_order_aux [CharZero A] {p q F₁ R E ψ : 𝕜 → A} {S : Set 𝕜}
    {x : 𝕜} (hS : IsOpen S) (hx : x ∈ S) (hp_sys : ∀ y ∈ S, p y ≠ 0) (hE_x : E x ≠ 0)
    (hdF₁ : HasDerivAt F₁ (R x / p x - F₁ x ^ 2 / p x - q x) x)
    (hdE : ∀ y ∈ S, HasDerivAt E (-2 * (F₁ y / p y) * E y) y)
    (hdψ : ∀ y ∈ S, HasDerivAt ψ (E y / p y) y) (hp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 p y)
    (hdp : DifferentiableAt 𝕜 (deriv p) x) :
    E x = p x * deriv ψ x ∧ F₁ x = -p x * deriv (deriv ψ) x / (2 * deriv ψ x) - deriv p x / 2 ∧
      ODE.curveSchwarzian ψ x + 2 * R x / p x ^ 2 = 2 * ODE.liouvilleInvariant p q x := by
  have hp_x := hp_ev.self_of_nhds; have hpx := hp_sys x hx; have hnh := hS.mem_nhds hx
  have hdψ_ev : deriv ψ =ᶠ[𝓝 x] fun y ↦ E y / p y :=
    eventually_of_mem hnh fun y hy ↦ (hdψ y hy).deriv
  have hdψ_ne : deriv ψ x ≠ 0 := hdψ_ev.eq_of_nhds ▸ div_ne_zero hE_x hpx
  have hddψ_ev : deriv (deriv ψ) =ᶠ[𝓝 x] fun y ↦ -(2 * F₁ y + deriv p y) * E y / p y ^ 2 :=
    hdψ_ev.deriv.trans <| ((eventually_of_mem hnh hp_sys).and
      ((eventually_of_mem hnh hdE).and hp_ev)).mono fun y ⟨hpy_ne, hdEy, hpy⟩ ↦ by
        dsimp only; rw [(hdEy.fun_div hpy.hasDerivAt hpy_ne).deriv]; field_simp; ring
  have hF₁_ev : F₁ =ᶠ[𝓝 x] fun y ↦ -p y * deriv (deriv ψ) y / (2 * deriv ψ y) - deriv p y / 2 := by
    filter_upwards [hnh, hdψ_ev, hddψ_ev, (hdE x hx).continuousAt.eventually_ne hE_x]
      with y hy h1 h2 hEy; have hpy_ne := hp_sys y hy; rw [h1, h2]; field_simp; ring
  have hdψ_d_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv ψ) y :=
    ((eventually_of_mem hnh fun y hy ↦ hy).and hp_ev).mono fun y ⟨hy, hpy⟩ ↦
      ((hdE y hy).differentiableAt.fun_div hpy (hp_sys y hy)).congr_of_eventuallyEq
        (eventually_of_mem (hS.mem_nhds hy) fun z hz ↦ (hdψ z hz).deriv)
  have hddψ_d := (((((hdF₁.differentiableAt.const_mul 2).fun_add hdp).fun_neg.fun_mul
    (hdE x hx).differentiableAt).fun_div (hp_x.fun_pow 2)
      (pow_ne_zero 2 hpx))).congr_of_eventuallyEq hddψ_ev
  refine ⟨by rw [(hdψ x hx).deriv]; field_simp, hF₁_ev.eq_of_nhds,
    (hasDerivAt_fp_iff_curveSchwarzian_aux rfl hpx hdψ_ne hp_ev hdp hdψ_d_ev hddψ_d).mpr ?_⟩
  have hdF₁' := hdF₁.congr_of_eventuallyEq hF₁_ev.symm; rwa [hF₁_ev.eq_of_nhds] at hdF₁'
private theorem isSchwarzianGSystem_of_curveSchwarzian_aux [CharZero A] {exp_fn : A → A}
    (hexp_ne : ∀ z, exp_fn z ≠ 0) {p q Λ g : 𝕜 → A} {S : Set 𝕜} (hS : IsOpen S)
    (hp : ∀ x ∈ S, p x ≠ 0) (hp_d : DifferentiableOn 𝕜 p S) (hdp_d : DifferentiableOn 𝕜 (deriv p) S)
    (hdg_d : DifferentiableOn 𝕜 (deriv g) S) (hddg_d : DifferentiableOn 𝕜 (deriv (deriv g)) S)
    (hΛ_d : DifferentiableOn 𝕜 Λ S) (hd_exp : ∀ x ∈ S,
      HasDerivAt (fun y ↦ exp_fn (-2 * Λ y)) (-2 * deriv Λ x * exp_fn (-2 * Λ x)) x)
    (hexp : ∀ x ∈ S, exp_fn (-2 * Λ x) = p x * deriv g x)
    (hsch : ∀ x ∈ S, ODE.curveSchwarzian g x = 2 * ODE.liouvilleInvariant p q x) :
    let F_p : 𝕜 → A := fun x ↦ -p x * deriv (deriv g) x / (2 * deriv g x) - deriv p x / 2
    ∀ x ∈ S, p x ≠ 0 ∧ HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
      HasDerivAt Λ (F_p x / p x) x ∧ HasDerivAt g (exp_fn (-2 * Λ x) / p x) x := by
  intro F_p x hx; have hpx := hp x hx; have hnh := hS.mem_nhds hx
  have hdg_ne : deriv g x ≠ 0 := fun h0 ↦ hexp_ne (-2 * Λ x) (by rw [hexp x hx, h0, mul_zero])
  have hdFp := (hasDerivAt_fp_iff_curveSchwarzian_aux (F₁ := F_p) (q := q) (R := 0) rfl hpx hdg_ne
    (eventually_of_mem hnh (diffAt_of_on hS hp_d)) (diffAt_of_on hS hdp_d x hx)
    (eventually_of_mem hnh (diffAt_of_on hS hdg_d)) (diffAt_of_on hS hddg_d x hx)).mp
    (by simpa using hsch x hx)
  have heq := (((diffAt_of_on hS hp_d x hx).hasDerivAt.fun_mul
    (diffAt_of_on hS hdg_d x hx).hasDerivAt).congr_of_eventuallyEq
    (eventually_of_mem hnh hexp)).unique (hd_exp x hx)
  refine ⟨hpx, by convert hdFp using 1; ring, (by
      rw [hexp x hx] at heq; dsimp only [F_p]; field_simp [hpx, hdg_ne] at heq ⊢
      linear_combination heq : deriv Λ x = F_p x / p x) ▸ (diffAt_of_on hS hΛ_d x hx).hasDerivAt,
    (by rw [hexp x hx]; field_simp : deriv g x = exp_fn (-2 * Λ x) / p x) ▸
      (diffAt_of_deriv_ne hdg_ne).hasDerivAt⟩
/-- **Section 3.1, lines 295–302 (`\label{eqgappr}` $\Rightarrow$ Eq. 11, complex)**. -/
theorem isSchwarzianGSystemComplexOn_of_curveSchwarzian [NormedAlgebra 𝕜 ℂ] {p q Λ g : 𝕜 → ℂ}
    {S : Set 𝕜} (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0) (hp_d : DifferentiableOn 𝕜 p S)
    (hdp_d : DifferentiableOn 𝕜 (deriv p) S) (hdg_d : DifferentiableOn 𝕜 (deriv g) S)
    (hddg_d : DifferentiableOn 𝕜 (deriv (deriv g)) S) (hΛ_d : DifferentiableOn 𝕜 Λ S)
    (hexp : ∀ x ∈ S, Complex.exp (-2 * Λ x) = p x * deriv g x)
    (hsch : ∀ x ∈ S, ODE.curveSchwarzian g x = 2 * ODE.liouvilleInvariant p q x) :
    IsSchwarzianGSystemComplexOn p q
      (fun x ↦ -p x * deriv (deriv g) x / (2 * deriv g x) - deriv p x / 2) Λ g S :=
  isSchwarzianGSystemComplexOn_iff.mpr <| isSchwarzianGSystem_of_curveSchwarzian_aux
    Complex.exp_ne_zero hS hp hp_d hdp_d hdg_d hddg_d hΛ_d
    (fun x hx ↦ hasDerivAt_cexp_const_mul (-2) (diffAt_of_on hS hΛ_d x hx).hasDerivAt) hexp hsch
/-- **Section 3.1, lines 295–302 (`\label{eqgappr}` $\Rightarrow$ Eq. 11, real)**. -/
theorem isSchwarzianGSystemRealOn_of_schwarzian {p q Λ g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hp : ∀ x ∈ S, p x ≠ 0) (hp_d : DifferentiableOn ℝ p S) (hdp_d : DifferentiableOn ℝ (deriv p) S)
    (hdg_d : DifferentiableOn ℝ (deriv g) S) (hddg_d : DifferentiableOn ℝ (deriv (deriv g)) S)
    (hΛ_d : DifferentiableOn ℝ Λ S) (hexp : ∀ x ∈ S, Real.exp (-2 * Λ x) = p x * deriv g x)
    (hsch : ∀ x ∈ S, Dynamics.schwarzian g x = 2 * ODE.liouvilleInvariant p q x) :
    IsSchwarzianGSystemRealOn p q
      (fun x ↦ -p x * deriv (deriv g) x / (2 * deriv g x) - deriv p x / 2) Λ g S :=
  isSchwarzianGSystemRealOn_iff.mpr <| isSchwarzianGSystem_of_curveSchwarzian_aux
    Real.exp_ne_zero hS hp hp_d hdp_d hdg_d hddg_d hΛ_d
    (fun x hx ↦ hasDerivAt_rexp_const_mul (-2) (diffAt_of_on hS hΛ_d x hx).hasDerivAt) hexp
    fun x hx ↦ by simpa [ODE.curveSchwarzian_self_eq] using hsch x hx
/-- **Section 3.1, converse Eq. 11 $\Rightarrow$ Eq. 9 (complex)**. -/
theorem schwarzianGSystemComplex_fp_and_curveSchwarzian [NormedAlgebra 𝕜 ℂ] {p q F_p Λ g : 𝕜 → ℂ}
    {S : Set 𝕜} {x : 𝕜} (hS : IsOpen S) (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g S)
    (hx : x ∈ S) (hp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 p y)
    (hdp : DifferentiableAt 𝕜 (deriv p) x) :
    F_p x = -p x * deriv (deriv g) x / (2 * deriv g x) - deriv p x / 2 ∧
      ODE.curveSchwarzian g x = 2 * ODE.liouvilleInvariant p q x := by
  have hs := isSchwarzianGSystemComplexOn_iff.mp hsys
  have h := curveSchwarzian_of_first_order_aux (R := fun _ ↦ 0)
    (E := fun y ↦ Complex.exp (-2 * Λ y)) hS hx (fun y hy ↦ (hs y hy).1) (Complex.exp_ne_zero _)
    (by simpa [zero_div, zero_sub] using (hs x hx).2.1)
    (fun y hy ↦ hasDerivAt_cexp_const_mul (-2) (hs y hy).2.2.1) (fun y hy ↦ (hs y hy).2.2.2) hp_ev
    hdp; exact ⟨h.2.1, by simpa using h.2.2⟩
/-- **Section 3.1, converse Eq. 11 $\Rightarrow$ Eq. 9 (real)**. -/
theorem schwarzianGSystemReal_fp_and_schwarzian {p q F_p Λ g : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : IsOpen S) (hsys : IsSchwarzianGSystemRealOn p q F_p Λ g S) (hx : x ∈ S)
    (hp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y) (hdp : DifferentiableAt ℝ (deriv p) x) :
    F_p x = -p x * deriv (deriv g) x / (2 * deriv g x) - deriv p x / 2 ∧
      Dynamics.schwarzian g x = 2 * ODE.liouvilleInvariant p q x := by
  rw [← ODE.curveSchwarzian_self_eq]; have hs := isSchwarzianGSystemRealOn_iff.mp hsys
  have h := curveSchwarzian_of_first_order_aux (R := fun _ ↦ 0) (E := fun y ↦ Real.exp (-2 * Λ y))
    hS hx (fun y hy ↦ (hs y hy).1) (Real.exp_ne_zero _)
    (by simpa [zero_div, zero_sub] using (hs x hx).2.1)
    (fun y hy ↦ hasDerivAt_rexp_const_mul (-2) (hs y hy).2.2.1) (fun y hy ↦ (hs y hy).2.2.2) hp_ev
    hdp; exact ⟨h.2.1, by simpa using h.2.2⟩
private theorem quad_deriv_alg_aux {F : Type*} [Field F] (p q Fp dFp dΛ E G dg : F) (hp : p ≠ 0)
    (hG : G ≠ 0) (hE : E ≠ 0) : dFp + (-2 * dΛ * E * G - E * dg) / G ^ 2 = -((Fp + E / G) ^ 2 / p) -
      q ↔ dg = E / p + (-2 * dΛ + 2 * Fp / p) * G + (q + dFp + Fp ^ 2 / p) * G ^ 2 / E := by
  constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination -h
/-- **Section 3.2, lines 349–351 quadratic $g'$ Riccati equivalence (complex)**. -/
theorem schwarzianGSplitComplex_riccati_iff_quad_deriv [NormedAlgebra 𝕜 ℂ] {p q F_p Λ g : 𝕜 → ℂ}
    {r : ℂ} {x : 𝕜} (hp : p x ≠ 0) (hgr : g x + r ≠ 0) (hdFp : DifferentiableAt 𝕜 F_p x)
    (hdΛ : DifferentiableAt 𝕜 Λ x) (hdg : DifferentiableAt 𝕜 g x) :
    (HasDerivAt (schwarzianGSplitComplex F_p Λ g r)
        (-(schwarzianGSplitComplex F_p Λ g r x ^ 2 / p x) - q x) x ↔
      HasDerivAt g (Complex.exp (-2 * Λ x) / p x + (-2 * deriv Λ x + 2 * F_p x / p x) * (g x + r) +
        (q x + deriv F_p x + F_p x ^ 2 / p x) * (g x + r) ^ 2 / Complex.exp (-2 * Λ x)) x) ∧
      ((-2 * deriv Λ x + 2 * F_p x / p x = 0 ∧ q x + deriv F_p x + F_p x ^ 2 / p x = 0) ↔
        deriv Λ x = F_p x / p x ∧ deriv F_p x = -(F_p x ^ 2 / p x) - q x) := by
  rw [schwarzianGSplitComplex_def]; have hdF := hdFp.hasDerivAt.fun_add
    ((hasDerivAt_cexp_const_mul (-2) hdΛ.hasDerivAt).fun_div (hdg.hasDerivAt.add_const r) hgr)
  have halg := quad_deriv_alg_aux (p x) (q x) (F_p x) (deriv F_p x) (deriv Λ x)
    (Complex.exp (-2 * Λ x)) (g x + r) (deriv g x) hp hgr (Complex.exp_ne_zero (-2 * Λ x))
  exact ⟨⟨fun h ↦ halg.mp (hdF.unique h) ▸ hdg.hasDerivAt,
      fun h ↦ halg.mpr (hdg.hasDerivAt.unique h) ▸ hdF⟩,
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -h1 / 2, by linear_combination h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination -2 * h1, by linear_combination h2⟩⟩⟩
/-- **Section 3.2, lines 349–351 quadratic $g'$ Riccati equivalence (real)**. -/
theorem schwarzianGSplitReal_riccati_iff_quad_deriv {p q F_p Λ g : ℝ → ℝ} {r x : ℝ} (hp : p x ≠ 0)
    (hgr : g x + r ≠ 0) (hdFp : DifferentiableAt ℝ F_p x) (hdΛ : DifferentiableAt ℝ Λ x)
    (hdg : DifferentiableAt ℝ g x) :
    HasDerivAt (schwarzianGSplitReal F_p Λ g r)
        (-(schwarzianGSplitReal F_p Λ g r x ^ 2 / p x) - q x) x ↔
      HasDerivAt g (Real.exp (-2 * Λ x) / p x + (-2 * deriv Λ x + 2 * F_p x / p x) * (g x + r) +
        (q x + deriv F_p x + F_p x ^ 2 / p x) * (g x + r) ^ 2 / Real.exp (-2 * Λ x)) x := by
  rw [schwarzianGSplitReal_def]; have hdF := hdFp.hasDerivAt.fun_add
    ((hasDerivAt_rexp_const_mul (-2) hdΛ.hasDerivAt).fun_div (hdg.hasDerivAt.add_const r) hgr)
  have halg := quad_deriv_alg_aux (p x) (q x) (F_p x) (deriv F_p x) (deriv Λ x)
    (Real.exp (-2 * Λ x)) (g x + r) (deriv g x) hp hgr (Real.exp_ne_zero (-2 * Λ x))
  exact ⟨fun h ↦ halg.mp (hdF.unique h) ▸ hdg.hasDerivAt,
    fun h ↦ halg.mpr (hdg.hasDerivAt.unique h) ▸ hdF⟩
/-- **Section 3.1, line 309 Möbius initial-condition gauge invariance**: for $a d - b c = 1$ with
$c g + d \ne 0$ on open $S$, $(\tilde F_p, \tilde\Lambda, \tilde g)$ preserves Eqs. 10–12. -/
theorem isSchwarzianGSystemComplexOn_moebius_gauge [NormedAlgebra 𝕜 ℂ] {p q F_p Λ Λ_t g : 𝕜 → ℂ}
    {S : Set 𝕜} {a b c d : ℂ} (hS : IsOpen S) (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g S)
    (hdet : a * d - b * c = 1) (hden : ∀ x ∈ S, c * g x + d ≠ 0)
    (hdΛ_t : ∀ x ∈ S, DifferentiableAt 𝕜 Λ_t x)
    (hexp : ∀ x ∈ S, Complex.exp (-Λ_t x) = Complex.exp (-Λ x) / (c * g x + d)) :
    let F_t : 𝕜 → ℂ := fun x ↦ F_p x + c * Complex.exp (-2 * Λ x) / (c * g x + d)
    let g_t : 𝕜 → ℂ := fun x ↦ (a * g x + b) / (c * g x + d)
    IsSchwarzianGSystemComplexOn p q F_t Λ_t g_t S ∧
      (∀ C₁ C₂ : ℂ, ∀ x ∈ S, ((d * C₁ - c * C₂) * g_t x + (a * C₂ - b * C₁)) /
        Complex.exp (-Λ_t x) = (C₁ * g x + C₂) / Complex.exp (-Λ x)) ∧
      (∀ r : ℂ, ∀ x ∈ S, g x + r ≠ 0 → d - c * r ≠ 0 →
        schwarzianGSplitComplex F_t Λ_t g_t ((a * r - b) / (d - c * r)) x =
          schwarzianGSplitComplex F_p Λ g r x) := by
  intro F_t g_t; have hsq (z : ℂ) : (-2 * z).exp = (-z).exp ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp2 (x) (hx : x ∈ S) : (-2 * Λ_t x).exp = (-2 * Λ x).exp / (c * g x + d) ^ 2 := by
    rw [hsq, hexp x hx, div_pow, ← hsq]
  refine ⟨isSchwarzianGSystemComplexOn_iff.mpr fun x hx ↦ ?_, fun C₁ C₂ x hx ↦ ?_,
    fun r x hx hgr hdr ↦ ?_⟩
  · obtain ⟨hp, hdFp, hdΛ, hdg⟩ := isSchwarzianGSystemComplexOn_iff.mp hsys x hx
    have hden_x := hden x hx
    have hdFt : HasDerivAt F_t (-(F_t x ^ 2 / p x) - q x) x := by
      convert hdFp.fun_add (((hasDerivAt_cexp_const_mul (-2) hdΛ).const_mul c).fun_div
        ((hdg.const_mul c).add_const d) hden_x) using 1; dsimp only [F_t]; field_simp; ring
    have heq := (((hasDerivAt_cexp_neg hdΛ).fun_div ((hdg.const_mul c).add_const d)
      hden_x).congr_of_eventuallyEq (eventually_of_mem (hS.mem_nhds hx) hexp)).unique
      (hasDerivAt_cexp_neg (hdΛ_t x hx).hasDerivAt)
    have hd_eq : deriv Λ_t x = F_t x / p x := by
      dsimp only [F_t]; rw [hexp x hx, hsq] at heq; rw [hsq]
      field_simp [hden_x, hp] at heq ⊢; linear_combination heq
    refine ⟨hp, hdFt, hd_eq ▸ (hdΛ_t x hx).hasDerivAt, ?_⟩
    convert (((hdg.const_mul a).add_const b).fun_div ((hdg.const_mul c).add_const d) hden_x :
      HasDerivAt g_t _ x) using 1
    rw [hexp2 x hx]; field_simp [hden_x, hp]; linear_combination -hdet
  · have hden_x := hden x hx; rw [hexp x hx]; dsimp only [g_t]; field_simp [hden_x]
    linear_combination (C₁ * g x + C₂) * hdet
  · have hden_x := hden x hx; have hp_ne := mul_ne_zero hden_x hdr
    have hgt_r : g_t x + (a * r - b) / (d - c * r) = (g x + r) / ((c * g x + d) * (d - c * r)) := by
      dsimp only [g_t]; rw [div_add_div _ _ hden_x hdr, div_eq_div_iff hp_ne hp_ne]
      linear_combination (g x + r) * hdet * ((c * g x + d) * (d - c * r))
    rw [schwarzianGSplitComplex_apply, schwarzianGSplitComplex_apply, hexp2 x hx, hgt_r]
    dsimp only [F_t]; field_simp [hden_x, hdr, hgr]; ring

/-! ### 2. Section 3.2: The Schwarzian-$\Phi$ Approach & Gauge Equivalences (Eqs. 13–17) -/

/-- **Section 3.2, Eq. 14 cocycle identity (complex)** (`\label{eqPhiappr}`, lines 315–321). -/
theorem curveSchwarzian_tan_half_add_complex [NormedAlgebra 𝕜 ℂ] {Φ : 𝕜 → ℂ} {C : ℂ} {x : 𝕜}
    (hcos : Complex.cos ((Φ x + C) / 2) ≠ 0) (hΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 Φ y)
    (hdΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv Φ) y)
    (hddΦ : DifferentiableAt 𝕜 (deriv (deriv Φ)) x) :
    ODE.curveSchwarzian (fun y ↦ Complex.tan ((Φ y + C) / 2)) x =
      ODE.curveSchwarzian Φ x + (1 / 2 : ℂ) * deriv Φ x ^ 2 := by
  have hl : AnalyticAt ℂ (fun w : ℂ ↦ (w + C) / 2) (Φ x) :=
    (analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero
  have hT_an : AnalyticAt ℂ (fun w ↦ Complex.tan ((w + C) / 2)) (Φ x) := by
    simp only [Complex.tan_eq_sin_div_cos]
    exact (Complex.analyticAt_sin.comp hl).div (Complex.analyticAt_cos.comp hl) hcos
  have ht := (Complex.hasDerivAt_tan hcos).comp (Φ x) (((hasDerivAt_id _).add_const C).div_const 2)
  change HasDerivAt (fun w ↦ Complex.tan ((w + C) / 2)) _ (Φ x) at ht
  have hT_d := ht.deriv ▸ mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero 2 hcos)) (by norm_num)
  change ODE.curveSchwarzian ((fun w ↦ Complex.tan ((w + C) / 2)) ∘ Φ) x = _
  rw [ODE.curveSchwarzian_comp_analytic hT_an hT_d hΦ_ev hdΦ_ev hddΦ, ← ODE.curveSchwarzian_self_eq,
    ODE.curveSchwarzian_complex_eq, ODE.schwarzian_tan_half_complex C (Φ x) hcos]; ring
/-- **Section 3.2, Eq. 14 cocycle identity (real)**. -/
theorem schwarzian_tan_half_add_real {Φ : ℝ → ℝ} {C x : ℝ} (hcos : Real.cos ((Φ x + C) / 2) ≠ 0)
    (hΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y)
    (hdΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv Φ) y)
    (hddΦ : DifferentiableAt ℝ (deriv (deriv Φ)) x) :
    Dynamics.schwarzian (fun y ↦ Real.tan ((Φ y + C) / 2)) x =
      Dynamics.schwarzian Φ x + (1 / 2 : ℝ) * deriv Φ x ^ 2 := by
  have hl : AnalyticAt ℝ (fun w : ℝ ↦ (w + C) / 2) (Φ x) :=
    (analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero
  have hT_an : AnalyticAt ℝ (fun w ↦ Real.tan ((w + C) / 2)) (Φ x) := by
    simp only [Real.tan_eq_sin_div_cos]
    exact (Real.analyticAt_sin.comp hl).div (Real.analyticAt_cos.comp hl) hcos
  have htan := (Real.hasDerivAt_tan hcos).comp (Φ x) (((hasDerivAt_id _).add_const C).div_const 2)
  change HasDerivAt (fun w ↦ Real.tan ((w + C) / 2)) _ (Φ x) at htan
  have hT_d := htan.deriv ▸ mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero 2 hcos)) (by norm_num)
  rw [← ODE.curveSchwarzian_self_eq, ← ODE.curveSchwarzian_self_eq Φ]
  change ODE.curveSchwarzian ((fun w ↦ Real.tan ((w + C) / 2)) ∘ Φ) x = _
  rw [ODE.curveSchwarzian_comp_analytic hT_an hT_d hΦ_ev hdΦ_ev hddΦ,
    ODE.schwarzian_tan_half_real C (Φ x) hcos]; ring
/-- **Section 3.2, Eqs. 15–16 (complex)**. -/
theorem isMinimalistRiccatiOn_schwarzianPhiSplitComplex [NormedAlgebra 𝕜 ℂ] {p q F₁ F₂ Φ : 𝕜 → ℂ}
    {S : Set 𝕜} (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (C : ℂ) :
    IsMinimalistRiccatiOn p q (schwarzianPhiSplitComplex F₁ F₂ Φ C)
      {x ∈ S | Complex.sin ((Φ x + C) / 2) ≠ 0} := by
  rw [isMinimalistRiccatiOn_iff, schwarzianPhiSplitComplex_def]; rintro x ⟨hx, hsin⟩
  obtain ⟨hp, hdF₁, hdF₂, hdΦ⟩ := isSchwarzianPhiSystemOn_iff.mp hsys x hx
  have hc := HasDerivAt.scomp x (hasDerivAt_complex_cot hsin) ((hdΦ.add_const C).div_const 2)
  change HasDerivAt (fun y ↦ Complex.cot ((Φ y + C) / 2)) _ x at hc; refine ⟨hp, ?_⟩
  convert hdF₁.fun_add (hdF₂.fun_mul hc) using 1
  simp only [Complex.cot_eq_cos_div_sin, smul_eq_mul]; field_simp
  linear_combination -(F₂ x ^ 2) * Complex.cos_sq_add_sin_sq ((Φ x + C) / 2)
/-- **Section 3.2, Eqs. 15–16 (real)**: `schwarzianPhiSplitReal` solves Riccati. -/
theorem isMinimalistRiccatiOn_schwarzianPhiSplitReal {p q F₁ F₂ Φ : ℝ → ℝ} {S : Set ℝ}
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (C : ℝ) :
    IsMinimalistRiccatiOn p q (schwarzianPhiSplitReal F₁ F₂ Φ C)
      {x ∈ S | Real.sin ((Φ x + C) / 2) ≠ 0} := by
  rw [isMinimalistRiccatiOn_iff, schwarzianPhiSplitReal_def]; rintro x ⟨hx, hsin⟩
  obtain ⟨hp, hdF₁, hdF₂, hdΦ⟩ := isSchwarzianPhiSystemOn_iff.mp hsys x hx
  have hc := (hasDerivAt_real_cot hsin).comp x ((hdΦ.add_const C).div_const 2)
  change HasDerivAt (fun y ↦ Real.cot ((Φ y + C) / 2)) _ x at hc; refine ⟨hp, ?_⟩
  convert hdF₁.fun_add (hdF₂.fun_mul hc) using 1; simp only [Real.cot_eq_cos_div_sin]; field_simp
  linear_combination -(F₂ x ^ 2) * Real.cos_sq_add_sin_sq ((Φ x + C) / 2)
private theorem isGenSturmLiouvilleOn_of_phi_branch_aux [CharZero A] {S_fn C_fn K_fn : A → A}
    {c : A} (hc0 : c ≠ 0) (hdS : ∀ w, HasDerivAt S_fn (C_fn w) w)
    (hdC : ∀ w, HasDerivAt C_fn (-S_fn w) w) (hK : ∀ w, K_fn w = C_fn w / S_fn w)
    {p q F₁ F₂ Φ s₂ : 𝕜 → A} {S : Set 𝕜} (D C : A) (hS : IsOpen S)
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (hs₂_diff : ∀ x ∈ S, DifferentiableAt 𝕜 s₂ x)
    (hs₂_sq : ∀ x ∈ S, s₂ x ^ 2 = c * F₂ x) (hs₂_ne : ∀ x ∈ S, s₂ x ≠ 0) :
    let f : 𝕜 → A := fun x ↦ D * S_fn ((Φ x + C) / 2) / s₂ x
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, D ≠ 0 → S_fn ((Φ x + C) / 2) ≠ 0 →
      minimalistRatio p f x = F₁ x + F₂ x * K_fn ((Φ x + C) / 2) := by
  intro f; have hs := isSchwarzianPhiSystemOn_iff.mp hsys
  have hF₂ (y) (hy : y ∈ S) : F₂ y = s₂ y ^ 2 / c := by rw [hs₂_sq _ hy, mul_div_cancel_left₀ _ hc0]
  have hds₂ (y) (hy : y ∈ S) : HasDerivAt s₂ (-(F₁ y * s₂ y / p y)) y := by
    have hpy := (hs y hy).1; have hsne := hs₂_ne y hy
    have hlhs : HasDerivAt (fun z ↦ s₂ z ^ 2) (2 * s₂ y * deriv s₂ y) y := by
      convert HasDerivAt.fun_pow (hs₂_diff y hy).hasDerivAt 2 using 1; push_cast; ring
    have heq := (((hs y hy).2.2.1.const_mul c).congr_of_eventuallyEq
      (eventually_of_mem (hS.mem_nhds hy) hs₂_sq)).unique hlhs
    rw [hF₂ y hy] at heq; exact (by field_simp at heq ⊢; linear_combination -heq :
      deriv s₂ y = -(F₁ y * s₂ y / p y)) ▸ (hs₂_diff y hy).hasDerivAt
  have hhalf (y) (hy : y ∈ S) : HasDerivAt (fun z ↦ (Φ z + C) / 2) (s₂ y ^ 2 / (c * p y)) y := by
    convert ((hs y hy).2.2.2.add_const C).div_const 2 using 1; rw [hs₂_sq y hy]; field_simp [hc0]
  have hdf_at (y) (hy : y ∈ S) : HasDerivAt f
      ((D / c * s₂ y * C_fn ((Φ y + C) / 2) + F₁ y * f y) / p y) y := by
    have hpy := (hs y hy).1; have hsne := hs₂_ne y hy
    have hc := HasDerivAt.scomp y (hdS ((Φ y + C) / 2)) (hhalf y hy)
    change HasDerivAt (fun z ↦ S_fn ((Φ z + C) / 2)) _ y at hc
    convert ((hc.const_mul D).fun_div (hds₂ y hy) hsne : HasDerivAt f _ y) using 1
    dsimp only [f]; rw [smul_eq_mul]; field_simp; ring
  refine ⟨isGenSturmLiouvilleOn_of_quasi_split_aux (M := fun y ↦ F₂ y ^ 2) hS
    (fun x hx ↦ (hs x hx).1) hdf_at (fun x hx ↦ by
      have hpx := (hs x hx).1; have hsne := hs₂_ne x hx
      have hc := HasDerivAt.scomp x (hdC ((Φ x + C) / 2)) (hhalf x hx)
      change HasDerivAt (fun y ↦ C_fn ((Φ y + C) / 2)) _ x at hc
      convert ((hds₂ x hx).const_mul (D / c)).fun_mul hc using 1
      dsimp only [f]; rw [smul_eq_mul, hF₂ x hx]; field_simp; ring)
    (fun x hx ↦ (hs x hx).2.1), fun x hx hD hsin ↦ ?_⟩
  have hpx := (hs x hx).1; have hsne := hs₂_ne x hx
  rw [minimalistRatio_apply, (hdf_at x hx).deriv, hF₂ x hx, hK]; dsimp only [f]; field_simp; ring
/-- **Section 3.2, Eq. 17 & Endnote 1 (complex)** (`\label{eqforbPhiF2}`, branch $s_2^2 = F_2$). -/
theorem isGenSturmLiouvilleOn_of_isSchwarzianPhiSystemComplex [NormedAlgebra 𝕜 ℂ]
    {p q F₁ F₂ Φ s₂ : 𝕜 → ℂ} {S : Set 𝕜} (D C : ℂ) (hS : IsOpen S)
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (hs₂_diff : ∀ x ∈ S, DifferentiableAt 𝕜 s₂ x)
    (hs₂_sq : ∀ x ∈ S, s₂ x ^ 2 = F₂ x) (hs₂_ne : ∀ x ∈ S, s₂ x ≠ 0) :
    let f : 𝕜 → ℂ := fun x ↦ D * Complex.sin ((Φ x + C) / 2) / s₂ x
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, D ≠ 0 → Complex.sin ((Φ x + C) / 2) ≠ 0 →
      minimalistRatio p f x = schwarzianPhiSplitComplex F₁ F₂ Φ C x := by
  simpa [schwarzianPhiSplitComplex_apply] using isGenSturmLiouvilleOn_of_phi_branch_aux one_ne_zero
    Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.cot_eq_cos_div_sin D C hS hsys hs₂_diff
    (fun x hx ↦ by simp [hs₂_sq x hx]) hs₂_ne
/-- **Section 3.2, Eq. 17 & Endnote 1 (real)**. -/
theorem isGenSturmLiouvilleOn_of_isSchwarzianPhiSystemReal {p q F₁ F₂ Φ s₂ : ℝ → ℝ} {S : Set ℝ}
    (D C : ℝ) (hS : IsOpen S) (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S)
    (hs₂_diff : ∀ x ∈ S, DifferentiableAt ℝ s₂ x) (hs₂_sq : ∀ x ∈ S, s₂ x ^ 2 = F₂ x)
    (hs₂_ne : ∀ x ∈ S, s₂ x ≠ 0) :
    let f : ℝ → ℝ := fun x ↦ D * Real.sin ((Φ x + C) / 2) / s₂ x
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, D ≠ 0 → Real.sin ((Φ x + C) / 2) ≠ 0 →
      minimalistRatio p f x = schwarzianPhiSplitReal F₁ F₂ Φ C x := by
  simpa [schwarzianPhiSplitReal_apply] using isGenSturmLiouvilleOn_of_phi_branch_aux one_ne_zero
    Real.hasDerivAt_sin Real.hasDerivAt_cos Real.cot_eq_cos_div_sin D C hS hsys hs₂_diff
    (fun x hx ↦ by simp [hs₂_sq x hx]) hs₂_ne
/-- **Section 3.2, lines 329–337 (Eq. 14 $\Rightarrow$ Eq. 16)**:
$\{\Phi, x\} + \frac{1}{2}(\Phi'(x))^2 = 2\kappa^2(x)$ on open $S$ yields Eq. 16. -/
theorem isSchwarzianPhiSystemOn_of_curveSchwarzian [CharZero A] {p q Φ : 𝕜 → A} {S : Set 𝕜}
    (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0) (hdΦ_ne : ∀ x ∈ S, deriv Φ x ≠ 0)
    (hp_d : DifferentiableOn 𝕜 p S) (hdp_d : DifferentiableOn 𝕜 (deriv p) S)
    (hdΦ_d : DifferentiableOn 𝕜 (deriv Φ) S) (hddΦ_d : DifferentiableOn 𝕜 (deriv (deriv Φ)) S)
    (hsch : ∀ x ∈ S,
      ODE.curveSchwarzian Φ x + (1 / 2 : A) * deriv Φ x ^ 2 = 2 * ODE.liouvilleInvariant p q x) :
    IsSchwarzianPhiSystemOn p q (fun x ↦ -p x * deriv (deriv Φ) x / (2 * deriv Φ x) - deriv p x / 2)
      (fun x ↦ p x * deriv Φ x / 2) Φ S :=
  isSchwarzianPhiSystemOn_iff.mpr fun x hx ↦ by
    have hpx := hp x hx; have hdΦx := hdΦ_ne x hx; have hnh := hS.mem_nhds hx
    have hR : ODE.curveSchwarzian Φ x + 2 * (p x * deriv Φ x / 2) ^ 2 / p x ^ 2 =
        2 * ODE.liouvilleInvariant p q x := by convert hsch x hx using 2; field_simp
    have hdF₁ := (hasDerivAt_fp_iff_curveSchwarzian_aux rfl hpx hdΦx
      (eventually_of_mem hnh (diffAt_of_on hS hp_d)) (diffAt_of_on hS hdp_d x hx)
      (eventually_of_mem hnh (diffAt_of_on hS hdΦ_d)) (diffAt_of_on hS hddΦ_d x hx)).mp hR
    refine ⟨hpx, hdF₁, ?_, (by field_simp : deriv Φ x = 2 * (p x * deriv Φ x / 2) / p x) ▸
      (diffAt_of_deriv_ne hdΦx).hasDerivAt⟩
    convert (((diffAt_of_on hS hp_d x hx).hasDerivAt.fun_mul
      (diffAt_of_on hS hdΦ_d x hx).hasDerivAt).div_const 2) using 1; field_simp; ring
/-- **Section 3.2, Eq. 13 & line 324 (complex)** (`\label{eqforbPhi}`, branch $s^2 = p \Phi'$). -/
theorem schwarzianPhi_sturmLiouville_and_minimalistRatio_complex [NormedAlgebra 𝕜 ℂ] (D C : ℂ)
    {p q Φ s : 𝕜 → ℂ} {S : Set 𝕜} (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0)
    (hp_d : DifferentiableOn 𝕜 p S) (hdp_d : DifferentiableOn 𝕜 (deriv p) S)
    (hdΦ_d : DifferentiableOn 𝕜 (deriv Φ) S) (hddΦ_d : DifferentiableOn 𝕜 (deriv (deriv Φ)) S)
    (hs_d : DifferentiableOn 𝕜 s S) (hs_sq : ∀ x ∈ S, s x ^ 2 = p x * deriv Φ x)
    (hs_ne : ∀ x ∈ S, s x ≠ 0) (hsch : ∀ x ∈ S,
      ODE.curveSchwarzian Φ x + (1 / 2 : ℂ) * deriv Φ x ^ 2 = 2 * ODE.liouvilleInvariant p q x) :
    let f : 𝕜 → ℂ := fun x ↦ D * Complex.sin ((Φ x + C) / 2) / s x
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, D ≠ 0 → Complex.sin ((Φ x + C) / 2) ≠ 0 →
      minimalistRatio p f x = -p x * deriv (deriv Φ) x / (2 * deriv Φ x) - deriv p x / 2 +
        p x * deriv Φ x / 2 * Complex.cot ((Φ x + C) / 2) :=
  isGenSturmLiouvilleOn_of_phi_branch_aux two_ne_zero Complex.hasDerivAt_sin Complex.hasDerivAt_cos
    Complex.cot_eq_cos_div_sin D C hS
    (isSchwarzianPhiSystemOn_of_curveSchwarzian hS hp
      (fun x hx h0 ↦ pow_ne_zero 2 (hs_ne x hx) (by rw [hs_sq x hx, h0, mul_zero]))
      hp_d hdp_d hdΦ_d hddΦ_d hsch)
    (diffAt_of_on hS hs_d) (fun x hx ↦ by rw [hs_sq x hx]; ring) hs_ne
/-- **Section 3.2, Eq. 13 & line 324 (real)**. -/
theorem schwarzianPhi_sturmLiouville_and_minimalistRatio_real (D C : ℝ) {p q Φ s : ℝ → ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hp : ∀ x ∈ S, p x ≠ 0) (hp_d : DifferentiableOn ℝ p S)
    (hdp_d : DifferentiableOn ℝ (deriv p) S) (hdΦ_d : DifferentiableOn ℝ (deriv Φ) S)
    (hddΦ_d : DifferentiableOn ℝ (deriv (deriv Φ)) S) (hs_d : DifferentiableOn ℝ s S)
    (hs_sq : ∀ x ∈ S, s x ^ 2 = p x * deriv Φ x) (hs_ne : ∀ x ∈ S, s x ≠ 0) (hsch : ∀ x ∈ S,
      Dynamics.schwarzian Φ x + (1 / 2 : ℝ) * deriv Φ x ^ 2 = 2 * ODE.liouvilleInvariant p q x) :
    let f : ℝ → ℝ := fun x ↦ D * Real.sin ((Φ x + C) / 2) / s x
    IsGenSturmLiouvilleOn p q f S ∧ ∀ x ∈ S, D ≠ 0 → Real.sin ((Φ x + C) / 2) ≠ 0 →
      minimalistRatio p f x = -p x * deriv (deriv Φ) x / (2 * deriv Φ x) - deriv p x / 2 +
        p x * deriv Φ x / 2 * Real.cot ((Φ x + C) / 2) :=
  isGenSturmLiouvilleOn_of_phi_branch_aux two_ne_zero Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.cot_eq_cos_div_sin D C hS
    (isSchwarzianPhiSystemOn_of_curveSchwarzian hS hp
      (fun x hx h0 ↦ pow_ne_zero 2 (hs_ne x hx) (by rw [hs_sq x hx, h0, mul_zero])) hp_d hdp_d
      hdΦ_d hddΦ_d fun x hx ↦ by simpa [ODE.curveSchwarzian_self_eq] using hsch x hx)
    (diffAt_of_on hS hs_d) (fun x hx ↦ by rw [hs_sq x hx]; ring) hs_ne
/-- **Section 3.2, converse Eq. 16 $\Rightarrow$ Eq. 14**: on open $S$, `IsSchwarzianPhiSystemOn`
with $F_2(x) \ne 0$ gives $F_2 = p\Phi'/2$, $F_1 = -p\Phi''/(2\Phi') - p'/2$, and Eq. 14. -/
theorem schwarzianPhiSystem_f1_f2_and_curveSchwarzian [CharZero A] {p q F₁ F₂ Φ : 𝕜 → A}
    {S : Set 𝕜} {x : 𝕜} (hS : IsOpen S) (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (hx : x ∈ S)
    (hF₂ : F₂ x ≠ 0) (hp_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 p y)
    (hdp : DifferentiableAt 𝕜 (deriv p) x) :
    F₂ x = p x * deriv Φ x / 2 ∧
      F₁ x = -p x * deriv (deriv Φ) x / (2 * deriv Φ x) - deriv p x / 2 ∧
      ODE.curveSchwarzian Φ x + (1 / 2 : A) * deriv Φ x ^ 2 = 2 * ODE.liouvilleInvariant p q x := by
  have hs := isSchwarzianPhiSystemOn_iff.mp hsys
  have h := curveSchwarzian_of_first_order_aux (R := fun y ↦ F₂ y ^ 2) (E := fun y ↦ 2 * F₂ y)
    hS hx (fun y hy ↦ (hs y hy).1) (mul_ne_zero two_ne_zero hF₂) (hs x hx).2.1
    (fun y hy ↦ by convert (hs y hy).2.2.1.const_mul 2 using 1; ring)
    (fun y hy ↦ (hs y hy).2.2.2) hp_ev hdp
  refine ⟨by linear_combination h.1 / 2, h.2.1, ?_⟩
  rw [(hs x hx).2.2.2.deriv]; have hpx := (hs x hx).1; convert h.2.2 using 2; field_simp
private theorem trig_gauge_aux [CharZero A] {S_fn C_fn T_fn K_fn : A → A}
    (hdS : ∀ w, HasDerivAt S_fn (C_fn w) w) (hdC : ∀ w, HasDerivAt C_fn (-S_fn w) w)
    (hpyth : ∀ w, C_fn w ^ 2 + S_fn w ^ 2 = 1) (hT : ∀ w, T_fn w = S_fn w / C_fn w)
    (hK : ∀ w, K_fn w = C_fn w / S_fn w) {p q F₁ F₂ Φ : 𝕜 → A} {S : Set 𝕜}
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (C : A) {x : 𝕜} (hx : x ∈ S)
    (hcos : C_fn ((Φ x + C) / 2) ≠ 0) :
    let g_t : 𝕜 → A := fun y ↦ T_fn ((Φ y + C) / 2); let F_p : 𝕜 → A := fun y ↦ F₁ y - F₂ y * g_t y
    let E_Λ : 𝕜 → A := fun y ↦ F₂ y / C_fn ((Φ y + C) / 2) ^ 2
    HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
      HasDerivAt E_Λ (-(2 * (F_p x / p x) * E_Λ x)) x ∧ HasDerivAt g_t (E_Λ x / p x) x ∧
      (S_fn ((Φ x + C) / 2) ≠ 0 → F_p x + E_Λ x / g_t x = F₁ x + F₂ x * K_fn ((Φ x + C) / 2)) := by
  intro g_t F_p E_Λ; obtain ⟨hp, hdF₁, hdF₂, hdΦ⟩ := isSchwarzianPhiSystemOn_iff.mp hsys x hx
  have hhalf : HasDerivAt (fun y ↦ (Φ y + C) / 2) (F₂ x / p x) x := by
    convert (hdΦ.add_const C).div_const 2 using 1; field_simp
  have hsin_d := HasDerivAt.scomp x (hdS ((Φ x + C) / 2)) hhalf
  have hcos_d := HasDerivAt.scomp x (hdC ((Φ x + C) / 2)) hhalf
  have hdgt : HasDerivAt g_t (E_Λ x / p x) x := by
    have hdiv := hsin_d.fun_div hcos_d hcos
    rw [show (fun y ↦ (S_fn ∘ fun z ↦ (Φ z + C) / 2) y / (C_fn ∘ fun z ↦ (Φ z + C) / 2) y) = g_t
      from funext fun _ ↦ (hT _).symm] at hdiv
    convert hdiv using 1; simp only [E_Λ, Function.comp_apply, smul_eq_mul]; field_simp [hcos, hp]
    linear_combination -F₂ x * hpyth ((Φ x + C) / 2)
  have hdE : HasDerivAt E_Λ (-(2 * (F_p x / p x) * E_Λ x)) x := by
    have hdiv := hdF₂.fun_div (HasDerivAt.fun_pow hcos_d 2) (pow_ne_zero 2 hcos)
    change HasDerivAt E_Λ _ x at hdiv; convert hdiv using 1
    simp only [F_p, E_Λ, g_t, hT, Function.comp_apply, smul_eq_mul]; push_cast
    field_simp [hcos, hp]; ring
  have hdFp : HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x := by
    convert hdF₁.fun_sub (hdF₂.fun_mul hdgt) using 1; simp only [F_p, E_Λ, g_t, hT]
    field_simp [hcos, hp]; linear_combination -(F₂ x ^ 2) * hpyth ((Φ x + C) / 2)
  refine ⟨hdFp, hdE, hdgt, fun hs0 ↦ ?_⟩; simp only [F_p, E_Λ, g_t, hT, hK]; field_simp [hcos, hs0]
  linear_combination -F₂ x * hpyth ((Φ x + C) / 2)
/-- **Section 3.2, lines 344–345 trigonometric gauge equivalence (complex)**. -/
theorem schwarzianPhi_trig_gauge_complex [NormedAlgebra 𝕜 ℂ] {p q F₁ F₂ Φ : 𝕜 → ℂ} {S : Set 𝕜}
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (C : ℂ) :
    let g_t : 𝕜 → ℂ := fun x ↦ Complex.tan ((Φ x + C) / 2); let F_p := fun x ↦ F₁ x - F₂ x * g_t x
    let E_Λ : 𝕜 → ℂ := fun x ↦ F₂ x / Complex.cos ((Φ x + C) / 2) ^ 2
    ∀ x ∈ S, Complex.cos ((Φ x + C) / 2) ≠ 0 → HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
      HasDerivAt E_Λ (-(2 * (F_p x / p x) * E_Λ x)) x ∧ HasDerivAt g_t (E_Λ x / p x) x ∧
      (Complex.sin ((Φ x + C) / 2) ≠ 0 →
        F_p x + E_Λ x / g_t x = schwarzianPhiSplitComplex F₁ F₂ Φ C x) := fun _ hx hcos ↦ by
  simpa [schwarzianPhiSplitComplex_apply] using trig_gauge_aux Complex.hasDerivAt_sin
    Complex.hasDerivAt_cos Complex.cos_sq_add_sin_sq Complex.tan_eq_sin_div_cos
    Complex.cot_eq_cos_div_sin hsys C hx hcos
/-- **Section 3.2, lines 344–345 trigonometric gauge equivalence (real)**. -/
theorem schwarzianPhi_trig_gauge_real {p q F₁ F₂ Φ : ℝ → ℝ} {S : Set ℝ}
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (C : ℝ) :
    let g_t : ℝ → ℝ := fun x ↦ Real.tan ((Φ x + C) / 2); let F_p := fun x ↦ F₁ x - F₂ x * g_t x
    let E_Λ : ℝ → ℝ := fun x ↦ F₂ x / Real.cos ((Φ x + C) / 2) ^ 2
    ∀ x ∈ S, Real.cos ((Φ x + C) / 2) ≠ 0 → HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
      HasDerivAt E_Λ (-(2 * (F_p x / p x) * E_Λ x)) x ∧ HasDerivAt g_t (E_Λ x / p x) x ∧
      (Real.sin ((Φ x + C) / 2) ≠ 0 →
        F_p x + E_Λ x / g_t x = schwarzianPhiSplitReal F₁ F₂ Φ C x) := fun _ hx hcos ↦ by
  simpa [schwarzianPhiSplitReal_apply] using trig_gauge_aux Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.cos_sq_add_sin_sq Real.tan_eq_sin_div_cos Real.cot_eq_cos_div_sin hsys C hx hcos
/-- **Section 3.2, lines 345–346 complex-exponential & Möbius gauge equivalence**. -/
theorem schwarzianPhi_exp_gauge_complex [NormedAlgebra 𝕜 ℂ] {p q F₁ F₂ Φ : 𝕜 → ℂ} {S : Set 𝕜}
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (C : ℂ) :
    let F_p : 𝕜 → ℂ := fun x ↦ F₁ x + Complex.I * F₂ x; let g_e := fun x ↦ (-Complex.I * Φ x).exp
    let E_Λ : 𝕜 → ℂ := fun x ↦ -2 * Complex.I * F₂ x * g_e x
    ∀ x ∈ S, HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x ∧
      HasDerivAt E_Λ (-(2 * (F_p x / p x) * E_Λ x)) x ∧ HasDerivAt g_e (E_Λ x / p x) x ∧
      (Complex.cos ((Φ x + C) / 2) ≠ 0 → Complex.tan ((Φ x + C) / 2) =
        Complex.I * (g_e x - Complex.exp (Complex.I * C)) / (g_e x + Complex.exp (Complex.I * C))) ∧
      (Complex.sin ((Φ x + C) / 2) ≠ 0 → F_p x + E_Λ x / (g_e x - Complex.exp (Complex.I * C)) =
        schwarzianPhiSplitComplex F₁ F₂ Φ C x) := by
  intro F_p g_e E_Λ x hx; obtain ⟨hp, hdF₁, hdF₂, hdΦ⟩ := isSchwarzianPhiSystemOn_iff.mp hsys x hx
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq; have hI_ne := Complex.I_ne_zero
  have hdge : HasDerivAt g_e (E_Λ x / p x) x := by
    convert hasDerivAt_cexp_const_mul (-Complex.I) hdΦ using 1; dsimp only [E_Λ, g_e]; ring
  have hdFp : HasDerivAt F_p (-(F_p x ^ 2 / p x) - q x) x := by
    convert hdF₁.fun_add (hdF₂.const_mul Complex.I) using 1
    dsimp only [F_p]; field_simp [hp]; linear_combination -(F₂ x ^ 2) * hI2
  have hdE : HasDerivAt E_Λ (-(2 * (F_p x / p x) * E_Λ x)) x := by
    convert (hdF₂.const_mul (-2 * Complex.I)).fun_mul hdge using 1; dsimp [F_p, E_Λ]; field_simp
  set θ : ℂ := (Φ x + C) / 2; set eC : ℂ := (Complex.I * C).exp; set u := θ.cos - Complex.I * θ.sin
  have hu : Complex.exp ((-θ) * Complex.I) = u := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; dsimp only [u]; ring
  have hu_ne : u ≠ 0 := hu ▸ Complex.exp_ne_zero _; have heC_ne : eC ≠ 0 := Complex.exp_ne_zero _
  have hge : g_e x = eC * u ^ 2 := by
    rw [show g_e x = Complex.exp (Complex.I * C + ((-θ) * Complex.I + (-θ) * Complex.I)) from
      congrArg Complex.exp (by dsimp only [θ]; ring), Complex.exp_add, Complex.exp_add, hu, sq]
  have hp0 := Complex.cos_sq_add_sin_sq θ
  have hadd : g_e x + eC = 2 * eC * Complex.cos θ * u := by
    rw [hge]; dsimp only [u]; linear_combination -eC * hp0 + eC * Complex.sin θ ^ 2 * hI2
  have hsub : g_e x - eC = -2 * Complex.I * eC * Complex.sin θ * u := by
    rw [hge]; dsimp only [u]; linear_combination eC * hp0 - eC * Complex.sin θ ^ 2 * hI2
  refine ⟨hdFp, hdE, hdge, fun hcos ↦ ?_, fun hsin ↦ ?_⟩
  · rw [Complex.tan_eq_sin_div_cos, hsub, hadd]; field_simp [hcos, heC_ne, hu_ne]
    linear_combination Complex.sin θ * hI2
  · rw [schwarzianPhiSplitComplex_apply, Complex.cot_eq_cos_div_sin]
    change F_p x + (-2 * Complex.I * F₂ x * g_e x) / (g_e x - eC) = F₁ x + F₂ x * (θ.cos / θ.sin)
    rw [hsub, hge]; dsimp only [F_p, u]; field_simp [hsin, heC_ne, hu_ne, hI_ne]; ring
/-- **Section 3.2, lines 347–349 algebraic coefficient-vanishing equivalence**. -/
theorem cotangentPhase_coeff_zero_iff {F : Type*} [Field F] {p q F₁ F₂ dF₁ dF₂ : F} (hp : p ≠ 0) :
    (2 * F₁ * F₂ + p * dF₂ = 0 ∧ p * q + p * dF₁ + F₁ ^ 2 - F₂ ^ 2 = 0) ↔
      dF₁ = F₂ ^ 2 / p - F₁ ^ 2 / p - q ∧ dF₂ = -(2 * F₁ * F₂ / p) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨by field_simp; linear_combination h2, by field_simp; linear_combination h1⟩,
    fun ⟨hd1, hd2⟩ ↦ ⟨by field_simp [hp] at hd2; linear_combination hd2,
      by field_simp [hp] at hd1; linear_combination hd1⟩⟩
private theorem phase_const_zero_aux {F : Type*} [Field F] [CharZero F] {S_fn C_fn : F → F}
    {z p0 p2 a b c d : F} (hd : d ≠ 0) (hsz : S_fn z = 0) (hcz : C_fn z = 1) (hsp : S_fn p0 = 0)
    (hcp : C_fn p0 = -1) (hs2 : S_fn p2 = 1) (hc2 : C_fn p2 = 0) (hsn : S_fn (-p2) = -1)
    (hcn : C_fn (-p2) = 0) :
    (∀ θ₁ θ₂, a / d * S_fn θ₁ - b / d * C_fn θ₁ + c / d =
      a / d * S_fn θ₂ - b / d * C_fn θ₂ + c / d) ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ by
    have hc_eq := h z p0; have hs_eq := h p2 (-p2); rw [hsz, hcz, hsp, hcp] at hc_eq
    rw [hs2, hc2, hsn, hcn] at hs_eq; exact ⟨by field_simp at hs_eq; linear_combination hs_eq / 2,
      by field_simp at hc_eq; linear_combination -hc_eq / 2⟩, fun ⟨ha, hb⟩ _ _ ↦ by simp [ha, hb]⟩
/-- **Section 3.2, lines 347–349 connection to Section 2, Eq. 5 (real)**. -/
theorem cotangentPhaseRHSReal_phase_indep_iff {p q F₁ F₂ dF₁ dF₂ Φ : ℝ → ℝ} {C x : ℝ}
    (hp : p x ≠ 0) (hF₂ : F₂ x ≠ 0) :
    let R := cotangentPhaseRHSReal p q F₁ F₂ dF₁ dF₂
    ((∀ θ₁ θ₂ : ℝ, R (fun _ ↦ θ₁) x = R (fun _ ↦ θ₂) x) ↔
      dF₁ x = F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x ∧ dF₂ x = -(2 * F₁ x * F₂ x / p x)) ∧
    (dF₁ x = F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x → dF₂ x = -(2 * F₁ x * F₂ x / p x) →
      R (fun y ↦ Φ y + C) x = 2 * F₂ x / p x) :=
  ⟨Iff.trans (by
      simpa only [cotangentPhaseRHSReal_apply] using phase_const_zero_aux (mul_ne_zero hp hF₂)
        Real.sin_zero Real.cos_zero Real.sin_pi Real.cos_pi Real.sin_pi_div_two Real.cos_pi_div_two
        (by simp) (by simp)) (cotangentPhase_coeff_zero_iff hp),
    fun hd1 hd2 ↦ by rw [cotangentPhaseRHSReal_apply, hd1, hd2]; field_simp; ring⟩
/-- **Section 3.2, lines 347–349 connection to Section 2, Eq. 5 (complex)**. -/
theorem cotangentPhaseRHSComplex_phase_indep_iff {ι : Type*} {p q F₁ F₂ dF₁ dF₂ Φ : ι → ℂ}
    {C : ℂ} {x : ι} (hp : p x ≠ 0) (hF₂ : F₂ x ≠ 0) :
    let R := cotangentPhaseRHSComplex p q F₁ F₂ dF₁ dF₂
    ((∀ θ₁ θ₂ : ℂ, R (fun _ ↦ θ₁) x = R (fun _ ↦ θ₂) x) ↔
      dF₁ x = F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x ∧ dF₂ x = -(2 * F₁ x * F₂ x / p x)) ∧
    (dF₁ x = F₂ x ^ 2 / p x - F₁ x ^ 2 / p x - q x → dF₂ x = -(2 * F₁ x * F₂ x / p x) →
      R (fun y ↦ Φ y + C) x = 2 * F₂ x / p x) :=
  ⟨Iff.trans (by
      simpa only [cotangentPhaseRHSComplex_apply] using phase_const_zero_aux (mul_ne_zero hp hF₂)
        Complex.sin_zero Complex.cos_zero Complex.sin_pi Complex.cos_pi Complex.sin_pi_div_two
        Complex.cos_pi_div_two (by simp) (by simp)) (cotangentPhase_coeff_zero_iff hp),
    fun hd1 hd2 ↦ by rw [cotangentPhaseRHSComplex_apply, hd1, hd2]; field_simp; ring⟩
/-- Intended-domain joint non-vacuity check on $(-\pi/2, \pi/2)$: $(-\tan x, \log(\cos x), \tan x)$
solves `IsSchwarzianGSystemRealOn` and $(0, 1, 2 x)$ solves `IsSchwarzianPhiSystemOn`. -/
theorem schwarzian_approaches_harmonic_witness :
    IsSchwarzianGSystemRealOn (fun _ ↦ 1) (fun _ ↦ 1) (fun x ↦ -Real.tan x)
        (fun x ↦ Real.log (Real.cos x)) Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      IsSchwarzianPhiSystemOn (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun x ↦ 2 * x) univ := by
  refine ⟨isSchwarzianGSystemRealOn_iff.mpr fun x hx ↦ ?_, isSchwarzianPhiSystemOn_iff.mpr
    fun x _ ↦ ⟨one_ne_zero, by convert hasDerivAt_const x (0 : ℝ) using 1; ring,
      by convert hasDerivAt_const x (1 : ℝ) using 1; ring,
      by convert (hasDerivAt_id' x).const_mul (2 : ℝ) using 1; ring⟩⟩
  have hcp := Real.cos_pos_of_mem_Ioo hx; have hc := hcp.ne'; refine ⟨one_ne_zero, ?_, ?_, ?_⟩
  · convert (Real.hasDerivAt_tan hc).fun_neg using 1
    rw [Real.tan_eq_sin_div_cos]; field_simp; linear_combination -Real.cos_sq_add_sin_sq x
  · convert (Real.hasDerivAt_cos x).log hc using 1; rw [Real.tan_eq_sin_div_cos]; ring
  · convert Real.hasDerivAt_tan hc using 1
    rw [show -2 * Real.log (Real.cos x) = -(Real.log (Real.cos x) + Real.log (Real.cos x)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log hcp, sq]; field_simp
end Papers.arxiv_2405_12549
