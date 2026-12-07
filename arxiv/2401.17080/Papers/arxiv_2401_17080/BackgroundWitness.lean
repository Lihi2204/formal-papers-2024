module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2401_17080.Background
public import Papers.arxiv_2401_17080.SpectralParams
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Self-Gravitating `SolarBackground` Witness

Constructs an explicit, smooth, self-gravitating ($G > 0$) stratified solar background model
`canonicalSolarBackground : SolarBackground` under standard Lean axioms, establishing joint
non-vacuity of the `SolarBackground` axioms together with the spectral-parameter and Schrödinger
potential identities from `SpectralParams`.

## Main declarations

- `Papers.arxiv_2401_17080.canonicalPhi`: Smooth radial gravitational potential derivative
  $\phi_0'(r) = r \int_0^1 \mathrm{e}^{-r u} u^2\,\mathrm{d}u$ for $\rho_0(r) = \mathrm{e}^{-r}$
  with $G = (4\pi)^{-1}$ and $R_{\mathrm{S}} = 1$.
- `Papers.arxiv_2401_17080.canonicalH`, `canonicalHInt`, `canonicalQ`, `canonicalP0`,
  `canonicalC0`: Smooth hydrostatic-to-isothermal transition profile and resulting background
  pressure and sound speed.
- `Papers.arxiv_2401_17080.canonicalSolarBackground`: Concrete `SolarBackground` instance with
  $G = (4\pi)^{-1} > 0$, $r_{\mathrm{s}} = 4$, $r_{\mathrm{a}} = 5$, $\alpha_{\mathrm{a}} = 1$,
  $\gamma \equiv 3/2$, $\Gamma \equiv 1$, and $c_{\mathrm{a}} = \sqrt{3/20}$.
- `Papers.arxiv_2401_17080.canonicalSolarBackground_G_pos`,
  `canonicalSolarBackground_Ehe_interior`, `canonicalSolarBackground_Ehe_atmo_neg`,
  `canonicalSolarBackground_Fell_ne_zero`, `canonicalSolarBackground_kBuoyancySq_eq`,
  `canonicalSolarBackground_potentialV_eq_scattering`: Joint intended-domain non-vacuity theorems.

## Source correspondence

- `sections/2.notations_v3.tex`: Model `S-AtmoI` (self-gravitating stratified background with
  hydrostatic interior and isothermal exponential atmosphere).
- `sections/3.forward.tex`: Scattering-theory equivalence for the modal Schrödinger potential.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17080

open scoped Real

/-! ### Smooth gravitational potential derivative for exponential density -/

/-- Smooth gravitational potential derivative
$\phi_0'(r) = r \int_0^1 \mathrm{e}^{-r u} u^2\,\mathrm{d}u$ corresponding to
$\rho_0(r) = \mathrm{e}^{-r}$, $G = (4\pi)^{-1}$, and $R_{\mathrm{S}} = 1$. -/
noncomputable def canonicalPhi (r : ℝ) : ℝ :=
  r * ∫ u in (0 : ℝ)..1, Real.exp (-(r * u)) * u ^ 2

theorem canonicalPhi_def (r : ℝ) :
    canonicalPhi r = r * ∫ u in (0 : ℝ)..1, Real.exp (-(r * u)) * u ^ 2 :=
  rfl

private theorem contDiff_of_hasDerivAt {f f' : ℝ → ℝ} {n : ℕ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ n f') :
    ContDiff ℝ (n + 1 : ℕ) f := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hderiv x).differentiableAt
  have hdeq : deriv f = f' := funext fun x ↦ (hderiv x).deriv
  have hne : ((n : ℕ) : WithTop ℕ∞) ≠ ⊤ := by simp
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨hdiff, fun h ↦ absurd h hne, hdeq ▸ hf'⟩

private theorem integral_exp_neg_mul_sq (r : ℝ) :
    ∫ s in (0 : ℝ)..r, Real.exp (-s) * s ^ 2 = 2 - Real.exp (-r) * (r ^ 2 + 2 * r + 2) := by
  let F : ℝ → ℝ := fun s ↦ -(Real.exp (-s) * (s ^ 2 + 2 * s + 2))
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F (Real.exp (-s) * s ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-s) * (-1)) s := by
      simpa using (hasDerivAt_id s).fun_neg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t + 2) (2 * s + 2) s := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      simpa using (hp.add hl).add_const 2
    have h3 := (h1.fun_mul h2).fun_neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) * s ^ 2) MeasureTheory.volume 0 r :=
    ((Real.continuous_exp.comp continuous_neg).mul (continuous_pow 2)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, neg_zero, Real.exp_zero]
  ring

private theorem canonicalPhi_mul_sq (r : ℝ) :
    r ^ 2 * canonicalPhi r = 2 - Real.exp (-r) * (r ^ 2 + 2 * r + 2) := by
  let G : ℝ → ℝ := fun u ↦ -(Real.exp (-(r * u)) * (r ^ 2 * u ^ 2 + 2 * r * u + 2))
  have hG : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (r ^ 3 * (Real.exp (-(r * u)) * u ^ 2)) u := by
    intro u _
    have harg : HasDerivAt (fun t : ℝ ↦ -(r * t)) (-r) u := by
      simpa using ((hasDerivAt_id u).const_mul r).fun_neg
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t))) (Real.exp (-(r * u)) * (-r)) u :=
      harg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ r ^ 2 * t ^ 2 + 2 * r * t + 2)
        (2 * r ^ 2 * u + 2 * r) u := by
      have hp : HasDerivAt (fun t : ℝ ↦ r ^ 2 * t ^ 2) (r ^ 2 * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul (r ^ 2)
      have hl : HasDerivAt (fun t : ℝ ↦ 2 * r * t) (2 * r) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * r)
      have hsum := (hp.add hl).add_const 2
      convert hsum using 1
      ring
    have h3 := (h1.fun_mul h2).fun_neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ r ^ 3 * (Real.exp (-(r * u)) * u ^ 2))
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun u : ℝ ↦ r ^ 3 * (Real.exp (-(r * u)) * u ^ 2)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          (continuous_pow 2))
    exact hcont.intervalIntegrable 0 1
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [intervalIntegral.integral_const_mul] at hval
  have hrew : r ^ 2 * canonicalPhi r =
      r ^ 3 * ∫ u in (0 : ℝ)..1, Real.exp (-(r * u)) * u ^ 2 := by
    rw [canonicalPhi_def]
    ring
  rw [hrew, hval]
  simp only [G, mul_one, mul_zero, neg_zero, Real.exp_zero]
  ring

private theorem canonicalPhi_eq_closed {r : ℝ} (hr : r ≠ 0) :
    canonicalPhi r = (2 - Real.exp (-r) * (r ^ 2 + 2 * r + 2)) / r ^ 2 := by
  have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [eq_div_iff hsq, mul_comm]
  exact canonicalPhi_mul_sq r

/-- Identification of `canonicalPhi` with `gravPotentialDeriv` for $G = (4\pi)^{-1}$,
$R_{\mathrm{S}} = 1$, and $\rho_0(s) = \mathrm{e}^{-s}$. -/
theorem canonicalPhi_eq_gravPotentialDeriv (r : ℝ) :
    canonicalPhi r = gravPotentialDeriv (1 / (4 * Real.pi)) 1 (fun s ↦ Real.exp (-s)) r := by
  rw [gravPotentialDeriv_def, integral_exp_neg_mul_sq]
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hconst : 4 * Real.pi * (1 / (4 * Real.pi)) * (1 : ℝ) ^ 2 = 1 := by
    field_simp [hpi]
  rw [hconst]
  by_cases hr : r = 0
  · subst hr
    simp [canonicalPhi_def]
  · rw [canonicalPhi_eq_closed hr]
    ring

private theorem contDiff_canonicalPhi : ContDiff ℝ 2 canonicalPhi := by
  have hf : ContDiff ℝ (2 : ℕ∞) (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 * p.2)) * p.2 ^ 2) :=
    ((contDiff_fst.mul contDiff_snd).neg.exp).mul (contDiff_snd.pow 2)
  have hint : ContDiff ℝ (2 : ℕ∞)
      (fun r : ℝ ↦ ∫ u in (0 : ℝ)..1, Real.exp (-(r * u)) * u ^ 2) :=
    hf.parametric_intervalIntegral (a := 0) (b := 1)
  exact contDiff_id.mul hint

private theorem canonicalPhi_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ canonicalPhi r := by
  rw [canonicalPhi_def]
  refine mul_nonneg hr (intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ ?_)
  positivity

private theorem canonicalPhi_pos {r : ℝ} (hr : 0 < r) : 0 < canonicalPhi r := by
  rw [canonicalPhi_eq_closed (ne_of_gt hr)]
  apply div_pos _ (sq_pos_of_pos hr)
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hr) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  have h1 : r ^ 2 + 2 * r + 2 < 2 * Real.exp r := by
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    linarith
  have h2 : Real.exp (-r) * (r ^ 2 + 2 * r + 2) < Real.exp (-r) * (2 * Real.exp r) :=
    mul_lt_mul_of_pos_left h1 (Real.exp_pos (-r))
  have h3 : Real.exp (-r) * (2 * Real.exp r) = 2 := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

private theorem deriv_canonicalPhi_eq {r : ℝ} (hr : 0 < r) :
    deriv canonicalPhi r = Real.exp (-r) - 2 / r * canonicalPhi r := by
  have hrho : ContinuousOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hd := deriv_gravPotentialDeriv (G := 1 / (4 * Real.pi)) (Rsun := 1) hr hrho
  have hfun : canonicalPhi = gravPotentialDeriv (1 / (4 * Real.pi)) 1 (fun s ↦ Real.exp (-s)) :=
    funext canonicalPhi_eq_gravPotentialDeriv
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hconst : 4 * Real.pi * (1 / (4 * Real.pi)) * (1 : ℝ) ^ 2 = 1 := by
    field_simp [hpi]
  rw [hfun, hd, hconst, one_mul]

private theorem deriv_canonicalPhi_neg {r : ℝ} (hr : 2 ≤ r) : deriv canonicalPhi r < 0 := by
  have hrpos : 0 < r := by linarith
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  rw [deriv_canonicalPhi_eq hrpos, canonicalPhi_eq_closed hr0]
  have hrew : Real.exp (-r) - 2 / r * ((2 - Real.exp (-r) * (r ^ 2 + 2 * r + 2)) / r ^ 2) =
      (Real.exp (-r) * (r ^ 3 + 2 * r ^ 2 + 4 * r + 4) - 4) / r ^ 3 := by
    field_simp [hr0]
    ring
  rw [hrew]
  apply div_neg_of_neg_of_pos _ (pow_pos hrpos 3)
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hrpos) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  have hpoly : r ^ 3 + 2 * r ^ 2 + 4 * r + 4 <
      4 * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) := by
    have hdiff : 4 * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120) -
        (r ^ 3 + 2 * r ^ 2 + 4 * r + 4) = r ^ 3 * ((r - 2) * (r + 7) + 4) / 30 := by
      ring
    have hpos : 0 < r ^ 3 * ((r - 2) * (r + 7) + 4) / 30 := by
      have hq : 0 < (r - 2) * (r + 7) + 4 := by nlinarith
      positivity
    linarith
  have hlt : r ^ 3 + 2 * r ^ 2 + 4 * r + 4 < 4 * Real.exp r := by linarith
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-r))
  have hcancel : Real.exp (-r) * (4 * Real.exp r) = 4 := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

private theorem antitoneOn_canonicalPhi : AntitoneOn canonicalPhi (Set.Ici 2) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 2) contDiff_canonicalPhi.continuous.continuousOn
    (contDiff_canonicalPhi.differentiable (by norm_num)).differentiableOn ?_
  intro r hr
  rw [interior_Ici] at hr
  exact le_of_lt (deriv_canonicalPhi_neg (le_of_lt hr))

private theorem canonicalPhi_four_lt : canonicalPhi 4 < 1 / 10 := by
  rw [canonicalPhi_eq_closed (by norm_num)]
  have hexp4 : Real.exp 4 < 65 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    have hpow : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    linarith [show ((2.7182818286 : ℝ) ^ 4) < 65 by norm_num]
  have hprod : 4 < 260 * Real.exp (-4) := by
    have hmul : Real.exp 4 * (4 * Real.exp (-4)) < 65 * (4 * Real.exp (-4)) :=
      mul_lt_mul_of_pos_right hexp4 (by positivity)
    have hcancel : Real.exp 4 * (4 * Real.exp (-4)) = 4 := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  linarith

private theorem canonicalPhi_five_gt : 3 / 50 < canonicalPhi 5 := by
  rw [canonicalPhi_eq_closed (by norm_num)]
  have hexp5 : 74 < Real.exp 5 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5]
    have hpow : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith [show (74 : ℝ) < (2.7182818283 : ℝ) ^ 5 by norm_num]
  have hprod : 74 * Real.exp (-5) < 1 := by
    have hmul : 74 * Real.exp (-5) < Real.exp 5 * Real.exp (-5) :=
      mul_lt_mul_of_pos_right hexp5 (Real.exp_pos (-5))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  linarith

/-! ### Smooth transition profile and integrating-factor pressure construction -/

/-- Smooth transition profile $h(r) = 1 - \chi(r - 4)\bigl(1 - 10 \phi_0'(r)\bigr)$, equal to
$1$ on $(-\infty, 4]$ and to $10 \phi_0'(r)$ on $[5, \infty)$. -/
noncomputable def canonicalH (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (r - 4) * (1 - 10 * canonicalPhi r)

theorem canonicalH_def (r : ℝ) :
    canonicalH r = 1 - Real.smoothTransition (r - 4) * (1 - 10 * canonicalPhi r) :=
  rfl

theorem canonicalH_of_le_four {r : ℝ} (hr : r ≤ 4) : canonicalH r = 1 := by
  rw [canonicalH_def, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem canonicalH_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    canonicalH r = 10 * canonicalPhi r := by
  rw [canonicalH_def, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem contDiff_canonicalH : ContDiff ℝ 2 canonicalH := by
  have hchi : ContDiff ℝ (2 : ℕ∞) (fun r : ℝ ↦ Real.smoothTransition (r - 4)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.sub
    (hchi.mul (contDiff_const.sub (contDiff_const.mul contDiff_canonicalPhi)))

theorem canonicalH_le_one (r : ℝ) : canonicalH r ≤ 1 := by
  by_cases h4 : r ≤ 4
  · rw [canonicalH_of_le_four h4]
  · push Not at h4
    have hphi : canonicalPhi r < 1 / 10 :=
      lt_of_le_of_lt
        (antitoneOn_canonicalPhi (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) (le_of_lt h4))
        canonicalPhi_four_lt
    have h1 : 0 ≤ Real.smoothTransition (r - 4) := Real.smoothTransition.nonneg _
    have h2 : 0 ≤ 1 - 10 * canonicalPhi r := by linarith
    rw [canonicalH_def]
    nlinarith

private theorem ten_mul_canonicalPhi_le_canonicalH {r : ℝ} (hr : 4 ≤ r) :
    10 * canonicalPhi r ≤ canonicalH r := by
  have hphi : canonicalPhi r < 1 / 10 :=
    lt_of_le_of_lt
      (antitoneOn_canonicalPhi (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr (by linarith)) hr)
      canonicalPhi_four_lt
  have h1 : Real.smoothTransition (r - 4) ≤ 1 := Real.smoothTransition.le_one _
  rw [canonicalH_def]
  nlinarith

theorem antitoneOn_canonicalH : AntitoneOn canonicalH (Set.Ici 0) := by
  intro r₁ _ r₂ _ hle
  by_cases h4 : r₁ ≤ 4
  · rw [canonicalH_of_le_four h4]
    exact canonicalH_le_one r₂
  · push Not at h4
    have hr1_4 : (4 : ℝ) ≤ r₁ := le_of_lt h4
    have hr2_4 : (4 : ℝ) ≤ r₂ := le_trans hr1_4 hle
    have hchi : Real.smoothTransition (r₁ - 4) ≤ Real.smoothTransition (r₂ - 4) :=
      Real.smoothTransition.monotone (by linarith)
    have hphi_le : canonicalPhi r₂ ≤ canonicalPhi r₁ :=
      antitoneOn_canonicalPhi (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith)) hle
    have hphi1 : canonicalPhi r₁ < 1 / 10 :=
      lt_of_le_of_lt
        (antitoneOn_canonicalPhi (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) hr1_4)
        canonicalPhi_four_lt
    have hprod : Real.smoothTransition (r₁ - 4) * (1 - 10 * canonicalPhi r₁) ≤
        Real.smoothTransition (r₂ - 4) * (1 - 10 * canonicalPhi r₂) :=
      mul_le_mul hchi (by linarith) (by linarith) (Real.smoothTransition.nonneg _)
    rw [canonicalH_def, canonicalH_def]
    linarith

/-- Primitive $H(r) = \int_5^r h(t)\,\mathrm{d}t$ of the transition profile `canonicalH`. -/
noncomputable def canonicalHInt (r : ℝ) : ℝ :=
  ∫ t in (5 : ℝ)..r, canonicalH t

theorem canonicalHInt_def (r : ℝ) :
    canonicalHInt r = ∫ t in (5 : ℝ)..r, canonicalH t :=
  rfl

private theorem canonicalHInt_five : canonicalHInt 5 = 0 := by
  rw [canonicalHInt_def, intervalIntegral.integral_same]

private theorem hasDerivAt_canonicalHInt (r : ℝ) :
    HasDerivAt canonicalHInt (canonicalH r) r := by
  have hcont : Continuous canonicalH := contDiff_canonicalH.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 5 r)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private theorem contDiff_canonicalHInt : ContDiff ℝ 3 canonicalHInt :=
  contDiff_of_hasDerivAt hasDerivAt_canonicalHInt contDiff_canonicalH

private theorem integral_canonicalH_mul_exp (a b : ℝ) :
    ∫ t in a..b, canonicalH t * Real.exp (-canonicalHInt t) =
      Real.exp (-canonicalHInt a) - Real.exp (-canonicalHInt b) := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-canonicalHInt t)
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (canonicalH t * Real.exp (-canonicalHInt t)) t := by
    intro t _
    have h1 := ((hasDerivAt_canonicalHInt t).fun_neg.exp).fun_neg
    convert h1 using 1
    ring
  have hcont : Continuous (fun t : ℝ ↦ canonicalH t * Real.exp (-canonicalHInt t)) :=
    contDiff_canonicalH.continuous.mul
      (Real.continuous_exp.comp contDiff_canonicalHInt.continuous.neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable a b)]
  simp only [F]
  ring

/-- Scaled pressure quotient $q(r) = p_0(r)/\rho_0(r)$ solving $q' = h q - \phi_0'$ with
$q(r) = 1/10$ for $r \ge 5$. -/
noncomputable def canonicalQ (r : ℝ) : ℝ :=
  Real.exp (canonicalHInt r) *
    ((1 : ℝ) / 10 - ∫ t in (5 : ℝ)..r, Real.exp (-canonicalHInt t) * canonicalPhi t)

theorem canonicalQ_def (r : ℝ) :
    canonicalQ r = Real.exp (canonicalHInt r) *
      ((1 : ℝ) / 10 - ∫ t in (5 : ℝ)..r, Real.exp (-canonicalHInt t) * canonicalPhi t) :=
  rfl

private theorem continuous_exp_neg_HInt_mul_phi :
    Continuous (fun t : ℝ ↦ Real.exp (-canonicalHInt t) * canonicalPhi t) :=
  (Real.continuous_exp.comp contDiff_canonicalHInt.continuous.neg).mul
    contDiff_canonicalPhi.continuous

private theorem hasDerivAt_canonicalQ (r : ℝ) :
    HasDerivAt canonicalQ (canonicalH r * canonicalQ r - canonicalPhi r) r := by
  let J : ℝ → ℝ := fun s ↦ ∫ t in (5 : ℝ)..s, Real.exp (-canonicalHInt t) * canonicalPhi t
  have hJ : HasDerivAt J (Real.exp (-canonicalHInt r) * canonicalPhi r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_exp_neg_HInt_mul_phi.intervalIntegrable 5 r)
      (continuous_exp_neg_HInt_mul_phi.stronglyMeasurableAtFilter _ _)
      continuous_exp_neg_HInt_mul_phi.continuousAt
  have h1 : HasDerivAt (fun s ↦ Real.exp (canonicalHInt s))
      (Real.exp (canonicalHInt r) * canonicalH r) r :=
    (hasDerivAt_canonicalHInt r).exp
  have h2 : HasDerivAt (fun s ↦ (1 : ℝ) / 10 - J s)
      (-(Real.exp (-canonicalHInt r) * canonicalPhi r)) r := by
    simpa using hJ.const_sub ((1 : ℝ) / 10)
  have hmul : HasDerivAt canonicalQ
      (Real.exp (canonicalHInt r) * canonicalH r * ((1 : ℝ) / 10 - J r) +
        Real.exp (canonicalHInt r) * -(Real.exp (-canonicalHInt r) * canonicalPhi r)) r :=
    h1.fun_mul h2
  convert hmul using 1
  rw [canonicalQ_def]
  have hcancel : Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    canonicalH r * (Real.exp (canonicalHInt r) * ((1 : ℝ) / 10 - J r)) - canonicalPhi r
        = Real.exp (canonicalHInt r) * canonicalH r * ((1 : ℝ) / 10 - J r) -
            (Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r)) * canonicalPhi r := by
          rw [hcancel, one_mul]; ring
    _ = Real.exp (canonicalHInt r) * canonicalH r * ((1 : ℝ) / 10 - J r) +
          Real.exp (canonicalHInt r) * -(Real.exp (-canonicalHInt r) * canonicalPhi r) := by
          ring

private theorem contDiff_canonicalQ : ContDiff ℝ 3 canonicalQ := by
  let J : ℝ → ℝ := fun s ↦ ∫ t in (5 : ℝ)..s, Real.exp (-canonicalHInt t) * canonicalPhi t
  have hJderiv : ∀ r, HasDerivAt J (Real.exp (-canonicalHInt r) * canonicalPhi r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (continuous_exp_neg_HInt_mul_phi.intervalIntegrable 5 r)
      (continuous_exp_neg_HInt_mul_phi.stronglyMeasurableAtFilter _ _)
      continuous_exp_neg_HInt_mul_phi.continuousAt
  have hH2 : ContDiff ℝ 2 canonicalHInt := contDiff_canonicalHInt.of_le (by norm_num)
  have hJ' : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-canonicalHInt t) * canonicalPhi t) :=
    (hH2.neg.exp).mul contDiff_canonicalPhi
  have hJ3 : ContDiff ℝ 3 J := contDiff_of_hasDerivAt hJderiv hJ'
  exact (contDiff_canonicalHInt.exp).mul (contDiff_const.sub hJ3)

private theorem canonicalQ_eq_add_integral (r : ℝ) :
    canonicalQ r = Real.exp (canonicalHInt r) *
      ((1 : ℝ) / 10 + ∫ t in r..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t) := by
  rw [canonicalQ_def, intervalIntegral.integral_symm r (5 : ℝ), sub_neg_eq_add]

private theorem canonicalQ_atmo {r : ℝ} (hr : 5 ≤ r) : canonicalQ r = 1 / 10 := by
  have heq : Set.EqOn (fun t ↦ Real.exp (-canonicalHInt t) * canonicalPhi t)
      (fun t ↦ (1 : ℝ) / 10 * (canonicalH t * Real.exp (-canonicalHInt t))) (Set.uIcc 5 r) := by
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    dsimp only
    rw [canonicalH_of_five_le ht.1]
    ring
  have hint : ∫ t in (5 : ℝ)..r, Real.exp (-canonicalHInt t) * canonicalPhi t =
      (1 : ℝ) / 10 * (1 - Real.exp (-canonicalHInt r)) := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_canonicalH_mul_exp, canonicalHInt_five, neg_zero, Real.exp_zero]
  rw [canonicalQ_def, hint]
  have hcancel : Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp (canonicalHInt r) * ((1 : ℝ) / 10 - (1 : ℝ) / 10 * (1 - Real.exp (-canonicalHInt r)))
        = (1 : ℝ) / 10 * (Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r)) := by ring
    _ = 1 / 10 := by rw [hcancel, mul_one]

private theorem canonicalQ_pos {r : ℝ} (hr : 0 ≤ r) : 0 < canonicalQ r := by
  by_cases h5 : 5 ≤ r
  · rw [canonicalQ_atmo h5]
    norm_num
  · push Not at h5
    rw [canonicalQ_eq_add_integral]
    have hint_nonneg :
        0 ≤ ∫ t in r..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t := by
      refine intervalIntegral.integral_nonneg (le_of_lt h5) fun t ht ↦ ?_
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (canonicalPhi_nonneg (le_trans hr ht.1))
    exact mul_pos (Real.exp_pos _) (by linarith)

private theorem canonicalQ_le_tenth {r : ℝ} (hr4 : 4 ≤ r) (hr5 : r ≤ 5) :
    canonicalQ r ≤ 1 / 10 := by
  have hmono : ∫ t in r..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t ≤
      ∫ t in r..(5 : ℝ), (1 : ℝ) / 10 * (canonicalH t * Real.exp (-canonicalHInt t)) := by
    refine intervalIntegral.integral_mono_on hr5
      (continuous_exp_neg_HInt_mul_phi.intervalIntegrable r 5)
      ((continuous_const.mul (contDiff_canonicalH.continuous.mul
        (Real.continuous_exp.comp contDiff_canonicalHInt.continuous.neg))).intervalIntegrable r 5)
      fun t ht ↦ ?_
    have hle : 10 * canonicalPhi t ≤ canonicalH t :=
      ten_mul_canonicalPhi_le_canonicalH (le_trans hr4 ht.1)
    have hexp : 0 ≤ Real.exp (-canonicalHInt t) := le_of_lt (Real.exp_pos _)
    nlinarith
  rw [intervalIntegral.integral_const_mul, integral_canonicalH_mul_exp, canonicalHInt_five,
    neg_zero, Real.exp_zero] at hmono
  rw [canonicalQ_eq_add_integral]
  have hmul : Real.exp (canonicalHInt r) *
      ((1 : ℝ) / 10 + ∫ t in r..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t) ≤
      Real.exp (canonicalHInt r) *
        ((1 : ℝ) / 10 + (1 : ℝ) / 10 * (Real.exp (-canonicalHInt r) - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
  have hcancel : Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrhs : Real.exp (canonicalHInt r) *
      ((1 : ℝ) / 10 + (1 : ℝ) / 10 * (Real.exp (-canonicalHInt r) - 1)) = 1 / 10 := by
    calc
      Real.exp (canonicalHInt r) *
          ((1 : ℝ) / 10 + (1 : ℝ) / 10 * (Real.exp (-canonicalHInt r) - 1))
          = (1 : ℝ) / 10 * (Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r)) := by ring
      _ = 1 / 10 := by rw [hcancel, mul_one]
  linarith

private theorem canonicalQ_lt_five_thirds_phi {r : ℝ} (hr2 : 2 ≤ r) (hr5 : r ≤ 5) :
    canonicalQ r < 5 / 3 * canonicalPhi r := by
  have hphi5_le : canonicalPhi 5 ≤ canonicalPhi r :=
    antitoneOn_canonicalPhi (Set.mem_Ici.mpr hr2) (Set.mem_Ici.mpr (by norm_num)) hr5
  have htenth_lt : (1 : ℝ) / 10 < 5 / 3 * canonicalPhi r := by
    linarith [canonicalPhi_five_gt]
  by_cases h4 : 4 ≤ r
  · exact lt_of_le_of_lt (canonicalQ_le_tenth h4 hr5) htenth_lt
  · push Not at h4
    have hsplit : ∫ t in r..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t =
        (∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t) +
          ∫ t in (4 : ℝ)..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuous_exp_neg_HInt_mul_phi.intervalIntegrable r 4)
        (continuous_exp_neg_HInt_mul_phi.intervalIntegrable 4 5)).symm
    have hQ4 : canonicalQ 4 ≤ 1 / 10 := canonicalQ_le_tenth le_rfl (by norm_num)
    have hmono : ∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t ≤
        canonicalPhi r * (Real.exp (-canonicalHInt r) - Real.exp (-canonicalHInt 4)) := by
      have hle : ∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t ≤
          ∫ t in r..(4 : ℝ), canonicalPhi r * (canonicalH t * Real.exp (-canonicalHInt t)) := by
        refine intervalIntegral.integral_mono_on (le_of_lt h4)
          (continuous_exp_neg_HInt_mul_phi.intervalIntegrable r 4)
          ((continuous_const.mul (contDiff_canonicalH.continuous.mul
            (Real.continuous_exp.comp contDiff_canonicalHInt.continuous.neg))).intervalIntegrable
            r 4) fun t ht ↦ ?_
        have hht : canonicalH t = 1 := canonicalH_of_le_four ht.2
        have hphit : canonicalPhi t ≤ canonicalPhi r :=
          antitoneOn_canonicalPhi (Set.mem_Ici.mpr hr2)
            (Set.mem_Ici.mpr (le_trans hr2 ht.1)) ht.1
        rw [hht, one_mul, mul_comm (canonicalPhi r)]
        exact mul_le_mul_of_nonneg_left hphit (le_of_lt (Real.exp_pos _))
      rw [intervalIntegral.integral_const_mul, integral_canonicalH_mul_exp] at hle
      exact hle
    have hHle : canonicalHInt r ≤ canonicalHInt 4 := by
      have hadj : canonicalHInt r + ∫ t in r..(4 : ℝ), canonicalH t = canonicalHInt 4 := by
        rw [canonicalHInt_def, canonicalHInt_def]
        exact intervalIntegral.integral_add_adjacent_intervals
          (contDiff_canonicalH.continuous.intervalIntegrable 5 r)
          (contDiff_canonicalH.continuous.intervalIntegrable r 4)
      have hpos : 0 ≤ ∫ t in r..(4 : ℝ), canonicalH t := by
        refine intervalIntegral.integral_nonneg (le_of_lt h4) fun t ht ↦ ?_
        rw [canonicalH_of_le_four ht.2]
        norm_num
      linarith
    set lam : ℝ := Real.exp (canonicalHInt r - canonicalHInt 4)
    have hlam_pos : 0 < lam := Real.exp_pos _
    have hlam_le : lam ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hQeq : canonicalQ r = lam * canonicalQ 4 +
        Real.exp (canonicalHInt r) *
          ∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t := by
      rw [canonicalQ_eq_add_integral r, canonicalQ_eq_add_integral 4, hsplit]
      have hexp_mul : lam * Real.exp (canonicalHInt 4) = Real.exp (canonicalHInt r) := by
        rw [← Real.exp_add, sub_add_cancel]
      calc
        Real.exp (canonicalHInt r) *
            ((1 : ℝ) / 10 +
              ((∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t) +
                ∫ t in (4 : ℝ)..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t))
            = Real.exp (canonicalHInt r) *
                ((1 : ℝ) / 10 +
                  ∫ t in (4 : ℝ)..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t) +
                Real.exp (canonicalHInt r) *
                  ∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t := by ring
        _ = lam * (Real.exp (canonicalHInt 4) *
              ((1 : ℝ) / 10 +
                ∫ t in (4 : ℝ)..(5 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t)) +
              Real.exp (canonicalHInt r) *
                ∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t := by
              rw [← mul_assoc, hexp_mul]
    have hterm : Real.exp (canonicalHInt r) *
        ∫ t in r..(4 : ℝ), Real.exp (-canonicalHInt t) * canonicalPhi t ≤
        (1 - lam) * canonicalPhi r := by
      have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos (canonicalHInt r)))
      have hsimp : Real.exp (canonicalHInt r) *
          (canonicalPhi r * (Real.exp (-canonicalHInt r) - Real.exp (-canonicalHInt 4))) =
          (1 - lam) * canonicalPhi r := by
        have h1 : Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2 : Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt 4) = lam := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
        calc
          Real.exp (canonicalHInt r) *
              (canonicalPhi r * (Real.exp (-canonicalHInt r) - Real.exp (-canonicalHInt 4)))
              = canonicalPhi r *
                  (Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt r) -
                    Real.exp (canonicalHInt r) * Real.exp (-canonicalHInt 4)) := by ring
          _ = (1 - lam) * canonicalPhi r := by rw [h1, h2]; ring
      linarith
    have hphi_pos : 0 < canonicalPhi r := canonicalPhi_pos (by linarith)
    have hbound1 : lam * canonicalQ 4 < lam * (5 / 3 * canonicalPhi r) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hQ4 htenth_lt) hlam_pos
    have hbound2 : (1 - lam) * canonicalPhi r ≤ (1 - lam) * (5 / 3 * canonicalPhi r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-! ### Pressure, sound speed, monotonicity, and hydrostatic deviation -/

/-- Background pressure $p_0(r) = \mathrm{e}^{-r} q(r)$ of the canonical self-gravitating
background. -/
noncomputable def canonicalP0 (r : ℝ) : ℝ :=
  Real.exp (-r) * canonicalQ r

theorem canonicalP0_def (r : ℝ) :
    canonicalP0 r = Real.exp (-r) * canonicalQ r :=
  rfl

/-- Background sound speed $c_0(r) = \sqrt{\frac{3}{2} q(r)}$ of the canonical self-gravitating
background. -/
noncomputable def canonicalC0 (r : ℝ) : ℝ :=
  Real.sqrt ((3 : ℝ) / 2 * canonicalQ r)

theorem canonicalC0_def (r : ℝ) :
    canonicalC0 r = Real.sqrt ((3 : ℝ) / 2 * canonicalQ r) :=
  rfl

theorem contDiff_canonicalP0 : ContDiffOn ℝ 3 canonicalP0 (Set.Ici 0) :=
  ((contDiff_neg.exp).mul contDiff_canonicalQ).contDiffOn

theorem canonicalP0_pos {r : ℝ} (hr : 0 ≤ r) : 0 < canonicalP0 r :=
  mul_pos (Real.exp_pos (-r)) (canonicalQ_pos hr)

theorem canonicalC0_pos {r : ℝ} (hr : 0 ≤ r) : 0 < canonicalC0 r :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (canonicalQ_pos hr))

theorem canonicalC0_sq {r : ℝ} (hr : 0 ≤ r) :
    canonicalC0 r ^ 2 = (3 : ℝ) / 2 * canonicalQ r :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (le_of_lt (canonicalQ_pos hr)))

theorem canonicalC0_atmo {r : ℝ} (hr : 5 ≤ r) :
    canonicalC0 r = Real.sqrt (3 / 20) := by
  rw [canonicalC0_def, canonicalQ_atmo hr]
  norm_num

private theorem strictMonoOn_sq_div_canonicalQ :
    StrictMonoOn (fun r : ℝ ↦ r ^ 2 / canonicalQ r) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_pow 2).continuousOn.div contDiff_canonicalQ.continuous.continuousOn
      fun r hr ↦ ne_of_gt (canonicalQ_pos hr)
  · intro r hr
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    have hq_pos : 0 < canonicalQ r := canonicalQ_pos (le_of_lt hr0)
    have hq_ne : canonicalQ r ≠ 0 := ne_of_gt hq_pos
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv := hnum.fun_div (hasDerivAt_canonicalQ r) hq_ne
    rw [hdiv.deriv]
    have hrew : (2 * r * canonicalQ r - r ^ 2 * (canonicalH r * canonicalQ r - canonicalPhi r)) /
        canonicalQ r ^ 2 =
        r * (2 * canonicalQ r - r * (canonicalH r * canonicalQ r - canonicalPhi r)) /
          canonicalQ r ^ 2 := by
      ring
    rw [hrew]
    refine div_pos (mul_pos hr0 ?_) (sq_pos_of_pos hq_pos)
    by_cases h5 : 5 ≤ r
    · rw [canonicalH_of_five_le h5, canonicalQ_atmo h5]
      linarith
    · push Not at h5
      by_cases h2 : r ≤ 2
      · rw [canonicalH_of_le_four (by linarith)]
        have hphi : 0 < canonicalPhi r := canonicalPhi_pos hr0
        nlinarith
      · push Not at h2
        have hHle : canonicalH r ≤ 1 := canonicalH_le_one r
        have hQlt : canonicalQ r < 5 / 3 * canonicalPhi r :=
          canonicalQ_lt_five_thirds_phi (le_of_lt h2) (le_of_lt h5)
        have hstep1 : (r * canonicalH r - 2) * canonicalQ r ≤ (3 / 5 * r) * canonicalQ r := by
          have hcoef : r * canonicalH r - 2 ≤ 3 / 5 * r := by nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hq_pos)
        have hstep2 : (3 / 5 * r) * canonicalQ r < r * canonicalPhi r := by
          nlinarith
        linarith

theorem strictMonoOn_div_canonicalC0 :
    StrictMonoOn (fun r : ℝ ↦ r / canonicalC0 r) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsq_eq : ∀ r : ℝ, 0 ≤ r →
      r / canonicalC0 r = Real.sqrt (2 / 3 * (r ^ 2 / canonicalQ r)) := by
    intro r hr
    have hc_pos : 0 < canonicalC0 r := canonicalC0_pos hr
    have hnonneg : 0 ≤ r / canonicalC0 r := div_nonneg hr (le_of_lt hc_pos)
    rw [← Real.sqrt_sq hnonneg, div_pow, canonicalC0_sq hr]
    congr 1
    ring
  dsimp only
  rw [hsq_eq r₁ hr₁, hsq_eq r₂ hr₂]
  have h1 : r₁ ^ 2 / canonicalQ r₁ < r₂ ^ 2 / canonicalQ r₂ :=
    strictMonoOn_sq_div_canonicalQ hr₁ hr₂ hlt
  have hnonneg : 0 ≤ 2 / 3 * (r₁ ^ 2 / canonicalQ r₁) := by
    have hq1 : 0 < canonicalQ r₁ := canonicalQ_pos hr₁
    positivity
  exact Real.sqrt_lt_sqrt hnonneg (by linarith)

theorem canonical_hydrostaticDeviation_eq {r : ℝ} (hr : 0 ≤ r) :
    hydrostaticDeviation (1 / (4 * Real.pi)) 1 (fun t ↦ Real.exp (-t)) (fun _ ↦ 3 / 2)
      canonicalP0 canonicalC0 r = 2 / 3 * (canonicalH r - 1) := by
  rw [hydrostaticDeviation_def, invScaleHeight_def, ← canonicalPhi_eq_gravPotentialDeriv r]
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-r) * (-1)) r := by
    simpa using (hasDerivAt_id r).fun_neg.exp
  have hp_d : HasDerivAt canonicalP0
      (Real.exp (-r) * (-1) * canonicalQ r +
        Real.exp (-r) * (canonicalH r * canonicalQ r - canonicalPhi r)) r :=
    hexp_d.fun_mul (hasDerivAt_canonicalQ r)
  rw [hp_d.deriv, canonicalP0_def, canonicalC0_sq hr]
  have hexp : Real.exp (-r) ≠ 0 := Real.exp_ne_zero (-r)
  have hq : canonicalQ r ≠ 0 := ne_of_gt (canonicalQ_pos hr)
  field_simp [hexp, hq]
  ring

/-! ### Canonical self-gravitating `SolarBackground` and non-vacuity theorems -/

/-- Explicit smooth self-gravitating (`0 < G`) stratified solar background model with
$R_{\mathrm{S}} = 1$, $G = (4\pi)^{-1}$, $r_{\mathrm{s}} = 4$, $r_{\mathrm{a}} = 5$,
$\rho_0(r) = \mathrm{e}^{-r}$, $\gamma \equiv 3/2$, $\Gamma \equiv 1$, and
$c_{\mathrm{a}} = \sqrt{3/20}$. -/
noncomputable def canonicalSolarBackground : SolarBackground where
  Rsun := 1
  G := 1 / (4 * Real.pi)
  rs := 4
  ra := 5
  rho0 := fun r ↦ Real.exp (-r)
  gamma := fun _ ↦ 3 / 2
  p0 := canonicalP0
  c0 := canonicalC0
  Gamma := fun _ _ ↦ 1
  Gamma_a := fun _ ↦ 1
  gamma_a := 3 / 2
  c_a := Real.sqrt (3 / 20)
  alpha_a := 1
  Rsun_pos := by norm_num
  G_nonneg := by positivity
  rs_pos := by norm_num
  rs_lt_ra := by norm_num
  alpha_a_pos := by norm_num
  contDiff_rho0 := (contDiff_neg.exp).contDiffOn
  contDiff_gamma := contDiffOn_const
  contDiff_Gamma := fun _ ↦ contDiffOn_const
  contDiff_p0 := contDiff_canonicalP0
  Gamma_nonneg := fun _ _ _ ↦ by norm_num
  one_lt_gamma := fun _ _ ↦ by norm_num
  gamma_lt_two := fun _ _ ↦ by norm_num
  rho0_pos := fun r _ ↦ Real.exp_pos (-r)
  p0_pos := fun _ hr ↦ canonicalP0_pos hr
  c0_pos := fun _ hr ↦ canonicalC0_pos hr
  adiabatic := fun r hr ↦ by
    rw [canonicalC0_sq hr, canonicalP0_def]
    ring
  strictMono_div_c0 := strictMonoOn_div_canonicalC0
  hydrostatic_interior := fun r hr ↦ by
    rw [canonical_hydrostaticDeviation_eq hr.1, canonicalH_of_le_four hr.2]
    ring
  hydrostatic_nonpos := fun r hr ↦ by
    rw [canonical_hydrostaticDeviation_eq hr]
    linarith [canonicalH_le_one r]
  hydrostatic_antitone := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    rw [canonical_hydrostaticDeviation_eq hr₁, canonical_hydrostaticDeviation_eq hr₂]
    linarith [antitoneOn_canonicalH hr₁ hr₂ hle]
  Gamma_atmo := fun _ _ _ ↦ rfl
  gamma_atmo := fun _ _ ↦ rfl
  c0_atmo := fun _ hr ↦ canonicalC0_atmo hr
  rho0_atmo := fun r _ ↦ by
    rw [← Real.exp_add]
    congr 1
    ring

/-- The canonical background witness is genuinely self-gravitating ($G > 0$). -/
theorem canonicalSolarBackground_G_pos : 0 < canonicalSolarBackground.G := by
  change 0 < 1 / (4 * Real.pi)
  positivity

/-- Hydrostatic equilibrium holds identically on the interior $[0, 4]$. -/
theorem canonicalSolarBackground_Ehe_interior :
    ∀ r ∈ Set.Icc (0 : ℝ) 4, canonicalSolarBackground.Ehe r = 0 := by
  intro r hr
  rw [SolarBackground.Ehe_def]
  exact canonicalSolarBackground.hydrostatic_interior r hr

/-- Hydrostatic deviation is strictly negative throughout the isothermal atmosphere $[5, \infty)$.
-/
theorem canonicalSolarBackground_Ehe_atmo_neg :
    ∀ r ≥ (5 : ℝ), canonicalSolarBackground.Ehe r < 0 := by
  intro r hr
  rw [SolarBackground.Ehe_def]
  change hydrostaticDeviation (1 / (4 * Real.pi)) 1 (fun t ↦ Real.exp (-t)) (fun _ ↦ 3 / 2)
    canonicalP0 canonicalC0 r < 0
  rw [canonical_hydrostaticDeviation_eq (by linarith), canonicalH_of_five_le hr]
  have hphi : canonicalPhi r < 1 / 10 :=
    lt_of_le_of_lt
      (antitoneOn_canonicalPhi (Set.mem_Ici.mpr (by norm_num))
        (Set.mem_Ici.mpr (by linarith)) (by linarith))
      canonicalPhi_four_lt
  linarith

/-- Positive attenuation prevents Lamb singularities: $\mathsf{F}_\ell(r; \omega) \ne 0$ for all
$\omega > 0$, $\ell \in \mathbb{N}$, and $r > 0$. -/
theorem canonicalSolarBackground_Fell_ne_zero :
    ∀ ω > 0, ∀ ℓ : ℕ, ∀ r > 0, canonicalSolarBackground.Fell ω ℓ r ≠ 0 := by
  intro ω hω ℓ r hr
  refine canonicalSolarBackground.Fell_ne_zero_of_pos hω hr ?_
  change (0 : ℝ) < 1
  norm_num

/-- Concrete non-vacuous instantiation of the generalized buoyancy wavenumber identity on
`canonicalSolarBackground` at $r = 6$. -/
theorem canonicalSolarBackground_kBuoyancySq_eq :
    canonicalSolarBackground.kBuoyancySq 6 =
      deriv canonicalSolarBackground.phi0Deriv 6 / canonicalSolarBackground.c0 6 ^ 2 -
        deriv (fun t ↦ invScaleHeight canonicalSolarBackground.p0 t /
          canonicalSolarBackground.gamma t) 6 +
        (invScaleHeight canonicalSolarBackground.p0 6 / canonicalSolarBackground.gamma 6) *
          (invScaleHeight (fun t ↦ canonicalSolarBackground.gamma t *
            canonicalSolarBackground.p0 t) 6 -
            invScaleHeight canonicalSolarBackground.p0 6 / canonicalSolarBackground.gamma 6) :=
  canonicalSolarBackground.kBuoyancySq_eq (by norm_num)

/-- Concrete non-vacuous instantiation of the scattering-theory Schrödinger potential equivalence
on `canonicalSolarBackground` at $\omega = 1$, $\ell = 2$, $r = 6$. -/
theorem canonicalSolarBackground_potentialV_eq_scattering :
    canonicalSolarBackground.potentialV 1 2 6 =
      -canonicalSolarBackground.ksfSq 1 6 +
        ((deriv canonicalSolarBackground.phi0Deriv 6 /
          canonicalSolarBackground.c0 6 ^ 2 : ℝ) : ℂ) -
        ((canonicalSolarBackground.etaCoeff 6 / 6 : ℝ) : ℂ) +
        (canonicalSolarBackground.nuSq 1 2 6 - 1 / 4) / (6 : ℂ) ^ 2 := by
  have hF0 : canonicalSolarBackground.F0 1 6 ≠ 0 := by
    have h := canonicalSolarBackground_Fell_ne_zero 1 (by norm_num) 0 6 (by norm_num)
    rwa [SolarBackground.Fell_zero] at h
  have hF2 : canonicalSolarBackground.Fell 1 2 6 ≠ 0 :=
    canonicalSolarBackground_Fell_ne_zero 1 (by norm_num) 2 6 (by norm_num)
  exact canonicalSolarBackground.potentialV_eq_scattering 1 2 (by norm_num) hF0 hF2

end Papers.arxiv_2401_17080
