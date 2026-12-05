module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Cruz-Zamorano,
   "Characterization of finite shift via Herglotz's representation", arXiv:2407.10664 (v1),
   https://arxiv.org/abs/2407.10664, DOI: https://doi.org/10.1016/j.jmaa.2024.128883. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10664.FirstMomentNecessity
public import Papers.arxiv_2407_10664.HerglotzSufficiency

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Characterization of Finite Shift, Cesàro Convergence, and Convergence Rates on the Unit Disc

Formalizes the complete Herglotz characterization of finite shift, the angular-class
characterization under positive hyperbolic step, locally uniform Cesàro convergence on `ℍ`, and
the exact discrete and continuous rates of convergence to the Denjoy–Wolff point on `𝔻` from
Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*
(`arXiv:2407.10664v1`, `main.tex`), all proved under standard Lean
axioms.

## Main declarations

- Complete Herglotz characterization of finite shift:
  `isFiniteShiftUHP_iff_herglotz_cases`, `finiteShift_herglotz_characterization`,
  `herglotzDrift_ne_zero_of_isFiniteShiftUHP`.
- Angular-class equivalence under positive hyperbolic step:
  `isFiniteShiftDiscAt_iff_isAngularClassAt_two`.
- Locally uniform and compact-uniform Cesàro convergence on `ℍ`:
  `tendstoLocallyUniformlyOn_iterate_div_of_isFiniteShiftUHP`,
  `tendstoUniformlyOn_iterate_div_of_isFiniteShiftUHP`.
- Disc Denjoy–Wolff convergence, Cayley identity, and exact discrete convergence rate on `𝔻`:
  `tendstoLocallyUniformlyOn_iterate_denjoyWolff_of_isParabolicDiscAt`,
  `iterate_sub_denjoyWolff_eq_div_cayley`, `discFiniteShiftRateConstant`,
  `discFiniteShiftRateConstant_def`, `discFiniteShiftRateConstant_eq_herglotz`,
  `discFiniteShiftRateConstant_pos_of_isFiniteShiftDiscAt`,
  `tendstoLocallyUniformlyOn_mul_sub_discFiniteShift`,
  `tendstoLocallyUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant`,
  `tendstoUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant`,
  `exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftDiscAt`.
- Continuous-time parabolic semigroup rate of convergence on `𝔻`:
  `tendstoLocallyUniformlyOn_mul_norm_sub_semigroup`,
  `tendstoUniformlyOn_mul_norm_sub_semigroup`,
  `exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftSemigroup`.
- Concrete non-degenerate joint witnesses:
  `twoSidedDiracMap_convergence_and_rate`, `exists_isFiniteShiftSemigroup_rate_witness`.

## Source correspondence

In `main.tex` (`arXiv:2407.10664v1`):

- `\label{thm:shift}` (lines 95–104): `isFiniteShiftUHP_iff_herglotz_cases`,
  `finiteShift_herglotz_characterization`, `herglotzDrift_ne_zero_of_isFiniteShiftUHP`.
- `\label{subsec:remarks}`, Theorem 3.4 (lines 260–263):
  `isFiniteShiftDiscAt_iff_isAngularClassAt_two`.
- `\label{cor:convergence}` (lines 109–114, 271–284):
  `tendstoLocallyUniformlyOn_iterate_div_of_isFiniteShiftUHP`,
  `tendstoUniformlyOn_iterate_div_of_isFiniteShiftUHP`.
- `\label{lemma:gtof}`, Remark 4.3 (lines 120–127, 285–298, 312–316):
  `tendstoLocallyUniformlyOn_iterate_denjoyWolff_of_isParabolicDiscAt`,
  `iterate_sub_denjoyWolff_eq_div_cayley`, `discFiniteShiftRateConstant`,
  `discFiniteShiftRateConstant_eq_herglotz`,
  `tendstoLocallyUniformlyOn_mul_sub_discFiniteShift`,
  `tendstoLocallyUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant`,
  `tendstoUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant`,
  `exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftDiscAt`.
- `\label{thm:semigroup}`, Remark 4.3 (lines 299–316):
  `tendstoLocallyUniformlyOn_mul_norm_sub_semigroup`,
  `tendstoUniformlyOn_mul_norm_sub_semigroup`,
  `exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftSemigroup`.
-/

public section

namespace Papers.arxiv_2407_10664

open Complex Filter MeasureTheory Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

/-! ### Complete Herglotz Characterization of Finite Shift -/

/-- A parabolic self-map `f : ℍ → ℍ` with Denjoy–Wolff point at `∞` has finite shift if and only
if its Herglotz parameters `(β, μ)` satisfy `FiniteShiftHerglotzCaseI f` or
`FiniteShiftHerglotzCaseII f`. -/
theorem isFiniteShiftUHP_iff_herglotz_cases {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    IsFiniteShiftUHP f ↔ FiniteShiftHerglotzCaseI f ∨ FiniteShiftHerglotzCaseII f :=
  ⟨herglotz_cases_of_isFiniteShiftUHP, isFiniteShiftUHP_of_herglotz_cases hf⟩

/-- Complete Herglotz characterization of parabolic half-plane self-maps of finite shift: finite
shift implies `∫_ℝ |t| dμ(t) < +∞`, and is equivalent to the disjunction of the two asymmetric
moment-and-drift regimes `FiniteShiftHerglotzCaseI f` and `FiniteShiftHerglotzCaseII f`. -/
theorem finiteShift_herglotz_characterization {f : ℂ → ℂ} (hf : IsParabolicAtInf f) :
    (IsFiniteShiftUHP f → Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f)) ∧
      (IsFiniteShiftUHP f ↔ FiniteShiftHerglotzCaseI f ∨ FiniteShiftHerglotzCaseII f) :=
  ⟨integrable_abs_of_isFiniteShiftUHP, isFiniteShiftUHP_iff_herglotz_cases hf⟩

/-- Every parabolic self-map of `ℍ` at `∞` of finite shift has nonzero horizontal Herglotz drift
`β - ∫_ℝ t dμ(t) ≠ 0`. -/
theorem herglotzDrift_ne_zero_of_isFiniteShiftUHP {f : ℂ → ℂ} (hf : IsFiniteShiftUHP f) :
    herglotzDrift f ≠ 0 := by
  rcases herglotz_cases_of_isFiniteShiftUHP hf with hI | hII
  · exact (integrable_abs_of_caseI hI).2.ne'
  · exact (integrable_abs_of_caseII hII).2.ne

/-! ### Angular-Class Characterization of Finite Shift under Positive Hyperbolic Step -/

/-- A parabolic self-map `φ : 𝔻 → 𝔻` of positive hyperbolic step with Denjoy–Wolff point
`τ ∈ ∂𝔻` has finite shift if and only if `φ` belongs to the second-order angular regularity class
`C_A^2(τ)`. -/
theorem isFiniteShiftDiscAt_iff_isAngularClassAt_two {φ : ℂ → ℂ} {τ : ℂ}
    (hphs : IsPositiveHyperbolicStepDiscAt φ τ) :
    IsFiniteShiftDiscAt φ τ ↔ IsAngularClassAt 2 φ τ := by
  refine ⟨fun hfs ↦ ?_,
    isFiniteShiftDiscAt_of_isPositiveHyperbolicStepDiscAt_of_isAngularClassAt_two hphs⟩
  have hpar : IsParabolicDiscAt φ τ := (isFiniteShiftDiscAt_iff.mp hfs).1
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hpar
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  let f : ℂ → ℂ := discToUHPConj τ φ
  have hf_fs : IsFiniteShiftUHP f := (finiteShift_disc_iff_uhp hτ hd hm).1.mp hfs
  have hf_par : IsParabolicAtInf f := (isFiniteShiftUHP_iff.mp hf_fs).1
  have hmom : Integrable (fun t : ℝ ↦ |t|) (uhpHerglotzMeasure f) :=
    integrable_abs_of_isFiniteShiftUHP hf_fs
  refine isAngularClassAt_two_of_cayley_conj_integrable_abs hτ hd hm hf_par hmom fun w hw ↦ ?_
  have hw_ne : w ≠ τ := by
    intro h; have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [h, hτ] at hlt; exact lt_irrefl 1 hlt
  dsimp only [f]
  rw [discToUHPConj_def, uhpToDisc_cayleyToUHP hτ_ne hw_ne]

/-! ### Locally Uniform and Compact-Uniform Cesàro Convergence on `ℍ` -/

/-- For every parabolic self-map `f : ℍ → ℍ` of finite shift at `∞`, the normalized iterates
`f^[n] z / n` converge locally uniformly on `ℍ` to the horizontal Herglotz drift
`β - ∫_ℝ t dμ(t)`. -/
theorem tendstoLocallyUniformlyOn_iterate_div_of_isFiniteShiftUHP {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ))
      (fun _ ↦ (herglotzDrift f : ℂ)) atTop upperHalfPlaneSet :=
  tendstoLocallyUniformlyOn_iterate_div_of_cases hf (herglotz_cases_of_isFiniteShiftUHP hf)

/-- For every parabolic self-map `f : ℍ → ℍ` of finite shift at `∞`, the normalized iterates
`f^[n] z / n` converge uniformly on every compact subset `K ⊆ ℍ` to `β - ∫_ℝ t dμ(t)`. -/
theorem tendstoUniformlyOn_iterate_div_of_isFiniteShiftUHP {f : ℂ → ℂ}
    (hf : IsFiniteShiftUHP f) {K : Set ℂ} (hK_sub : K ⊆ upperHalfPlaneSet)
    (hK_cpt : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ))
      (fun _ ↦ (herglotzDrift f : ℂ)) atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet).mp
    (tendstoLocallyUniformlyOn_iterate_div_of_isFiniteShiftUHP hf) K hK_sub hK_cpt

/-! ### Disc Denjoy–Wolff Convergence, Cayley Identity, and Discrete Convergence Rate -/

/-- For every parabolic self-map `g : 𝔻 → 𝔻` with Denjoy–Wolff point `τ ∈ ∂𝔻`, the iterates
`g^[n]` converge locally uniformly on `𝔻` to `τ`. -/
theorem tendstoLocallyUniformlyOn_iterate_denjoyWolff_of_isParabolicDiscAt {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsParabolicDiscAt g τ) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ g^[n] z)
      (fun _ ↦ τ) atTop (ball 0 1) := by
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hg
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  let f : ℂ → ℂ := discToUHPConj τ g
  have hf_par : IsParabolicAtInf f := (isParabolicDiscAt_iff_isParabolicAtInf hτ hd hm).mp hg
  obtain ⟨hf_ne, hdw, _⟩ := isParabolicAtInf_iff.mp hf_par
  have hspec := hf_ne.uhpDenjoyWolffPt_spec
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_cpt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hS_cont : ContinuousOn (cayleyToUHP τ) K :=
    (differentiableOn_cayleyToUHP_ball hτ).continuousOn.mono hK_sub
  have hK'_cpt : IsCompact (cayleyToUHP τ '' K) := hK_cpt.image_of_continuousOn hS_cont
  have hK'_sub : cayleyToUHP τ '' K ⊆ upperHalfPlaneSet := by
    rintro _ ⟨z, hz, rfl⟩; exact im_cayleyToUHP_pos hτ (hK_sub hz)
  obtain ⟨N, hN⟩ := hspec.2.2.2 hdw (cayleyToUHP τ '' K) hK'_sub hK'_cpt (2 / ε + 1)
  filter_upwards [eventually_ge_atTop N] with n hn z hzK
  have hz : z ∈ ball (0 : ℂ) 1 := hK_sub hzK
  have hbig : 2 / ε + 1 < ‖f^[n] (cayleyToUHP τ z)‖ := hN n hn _ ⟨z, hzK, rfl⟩
  have hden_ge : 2 / ε < ‖f^[n] (cayleyToUHP τ z) + I‖ := by
    have htri := norm_add_le (f^[n] (cayleyToUHP τ z) + I) (-I)
    simp only [add_neg_cancel_right, norm_neg, norm_I] at htri
    linarith
  have hden_pos : 0 < ‖f^[n] (cayleyToUHP τ z) + I‖ := lt_trans (by positivity) hden_ge
  rw [dist_comm, Complex.dist_eq, Complex.iterate_sub_eq_div_discToUHPConj hτ hm n hz, norm_div]
  have hnum : ‖(-2 : ℂ) * I * τ‖ = 2 := by
    rw [norm_mul, norm_mul, norm_neg, norm_ofNat, norm_I, hτ]; ring
  rw [hnum, div_lt_iff₀ hden_pos]
  have h2 := (div_lt_iff₀ hε).mp hden_ge
  linarith

/-- Cayley identity expressing the distance vector `g^[n] z - τ` to the boundary Denjoy–Wolff
point `τ ∈ ∂𝔻` in terms of the half-plane conjugate `f = discToUHPConj τ g`. -/
theorem iterate_sub_denjoyWolff_eq_div_cayley {g : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    g^[n] z - τ = -2 * I * τ / ((discToUHPConj τ g)^[n] (cayleyToUHP τ z) + I) :=
  Complex.iterate_sub_eq_div_discToUHPConj hτ hmaps n hz

/-- The asymptotic rate constant `C = 2 / |β - ∫_ℝ t dμ(t)|` for the convergence
`n |g^[n] - τ| → C` of a parabolic disc self-map of finite shift with Denjoy–Wolff point
`τ ∈ ∂𝔻`. -/
noncomputable def discFiniteShiftRateConstant (τ : ℂ) (g : ℂ → ℂ) : ℝ :=
  2 / |herglotzDrift (discToUHPConj τ g)|

/-- Definitional formula for `discFiniteShiftRateConstant`. -/
theorem discFiniteShiftRateConstant_def (τ : ℂ) (g : ℂ → ℂ) :
    discFiniteShiftRateConstant τ g = 2 / |herglotzDrift (discToUHPConj τ g)| := by rfl

/-- Explicit Herglotz formula `C = 2 / |β - ∫_ℝ t dμ(t)|` for `discFiniteShiftRateConstant`. -/
theorem discFiniteShiftRateConstant_eq_herglotz (τ : ℂ) (g : ℂ → ℂ) :
    discFiniteShiftRateConstant τ g =
      2 / |uhpHerglotzShift (discToUHPConj τ g) -
        ∫ t : ℝ, t ∂(uhpHerglotzMeasure (discToUHPConj τ g))| := by
  rw [discFiniteShiftRateConstant_def, herglotzDrift_def]

/-- For every parabolic disc self-map `g` of finite shift at `τ ∈ ∂𝔻`, the asymptotic rate
constant `discFiniteShiftRateConstant τ g` is strictly positive. -/
theorem discFiniteShiftRateConstant_pos_of_isFiniteShiftDiscAt {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) : 0 < discFiniteShiftRateConstant τ g := by
  have hpar : IsParabolicDiscAt g τ := (isFiniteShiftDiscAt_iff.mp hg).1
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hpar
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  have hf_fs : IsFiniteShiftUHP (discToUHPConj τ g) := (finiteShift_disc_iff_uhp hτ hd hm).1.mp hg
  have hd_ne : herglotzDrift (discToUHPConj τ g) ≠ 0 :=
    herglotzDrift_ne_zero_of_isFiniteShiftUHP hf_fs
  rw [discFiniteShiftRateConstant_def]
  exact div_pos two_pos (abs_pos.mpr hd_ne)

/-- Complex-valued convergence rate on `𝔻`: for any parabolic disc self-map `g` of finite shift at
`τ ∈ ∂𝔻`, `n * (g^[n] z - τ)` converges locally uniformly on `𝔻` to
`-2 i τ / (β - ∫_ℝ t dμ(t))`. -/
theorem tendstoLocallyUniformlyOn_mul_sub_discFiniteShift {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℝ) * (g^[n] z - τ))
      (fun _ ↦ -2 * I * τ / (herglotzDrift (discToUHPConj τ g) : ℂ)) atTop (ball 0 1) := by
  have hpar : IsParabolicDiscAt g τ := (isFiniteShiftDiscAt_iff.mp hg).1
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hpar
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  let f : ℂ → ℂ := discToUHPConj τ g
  let d : ℝ := herglotzDrift f
  have hf_fs : IsFiniteShiftUHP f := (finiteShift_disc_iff_uhp hτ hd hm).1.mp hg
  have hd_ne : d ≠ 0 := herglotzDrift_ne_zero_of_isFiniteShiftUHP hf_fs
  have hd_abs : 0 < |d| := abs_pos.mpr hd_ne
  have hd_c_ne : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd_ne
  have hnum_norm : ‖(-2 : ℂ) * I * τ‖ = 2 := by
    rw [norm_mul, norm_mul, norm_neg, norm_ofNat, norm_I, hτ]; ring
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_cpt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hS_cont : ContinuousOn (cayleyToUHP τ) K :=
    (differentiableOn_cayleyToUHP_ball hτ).continuousOn.mono hK_sub
  have hK'_cpt : IsCompact (cayleyToUHP τ '' K) := hK_cpt.image_of_continuousOn hS_cont
  have hK'_sub : cayleyToUHP τ '' K ⊆ upperHalfPlaneSet := by
    rintro _ ⟨z, hz, rfl⟩; exact im_cayleyToUHP_pos hτ (hK_sub hz)
  have hUHP := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_iterate_div_of_isFiniteShiftUHP hf_fs hK'_sub hK'_cpt)
  let δ : ℝ := min (|d| / 2) (ε * |d| ^ 2 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hUHP (δ / 2) (half_pos hδ_pos))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
  refine eventually_atTop.mpr ⟨max (max N₁ N₂) 1, fun n hn z hzK ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ 1).trans hn)
  have hn_c_ne : ((n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn_pos.ne'
  have hz : z ∈ ball (0 : ℂ) 1 := hK_sub hzK
  let w : ℂ := f^[n] (cayleyToUHP τ z) / (n : ℝ) + I / (n : ℝ)
  have hmul_eq : ((n : ℝ) : ℂ) * (g^[n] z - τ) = -2 * I * τ / w := by
    rw [iterate_sub_denjoyWolff_eq_div_cayley hτ hm n hz]
    have hden_eq : f^[n] (cayleyToUHP τ z) + I = ((n : ℝ) : ℂ) * w := by
      dsimp only [w]; field_simp [hn_c_ne]
    change ((n : ℝ) : ℂ) * (-2 * I * τ / (f^[n] (cayleyToUHP τ z) + I)) = -2 * I * τ / w
    rw [hden_eq, mul_div_assoc', mul_div_mul_left _ _ hn_c_ne]
  have h1_lt : ‖f^[n] (cayleyToUHP τ z) / (n : ℝ) - (d : ℂ)‖ < δ / 2 := by
    have h := hN₁ n hn₁ (cayleyToUHP τ z) ⟨z, hzK, rfl⟩
    rwa [dist_comm, Complex.dist_eq] at h
  have h2_lt : ‖I / ((n : ℝ) : ℂ)‖ < δ / 2 := by
    rw [norm_div, norm_I, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
      div_lt_iff₀ hn_pos]
    have hN₂_lt : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn₂)
    have h2' := (div_lt_iff₀ hδ_pos).mp hN₂_lt
    linarith
  have hw_sub : ‖w - (d : ℂ)‖ < δ := by
    have hsplit : w - (d : ℂ) = (f^[n] (cayleyToUHP τ z) / (n : ℝ) - (d : ℂ)) + I / (n : ℝ) := by
      dsimp only [w]; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hw_norm_gt : |d| / 2 < ‖w‖ := by
    have htri : ‖(d : ℂ)‖ - ‖w‖ ≤ ‖(d : ℂ) - w‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at htri
    have hδ_le : δ ≤ |d| / 2 := min_le_left _ _
    linarith
  have hw_pos : 0 < ‖w‖ := lt_trans (half_pos hd_abs) hw_norm_gt
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  rw [dist_comm, Complex.dist_eq, hmul_eq]
  have hdiff_eq : -2 * I * τ / w - -2 * I * τ / (d : ℂ) =
      (-2 * I * τ) * ((d : ℂ) - w) / (w * (d : ℂ)) := by
    field_simp [hw_ne, hd_c_ne]; ring
  rw [hdiff_eq, norm_div, norm_mul, hnum_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_sub_rev]
  have hden_ge : |d| ^ 2 / 2 < ‖w‖ * |d| := by
    have := mul_lt_mul_of_pos_right hw_norm_gt hd_abs
    linarith [show |d| / 2 * |d| = |d| ^ 2 / 2 by ring]
  calc 2 * ‖w - (d : ℂ)‖ / (‖w‖ * |d|)
      < 2 * δ / (‖w‖ * |d|) :=
        div_lt_div_of_pos_right (by linarith) (mul_pos hw_pos hd_abs)
    _ ≤ 2 * δ / (|d| ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge.le
    _ = 4 * δ / |d| ^ 2 := by ring
    _ ≤ ε := by
        rw [div_le_iff₀ (sq_pos_of_pos hd_abs)]
        have hδ_le : δ ≤ ε * |d| ^ 2 / 4 := min_le_right _ _
        linarith

/-- Locally uniform modulus rate of convergence on `𝔻`: `n * ‖g^[n] z - τ‖` converges locally
uniformly on `𝔻` to `discFiniteShiftRateConstant τ g = 2 / |β - ∫_ℝ t dμ(t)|`. -/
theorem tendstoLocallyUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℝ) * ‖g^[n] z - τ‖)
      (fun _ ↦ discFiniteShiftRateConstant τ g) atTop (ball 0 1) := by
  have hpar : IsParabolicDiscAt g τ := (isFiniteShiftDiscAt_iff.mp hg).1
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp (isParabolicDiscAt_iff.mp hpar).2.2.2).1
  have hcomp := uniformContinuous_norm.comp_tendstoLocallyUniformlyOn
    (tendstoLocallyUniformlyOn_mul_sub_discFiniteShift hg)
  have hlim : (norm ∘ fun _ : ℂ ↦ -2 * I * τ / (herglotzDrift (discToUHPConj τ g) : ℂ)) =
      fun _ : ℂ ↦ discFiniteShiftRateConstant τ g := by
    ext z
    simp only [Function.comp_apply, norm_div, norm_mul, norm_neg, norm_ofNat, norm_I, hτ,
      Complex.norm_real, Real.norm_eq_abs, discFiniteShiftRateConstant_def]
    ring
  rw [hlim] at hcomp
  refine hcomp.congr fun n z _ ↦ ?_
  simp only [Function.comp_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg n)]

/-- Uniform modulus rate of convergence on compact subsets `K ⊆ 𝔻`: `n * ‖g^[n] z - τ‖ → C`
uniformly on `K`, where `C = discFiniteShiftRateConstant τ g`. -/
theorem tendstoUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) {K : Set ℂ} (hK_sub : K ⊆ ball (0 : ℂ) 1)
    (hK_cpt : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℝ) * ‖g^[n] z - τ‖)
      (fun _ ↦ discFiniteShiftRateConstant τ g) atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    (tendstoLocallyUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant hg) K hK_sub hK_cpt

/-- Rate of convergence to the Denjoy–Wolff point on `𝔻`: for every parabolic disc self-map `g`
of finite shift with Denjoy–Wolff point `τ ∈ ∂𝔻`, there exists `C > 0` such that
`n * ‖g^[n] - τ‖ → C` uniformly on compact subsets of `𝔻`. -/
theorem exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftDiscAt {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsFiniteShiftDiscAt g τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
      TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℝ) * ‖g^[n] z - τ‖)
        (fun _ ↦ C) atTop K :=
  ⟨discFiniteShiftRateConstant τ g, discFiniteShiftRateConstant_pos_of_isFiniteShiftDiscAt hg,
    fun _ hK_sub hK_cpt ↦
      tendstoUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant hg hK_sub hK_cpt⟩

/-! ### Continuous-Time Rate of Convergence for Parabolic Semigroups of Finite Shift -/

private lemma norm_sub_le_of_mapsTo_ball {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (ball 0 1))
    {r : ℝ} (hr : r < 1) {z w : ℂ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖g z - g w‖ ≤ (2 / (1 - r ^ 2)) * ‖z - w‖ := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw.trans_lt hr)
  have hgz_ball : g z ∈ ball (0 : ℂ) 1 := hm hz_ball
  have hgw_ball : g w ∈ ball (0 : ℂ) 1 := hm hw_ball
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hd hm hz_ball hw_ball
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, norm_div,
    norm_div] at hsp
  have hden_g_le : ‖1 - starRingEnd ℂ (g w) * g z‖ ≤ 2 := by
    have h1 : ‖starRingEnd ℂ (g w) * g z‖ ≤ 1 := by
      rw [norm_mul, RCLike.norm_conj]
      have hgz1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp hgz_ball
      have hgw1 : ‖g w‖ < 1 := mem_ball_zero_iff.mp hgw_ball
      nlinarith [norm_nonneg (g z), norm_nonneg (g w)]
    calc ‖1 - starRingEnd ℂ (g w) * g z‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (g w) * g z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hden_g_pos : 0 < ‖1 - starRingEnd ℂ (g w) * g z‖ := by
    have hlt : ‖starRingEnd ℂ (g w) * g z‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      have hgz1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp hgz_ball
      have hgw1 : ‖g w‖ < 1 := mem_ball_zero_iff.mp hgw_ball
      nlinarith [norm_nonneg (g z), norm_nonneg (g w)]
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (g w) * g z)
    rw [norm_one] at htri; linarith
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z]
  have hden_zw_ge : 1 - r ^ 2 ≤ ‖1 - starRingEnd ℂ w * z‖ := by
    have hmul : ‖starRingEnd ℂ w * z‖ ≤ r ^ 2 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg w]
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * z)
    rw [norm_one] at htri; linarith
  have hleft : ‖g z - g w‖ / 2 ≤ ‖g z - g w‖ / ‖1 - starRingEnd ℂ (g w) * g z‖ :=
    div_le_div_of_nonneg_left (norm_nonneg _) hden_g_pos hden_g_le
  have hright : ‖z - w‖ / ‖1 - starRingEnd ℂ w * z‖ ≤ ‖z - w‖ / (1 - r ^ 2) :=
    div_le_div_of_nonneg_left (norm_nonneg _) h1r_pos hden_zw_ge
  have hcomb : ‖g z - g w‖ / 2 ≤ ‖z - w‖ / (1 - r ^ 2) := hleft.trans (hsp.trans hright)
  calc ‖g z - g w‖ = 2 * (‖g z - g w‖ / 2) := by ring
    _ ≤ 2 * (‖z - w‖ / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hcomb zero_le_two
    _ = (2 / (1 - r ^ 2)) * ‖z - w‖ := by ring

private lemma continuousOn_semigroup_prod {φ : ℝ → ℂ → ℂ} (hsemi : IsHolomorphicSemigroup φ)
    {K : Set ℂ} (hK_sub : K ⊆ ball (0 : ℂ) 1) (hK_cpt : IsCompact K) :
    ContinuousOn (fun p : ℝ × ℂ ↦ φ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  · obtain ⟨gen, hgen⟩ := hsemi.exists_isInfinitesimalGeneratorOf
    obtain ⟨z_max, hz_max_mem, hz_max⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_norm.continuousOn
    let r : ℝ := ‖z_max‖
    have hr : r < 1 := mem_ball_zero_iff.mp (hK_sub hz_max_mem)
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z_max]
    let L : ℝ := 2 / (1 - r ^ 2)
    have hL_pos : 0 < L := by positivity
    rw [Metric.continuousOn_iff]
    rintro ⟨s₀, z₀⟩ ⟨hs₀, hz₀⟩ ε hε
    have hcont_t := Metric.continuousOn_iff.mp (hgen.continuousOn_t (hK_sub hz₀)) s₀ hs₀.1
      (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_t
    let δ₂ : ℝ := (ε / 2) / L
    have hδ₂_pos : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
    rintro ⟨s, z⟩ ⟨hs, hz⟩ hdist
    have hs_dist : dist s s₀ < δ₁ :=
      (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hz_dist : dist z z₀ < δ₂ :=
      (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 : ‖φ s z - φ s z₀‖ ≤ L * ‖z - z₀‖ :=
      norm_sub_le_of_mapsTo_ball (hsemi.differentiableOn hs.1) (hsemi.mapsTo hs.1) hr
        (hz_max hz) (hz_max hz₀)
    have h2 : ‖φ s z₀ - φ s₀ z₀‖ < ε / 2 := by
      simpa [Complex.dist_eq] using hδ₁ s hs.1 hs_dist
    have h1_lt : L * ‖z - z₀‖ < ε / 2 := by
      rw [← Complex.dist_eq]
      calc L * dist z z₀ < L * δ₂ := mul_lt_mul_of_pos_left hz_dist hL_pos
        _ = ε / 2 := mul_div_cancel₀ _ hL_pos.ne'
    change dist (φ s z) (φ s₀ z₀) < ε
    rw [Complex.dist_eq]
    have htri : ‖φ s z - φ s₀ z₀‖ ≤ ‖φ s z - φ s z₀‖ + ‖φ s z₀ - φ s₀ z₀‖ := by
      have : φ s z - φ s₀ z₀ = (φ s z - φ s z₀) + (φ s z₀ - φ s₀ z₀) := by ring
      rw [this]; exact norm_add_le _ _
    linarith

private lemma semigroup_natCast_apply {φ : ℝ → ℂ → ℂ} (hsemi : IsHolomorphicSemigroup φ) :
    ∀ (n : ℕ) {w : ℂ}, w ∈ ball (0 : ℂ) 1 → φ (n : ℝ) w = (φ 1)^[n] w
  | 0, w, hw => by simpa using hsemi.zero_apply hw
  | n + 1, w, hw => by
      rw [Nat.cast_add, Nat.cast_one, add_comm,
        hsemi.add_apply zero_le_one (Nat.cast_nonneg n) hw,
        semigroup_natCast_apply hsemi n hw, Function.iterate_succ_apply']

/-- Uniform rate of convergence on compact subsets `K ⊆ 𝔻` for continuous parabolic semigroups of
finite shift: `t * ‖φ t z - denjoyWolffPt φ‖ → discFiniteShiftRateConstant (denjoyWolffPt φ)
(φ 1)` uniformly on `K` as `t → +∞`. -/
theorem tendstoUniformlyOn_mul_norm_sub_semigroup {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) {K : Set ℂ} (hK_sub : K ⊆ ball (0 : ℂ) 1)
    (hK_cpt : IsCompact K) :
    TendstoUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ t * ‖φ t z - denjoyWolffPt φ‖)
      (fun _ ↦ discFiniteShiftRateConstant (denjoyWolffPt φ) (φ 1)) atTop K := by
  have hsemi : IsHolomorphicSemigroup φ :=
    (isNonEllipticSemigroup_iff.mp (isFiniteShiftSemigroup_iff.mp hφ).1).1
  let τ : ℂ := denjoyWolffPt φ
  let g : ℂ → ℂ := φ 1
  let C : ℝ := discFiniteShiftRateConstant τ g
  have hg_fs : IsFiniteShiftDiscAt g τ := hφ.isFiniteShiftDiscAt_one
  have hC_pos : 0 < C := discFiniteShiftRateConstant_pos_of_isFiniteShiftDiscAt hg_fs
  let K' : Set ℂ := (fun p : ℝ × ℂ ↦ φ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ K)
  have hK'_cpt : IsCompact K' :=
    (isCompact_Icc.prod hK_cpt).image_of_continuousOn
      (continuousOn_semigroup_prod hsemi hK_sub hK_cpt)
  have hK'_sub : K' ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    exact hsemi.mapsTo hs.1 (hK_sub hz)
  have hdisc := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant hg_fs hK'_sub hK'_cpt)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdisc (min (ε / 2) 1) (lt_min (half_pos hε) one_pos))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((C + 1) / (ε / 2))
  refine eventually_atTop.mpr ⟨(max (max N₁ N₂) 1 : ℕ), fun t ht z hzK ↦ ?_⟩
  have ht_ge_one : (1 : ℝ) ≤ t :=
    le_trans (by exact_mod_cast le_max_right (max N₁ N₂) 1) ht
  have ht_nonneg : 0 ≤ t := le_trans zero_le_one ht_ge_one
  let n : ℕ := Nat.floor t
  let s : ℝ := t - (n : ℝ)
  have hn_ge_max : max (max N₁ N₂) 1 ≤ n := Nat.le_floor ht
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn_ge_max)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn_ge_max)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ 1).trans hn_ge_max)
  have hs_nonneg : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le ht_nonneg)
  have hs_lt_one : s < 1 := by dsimp only [s]; linarith [Nat.lt_floor_add_one t]
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs_nonneg, hs_lt_one.le⟩
  have hw_K' : φ s z ∈ K' := ⟨(s, z), ⟨hs_Icc, hzK⟩, rfl⟩
  have hφt : φ t z = g^[n] (φ s z) := by
    have ht_eq : t = (n : ℝ) + s := by dsimp only [s]; ring
    rw [ht_eq, hsemi.add_apply (Nat.cast_nonneg n) hs_nonneg (hK_sub hzK),
      semigroup_natCast_apply hsemi n (hsemi.mapsTo hs_nonneg (hK_sub hzK))]
  have hclose : |(n : ℝ) * ‖g^[n] (φ s z) - τ‖ - C| < min (ε / 2) 1 := by
    have h := hN₁ n hn₁ (φ s z) hw_K'
    rwa [dist_comm, Real.dist_eq] at h
  have hclose_half : |(n : ℝ) * ‖g^[n] (φ s z) - τ‖ - C| < ε / 2 :=
    hclose.trans_le (min_le_left _ _)
  have hbd_n : (n : ℝ) * ‖g^[n] (φ s z) - τ‖ ≤ C + 1 := by
    have h1 := (abs_lt.mp (hclose.trans_le (min_le_right _ _))).2
    linarith
  have hrem : s * ‖g^[n] (φ s z) - τ‖ < ε / 2 := by
    have hnorm_le : ‖g^[n] (φ s z) - τ‖ ≤ (C + 1) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    have hN₂_lt : (C + 1) / (ε / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn₂)
    have hdiv_lt : (C + 1) / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have h2 := (div_lt_iff₀ (half_pos hε)).mp hN₂_lt
      linarith
    calc s * ‖g^[n] (φ s z) - τ‖
        ≤ 1 * ‖g^[n] (φ s z) - τ‖ :=
          mul_le_mul_of_nonneg_right hs_lt_one.le (norm_nonneg _)
      _ = ‖g^[n] (φ s z) - τ‖ := one_mul _
      _ ≤ (C + 1) / (n : ℝ) := hnorm_le
      _ < ε / 2 := hdiv_lt
  rw [dist_comm, Real.dist_eq, hφt]
  have hsplit : t * ‖g^[n] (φ s z) - τ‖ - C =
      ((n : ℝ) * ‖g^[n] (φ s z) - τ‖ - C) + s * ‖g^[n] (φ s z) - τ‖ := by
    dsimp only [s]; ring
  rw [hsplit]
  have habs_s : |s * ‖g^[n] (φ s z) - τ‖| = s * ‖g^[n] (φ s z) - τ‖ :=
    abs_of_nonneg (mul_nonneg hs_nonneg (norm_nonneg _))
  calc |((n : ℝ) * ‖g^[n] (φ s z) - τ‖ - C) + s * ‖g^[n] (φ s z) - τ‖|
      ≤ |(n : ℝ) * ‖g^[n] (φ s z) - τ‖ - C| + |s * ‖g^[n] (φ s z) - τ‖| := abs_add_le _ _
    _ = |(n : ℝ) * ‖g^[n] (φ s z) - τ‖ - C| + s * ‖g^[n] (φ s z) - τ‖ := by rw [habs_s]
    _ < ε / 2 + ε / 2 := add_lt_add hclose_half hrem
    _ = ε := add_halves ε

/-- Locally uniform rate of convergence on `𝔻` for continuous parabolic semigroups of finite
shift. -/
theorem tendstoLocallyUniformlyOn_mul_norm_sub_semigroup {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) :
    TendstoLocallyUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ t * ‖φ t z - denjoyWolffPt φ‖)
      (fun _ ↦ discFiniteShiftRateConstant (denjoyWolffPt φ) (φ 1)) atTop (ball 0 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun _ hK_sub hK_cpt ↦
    tendstoUniformlyOn_mul_norm_sub_semigroup hφ hK_sub hK_cpt

/-- Rate of convergence to the Denjoy–Wolff point for continuous parabolic semigroups of finite
shift: there exists `C > 0` such that `t * ‖φ t - τ‖ → C` uniformly on compact subsets of `𝔻`. -/
theorem exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftSemigroup {φ : ℝ → ℂ → ℂ}
    (hφ : IsFiniteShiftSemigroup φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
      TendstoUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ t * ‖φ t z - denjoyWolffPt φ‖)
        (fun _ ↦ C) atTop K :=
  ⟨discFiniteShiftRateConstant (denjoyWolffPt φ) (φ 1),
    discFiniteShiftRateConstant_pos_of_isFiniteShiftDiscAt hφ.isFiniteShiftDiscAt_one,
    fun _ hK_sub hK_cpt ↦ tendstoUniformlyOn_mul_norm_sub_semigroup hφ hK_sub hK_cpt⟩

/-! ### Concrete Non-Degenerate Joint Witnesses -/

private lemma eqOn_discToUHPConj_uhpToDiscConj {f : ℂ → ℂ} {τ : ℂ} (hτ : ‖τ‖ = 1)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    EqOn (discToUHPConj τ (uhpToDiscConj τ f)) f upperHalfPlaneSet := by
  intro z hz
  have hzI : z + I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; have : 0 < z.im := hz; linarith
  have hfzI : f z + I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; have : 0 < (f z).im := hm hz; linarith
  rw [discToUHPConj_def, uhpToDiscConj_def, cayleyToUHP_uhpToDisc hτ hzI,
    cayleyToUHP_uhpToDisc hτ hfzI]

private lemma herglotzDrift_eq_of_eqOn {f₁ f₂ : ℂ → ℂ} (hf₁ : IsParabolicAtInf f₁)
    (hf₂ : IsParabolicAtInf f₂) (heq : EqOn f₁ f₂ upperHalfPlaneSet) :
    herglotzDrift f₁ = herglotzDrift f₂ := by
  have hrep := hf₁.eq_uhpHerglotzShift_and_uhpHerglotzMeasure (β := uhpHerglotzShift f₂)
    (μ := uhpHerglotzMeasure f₂) fun z hz ↦ (heq hz).trans (hf₂.eq_add_uhpHerglotz hz)
  rw [herglotzDrift_def, herglotzDrift_def, hrep.1, hrep.2]

/-- Concrete non-degenerate joint witness on `ℍ` and `𝔻` using the two-sided rational Herglotz
family `f = twoSidedDiracMap β` (`μ = δ_{-1} + δ_1 ≠ 0` charging both half-lines) and its Cayley
conjugate `g = uhpToDiscConj τ f` at any boundary point `τ ∈ ∂𝔻`: simultaneously realizes finite
shift, positive hyperbolic step, `C_A^2(τ)` regularity, locally uniform Cesàro limit `β`, and
exact disc convergence rate `2 / |β|`. -/
theorem twoSidedDiracMap_convergence_and_rate {β : ℝ} (hβ : β ≠ 0) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    let f := twoSidedDiracMap β
    let g := uhpToDiscConj τ f
    (IsFiniteShiftUHP f ∧ IsPositiveHyperbolicStepUHP f) ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ))
        (fun _ ↦ (β : ℂ)) atTop upperHalfPlaneSet ∧
      (IsFiniteShiftDiscAt g τ ∧ IsAngularClassAt 2 g τ) ∧
      discFiniteShiftRateConstant τ g = 2 / |β| ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℝ) * ‖g^[n] z - τ‖)
        (fun _ ↦ 2 / |β|) atTop (ball 0 1) := by
  intro f g
  have hf_par : IsParabolicAtInf f := isParabolicAtInf_twoSidedDiracMap β
  have hf_fs : IsFiniteShiftUHP f := by
    rcases lt_or_gt_of_ne hβ with hneg | hpos
    · exact isFiniteShiftUHP_twoSidedDiracMap_of_neg hneg
    · exact isFiniteShiftUHP_twoSidedDiracMap_of_pos hpos
  have hf_phs : IsPositiveHyperbolicStepUHP f := finiteShift_imp_positiveHyperbolicStep hf_fs
  have hdrift_f : herglotzDrift f = β := herglotzDrift_twoSidedDiracMap β
  have hcesaro : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ f^[n] z / (n : ℝ))
      (fun _ ↦ (β : ℂ)) atTop upperHalfPlaneSet := by
    simpa [hdrift_f] using tendstoLocallyUniformlyOn_iterate_div_of_isFiniteShiftUHP hf_fs
  have hg_fs : IsFiniteShiftDiscAt g τ :=
    (isFiniteShiftUHP_iff_isFiniteShiftDiscAt hτ hf_par.1.1 hf_par.1.2.1).mp hf_fs
  have hg_ca2 : IsAngularClassAt 2 g τ :=
    (isFiniteShiftDiscAt_iff_isAngularClassAt_two hg_fs.isPositiveHyperbolicStepDiscAt).mp hg_fs
  have hconj_par : IsParabolicAtInf (discToUHPConj τ g) :=
    (isParabolicDiscAt_iff_isParabolicAtInf hτ
      (differentiableOn_uhpToDiscConj hτ hf_par.1.1 hf_par.1.2.1)
      (mapsTo_uhpToDiscConj hτ hf_par.1.2.1)).mp (isFiniteShiftDiscAt_iff.mp hg_fs).1
  have hdrift_conj : herglotzDrift (discToUHPConj τ g) = β :=
    (herglotzDrift_eq_of_eqOn hconj_par hf_par
      (eqOn_discToUHPConj_uhpToDiscConj hτ hf_par.1.2.1)).trans hdrift_f
  have hrate_const : discFiniteShiftRateConstant τ g = 2 / |β| := by
    rw [discFiniteShiftRateConstant_def, hdrift_conj]
  have hrate_conv : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ (n : ℝ) * ‖g^[n] z - τ‖)
      (fun _ ↦ 2 / |β|) atTop (ball 0 1) := by
    simpa [hrate_const] using
      tendstoLocallyUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant hg_fs
  exact ⟨⟨hf_fs, hf_phs⟩, hcesaro, ⟨hg_fs, hg_ca2⟩, hrate_const, hrate_conv⟩

/-- Concrete witness for continuous parabolic semigroups of finite shift: the horizontal
translation semigroup `z ↦ z + t` on `ℍ` conjugated to `𝔻` at `τ = 1` satisfies
`IsFiniteShiftSemigroup`, `IsParabolicSemigroup`, `denjoyWolffPt φ = 1`, exact rate constant `2`,
and `t * ‖φ t z - 1‖ → 2` locally uniformly on `𝔻`. -/
theorem exists_isFiniteShiftSemigroup_rate_witness :
    ∃ φ : ℝ → ℂ → ℂ,
      IsFiniteShiftSemigroup φ ∧ IsParabolicSemigroup φ ∧ denjoyWolffPt φ = 1 ∧
        discFiniteShiftRateConstant (denjoyWolffPt φ) (φ 1) = 2 ∧
        TendstoLocallyUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ t * ‖φ t z - 1‖)
          (fun _ ↦ (2 : ℝ)) atTop (ball 0 1) := by
  let φ : ℝ → ℂ → ℂ := fun t w ↦ uhpToDisc 1 (cayleyToUHP 1 w + (t : ℂ))
  have hC_im : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → 0 < (cayleyToUHP 1 w).im := fun hw ↦
    im_cayleyToUHP_pos norm_one hw
  have hshift_uhp : ∀ (t : ℝ) {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      cayleyToUHP 1 w + (t : ℂ) ∈ upperHalfPlaneSet := fun t {_} hw ↦ by
    change 0 < (cayleyToUHP 1 _ + (t : ℂ)).im
    simpa using hC_im hw
  have hshift_add_I : ∀ (t : ℝ) {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      cayleyToUHP 1 w + (t : ℂ) + I ≠ 0 := fun t {_} hw h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [add_im, ofReal_im, I_im, zero_im, add_zero] at him
    linarith [hC_im hw]
  have hφ_semi : IsHolomorphicSemigroup φ := by
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t _ ↦ ⟨?_, ?_⟩, fun w hw ↦ ?_,
      fun t _ s _ w hw ↦ ?_, ?_⟩
    · exact (differentiableOn_uhpToDisc_uhp 1).comp
        ((differentiableOn_cayleyToUHP_ball norm_one).add (differentiableOn_const (t : ℂ)))
        fun w hw ↦ hshift_uhp t hw
    · exact fun w hw ↦ (bijOn_uhpToDisc norm_one).mapsTo (hshift_uhp t hw)
    · have hw_ne : w ≠ 1 := fun h ↦ by
        have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      dsimp only [φ]
      rw [ofReal_zero, add_zero, uhpToDisc_cayleyToUHP one_ne_zero hw_ne]; rfl
    · dsimp only [φ, Function.comp_apply]
      rw [cayleyToUHP_uhpToDisc norm_one (hshift_add_I s hw), ofReal_add]
      ring_nf
    · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hK_sub hK_cpt
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hcont : ContinuousOn (fun p : ℝ × ℂ ↦ φ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K) :=
        (differentiableOn_uhpToDisc_uhp 1).continuousOn.comp
          (((differentiableOn_cayleyToUHP_ball norm_one).continuousOn.comp
            continuous_snd.continuousOn
            (fun (p : ℝ × ℂ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ K) ↦ hK_sub hp.2)).add
            (Complex.continuous_ofReal.comp continuous_fst).continuousOn)
          fun p hp ↦ hshift_uhp p.1 (hK_sub hp.2)
      have huc := (isCompact_Icc.prod hK_cpt).uniformContinuousOn_of_continuous hcont
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      filter_upwards [Ico_mem_nhdsGE (lt_min one_pos hδ)] with t ht z hz
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
      have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hdist : dist ((0 : ℝ), z) (t, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonpos (by linarith [ht.1])]
        exact lt_of_lt_of_le (by linarith [ht.2]) (min_le_right _ _)
      have hz_ne : z ≠ 1 := fun h ↦ by
        have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz)
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
      have h1 := hδ_spec (0, z) ⟨h0_Icc, hz⟩ (t, z) ⟨ht_Icc, hz⟩ hdist
      have h0_eq : φ 0 z = z := by
        dsimp only [φ]; rw [ofReal_zero, add_zero, uhpToDisc_cayleyToUHP one_ne_zero hz_ne]
      simpa only [id_eq, h0_eq] using h1
  have hφ_ne : IsNonEllipticSemigroup φ := by
    refine isNonEllipticSemigroup_iff.mpr ⟨hφ_semi, fun z hz ↦ ⟨1, one_pos, fun heq ↦ ?_⟩⟩
    have h1 := congrArg (cayleyToUHP 1) heq
    dsimp only [φ] at h1
    rw [cayleyToUHP_uhpToDisc norm_one (hshift_add_I 1 hz)] at h1
    simp at h1
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hφ_0 : ∀ t : ℝ, φ t 0 = (t : ℂ) / ((t : ℂ) + 2 * I) := fun t ↦ by
    dsimp only [φ]
    rw [cayleyToUHP_zero one_ne_zero, uhpToDisc_one]
    have h1 : I + (t : ℂ) - I = (t : ℂ) := by ring
    have h2 : I + (t : ℂ) + I = (t : ℂ) + 2 * I := by ring
    rw [h1, h2]
  have hτ_eq : denjoyWolffPt φ = 1 := by
    have h1 := hφ_ne.tendsto_denjoyWolffPt h0_ball
    have h2 : Tendsto (fun t : ℝ ↦ φ t 0) atTop (𝓝 (1 : ℂ)) := by
      have hdiv : Tendsto (fun t : ℝ ↦ (1 : ℂ) / (1 + (2 * I) / (t : ℂ))) atTop
          (𝓝 ((1 : ℂ) / (1 + 0))) := by
        refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by simp)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact tendsto_const_nhds.div_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)
      rw [add_zero, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hφ_0 t]
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      have hden : (t : ℂ) + 2 * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this
      field_simp [ht_ne, hden]
    exact tendsto_nhds_unique h1 h2
  have hφ_fs : IsFiniteShiftSemigroup φ := by
    refine isFiniteShiftSemigroup_iff.mpr ⟨hφ_ne, 0, h0_ball, 1 / 2, by norm_num, fun t ht ↦ ?_⟩
    rw [hτ_eq, notMem_horodisk_iff_im_cayleyToUHP_le norm_one (hφ_semi.mapsTo ht h0_ball)
      (by norm_num)]
    dsimp only [φ]
    rw [cayleyToUHP_uhpToDisc norm_one (hshift_add_I t h0_ball), cayleyToUHP_zero one_ne_zero]
    norm_num
  have hφ1_eq : φ 1 = uhpToDiscConj 1 (fun z : ℂ ↦ z + (1 : ℂ)) := by
    ext w; simp [φ, uhpToDiscConj_def]
  have hadd1 := Complex.isParabolicAtInf_add_real (β := (1 : ℝ)) one_ne_zero
  have hconj1_par : IsParabolicAtInf (discToUHPConj 1 (φ 1)) := by
    have h1 := hφ_fs.isParabolicDiscAt_one
    rw [hτ_eq] at h1
    exact (isParabolicDiscAt_iff_isParabolicAtInf norm_one
      (hφ_semi.differentiableOn zero_le_one) (hφ_semi.mapsTo zero_le_one)).mp h1
  have hdrift1 : herglotzDrift (discToUHPConj 1 (φ 1)) = 1 := by
    have heq : EqOn (discToUHPConj 1 (φ 1)) (fun z : ℂ ↦ z + (1 : ℂ)) upperHalfPlaneSet := by
      rw [hφ1_eq]
      exact eqOn_discToUHPConj_uhpToDiscConj norm_one hadd1.1.1.2.1
    rw [herglotzDrift_eq_of_eqOn hconj1_par hadd1.1 heq, herglotzDrift_def, hadd1.2.1, hadd1.2.2]
    simp
  have hrate : discFiniteShiftRateConstant (denjoyWolffPt φ) (φ 1) = 2 := by
    rw [hτ_eq, discFiniteShiftRateConstant_def, hdrift1]
    norm_num
  have hconv : TendstoLocallyUniformlyOn (fun (t : ℝ) (z : ℂ) ↦ t * ‖φ t z - 1‖)
      (fun _ ↦ (2 : ℝ)) atTop (ball 0 1) := by
    have h := tendstoLocallyUniformlyOn_mul_norm_sub_semigroup hφ_fs
    rwa [hrate, hτ_eq] at h
  exact ⟨φ, hφ_fs, hφ_fs.isParabolicSemigroup, hτ_eq, hrate, hconv⟩

end Papers.arxiv_2407_10664
