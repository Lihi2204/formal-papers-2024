module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.MetricRegularity
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A Priori Geodesic Bounds and Global Peano Existence

Establishes factored a priori bounds (energy, angular momentum, retarded-time growth, and linear
Grönwall growth of the radial null energy `geoK`) along future causal Bondi–Sachs geodesics,
together with global Peano ODE existence on `(-1, ∞)` for globally bounded continuous vector fields,
inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `geoK`, `geoCgr`, `geoCΔ`, `geoCgu`, `geoCK`
- `geodesic_apriori_on_convex`, `geodesic_geoK_psi_le`, `exists_global_peano_on_Ioi`

## Source correspondence

Supports Section 1 (`\eqref{me}`) and Section 3 (lines 856–861, future causal geodesic
completeness in Theorem `\ref{M}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Factored a priori bounds along Bondi–Sachs geodesics -/

/-- Radial null quantity `K(s) = g(u(s), r(s)) * (q(u(s), r(s)) * u'(s) + r'(s))` along `γ`. -/
noncomputable def geoK (g q : ℝ → ℝ → ℝ) (γ : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  g (γ s 0) (γ s 1) * (q (γ s 0) (γ s 1) * deriv γ s 0 + deriv γ s 1)

/-- Defining equation for `geoK`. -/
theorem geoK_def (g q : ℝ → ℝ → ℝ) (γ : ℝ → Fin 4 → ℝ) (s : ℝ) :
    geoK g q γ s = g (γ s 0) (γ s 1) * (q (γ s 0) (γ s 1) * deriv γ s 0 + deriv γ s 1) := by
  rfl

/-- Constant `C_gr = 4π c² ‖h‖_X²` controlling radial metric derivatives. -/
noncomputable def geoCgr (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  4 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2

/-- Defining equation for `geoCgr`. -/
theorem geoCgr_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    geoCgr ε h = 4 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 := by rfl

/-- Auxiliary constant `C_Δ = (1 + c) ‖h‖_X / 2 * (1 + 2 / ε)`. -/
noncomputable def geoCΔ (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  (1 + 5 / (ε * (1 - ε))) * xNorm ε h / 2 * (1 + 2 / ε)

/-- Defining equation for `geoCΔ`. -/
theorem geoCΔ_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    geoCΔ ε h = (1 + 5 / (ε * (1 - ε))) * xNorm ε h / 2 * (1 + 2 / ε) := by rfl

/-- Constant `C_gu = 8π c ‖h‖_X C_Δ / (1 + ε)` controlling `u`-derivatives of `g` and `q`. -/
noncomputable def geoCgu (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  8 * Real.pi * (5 / (ε * (1 - ε))) * xNorm ε h * geoCΔ ε h / (1 + ε)

/-- Defining equation for `geoCgu`. -/
theorem geoCgu_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    geoCgu ε h = 8 * Real.pi * (5 / (ε * (1 - ε))) * xNorm ε h * geoCΔ ε h / (1 + ε) := by rfl

/-- Linear Grönwall constant `C_K = (2 / k² + 1) C_gu` for `geoK`. -/
noncomputable def geoCK (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  (2 / metricLowerBound ε h ^ 2 + 1) * geoCgu ε h

/-- Defining equation for `geoCK`. -/
theorem geoCK_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    geoCK ε h = (2 / metricLowerBound ε h ^ 2 + 1) * geoCgu ε h := by rfl

private lemma geo_r_pos_on_convex {h : ℝ → ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hJ_nn : ∀ s ∈ J, 0 ≤ s) {γ : ℝ → Fin 4 → ℝ}
    (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J) (hr0 : 0 < γ 0 1) :
    ∀ s ∈ J, 0 < γ s 1 := by
  obtain ⟨hr_ne, _, hdiff, _⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  have hcont_γ : ContinuousOn γ J := fun s hs ↦ (hdiff s hs).1.continuousAt.continuousWithinAt
  intro s hs; by_contra hle; push Not at hle
  have hlt : γ s 1 < 0 := lt_of_le_of_ne hle (hr_ne s hs)
  have hsub : Icc 0 s ⊆ J := hJ.ordConnected.out h0 hs
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (hJ_nn s hs)
    ((continuous_apply 1).comp_continuousOn (hcont_γ.mono hsub)) ⟨hlt.le, hr0.le⟩
  exact hr_ne t (hsub ht) ht0

private lemma geo_causal_pt {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {γ : ℝ → Fin 4 → ℝ} {s : ℝ}
    (hu : 0 ≤ γ s 0) (hr : 0 < γ s 1)
    (hE : bondiQuadraticForm (metricG h) (metricQ h) (γ s) (deriv γ s) ≤ 0)
    (hKs : 0 < geoK (metricG h) (metricQ h) γ s) :
    IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) ∧
      0 ≤ deriv γ s 0 ∧
      deriv γ s 0 ≤ (2 / metricLowerBound ε h ^ 2) * geoK (metricG h) (metricQ h) γ s := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh hu hr.le
  have hg_pos : 0 < g (γ s 0) (γ s 1) := hk_pos.trans_le hbd.1
  have hq_pos : 0 < q (γ s 0) (γ s 1) := hk_pos.trans_le hbd.2.2.1
  let X := q (γ s 0) (γ s 1) * deriv γ s 0
  let Y := q (γ s 0) (γ s 1) * deriv γ s 0 + 2 * deriv γ s 1
  have hsum_pos : 0 < X + Y := by
    have : 2 * geoK g q γ s = g (γ s 0) (γ s 1) * (X + Y) := by
      dsimp only [geoK, X, Y]; ring
    nlinarith
  have hprod_nn : 0 ≤ g (γ s 0) (γ s 1) * deriv γ s 0 * Y := by
    rw [bondiQuadraticForm_apply] at hE
    have hang : 0 ≤ (γ s 1) ^ 2 * (deriv γ s 2) ^ 2 +
        (γ s 1) ^ 2 * Real.sin (γ s 2) ^ 2 * (deriv γ s 3) ^ 2 := by positivity
    dsimp only [Y]; linarith
  have hXY_nn : 0 ≤ X * Y := by
    have : q (γ s 0) (γ s 1) * (g (γ s 0) (γ s 1) * deriv γ s 0 * Y) =
        g (γ s 0) (γ s 1) * (X * Y) := by dsimp only [X]; ring
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hq_pos.le hprod_nn).trans_eq this) hg_pos
  have hX_nn : 0 ≤ X := by by_contra hlt; push Not at hlt; nlinarith
  have hY_nn : 0 ≤ Y := by by_contra hlt; push Not at hlt; nlinarith
  have hv0_nn : 0 ≤ deriv γ s 0 := nonneg_of_mul_nonneg_right hX_nn hq_pos
  have hv_ne : deriv γ s ≠ 0 := fun hzero ↦ by simp [X, Y, hzero] at hsum_pos
  have hku : k ^ 2 * deriv γ s 0 ≤ 2 * geoK g q γ s := by
    have h1 : k * k ≤ g (γ s 0) (γ s 1) * q (γ s 0) (γ s 1) :=
      mul_le_mul hbd.1 hbd.2.2.1 hk_pos.le hg_pos.le
    have h2 : g (γ s 0) (γ s 1) * q (γ s 0) (γ s 1) * deriv γ s 0 ≤ 2 * geoK g q γ s := by
      have : 2 * geoK g q γ s - g (γ s 0) (γ s 1) * q (γ s 0) (γ s 1) * deriv γ s 0 =
          g (γ s 0) (γ s 1) * Y := by dsimp only [geoK, Y]; ring
      nlinarith
    exact (mul_le_mul_of_nonneg_right (by ring_nf at h1 ⊢; exact h1) hv0_nn).trans h2
  refine ⟨(isFutureCausalBondiVec_iff g q _ _).mpr ⟨hE, hv0_nn, hY_nn, hv_ne⟩, hv0_nn, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk_pos)]; linarith

private lemma geoK0_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {J : Set ℝ} (h0 : (0 : ℝ) ∈ J)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu0 : 0 ≤ γ 0 0) (hr0 : 0 < γ 0 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) (γ 0) (deriv γ 0)) :
    0 < geoK (metricG h) (metricQ h) γ 0 := by
  obtain ⟨_, hpole, _, _⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  obtain ⟨hE0, hv0_nn, hY0_nn, hv0_ne⟩ := (isFutureCausalBondiVec_iff _ _ _ _).mp hfc0
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have hbd0 := metricG_and_metricQ_bounds hε₀ hε₁ hh hu0 hr0.le
  have hg0_pos : 0 < metricG h (γ 0 0) (γ 0 1) := hk_pos.trans_le hbd0.1
  have hq0_pos : 0 < metricQ h (γ 0 0) (γ 0 1) := hk_pos.trans_le hbd0.2.2.1
  by_contra hle; push Not at hle
  have hsum_le : metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 +
      (metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 + 2 * deriv γ 0 1) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have : 0 < 2 * geoK (metricG h) (metricQ h) γ 0 := by
      rw [show 2 * geoK (metricG h) (metricQ h) γ 0 =
        metricG h (γ 0 0) (γ 0 1) * (metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 +
          (metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 + 2 * deriv γ 0 1)) from by dsimp [geoK]; ring]
      exact mul_pos hg0_pos hgt
    linarith
  have hX0_nn : 0 ≤ metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 := mul_nonneg hq0_pos.le hv0_nn
  have hu0_z : deriv γ 0 0 = 0 :=
    (mul_eq_zero.mp (by linarith : metricQ h (γ 0 0) (γ 0 1) * deriv γ 0 0 = 0)).resolve_left
      hq0_pos.ne'
  have hr0_z : deriv γ 0 1 = 0 := by linarith [hu0_z]
  rw [bondiQuadraticForm_apply, hu0_z, hr0_z] at hE0
  have hsq2 : (γ 0 1) ^ 2 * (deriv γ 0 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (γ 0 1 * deriv γ 0 2),
      sq_nonneg (γ 0 1 * Real.sin (γ 0 2) * deriv γ 0 3)]
  have hsq3 : (γ 0 1) ^ 2 * Real.sin (γ 0 2) ^ 2 * (deriv γ 0 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (γ 0 1 * deriv γ 0 2),
      sq_nonneg (γ 0 1 * Real.sin (γ 0 2) * deriv γ 0 3)]
  have hv2_z : deriv γ 0 2 = 0 := by
    rcases mul_eq_zero.mp hsq2 with h1 | h2
    · exact absurd (sq_eq_zero_iff.mp h1) hr0.ne'
    · exact sq_eq_zero_iff.mp h2
  have hv3_z : deriv γ 0 3 = 0 := by
    by_cases hsin0 : Real.sin (γ 0 2) = 0
    · exact hpole 0 h0 hsin0
    · rcases mul_eq_zero.mp hsq3 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd (sq_eq_zero_iff.mp h1) hr0.ne'
        · exact absurd (sq_eq_zero_iff.mp h2) hsin0
      · exact sq_eq_zero_iff.mp h3
  exact hv0_ne (by ext i; fin_cases i <;> assumption)

private lemma hasDerivAt_geoK {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ s ∈ J, 0 ≤ γ s 0) (hr_pos : ∀ s ∈ J, 0 < γ s 1) :
    ∀ s ∈ interior J, HasDerivAt (geoK (metricG h) (metricQ h) γ)
      ((1 / 2) * (metricG h (γ s 0) (γ s 1) *
          derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
          derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
            metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2 +
        (derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
          metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s) s := by
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  obtain ⟨_, _, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  intro s hs_int; have hs : s ∈ J := interior_subset hs_int
  have hdγ := hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt
  have hdv := hasDerivAt_pi.mp (hdiff s hs).2.hasDerivAt
  have hmem : ∀ᶠ t in 𝓝 s, γ t 0 ∈ Ici (0 : ℝ) ∧ γ t 1 ∈ Ici (0 : ℝ) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hs_int] with t ht
    exact ⟨hu_nn t ht, (hr_pos t ht).le⟩
  have hdg := hasDerivAt_comp_uncurry_Ici hg_c1 (hdγ 0) (hdγ 1) hmem
  have hdq := hasDerivAt_comp_uncurry_Ici hq_c1 (hdγ 0) (hdγ 1) hmem
  refine ((hdg.fun_mul ((hdq.fun_mul (hdv 0)).fun_add (hdv 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hg0 : metricG h (γ s 0) (γ s 1) ≠ 0 := (metricG_pos h _ _).ne'
  have hd0 := eq_neg_of_add_eq_zero_left (hgeo s hs 0)
  have hd1 := eq_neg_of_add_eq_zero_left (hgeo s hs 1)
  simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def, bondiPartialMetric_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.zero_apply] at hd0 hd1
  dsimp only [geoK]; rw [hd0, hd1]; field_simp [hg0]; ring

private lemma geoK_coeff_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |(1 / 2) * (metricG h u r * derivWithin (fun u' ↦ metricQ h u' r) (Ici 0) u -
        derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u * metricQ h u r)| ≤
      geoCgu ε h / (1 + u) ^ (1 + 2 * ε) ∧
    |derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u / metricG h u r| ≤
      geoCgu ε h / (1 + u) ^ (1 + 2 * ε) := by
  obtain ⟨_, _, hgu_qu, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh hu hr
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have hg_pos : 0 < metricG h u r := hk_pos.trans_le hbd.1
  have hq_pos : 0 < metricQ h u r := hk_pos.trans_le hbd.2.2.1
  have hgu_b := (hgu_qu u hu r hr).1; have hqu_b := (hgu_qu u hu r hr).2
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCgu_nn : 0 ≤ geoCgu ε h := by dsimp only [geoCgu, geoCΔ]; positivity
  change |derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u| ≤
    geoCgu ε h * metricG h u r / (1 + u) ^ (1 + 2 * ε) at hgu_b
  change |derivWithin (fun u' ↦ metricQ h u' r) (Ici 0) u| ≤
    geoCgu ε h / (1 + u) ^ (1 + 2 * ε) at hqu_b
  have hgu_g : |derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u / metricG h u r| ≤
      geoCgu ε h / (1 + u) ^ (1 + 2 * ε) := by
    rw [abs_div, abs_of_pos hg_pos, div_le_iff₀ hg_pos]
    exact hgu_b.trans_eq (by ring)
  refine ⟨?_, hgu_g⟩
  rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 from by norm_num]
  have ht1 : |metricG h u r * derivWithin (fun u' ↦ metricQ h u' r) (Ici 0) u| ≤
      geoCgu ε h / (1 + u) ^ (1 + 2 * ε) := by
    rw [abs_mul, abs_of_pos hg_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hbd.2.1).trans hqu_b
  have ht2 : |derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u * metricQ h u r| ≤
      geoCgu ε h / (1 + u) ^ (1 + 2 * ε) := by
    rw [abs_mul, abs_of_pos hq_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) hbd.2.2.2).trans
      (hgu_b.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hCgu_nn hbd.2.1)
        (Real.rpow_nonneg (by linarith) _)))
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht1 ht2))
    (by norm_num)).trans_eq (by ring)

private lemma geoK_pos_on_convex {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hJ_nn : ∀ s ∈ J, 0 ≤ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ s ∈ J, 0 ≤ γ s 0) (hr_pos : ∀ s ∈ J, 0 < γ s 1)
    (hE_le : ∀ s ∈ J, bondiQuadraticForm (metricG h) (metricQ h) (γ s) (deriv γ s) ≤ 0)
    (hK0_pos : 0 < geoK (metricG h) (metricQ h) γ 0) :
    ∀ s ∈ J, 0 < geoK (metricG h) (metricQ h) γ s := by
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  obtain ⟨_, _, hdiff, _⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  have hcont_γ : ContinuousOn γ J := fun s hs ↦ (hdiff s hs).1.continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn (deriv γ) J :=
    fun s hs ↦ (hdiff s hs).2.continuousAt.continuousWithinAt
  have hcont_ur : ContinuousOn (fun s ↦ (γ s 0, γ s 1)) J :=
    ((continuous_apply 0).comp_continuousOn hcont_γ).prodMk
      ((continuous_apply 1).comp_continuousOn hcont_γ)
  have hcont_K : ContinuousOn (geoK (metricG h) (metricQ h) γ) J :=
    (hg_c1.continuousOn.comp hcont_ur fun s hs ↦ ⟨hu_nn s hs, (hr_pos s hs).le⟩).mul
      (((hq_c1.continuousOn.comp hcont_ur fun s hs ↦ ⟨hu_nn s hs, (hr_pos s hs).le⟩).mul
        ((continuous_apply 0).comp_continuousOn hcont_v)).add
        ((continuous_apply 1).comp_continuousOn hcont_v))
  have hd_K := hasDerivAt_geoK hε₀ hε₁ hh hsol hγ hu_nn hr_pos
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCgu_nn : 0 ≤ geoCgu ε h := by dsimp only [geoCgu, geoCΔ]; positivity
  intro s₁ hs₁; by_contra hle; push Not at hle
  let Z := {s ∈ Icc 0 s₁ | geoK (metricG h) (metricQ h) γ s ≤ 0}
  have hZ_ne : Z.Nonempty := ⟨s₁, ⟨hJ_nn s₁ hs₁, le_rfl⟩, hle⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun s hs ↦ hs.1.1⟩
  let s_star := sInf Z
  have hs_ge0 : 0 ≤ s_star := le_csInf hZ_ne fun s hs ↦ hs.1.1
  have hs_le1 : s_star ≤ s₁ := csInf_le hZ_bdd ⟨⟨hJ_nn s₁ hs₁, le_rfl⟩, hle⟩
  have hsub_s1 : Icc 0 s₁ ⊆ J := hJ.ordConnected.out h0 hs₁
  have hs_memZ : s_star ∈ Z :=
    (isClosed_Icc.isClosed_le (hcont_K.mono hsub_s1) continuousOn_const).csInf_mem hZ_ne hZ_bdd
  have hs_pos : 0 < s_star := lt_of_le_of_ne hs_ge0 fun heq ↦ by
    rw [← heq] at hs_memZ; linarith [hs_memZ.2, hK0_pos]
  have hlt_before : ∀ s ∈ Ico 0 s_star, 0 < geoK (metricG h) (metricQ h) γ s := fun s hs ↦ by
    by_contra hle'; push Not at hle'
    exact not_lt_of_ge (csInf_le hZ_bdd ⟨⟨hs.1, hs.2.le.trans hs_le1⟩, hle'⟩) hs.2
  obtain ⟨U_bd, hU_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_apply 0).comp_continuousOn hcont_v).mono
      ((Icc_subset_Icc_right hs_le1).trans hsub_s1))
  let U_m := max U_bd 0; let M_K := geoCK ε h * U_m + 1
  let Φ_pos := fun s ↦ geoK (metricG h) (metricQ h) γ s * Real.exp (M_K * s)
  have hcont_Φ : ContinuousOn Φ_pos (Icc 0 s_star) :=
    (hcont_K.mono ((Icc_subset_Icc_right hs_le1).trans hsub_s1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hd_Φ : ∀ s ∈ interior (Icc 0 s_star), 0 ≤ deriv Φ_pos s := fun s hs_i ↦ by
    rw [interior_Icc] at hs_i
    have hsJ : s ∈ J := hsub_s1 ⟨hs_i.1.le, hs_i.2.le.trans hs_le1⟩
    have hs_intJ : s ∈ interior J := mem_interior.mpr
      ⟨Ioo 0 s_star, fun t ht ↦ hsub_s1 ⟨ht.1.le, ht.2.le.trans hs_le1⟩, isOpen_Ioo, hs_i⟩
    have hhd : HasDerivAt Φ_pos
        (((1 / 2) * (metricG h (γ s 0) (γ s 1) *
            derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
            derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
              metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2 +
          (derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
            metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s) *
          Real.exp (M_K * s) +
        geoK (metricG h) (metricQ h) γ s * (Real.exp (M_K * s) * M_K)) s := by
      simpa [Φ_pos] using (hd_K s hs_intJ).fun_mul (((hasDerivAt_id' s).const_mul M_K).exp)
    rw [hhd.deriv]
    have hmul :
        ((1 / 2) * (metricG h (γ s 0) (γ s 1) *
            derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
            derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
              metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2 +
          (derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
            metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s) *
          Real.exp (M_K * s) +
        geoK (metricG h) (metricQ h) γ s * (Real.exp (M_K * s) * M_K) =
        ((1 / 2) * (metricG h (γ s 0) (γ s 1) *
            derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
            derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
              metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2 +
          (derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
            metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s +
          M_K * geoK (metricG h) (metricQ h) γ s) * Real.exp (M_K * s) := by ring
    rw [hmul]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hK_gt := hlt_before s ⟨hs_i.1.le, hs_i.2⟩
    obtain ⟨_, hu'_nn, hu'_leK⟩ :=
      geo_causal_pt hε₀ hε₁ hh (hu_nn s hsJ) (hr_pos s hsJ) (hE_le s hsJ) hK_gt
    have hU_abs : |deriv γ s 0| ≤ U_bd := by
      simpa [Real.norm_eq_abs] using hU_bd s ⟨hs_i.1.le, hs_i.2.le⟩
    have hu'_leU : deriv γ s 0 ≤ U_m :=
      (le_abs_self _).trans (hU_abs.trans (le_max_left _ _))
    have hcb := geoK_coeff_bounds hε₀ hε₁ hh hsol (hu_nn s hsJ) (hr_pos s hsJ).le
    have hc1 : geoCgu ε h / (1 + γ s 0) ^ (1 + 2 * ε) ≤ geoCgu ε h :=
      (div_le_div_of_nonneg_left hCgu_nn zero_lt_one
        (Real.one_le_rpow (by linarith [hu_nn s hsJ]) (by linarith))).trans_eq (div_one _)
    have ht1 : |(1 / 2) * (metricG h (γ s 0) (γ s 1) *
          derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
          derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
            metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2| ≤
        geoCgu ε h * U_m * ((2 / metricLowerBound ε h ^ 2) * geoK (metricG h) (metricQ h) γ s) := by
      rw [abs_mul, abs_pow, abs_of_nonneg hu'_nn, sq]
      exact (mul_le_mul (hcb.1.trans hc1) (mul_le_mul hu'_leU hu'_leK hu'_nn (le_max_right _ _))
        (mul_nonneg hu'_nn hu'_nn) hCgu_nn).trans_eq (by ring)
    have ht2 : |(derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
          metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s| ≤
        geoCgu ε h * U_m * geoK (metricG h) (metricQ h) γ s := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu'_nn, abs_of_pos hK_gt]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hcb.2.trans hc1) hu'_leU hu'_nn hCgu_nn) hK_gt.le
    have habs_dK : |(1 / 2) * (metricG h (γ s 0) (γ s 1) *
          derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
          derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
            metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2 +
        (derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
          metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s| ≤
        geoCK ε h * U_m * geoK (metricG h) (metricQ h) γ s :=
      ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [geoCK]; ring)
    have hlow := (neg_abs_le _).trans' (neg_le_neg habs_dK)
    dsimp only [M_K]; linarith [hK_gt]
  have hdiff_Φ : DifferentiableOn ℝ Φ_pos (interior (Icc 0 s_star)) := fun s hs_i ↦ by
    rw [interior_Icc] at hs_i
    have hs_intJ : s ∈ interior J := mem_interior.mpr
      ⟨Ioo 0 s_star, fun t ht ↦ hsub_s1 ⟨ht.1.le, ht.2.le.trans hs_le1⟩, isOpen_Ioo, hs_i⟩
    exact ((hd_K s hs_intJ).fun_mul
      (((hasDerivAt_id' s).const_mul M_K).exp)).differentiableAt.differentiableWithinAt
  have h0_le := (monotoneOn_of_deriv_nonneg (convex_Icc 0 s_star) hcont_Φ hdiff_Φ hd_Φ)
    ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
  dsimp only [Φ_pos] at h0_le; rw [mul_zero, Real.exp_zero, mul_one] at h0_le
  have hKs_le : Φ_pos s_star ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs_memZ.2 (Real.exp_pos _).le
  linarith [hK0_pos]

private lemma geo_u_deriv_bound {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hJ_nn : ∀ s ∈ J, 0 ≤ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ s ∈ J, 0 ≤ γ s 0) (hr_pos : ∀ s ∈ J, 0 < γ s 1) (hu0_nn : 0 ≤ deriv γ 0 0) :
    ∀ s ∈ J, deriv γ s 0 ≤
      deriv γ 0 0 * Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) := by
  obtain ⟨hg_c1, hq_c1, hgu_qu, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  obtain ⟨_, _, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  have hcont_γ : ContinuousOn γ J := fun s hs ↦ (hdiff s hs).1.continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn (deriv γ) J :=
    fun s hs ↦ (hdiff s hs).2.continuousAt.continuousWithinAt
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  let A_u := geoCgr ε h + geoCgu ε h
  have hCgr_nn : 0 ≤ geoCgr ε h := by dsimp only [geoCgr]; positivity
  have hCgu_nn : 0 ≤ geoCgu ε h := by dsimp only [geoCgu, geoCΔ]; positivity
  have hAu_nn : 0 ≤ A_u := add_nonneg hCgr_nn hCgu_nn
  let Ψ_u := fun u : ℝ ↦ -(A_u / (2 * ε * metricLowerBound ε h)) * (1 + u) ^ (-(2 * ε))
  let F_u := fun s ↦ deriv γ s 0 * Real.exp (-Ψ_u (γ s 0))
  have hcont_Fu : ContinuousOn F_u J :=
    ((continuous_apply 0).comp_continuousOn hcont_v).mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul ((continuousOn_const.add
        ((continuous_apply 0).comp_continuousOn hcont_γ)).rpow_const
          fun s hs ↦ Or.inl (by dsimp; linarith [hu_nn s hs]))).neg))
  have hd_Ψu : ∀ s ∈ interior J, HasDerivAt (fun t ↦ Ψ_u (γ t 0))
      ((A_u / metricLowerBound ε h) * (1 + γ s 0) ^ (-(1 + 2 * ε)) * deriv γ s 0) s :=
    fun s hs_i ↦ by
      have hs : s ∈ J := interior_subset hs_i
      have hdγ0 := (hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt) 0
      have hu1 : 0 < 1 + γ s 0 := by linarith [hu_nn s hs]
      refine (((hdγ0.const_add 1).rpow_const (Or.inl hu1.ne') (p := -(2 * ε))).const_mul
        (-(A_u / (2 * ε * metricLowerBound ε h)))).congr_deriv ?_
      rw [show -(2 * ε) - 1 = -(1 + 2 * ε) from by ring]
      field_simp [hε₀.ne', hk_pos.ne']
  have hd_Fu : ∀ s ∈ interior J, HasDerivAt F_u
      ((deriv (deriv γ) s 0 - (A_u / metricLowerBound ε h) * (1 + γ s 0) ^ (-(1 + 2 * ε)) *
          (deriv γ s 0) ^ 2) * Real.exp (-Ψ_u (γ s 0))) s ∧
      deriv (deriv γ) s 0 ≤
        (A_u / metricLowerBound ε h) * (1 + γ s 0) ^ (-(1 + 2 * ε)) * (deriv γ s 0) ^ 2 :=
    fun s hs_i ↦ by
      have hs : s ∈ J := interior_subset hs_i
      have hdv0 := (hasDerivAt_pi.mp (hdiff s hs).2.hasDerivAt) 0
      refine ⟨(hdv0.fun_mul (hd_Ψu s hs_i).fun_neg.exp).congr_deriv (by ring), ?_⟩
      have hd0 := eq_neg_of_add_eq_zero_left (hgeo s hs 0)
      simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def,
        bondiPartialMetric_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.zero_apply] at hd0
      have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs).le
      have hg_pos : 0 < metricG h (γ s 0) (γ s 1) := hk_pos.trans_le hbd.1
      have hrad := metricG_and_metricQ_radial_bounds hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs).le
      have hgu_b : |derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0)| ≤
          geoCgu ε h * metricG h (γ s 0) (γ s 1) / (1 + γ s 0) ^ (1 + 2 * ε) :=
        (hgu_qu (γ s 0) (hu_nn s hs) (γ s 1) (hr_pos s hs).le).1
      rw [show deriv (deriv γ) s 0 =
          ((derivWithin (metricG h (γ s 0)) (Ici 0) (γ s 1) * metricQ h (γ s 0) (γ s 1) +
              metricG h (γ s 0) (γ s 1) * derivWithin (metricQ h (γ s 0)) (Ici 0) (γ s 1) -
              2 * derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0)) /
            (2 * metricG h (γ s 0) (γ s 1))) * (deriv γ s 0) ^ 2 -
          (γ s 1 / metricG h (γ s 0) (γ s 1)) *
            ((deriv γ s 2) ^ 2 + Real.sin (γ s 2) ^ 2 * (deriv γ s 3) ^ 2) from by
        rw [hd0]; field_simp [hg_pos.ne']; ring]
      have hang_nn : 0 ≤ (γ s 1 / metricG h (γ s 0) (γ s 1)) *
          ((deriv γ s 2) ^ 2 + Real.sin (γ s 2) ^ 2 * (deriv γ s 3) ^ 2) :=
        mul_nonneg (div_nonneg (hr_pos s hs).le hg_pos.le) (by positivity)
      have h1 : derivWithin (metricG h (γ s 0)) (Ici 0) (γ s 1) * metricQ h (γ s 0) (γ s 1) ≤
          geoCgr ε h / (1 + γ s 0) ^ (1 + 2 * ε) :=
        (mul_le_of_le_one_right hrad.2.2.2.1 hbd.2.2.2).trans
          (hrad.2.2.2.2.1.trans (div_le_div_of_nonneg_right
            (mul_le_of_le_one_right hCgr_nn hbd.2.1)
            (Real.rpow_nonneg (by linarith [hu_nn s hs]) _)))
      have h2 : metricG h (γ s 0) (γ s 1) * derivWithin (metricQ h (γ s 0)) (Ici 0) (γ s 1) ≤
          geoCgr ε h / (1 + γ s 0) ^ (1 + 2 * ε) :=
        (mul_le_of_le_one_left hrad.2.2.2.2.2.2.1 hbd.2.1).trans hrad.2.2.2.2.2.2.2.1
      have h3 : -2 * derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) ≤
          2 * geoCgu ε h / (1 + γ s 0) ^ (1 + 2 * ε) := by
        have hb := (neg_le_abs _).trans (hgu_b.trans (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hCgu_nn hbd.2.1) (Real.rpow_nonneg (by linarith [hu_nn s hs]) _)))
        have hb2 := mul_le_mul_of_nonneg_left hb zero_le_two
        calc -2 * derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0)
            = 2 * -derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) := by ring
          _ ≤ 2 * (geoCgu ε h / (1 + γ s 0) ^ (1 + 2 * ε)) := hb2
          _ = 2 * geoCgu ε h / (1 + γ s 0) ^ (1 + 2 * ε) := by ring
      have hnum_le : derivWithin (metricG h (γ s 0)) (Ici 0) (γ s 1) * metricQ h (γ s 0) (γ s 1) +
          metricG h (γ s 0) (γ s 1) * derivWithin (metricQ h (γ s 0)) (Ici 0) (γ s 1) -
          2 * derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) ≤
          2 * A_u / (1 + γ s 0) ^ (1 + 2 * ε) :=
        (add_le_add (add_le_add h1 h2) (by simpa [neg_mul] using h3)).trans_eq
          (by dsimp only [A_u]; ring)
      have hrp_pos : 0 < (1 + γ s 0) ^ (1 + 2 * ε) :=
        Real.rpow_pos_of_pos (by linarith [hu_nn s hs]) _
      have hrp_eq : (2 * A_u / (1 + γ s 0) ^ (1 + 2 * ε)) / (2 * metricLowerBound ε h) =
          (A_u / metricLowerBound ε h) * (1 + γ s 0) ^ (-(1 + 2 * ε)) := by
        rw [Real.rpow_neg (by linarith [hu_nn s hs]), div_div, mul_comm ((1 + γ s 0) ^ (1 + 2 * ε)),
          ← div_div, mul_div_mul_left _ _ two_ne_zero, div_eq_mul_inv]
      have hdiv_le := ((div_le_div_of_nonneg_right hnum_le (mul_pos two_pos hg_pos).le).trans
        (div_le_div_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two hAu_nn) hrp_pos.le)
          (mul_pos two_pos hk_pos) (mul_le_mul_of_nonneg_left hbd.1 zero_le_two))).trans_eq hrp_eq
      exact (sub_le_self _ hang_nn).trans (mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _))
  have hanti_Fu := antitoneOn_of_deriv_nonpos hJ hcont_Fu
    (fun s hs ↦ (hd_Fu s hs).1.differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hd_Fu s hs).1.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd_Fu s hs).2) (Real.exp_pos _).le
  intro s hs
  have hle := hanti_Fu h0 hs (hJ_nn s hs); dsimp only [F_u] at hle
  have h1 : deriv γ s 0 ≤ deriv γ 0 0 * Real.exp (Ψ_u (γ s 0) - Ψ_u (γ 0 0)) := by
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    calc deriv γ s 0 * Real.exp (Ψ_u (γ 0 0))
        ≤ (deriv γ 0 0 * Real.exp (-Ψ_u (γ 0 0)) / Real.exp (-Ψ_u (γ s 0))) *
            Real.exp (Ψ_u (γ 0 0)) :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.exp_pos _)).mpr hle) (Real.exp_pos _).le
      _ = deriv γ 0 0 * Real.exp (Ψ_u (γ s 0)) := by
          rw [Real.exp_neg, Real.exp_neg]; field_simp
  have hΨ_diff : Ψ_u (γ s 0) - Ψ_u (γ 0 0) ≤ A_u / (2 * ε * metricLowerBound ε h) := by
    have hΨs_le : Ψ_u (γ s 0) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hAu_nn (by positivity)))
      (Real.rpow_nonneg (by linarith [hu_nn s hs]) _)
    have hΨ0_ge : -(Ψ_u (γ 0 0)) ≤ A_u / (2 * ε * metricLowerBound ε h) := by
      dsimp only [Ψ_u]; rw [neg_mul, neg_neg]
      refine mul_le_of_le_one_right (div_nonneg hAu_nn (by positivity)) ?_
      rw [Real.rpow_neg (by linarith [hu_nn 0 h0])]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hu_nn 0 h0]) (by positivity))
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΨ_diff) hu0_nn)

private lemma geoK_unif_and_gronwall {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hJ_nn : ∀ s ∈ J, 0 ≤ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ s ∈ J, 0 ≤ γ s 0) (hr_pos : ∀ s ∈ J, 0 < γ s 1)
    (hE_le : ∀ s ∈ J, bondiQuadraticForm (metricG h) (metricQ h) (γ s) (deriv γ s) ≤ 0)
    (hK_pos : ∀ s ∈ J, 0 < geoK (metricG h) (metricQ h) γ s)
    (hu'_bd : ∀ s ∈ J, deriv γ s 0 ≤
      deriv γ 0 0 * Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h))) :
    ∀ s ∈ J,
      geoK (metricG h) (metricQ h) γ 0 * Real.exp (-(geoCK ε h / (2 * ε))) ≤
        geoK (metricG h) (metricQ h) γ s ∧
      geoK (metricG h) (metricQ h) γ s ≤
        geoK (metricG h) (metricQ h) γ 0 * Real.exp (geoCK ε h / (2 * ε)) ∧
      geoK (metricG h) (metricQ h) γ s ≤
        geoK (metricG h) (metricQ h) γ 0 *
          Real.exp ((geoCK ε h * deriv γ 0 0 *
            Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) + 1) * s) ∧
      geoK (metricG h) (metricQ h) γ s *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + γ s 0) ^ (-(2 * ε))) ≤
        geoK (metricG h) (metricQ h) γ 0 *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + γ 0 0) ^ (-(2 * ε))) := by
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  obtain ⟨_, _, hdiff, _⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  have hcont_γ : ContinuousOn γ J := fun s hs ↦ (hdiff s hs).1.continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn (deriv γ) J :=
    fun s hs ↦ (hdiff s hs).2.continuousAt.continuousWithinAt
  have hcont_ur : ContinuousOn (fun s ↦ (γ s 0, γ s 1)) J :=
    ((continuous_apply 0).comp_continuousOn hcont_γ).prodMk
      ((continuous_apply 1).comp_continuousOn hcont_γ)
  have hcont_K : ContinuousOn (geoK (metricG h) (metricQ h) γ) J :=
    (hg_c1.continuousOn.comp hcont_ur fun s hs ↦ ⟨hu_nn s hs, (hr_pos s hs).le⟩).mul
      (((hq_c1.continuousOn.comp hcont_ur fun s hs ↦ ⟨hu_nn s hs, (hr_pos s hs).le⟩).mul
        ((continuous_apply 0).comp_continuousOn hcont_v)).add
        ((continuous_apply 1).comp_continuousOn hcont_v))
  have hd_K := hasDerivAt_geoK hε₀ hε₁ hh hsol hγ hu_nn hr_pos
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCgu_nn : 0 ≤ geoCgu ε h := by dsimp only [geoCgu, geoCΔ]; positivity
  have hCK_nn : 0 ≤ geoCK ε h := by dsimp only [geoCK]; positivity
  have hK'_abs : ∀ s ∈ interior J,
      |(1 / 2) * (metricG h (γ s 0) (γ s 1) *
          derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
          derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
            metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2 +
        (derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
          metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s| ≤
      geoCK ε h * (1 + γ s 0) ^ (-(1 + 2 * ε)) *
        deriv γ s 0 * geoK (metricG h) (metricQ h) γ s := fun s hs_i ↦ by
    have hs : s ∈ J := interior_subset hs_i; have hKs := hK_pos s hs
    obtain ⟨_, hu'_nn, hu'_leK⟩ :=
      geo_causal_pt hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs) (hE_le s hs) hKs
    have hcb := geoK_coeff_bounds hε₀ hε₁ hh hsol (hu_nn s hs) (hr_pos s hs).le
    have hrp : geoCgu ε h / (1 + γ s 0) ^ (1 + 2 * ε) =
        geoCgu ε h * (1 + γ s 0) ^ (-(1 + 2 * ε)) := by
      rw [Real.rpow_neg (by linarith [hu_nn s hs]), div_eq_mul_inv]
    have ht1 : |(1 / 2) * (metricG h (γ s 0) (γ s 1) *
          derivWithin (fun u' ↦ metricQ h u' (γ s 1)) (Ici 0) (γ s 0) -
          derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) *
            metricQ h (γ s 0) (γ s 1)) * (deriv γ s 0) ^ 2| ≤
        geoCgu ε h * (1 + γ s 0) ^ (-(1 + 2 * ε)) * deriv γ s 0 *
          ((2 / metricLowerBound ε h ^ 2) * geoK (metricG h) (metricQ h) γ s) := by
      rw [abs_mul, abs_pow, abs_of_nonneg hu'_nn, sq]
      exact (mul_le_mul (hcb.1.trans_eq hrp) (mul_le_mul_of_nonneg_left hu'_leK hu'_nn)
        (mul_nonneg hu'_nn hu'_nn)
        (mul_nonneg hCgu_nn (Real.rpow_nonneg (by linarith [hu_nn s hs]) _))).trans_eq (by ring)
    have ht2 : |(derivWithin (fun u' ↦ metricG h u' (γ s 1)) (Ici 0) (γ s 0) /
          metricG h (γ s 0) (γ s 1)) * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s| ≤
        geoCgu ε h * (1 + γ s 0) ^ (-(1 + 2 * ε)) *
          deriv γ s 0 * geoK (metricG h) (metricQ h) γ s := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu'_nn, abs_of_pos hKs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcb.2.trans_eq hrp) hu'_nn) hKs.le
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [geoCK]; ring)
  let Ψ_K := fun u : ℝ ↦ -(geoCK ε h / (2 * ε)) * (1 + u) ^ (-(2 * ε))
  have hcont_ΨK : ContinuousOn (fun t ↦ Ψ_K (γ t 0)) J := continuousOn_const.mul
    (((continuousOn_const.add ((continuous_apply 0).comp_continuousOn hcont_γ)).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [hu_nn t ht])))
  have hd_ΨK : ∀ s ∈ interior J, HasDerivAt (fun t ↦ Ψ_K (γ t 0))
      (geoCK ε h * (1 + γ s 0) ^ (-(1 + 2 * ε)) * deriv γ s 0) s := fun s hs_i ↦ by
    have hs : s ∈ J := interior_subset hs_i
    have hdγ0 := (hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt) 0
    have hu1 : 0 < 1 + γ s 0 := by linarith [hu_nn s hs]
    refine (((hdγ0.const_add 1).rpow_const (Or.inl hu1.ne') (p := -(2 * ε))).const_mul
      (-(geoCK ε h / (2 * ε)))).congr_deriv ?_
    rw [show -(2 * ε) - 1 = -(1 + 2 * ε) from by ring]; field_simp [hε₀.ne']
  have hanti := antitoneOn_of_deriv_nonpos hJ
    (f := fun t ↦ geoK (metricG h) (metricQ h) γ t * Real.exp (-Ψ_K (γ t 0)))
    (hcont_K.fun_mul (Real.continuous_exp.comp_continuousOn' hcont_ΨK.fun_neg))
    (fun t ht ↦ ((hd_K t ht).fun_mul
      (hd_ΨK t ht).fun_neg.exp).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      have hhd : HasDerivAt (fun i ↦ geoK (metricG h) (metricQ h) γ i * Real.exp (-Ψ_K (γ i 0)))
          _ t := (hd_K t ht).fun_mul (hd_ΨK t ht).fun_neg.exp
      rw [hhd.deriv, show ∀ a b c e : ℝ, a * e + b * (e * (-c)) = (a - b * c) * e from
        fun _ _ _ _ ↦ by ring]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      linarith [(le_abs_self _).trans (hK'_abs t ht)]
  have hmono := monotoneOn_of_deriv_nonneg hJ
    (f := fun t ↦ geoK (metricG h) (metricQ h) γ t * Real.exp (Ψ_K (γ t 0)))
    (hcont_K.fun_mul (Real.continuous_exp.comp_continuousOn' hcont_ΨK))
    (fun t ht ↦ ((hd_K t ht).fun_mul
      (hd_ΨK t ht).exp).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      have hhd : HasDerivAt (fun i ↦ geoK (metricG h) (metricQ h) γ i * Real.exp (Ψ_K (γ i 0)))
          _ t := (hd_K t ht).fun_mul (hd_ΨK t ht).exp
      rw [hhd.deriv, show ∀ a b c e : ℝ, a * e + b * (e * c) = (a + b * c) * e from
        fun _ _ _ _ ↦ by ring]
      refine mul_nonneg ?_ (Real.exp_pos _).le
      linarith [(neg_abs_le _).trans' (neg_le_neg (hK'_abs t ht))]
  have hΨ_bd : ∀ t ∈ J, -(geoCK ε h / (2 * ε)) ≤ Ψ_K (γ t 0) ∧ Ψ_K (γ t 0) ≤ 0 := fun t ht ↦ by
    refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hCK_nn (by positivity)))
      (Real.rpow_nonneg (by linarith [hu_nn t ht]) _)⟩
    dsimp only [Ψ_K]; rw [neg_mul, neg_le_neg_iff]
    refine mul_le_of_le_one_right (div_nonneg hCK_nn (by positivity)) ?_
    rw [Real.rpow_neg (by linarith [hu_nn t ht])]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hu_nn t ht]) (by positivity))
  let C₂ := geoCK ε h * deriv γ 0 0 *
    Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) + 1
  have hanti_G := antitoneOn_of_deriv_nonpos hJ
    (f := fun t ↦ geoK (metricG h) (metricQ h) γ t * Real.exp (-C₂ * t))
    (hcont_K.fun_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    (fun t ht ↦ ((hd_K t ht).fun_mul
      (((hasDerivAt_id' t).const_mul (-C₂)).exp)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have hhd : HasDerivAt (fun τ ↦ geoK (metricG h) (metricQ h) γ τ * Real.exp (-C₂ * τ)) _ t :=
        (hd_K t ht).fun_mul (((hasDerivAt_id' t).const_mul (-C₂)).exp)
      rw [hhd.deriv, show ∀ a b c e : ℝ, a * e + b * (e * (-c * 1)) = (a - b * c) * e from
        fun _ _ _ _ ↦ by ring]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have htJ : t ∈ J := interior_subset ht
      have hu'_nn := (geo_causal_pt hε₀ hε₁ hh (hu_nn t htJ) (hr_pos t htJ)
        (hE_le t htJ) (hK_pos t htJ)).2.1
      have hrp1 : (1 + γ t 0) ^ (-(1 + 2 * ε)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith [hu_nn t htJ])]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hu_nn t htJ]) (by linarith))
      have hdK_le : geoCK ε h * (1 + γ t 0) ^ (-(1 + 2 * ε)) * deriv γ t 0 *
          geoK (metricG h) (metricQ h) γ t ≤ C₂ * geoK (metricG h) (metricQ h) γ t := by
        have h1 : geoCK ε h * (1 + γ t 0) ^ (-(1 + 2 * ε)) * deriv γ t 0 ≤
            geoCK ε h * (deriv γ 0 0 * Real.exp ((geoCgr ε h + geoCgu ε h) /
              (2 * ε * metricLowerBound ε h))) := by
          have h1a : geoCK ε h * (1 + γ t 0) ^ (-(1 + 2 * ε)) ≤ geoCK ε h :=
            (mul_le_mul_of_nonneg_left hrp1 hCK_nn).trans_eq (mul_one _)
          exact mul_le_mul h1a (hu'_bd t htJ) hu'_nn hCK_nn
        exact (mul_le_mul_of_nonneg_right h1 (hK_pos t htJ).le).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith) (hK_pos t htJ).le)
      linarith [(le_abs_self _).trans ((hK'_abs t ht).trans hdK_le), hK_pos t htJ]
  intro s hs
  have hK0_pos := hK_pos 0 h0
  have hup1 : geoK (metricG h) (metricQ h) γ s ≤
      geoK (metricG h) (metricQ h) γ 0 * Real.exp (Ψ_K (γ s 0) - Ψ_K (γ 0 0)) := by
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    have hle := hanti h0 hs (hJ_nn s hs)
    calc geoK (metricG h) (metricQ h) γ s * Real.exp (Ψ_K (γ 0 0))
        ≤ (geoK (metricG h) (metricQ h) γ 0 * Real.exp (-Ψ_K (γ 0 0)) /
            Real.exp (-Ψ_K (γ s 0))) * Real.exp (Ψ_K (γ 0 0)) :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.exp_pos _)).mpr hle) (Real.exp_pos _).le
      _ = geoK (metricG h) (metricQ h) γ 0 * Real.exp (Ψ_K (γ s 0)) := by
          rw [Real.exp_neg, Real.exp_neg]; field_simp
  have hlo1 : geoK (metricG h) (metricQ h) γ 0 * Real.exp (Ψ_K (γ 0 0) - Ψ_K (γ s 0)) ≤
      geoK (metricG h) (metricQ h) γ s := by
    rw [Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
    exact hmono h0 hs (hJ_nn s hs)
  have hgron_s : geoK (metricG h) (metricQ h) γ s ≤
      geoK (metricG h) (metricQ h) γ 0 * Real.exp (C₂ * s) := by
    have hle := hanti_G h0 hs (hJ_nn s hs)
    change geoK (metricG h) (metricQ h) γ s * Real.exp (-C₂ * s) ≤
      geoK (metricG h) (metricQ h) γ 0 * Real.exp (-C₂ * 0) at hle
    rw [mul_zero, Real.exp_zero, mul_one, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hle
    exact (div_le_iff₀ (Real.exp_pos _)).mp hle
  refine ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [(hΨ_bd 0 h0).1, (hΨ_bd s hs).2])) hK0_pos.le).trans hlo1,
    hup1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [(hΨ_bd 0 h0).1, (hΨ_bd s hs).2])) hK0_pos.le),
    by simpa [C₂] using hgron_s, ?_⟩
  simpa [Ψ_K] using hanti h0 hs (hJ_nn s hs)

/-- Unified a priori bounds along any future causal Bondi–Sachs geodesic on a convex `J`
containing `0` with `J ⊆ [0, ∞)`. -/
theorem geodesic_apriori_on_convex {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hJ_nn : ∀ s ∈ J, 0 ≤ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ s ∈ J, 0 ≤ γ s 0) (hr0 : 0 < γ 0 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) (γ 0) (deriv γ 0)) :
    MonotoneOn (fun s ↦ γ s 0) J ∧ 0 < geoK (metricG h) (metricQ h) γ 0 ∧
      (∀ s ∈ J, 0 < γ s 1 ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) ∧
        0 ≤ deriv γ s 0 ∧
        deriv γ s 0 ≤ deriv γ 0 0 *
          Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) ∧
        metricG h (γ s 0) (γ s 1) * deriv γ s 0 ≤
          metricG h (γ 0 0) (γ 0 1) * deriv γ 0 0 *
            Real.exp ((geoCgr ε h + geoCgu ε h + geoCgr ε h * metricLowerBound ε h) /
              (2 * ε * metricLowerBound ε h)) ∧
        geoK (metricG h) (metricQ h) γ 0 * Real.exp (-(geoCK ε h / (2 * ε))) ≤
          geoK (metricG h) (metricQ h) γ s ∧
        geoK (metricG h) (metricQ h) γ s ≤
          geoK (metricG h) (metricQ h) γ 0 * Real.exp (geoCK ε h / (2 * ε)) ∧
        geoK (metricG h) (metricQ h) γ s ≤
          geoK (metricG h) (metricQ h) γ 0 *
            Real.exp ((geoCK ε h * deriv γ 0 0 *
              Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) + 1) * s) ∧
        deriv γ s 0 ≤ (2 / metricLowerBound ε h ^ 2) * geoK (metricG h) (metricQ h) γ s ∧
        |deriv γ s 1| ≤ (1 / metricLowerBound ε h + 2 / metricLowerBound ε h ^ 2) *
          geoK (metricG h) (metricQ h) γ s) ∧
      (0 < bondiAngularMomentumSq (γ 0) (deriv γ 0) → ∀ s ∈ J,
        Real.sqrt (bondiAngularMomentumSq (γ 0) (deriv γ 0)) * metricLowerBound ε h /
          (2 * (geoK (metricG h) (metricQ h) γ 0 * Real.exp (geoCK ε h / (2 * ε)))) ≤ γ s 1) := by
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  obtain ⟨_, _, hdiff, _⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
  have hk_pos : 0 < metricLowerBound ε h := metricLowerBound_pos ε h
  have hr_pos := geo_r_pos_on_convex hJ h0 hJ_nn hγ hr0
  have hdom : ∀ s ∈ J, 0 ≤ γ s 0 ∧ 0 ≤ γ s 1 ∧ metricG h (γ s 0) (γ s 1) ≠ 0 :=
    fun s hs ↦ ⟨hu_nn s hs, (hr_pos s hs).le, (metricG_pos h _ _).ne'⟩
  have hE_le : ∀ s ∈ J, bondiQuadraticForm (metricG h) (metricQ h) (γ s) (deriv γ s) ≤ 0 :=
    fun s hs ↦ by
      rw [bondiQuadraticForm_conserved hg_c1 hq_c1 hJ hγ hdom hs h0]
      exact ((isFutureCausalBondiVec_iff _ _ _ _).mp hfc0).1
  have hK0_pos := geoK0_pos hε₀ hε₁ hh h0 hγ (hu_nn 0 h0) hr0 hfc0
  have hK_pos := geoK_pos_on_convex hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr_pos hE_le hK0_pos
  have hu_mono : MonotoneOn (fun s ↦ γ s 0) J := by
    refine monotoneOn_of_deriv_nonneg hJ
      ((continuous_apply 0).comp_continuousOn fun s hs ↦
        (hdiff s hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hasDerivAt_pi.mp (hdiff s (interior_subset hs)).1.hasDerivAt)
        0).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [((hasDerivAt_pi.mp (hdiff s (interior_subset hs)).1.hasDerivAt) 0).deriv]
    exact (geo_causal_pt hε₀ hε₁ hh (hu_nn _ (interior_subset hs)) (hr_pos _ (interior_subset hs))
      (hE_le _ (interior_subset hs)) (hK_pos _ (interior_subset hs))).2.1
  have hu0_nn : 0 ≤ deriv γ 0 0 :=
    (geo_causal_pt hε₀ hε₁ hh (hu_nn 0 h0) hr0 (hE_le 0 h0) hK0_pos).2.1
  have hu'_bd := geo_u_deriv_bound hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr_pos hu0_nn
  have hK_bds :=
    geoK_unif_and_gronwall hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr_pos hE_le hK_pos hu'_bd
  refine ⟨hu_mono, hK0_pos, fun s hs ↦ ?_, fun hL_pos s hs ↦ ?_⟩
  · have hKs := hK_pos s hs
    obtain ⟨hfc_s, hu'_nn, hu'_leK⟩ :=
      geo_causal_pt hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs) (hE_le s hs) hKs
    have hbd_s := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs).le
    have hbd_0 := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn 0 h0) hr0.le
    have hgu'_bd : metricG h (γ s 0) (γ s 1) * deriv γ s 0 ≤
        metricG h (γ 0 0) (γ 0 1) * deriv γ 0 0 *
          Real.exp ((geoCgr ε h + geoCgu ε h + geoCgr ε h * metricLowerBound ε h) /
            (2 * ε * metricLowerBound ε h)) := by
      have hk_inv : 1 / metricLowerBound ε h =
          Real.exp ((geoCgr ε h * metricLowerBound ε h) / (2 * ε * metricLowerBound ε h)) := by
        rw [metricLowerBound_def]; dsimp only [geoCgr]; rw [one_div, ← Real.exp_neg]
        congr 1; field_simp [hε₀.ne', hk_pos.ne']; ring
      have h1 : metricG h (γ s 0) (γ s 1) * deriv γ s 0 ≤
          deriv γ 0 0 * Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) :=
        (mul_le_of_le_one_left hu'_nn hbd_s.2.1).trans (hu'_bd s hs)
      have h2 : deriv γ 0 0 ≤
          metricG h (γ 0 0) (γ 0 1) * deriv γ 0 0 * (1 / metricLowerBound ε h) := by
        rw [mul_one_div, le_div_iff₀ hk_pos]
        exact (mul_le_mul_of_nonneg_left hbd_0.1 hu0_nn).trans_eq (mul_comm _ _)
      calc metricG h (γ s 0) (γ s 1) * deriv γ s 0
          ≤ (metricG h (γ 0 0) (γ 0 1) * deriv γ 0 0 * (1 / metricLowerBound ε h)) *
              Real.exp ((geoCgr ε h + geoCgu ε h) / (2 * ε * metricLowerBound ε h)) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
        _ = metricG h (γ 0 0) (γ 0 1) * deriv γ 0 0 *
              Real.exp ((geoCgr ε h + geoCgu ε h + geoCgr ε h * metricLowerBound ε h) /
                (2 * ε * metricLowerBound ε h)) := by
            rw [hk_inv, mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr'_bd : |deriv γ s 1| ≤
        (1 / metricLowerBound ε h + 2 / metricLowerBound ε h ^ 2) *
          geoK (metricG h) (metricQ h) γ s := by
      have hg_pos : 0 < metricG h (γ s 0) (γ s 1) := hk_pos.trans_le hbd_s.1
      rw [show deriv γ s 1 =
          geoK (metricG h) (metricQ h) γ s / metricG h (γ s 0) (γ s 1) -
            metricQ h (γ s 0) (γ s 1) * deriv γ s 0 from by
          dsimp only [geoK]; field_simp [hg_pos.ne']; ring]
      have ht1 : |geoK (metricG h) (metricQ h) γ s / metricG h (γ s 0) (γ s 1)| ≤
          (1 / metricLowerBound ε h) * geoK (metricG h) (metricQ h) γ s := by
        rw [abs_div, abs_of_pos hKs, abs_of_pos hg_pos, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left hKs.le hk_pos hbd_s.1
      have ht2 : |metricQ h (γ s 0) (γ s 1) * deriv γ s 0| ≤
          (2 / metricLowerBound ε h ^ 2) * geoK (metricG h) (metricQ h) γ s := by
        rw [abs_mul, abs_of_pos (hk_pos.trans_le hbd_s.2.2.1), abs_of_nonneg hu'_nn]
        exact (mul_le_of_le_one_left hu'_nn hbd_s.2.2.2).trans hu'_leK
      exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    exact ⟨hr_pos s hs, hfc_s, hu'_nn, hu'_bd s hs, hgu'_bd, (hK_bds s hs).1, (hK_bds s hs).2.1,
      (hK_bds s hs).2.2.1, hu'_leK, hr'_bd⟩
  · have hKs := hK_pos s hs
    obtain ⟨_, hu'_nn, hu'_leK⟩ :=
      geo_causal_pt hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs) (hE_le s hs) hKs
    have hbd_s := metricG_and_metricQ_bounds hε₀ hε₁ hh (hu_nn s hs) (hr_pos s hs).le
    have hL_eq : bondiAngularMomentumSq (γ 0) (deriv γ 0) =
        (γ s 1) ^ 4 * ((deriv γ s 2) ^ 2 + Real.sin (γ s 2) ^ 2 * (deriv γ s 3) ^ 2) := by
      rw [bondiAngularMomentumSq_conserved hJ hγ h0 hs, bondiAngularMomentumSq_apply]
    have hE := hE_le s hs; rw [bondiQuadraticForm_apply] at hE
    have hdiv_le : bondiAngularMomentumSq (γ 0) (deriv γ 0) / (γ s 1) ^ 2 ≤
        metricG h (γ s 0) (γ s 1) * deriv γ s 0 *
          (metricQ h (γ s 0) (γ s 1) * deriv γ s 0 + 2 * deriv γ s 1) := by
      have hdiv_eq : bondiAngularMomentumSq (γ 0) (deriv γ 0) / (γ s 1) ^ 2 =
          (γ s 1) ^ 2 * (deriv γ s 2) ^ 2 +
            (γ s 1) ^ 2 * Real.sin (γ s 2) ^ 2 * (deriv γ s 3) ^ 2 := by
        rw [hL_eq]; field_simp [(hr_pos s hs).ne']
      rw [hdiv_eq]; linarith
    have h2K : metricG h (γ s 0) (γ s 1) * deriv γ s 0 *
        (metricQ h (γ s 0) (γ s 1) * deriv γ s 0 + 2 * deriv γ s 1) ≤
        2 * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s := by
      have : 2 * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s -
          metricG h (γ s 0) (γ s 1) * deriv γ s 0 *
            (metricQ h (γ s 0) (γ s 1) * deriv γ s 0 + 2 * deriv γ s 1) =
          metricG h (γ s 0) (γ s 1) * metricQ h (γ s 0) (γ s 1) * (deriv γ s 0) ^ 2 := by
        dsimp only [geoK]; ring
      nlinarith [mul_nonneg (hk_pos.trans_le hbd_s.1).le (hk_pos.trans_le hbd_s.2.2.1).le,
        sq_nonneg (deriv γ s 0)]
    let K_top := geoK (metricG h) (metricQ h) γ 0 * Real.exp (geoCK ε h / (2 * ε))
    have hK_top_pos : 0 < K_top := mul_pos hK0_pos (Real.exp_pos _)
    have hsq_le : bondiAngularMomentumSq (γ 0) (deriv γ 0) ≤
        (2 * K_top / metricLowerBound ε h * γ s 1) ^ 2 := by
      have h1 : 2 * deriv γ s 0 * geoK (metricG h) (metricQ h) γ s ≤
          (2 * geoK (metricG h) (metricQ h) γ s / metricLowerBound ε h) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu'_leK zero_le_two) hKs.le).trans_eq
          (by field_simp [hk_pos.ne'])
      have h2 : (2 * geoK (metricG h) (metricQ h) γ s / metricLowerBound ε h) ^ 2 ≤
          (2 * K_top / metricLowerBound ε h) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hK_bds s hs).2.1 zero_le_two)
            hk_pos.le) 2
      calc bondiAngularMomentumSq (γ 0) (deriv γ 0)
          = (bondiAngularMomentumSq (γ 0) (deriv γ 0) / (γ s 1) ^ 2) * (γ s 1) ^ 2 := by
            field_simp [(hr_pos s hs).ne']
        _ ≤ (2 * K_top / metricLowerBound ε h) ^ 2 * (γ s 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (hdiv_le.trans (h2K.trans (h1.trans h2))) (sq_nonneg _)
        _ = (2 * K_top / metricLowerBound ε h * γ s 1) ^ 2 := by ring
    have hsqrt_le : Real.sqrt (bondiAngularMomentumSq (γ 0) (deriv γ 0)) ≤
        2 * K_top / metricLowerBound ε h * γ s 1 := by
      have hpos_rhs : 0 ≤ 2 * K_top / metricLowerBound ε h * γ s 1 :=
        mul_nonneg (div_nonneg (mul_nonneg zero_le_two hK_top_pos.le) hk_pos.le) (hr_pos s hs).le
      rw [← Real.sqrt_sq hpos_rhs]
      exact Real.sqrt_le_sqrt hsq_le
    rw [div_le_iff₀ (mul_pos two_pos hK_top_pos)]
    have h1 := mul_le_mul_of_nonneg_right hsqrt_le hk_pos.le
    have hrhs : 2 * K_top / metricLowerBound ε h * γ s 1 * metricLowerBound ε h =
        γ s 1 * (2 * K_top) := by field_simp [hk_pos.ne']
    exact h1.trans_eq hrhs

/-- Telescoping `Ψ_K` monotone bound for `geoK` along any future causal Bondi–Sachs geodesic on a
convex set `J` containing `0` with `J ⊆ [0, ∞)`. -/
theorem geodesic_geoK_psi_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hJ_nn : ∀ s ∈ J, 0 ≤ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ J)
    (hu_nn : ∀ s ∈ J, 0 ≤ γ s 0) (hr0 : 0 < γ 0 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) (γ 0) (deriv γ 0)) :
    ∀ s ∈ J,
      geoK (metricG h) (metricQ h) γ s *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + γ s 0) ^ (-(2 * ε))) ≤
        geoK (metricG h) (metricQ h) γ 0 *
          Real.exp ((geoCK ε h / (2 * ε)) * (1 + γ 0 0) ^ (-(2 * ε))) := by
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  have hr_pos := geo_r_pos_on_convex hJ h0 hJ_nn hγ hr0
  have hdom : ∀ s ∈ J, 0 ≤ γ s 0 ∧ 0 ≤ γ s 1 ∧ metricG h (γ s 0) (γ s 1) ≠ 0 :=
    fun s hs ↦ ⟨hu_nn s hs, (hr_pos s hs).le, (metricG_pos h _ _).ne'⟩
  have hE_le : ∀ s ∈ J, bondiQuadraticForm (metricG h) (metricQ h) (γ s) (deriv γ s) ≤ 0 :=
    fun s hs ↦ by
      rw [bondiQuadraticForm_conserved hg_c1 hq_c1 hJ hγ hdom hs h0]
      exact ((isFutureCausalBondiVec_iff _ _ _ _).mp hfc0).1
  have hK0_pos := geoK0_pos hε₀ hε₁ hh h0 hγ (hu_nn 0 h0) hr0 hfc0
  have hK_pos := geoK_pos_on_convex hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr_pos hE_le hK0_pos
  have hu0_nn : 0 ≤ deriv γ 0 0 :=
    (geo_causal_pt hε₀ hε₁ hh (hu_nn 0 h0) hr0 (hE_le 0 h0) hK0_pos).2.1
  have hu'_bd := geo_u_deriv_bound hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr_pos hu0_nn
  have hK_bds :=
    geoK_unif_and_gronwall hε₀ hε₁ hh hsol hJ h0 hJ_nn hγ hu_nn hr_pos hE_le hK_pos hu'_bd
  exact fun s hs ↦ (hK_bds s hs).2.2.2

/-- Global Peano ODE solution on `Ioi (-1)` for a continuous, locally time-bounded vector
field on a finite-dimensional / proper normed space `E`. -/
theorem exists_global_peano_on_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : ℝ → E → E} (hf_cont : Continuous (Function.uncurry f))
    (hf_bd : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x : E, ‖f t x‖ ≤ L) (x₀ : E) :
    ∃ z : ℝ → E, z 0 = x₀ ∧ ∀ s ∈ Ioi (-1 : ℝ), HasDerivAt z (f s (z s)) s := by
  have hloc : ∀ (a b t₀ : ℝ) (y₀ : E), a ≤ t₀ → t₀ ≤ b →
      ∃ α : ℝ → E, α t₀ = y₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t :=
    fun a b t₀ y₀ ha hb ↦ by
      obtain ⟨L, hL0, hL⟩ := hf_bd a b
      let d := max (b - t₀) (t₀ - a)
      have hd : 0 ≤ d := (sub_nonneg.mpr ha).trans (le_max_right _ _)
      obtain ⟨α, _, hα0, _, hαd⟩ := ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        (f := f) (tmin := a) (tmax := b) (t₀ := t₀) (a := L * d) (L := L) (x₀ := y₀)
        ⟨ha, hb⟩ (mul_nonneg hL0 hd) hL0 le_rfl hf_cont.continuousOn fun t ht x _ ↦ hL t ht x
      exact ⟨α, hα0, hαd⟩
  let step0 := Classical.choose (hloc (-1) 1 0 x₀ (by norm_num) (by norm_num))
  have hstep0 := Classical.choose_spec (hloc (-1) 1 0 x₀ (by norm_num) (by norm_num))
  let nextStep (k : ℕ) (y : E) :=
    Classical.choose (hloc ((k : ℝ) + 1) ((k : ℝ) + 2) ((k : ℝ) + 1) y le_rfl (by linarith))
  have hnext (k : ℕ) (y : E) :=
    Classical.choose_spec (hloc ((k : ℝ) + 1) ((k : ℝ) + 2) ((k : ℝ) + 1) y le_rfl (by linarith))
  let seq : ℕ → ℝ → E := Nat.rec step0 fun k prev ↦ nextStep k (prev ((k : ℝ) + 1))
  have hseq_init (k : ℕ) : seq (k + 1) ((k : ℝ) + 1) = seq k ((k : ℝ) + 1) :=
    (hnext k (seq k ((k : ℝ) + 1))).1
  have hseq_d (k : ℕ) : ∀ t ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      HasDerivWithinAt (seq (k + 1)) (f t (seq (k + 1) t)) (Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) t :=
    (hnext k (seq k ((k : ℝ) + 1))).2
  let z (s : ℝ) : E := if s ≤ 1 then seq 0 s else seq (Nat.floor (s - 1) + 1) s
  have heq0 : EqOn z (seq 0) (Icc (-1) 1) := fun s hs ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot
  have heqk (k : ℕ) : EqOn z (seq (k + 1)) (Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) := fun s hs ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rcases k with _ | m
      · simp only [Nat.cast_zero, zero_add]; dsimp only [z]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]
        simpa using (hseq_init 0).symm
      · have hnot : ¬ (((m + 1 : ℕ) : ℝ) + 1 ≤ 1) := by push_cast; linarith
        dsimp only [z]
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot, add_sub_cancel_right, Nat.floor_natCast]
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hnot : ¬ ((k : ℝ) + 2 ≤ 1) := by linarith
        have hsub : (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        dsimp only [z]; rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot, hsub, Nat.floor_natCast]
        have hinit := hseq_init (k + 1)
        rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 from by push_cast; ring] at hinit
        exact hinit
      · have hnot : ¬ (s ≤ 1) := by linarith
        have hfl : Nat.floor (s - 1) = k :=
          (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
        dsimp only [z]; rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot, hfl]
  have hz0 : ∀ t ∈ Icc (-1) 1, HasDerivWithinAt z (f t (z t)) (Icc (-1) 1) t := fun t ht ↦ by
    rw [heq0 ht]; exact (hstep0.2 t ht).congr heq0 (heq0 ht)
  have hzk (k : ℕ) : ∀ t ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      HasDerivWithinAt z (f t (z t)) (Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) t := fun t ht ↦ by
    rw [heqk k ht]; exact (hseq_d k t ht).congr (heqk k) (heqk k ht)
  refine ⟨z, (heq0 ⟨by norm_num, by norm_num⟩).trans hstep0.1, fun s hs ↦ ?_⟩
  have hs_gt : -1 < s := mem_Ioi.mp hs
  by_cases hslt1 : s < 1
  · exact (hz0 s ⟨hs_gt.le, hslt1.le⟩).hasDerivAt (Icc_mem_nhds hs_gt hslt1)
  · push Not at hslt1; let k := Nat.floor (s - 1)
    have hk_le : (k : ℝ) + 1 ≤ s := by linarith [Nat.floor_le (sub_nonneg.mpr hslt1)]
    have hk_lt : s < (k : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (s - 1)]
    rcases eq_or_lt_of_le hk_le with hk_eq | hk_gt
    · rw [← hk_eq]; have hright := hzk k ((k : ℝ) + 1) ⟨le_rfl, by linarith⟩
      rcases k with _ | m
      · simp only [Nat.cast_zero, zero_add] at hright ⊢
        have hu := (hz0 1 ⟨by norm_num, le_rfl⟩).union hright
        rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu
        exact hu.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
      · have h2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        have hleft := hzk m ((m : ℝ) + 2) ⟨by linarith, le_rfl⟩; rw [← h2] at hleft
        have hu := hleft.union hright
        rw [Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)] at hu
        exact hu.hasDerivAt (Icc_mem_nhds (by push_cast; linarith) (by linarith))
    · exact (hzk k s ⟨hk_gt.le, hk_lt.le⟩).hasDerivAt (Icc_mem_nhds hk_gt hk_lt)

end Papers.arxiv_2404_19493
