module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270,
   https://arxiv.org/abs/2403.05270, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidingEdges
public import Papers.arxiv_2403_05270.AvoidingCharacterization
public import Papers.arxiv_2403_05270.InversionReduction
public import Papers.arxiv_2403_05270.TightConstruction

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tight `2n - 2` Upper Bound on Lenses in Pairwise Intersecting Circle Arrangements

Formalizes Theorem 1 (`\label{theorem:lenses}`, Section 1 lines 147–162 & Section 3 lines 410–483)
of Rom Pinchasi, *"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`):

* **Clockwise lens uniqueness at a boundary point (`unique_clockwise_lens_at_point`)**:
  for a fixed circle `C₁ ∈ F` and point `M ∈ C₁`, at most one circle `C₂ ∈ F` supports a lens
  `(C₁, C₂)` in `F` with `M ∈ C₂` and clockwise orientation
  `stdPlaneOrientation.areaForm (C₂.center -ᵥ C₁.center) (M -ᵥ C₁.center) < 0`.
  In particular, each blue edge `s(c₁, c₃)` of `circleGraph F` is charged by at most one pair
  of avoiding red edges (`{e, f}`), one for each of its two endpoints.
* **Blue-edge charging and avoiding-free subgraph (`lenses_upper_bound`)**:
  for every finite family `F` of pairwise intersecting circles in the plane, reducing first to a
  nested-disc-free subfamily (`exists_noNestedDiscs_subfamily`), then applying a generic planar
  inversion (`exists_inversion_collinear_sbtw`) so that collinear vertices on any edge of
  `circleGraph` lie strictly between its endpoints, deleting the larger edge (in a linear order on
  unordered pairs) from each avoiding pair, charging every deleted red edge injectively to its
  unique blue diagonal, and invoking the Katchalski--Last--Valtr bound
  (`PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw`) yields
  `lensCount F ≤ 2 * F.card - 2` (and `(lensCount F : ℤ) ≤ 2 * (F.card : ℤ) - 2` for
  `F.Nonempty`).
* **Tightness for every `n ≥ 4` (`lenses_tight_for_ge_four`, `theorem_lenses`)**:
  combining `lenses_upper_bound` with `two_mul_sub_two_le_lensCount_tightFamily` yields exact lens
  count `lensCount (tightFamily n) = 2 * n - 2` for every `4 ≤ n`.

## Main declarations

* `Papers.arxiv_2403_05270.lenses_upper_bound`
* `Papers.arxiv_2403_05270.lenses_upper_bound_int`
* `Papers.arxiv_2403_05270.lenses_tight_for_ge_four`
* `Papers.arxiv_2403_05270.theorem_lenses`

## Source correspondence

* `lenses_int_circles.tex`:
  - Section 1, lines 147–162 (Theorem 1 `\label{theorem:lenses}` & Figure `\ref{fig:tight}`).
  - Section 3, lines 410–483 (Proof of Theorem `\ref{theorem:lenses}`, Figure
    `\ref{fig:special_charge}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-! ### 1. Clockwise Lens Uniqueness at a Vertex `M` (Figure `\ref{fig:special_charge}`) -/

/-- For a fixed circle `C₁ ∈ F` and a point `M ∈ C₁`, at most one circle `C₂ ∈ F` supports a lens
`(C₁, C₂)` in `F` with `M ∈ C₂` and clockwise triple `(C₁.center, C₂.center, M)` (i.e.,
`stdPlaneOrientation.areaForm (C₂.center -ᵥ C₁.center) (M -ᵥ C₁.center) < 0`). -/
private lemma unique_clockwise_lens_at_point {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) {C₁ C₂ C₂' : Circle} {M : Plane}
    (hM1 : M ∈ (C₁ : Set Plane)) (hM2 : M ∈ (C₂ : Set Plane)) (hM2' : M ∈ (C₂' : Set Plane))
    (hl : IsLensIn F C₁ C₂) (hl' : IsLensIn F C₁ C₂')
    (hω : stdPlaneOrientation.areaForm (C₂.center -ᵥ C₁.center) (M -ᵥ C₁.center) < 0)
    (hω' : stdPlaneOrientation.areaForm (C₂'.center -ᵥ C₁.center) (M -ᵥ C₁.center) < 0) :
    C₂ = C₂' := by
  by_contra hne
  obtain ⟨_, h2F, hcr, _⟩ := isLensIn_iff.mp hl
  obtain ⟨_, h2'F, hcr', _⟩ := isLensIn_iff.mp hl'
  obtain ⟨hr₁, _, _, _⟩ := areCrossingCircles_iff.mp hcr
  set u : Plane := (1 / C₁.radius) • (M -ᵥ C₁.center)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hr₁)),
      ← dist_eq_norm_vsub, Metric.mem_sphere.mp hM1, one_div_mul_cancel (ne_of_gt hr₁)]
  have hM_eq : C₁.radius • u +ᵥ C₁.center = M := by
    have hv : C₁.radius • u = M -ᵥ C₁.center := by
      simp only [u, smul_smul, mul_one_div, div_self (ne_of_gt hr₁), one_smul]
    rw [hv, vsub_vadd]
  have hpos2 : 0 < @inner ℝ Plane _ (rot90 u) (C₂.center -ᵥ C₁.center) := by
    rw [← areaForm_eq_inner_rot90, stdPlaneOrientation.areaForm_swap]
    have hmul :
        stdPlaneOrientation.areaForm (C₂.center -ᵥ C₁.center) u =
          (1 / C₁.radius) *
            stdPlaneOrientation.areaForm (C₂.center -ᵥ C₁.center) (M -ᵥ C₁.center) := by
      dsimp [u]; rw [map_smul, smul_eq_mul]
    rw [hmul]; nlinarith [one_div_pos.mpr hr₁]
  have hpos2' : 0 < @inner ℝ Plane _ (rot90 u) (C₂'.center -ᵥ C₁.center) := by
    rw [← areaForm_eq_inner_rot90, stdPlaneOrientation.areaForm_swap]
    have hmul :
        stdPlaneOrientation.areaForm (C₂'.center -ᵥ C₁.center) u =
          (1 / C₁.radius) *
            stdPlaneOrientation.areaForm (C₂'.center -ᵥ C₁.center) (M -ᵥ C₁.center) := by
      dsimp [u]; rw [map_smul, smul_eq_mul]
    rw [hmul]; nlinarith [one_div_pos.mpr hr₁]
  -- Rational Weierstrass parameterization of `C₁ \ {-r₁ • u +ᵥ A₁}` starting at `p 0 = M`.
  let w : ℝ → Plane := fun t ↦
    ((1 - t ^ 2) / (1 + t ^ 2)) • u + ((2 * t) / (1 + t ^ 2)) • rot90 u
  have hw_norm : ∀ t : ℝ, ‖w t‖ = 1 := by
    intro t
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hsq : ‖w t‖ ^ 2 = 1 := by
      dsimp [w]
      rw [norm_add_sq_real, norm_smul ((1 - t ^ 2) / (1 + t ^ 2)),
        norm_smul (2 * t / (1 + t ^ 2)), norm_rot90, hu_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, inner_self_rot90,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      field_simp [ne_of_gt hden]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  let p : ℝ → Plane := fun t ↦ C₁.radius • w t +ᵥ C₁.center
  have hp_mem : ∀ t : ℝ, p t ∈ (C₁ : Set Plane) := by
    intro t
    change dist (p t) C₁.center = C₁.radius
    rw [dist_eq_norm_vsub]
    simp only [p, vadd_vsub, norm_smul, Real.norm_of_nonneg (le_of_lt hr₁), hw_norm t, mul_one]
  have hp_power : ∀ (C : Circle), M ∈ (C : Set Plane) → ∀ t : ℝ,
      dist (p t) C.center ^ 2 - C.radius ^ 2 =
        4 * C₁.radius * t / (1 + t ^ 2) *
          (t * @inner ℝ Plane _ u (C.center -ᵥ C₁.center) -
            @inner ℝ Plane _ (rot90 u) (C.center -ᵥ C₁.center)) := by
    intro C hMC t
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hM_sq : ‖M -ᵥ C.center‖ ^ 2 = C.radius ^ 2 := by
      rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hMC)
    have hsub_M : M -ᵥ C.center = C₁.radius • u - (C.center -ᵥ C₁.center) := by
      rw [← hM_eq]; simp only [vadd_eq_add, vsub_eq_sub]; abel
    have hsub_p : p t -ᵥ C.center = C₁.radius • w t - (C.center -ᵥ C₁.center) := by
      simp only [p, vadd_eq_add, vsub_eq_sub]; abel
    rw [dist_eq_norm_vsub, hsub_p, ← hM_sq, hsub_M, norm_sub_sq_real, norm_sub_sq_real,
      norm_smul C₁.radius (w t), norm_smul C₁.radius u, Real.norm_of_nonneg (le_of_lt hr₁),
      hw_norm t, hu_norm, real_inner_smul_left (w t) _ C₁.radius,
      real_inner_smul_left u _ C₁.radius]
    have hinner_w : @inner ℝ Plane _ (w t) (C.center -ᵥ C₁.center) =
        ((1 - t ^ 2) / (1 + t ^ 2)) * @inner ℝ Plane _ u (C.center -ᵥ C₁.center) +
        ((2 * t) / (1 + t ^ 2)) * @inner ℝ Plane _ (rot90 u) (C.center -ᵥ C₁.center) := by
      dsimp [w]
      rw [inner_add_left, real_inner_smul_left u _ ((1 - t ^ 2) / (1 + t ^ 2)),
        real_inner_smul_left (rot90 u) _ (2 * t / (1 + t ^ 2))]
    rw [hinner_w]
    field_simp [ne_of_gt hden]; ring
  set a₂ : ℝ := @inner ℝ Plane _ u (C₂.center -ᵥ C₁.center)
  set b₂ : ℝ := @inner ℝ Plane _ (rot90 u) (C₂.center -ᵥ C₁.center)
  set a₂' : ℝ := @inner ℝ Plane _ u (C₂'.center -ᵥ C₁.center)
  set b₂' : ℝ := @inner ℝ Plane _ (rot90 u) (C₂'.center -ᵥ C₁.center)
  -- Distinct slopes `a / b`: the second intersection of `C₁ ∩ D₁` lies inside `ball D₂`.
  have h_gt_contra : ∀ {D₁ D₂ : Circle},
      D₁ ∈ F → D₂ ∈ F → D₁ ≠ C₁ → D₁ ≠ D₂ →
      M ∈ (D₁ : Set Plane) → M ∈ (D₂ : Set Plane) →
      IsLensIn F C₁ D₂ →
      0 < @inner ℝ Plane _ (rot90 u) (D₁.center -ᵥ C₁.center) →
      @inner ℝ Plane _ u (D₂.center -ᵥ C₁.center) *
          @inner ℝ Plane _ (rot90 u) (D₁.center -ᵥ C₁.center) <
        @inner ℝ Plane _ u (D₁.center -ᵥ C₁.center) *
          @inner ℝ Plane _ (rot90 u) (D₂.center -ᵥ C₁.center) →
      False := by
    intro D₁ D₂ hD1F _ hD1_ne1 hD12 hMD1 hMD2 hlD2 hb1 hcross_lt
    set a1 := @inner ℝ Plane _ u (D₁.center -ᵥ C₁.center)
    set b1 := @inner ℝ Plane _ (rot90 u) (D₁.center -ᵥ C₁.center)
    set a2 := @inner ℝ Plane _ u (D₂.center -ᵥ C₁.center)
    set b2 := @inner ℝ Plane _ (rot90 u) (D₂.center -ᵥ C₁.center)
    have hrD1 : 0 < D₁.radius := (isPairwiseIntersecting_iff.mp hF).1 D₁ hD1F
    have hrD2 : 0 < D₂.radius := (areCrossingCircles_iff.mp (isLensIn_iff.mp hlD2).2.2.1).2.1
    by_cases ha1 : a1 = 0
    · have ha2_neg : a2 < 0 := by
        have hlt0 : a2 * b1 < 0 := by
          have hc : a2 * b1 < a1 * b2 := hcross_lt
          rwa [ha1, zero_mul] at hc
        exact ((mul_neg_iff.mp hlt0).resolve_left fun h ↦ absurd h.2 (not_lt_of_gt hb1)).1
      set q : Plane := (-C₁.radius) • u +ᵥ C₁.center
      have hq1 : q ∈ (C₁ : Set Plane) := by
        change dist q C₁.center = C₁.radius
        rw [dist_eq_norm_vsub]; simp only [q, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hr₁, hu_norm, mul_one]
      have hq_pow : ∀ (C : Circle), M ∈ (C : Set Plane) →
          dist q C.center ^ 2 - C.radius ^ 2 =
            4 * C₁.radius * @inner ℝ Plane _ u (C.center -ᵥ C₁.center) := by
        intro C hMC
        have hM_sq : ‖M -ᵥ C.center‖ ^ 2 = C.radius ^ 2 := by
          rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hMC)
        have hsub_M : M -ᵥ C.center = C₁.radius • u - (C.center -ᵥ C₁.center) := by
          rw [← hM_eq]; simp only [vadd_eq_add, vsub_eq_sub]; abel
        have hsub_q : q -ᵥ C.center = (-C₁.radius) • u - (C.center -ᵥ C₁.center) := by
          simp only [q, vadd_eq_add, vsub_eq_sub]; abel
        rw [dist_eq_norm_vsub, hsub_q, ← hM_sq, hsub_M, norm_sub_sq_real, norm_sub_sq_real,
          norm_smul (-C₁.radius) u, norm_smul C₁.radius u, Real.norm_eq_abs, abs_neg,
          abs_of_pos hr₁, Real.norm_of_nonneg (le_of_lt hr₁), hu_norm,
          real_inner_smul_left u _ (-C₁.radius), real_inner_smul_left u _ C₁.radius]
        ring
      have hqD1 : q ∈ (D₁ : Set Plane) := by
        change dist q D₁.center = D₁.radius
        have h0 := hq_pow D₁ hMD1
        rw [show @inner ℝ Plane _ u (D₁.center -ᵥ C₁.center) = a1 from rfl, ha1, mul_zero] at h0
        exact (sq_eq_sq₀ dist_nonneg (le_of_lt hrD1)).mp (sub_eq_zero.mp h0)
      have hqD2 : q ∈ Metric.ball D₂.center D₂.radius := by
        rw [Metric.mem_ball]
        have h0 : dist q D₂.center ^ 2 - D₂.radius ^ 2 = 4 * C₁.radius * a2 := hq_pow D₂ hMD2
        have hlt_sq : dist q D₂.center ^ 2 < D₂.radius ^ 2 := by
          have hneg : 4 * C₁.radius * a2 < 0 := mul_neg_of_pos_of_neg (by positivity) ha2_neg
          linarith
        exact (sq_lt_sq₀ dist_nonneg (le_of_lt hrD2)).mp hlt_sq
      exact Set.disjoint_left.mp (hlD2.disjoint_left_arc hD1F hD1_ne1 hD12) hqD1 ⟨hq1, hqD2⟩
    · set t : ℝ := b1 / a1
      have hqD1 : p t ∈ (D₁ : Set Plane) := by
        change dist (p t) D₁.center = D₁.radius
        have h0 := hp_power D₁ hMD1 t
        have hzero : t * a1 - b1 = 0 := by
          dsimp [t]; rw [div_mul_cancel₀ _ ha1, sub_self]
        have hsq : dist (p t) D₁.center ^ 2 - D₁.radius ^ 2 = 0 := by
          rw [h0]; change 4 * C₁.radius * t / (1 + t ^ 2) * (t * a1 - b1) = 0
          rw [hzero, mul_zero]
        exact (sq_eq_sq₀ dist_nonneg (le_of_lt hrD1)).mp (sub_eq_zero.mp hsq)
      have hqD2 : p t ∈ Metric.ball D₂.center D₂.radius := by
        rw [Metric.mem_ball]
        have h0 := hp_power D₂ hMD2 t
        have hden : 0 < 1 + t ^ 2 := by positivity
        have ha1_sq : 0 < a1 ^ 2 := sq_pos_of_ne_zero ha1
        have hrew : 4 * C₁.radius * t / (1 + t ^ 2) * (t * a2 - b2) =
            (4 * C₁.radius * b1 / ((1 + t ^ 2) * a1 ^ 2)) * (a2 * b1 - a1 * b2) := by
          dsimp [t]; field_simp [ne_of_gt hden, ha1]
        have hlt_sq : dist (p t) D₂.center ^ 2 < D₂.radius ^ 2 := by
          have hneg : dist (p t) D₂.center ^ 2 - D₂.radius ^ 2 < 0 := by
            rw [h0]
            change 4 * C₁.radius * t / (1 + t ^ 2) * (t * a2 - b2) < 0
            rw [hrew]
            exact mul_neg_of_pos_of_neg (div_pos (by positivity) (by positivity)) (by linarith)
          linarith
        exact (sq_lt_sq₀ dist_nonneg (le_of_lt hrD2)).mp hlt_sq
      exact Set.disjoint_left.mp (hlD2.disjoint_left_arc hD1F hD1_ne1 hD12) hqD1 ⟨hp_mem t, hqD2⟩
  rcases lt_trichotomy (a₂' * b₂) (a₂ * b₂') with hlt | heq | hgt
  · exact h_gt_contra h2F h2'F hl.ne.symm hne hM2 hM2' hl' hpos2 hlt
  · -- Equal slope: `C₂.center -ᵥ C₁.center = lam • (C₂'.center -ᵥ C₁.center)`
    -- with `lam > 0` and `lam ≠ 1`.
    set lam : ℝ := b₂ / b₂'
    have hlam_pos : 0 < lam := div_pos hpos2 hpos2'
    have hd_eq : C₂.center -ᵥ C₁.center = lam • (C₂'.center -ᵥ C₁.center) := by
      have hdec2 : C₂.center -ᵥ C₁.center = a₂ • u + b₂ • rot90 u := by
        have h := orthonormal_rot90_decomp hu_norm (C₂.center -ᵥ C₁.center)
        rwa [real_inner_comm u _, areaForm_eq_inner_rot90] at h
      have hdec2' : C₂'.center -ᵥ C₁.center = a₂' • u + b₂' • rot90 u := by
        have h := orthonormal_rot90_decomp hu_norm (C₂'.center -ᵥ C₁.center)
        rwa [real_inner_comm u _, areaForm_eq_inner_rot90] at h
      have h1 : lam * a₂' = a₂ := by
        dsimp [lam]
        rw [div_mul_eq_mul_div, mul_comm b₂ a₂', heq, mul_div_cancel_right₀ _ (ne_of_gt hpos2')]
      have h2 : lam * b₂' = b₂ := div_mul_cancel₀ _ (ne_of_gt hpos2')
      rw [hdec2, hdec2', smul_add, smul_smul lam a₂', smul_smul lam b₂', h1, h2]
    have hlam_ne1 : lam ≠ 1 := by
      intro h1; rw [h1, one_smul] at hd_eq
      have hc : C₂.center = C₂'.center := by
        calc C₂.center = (C₂.center -ᵥ C₁.center) +ᵥ C₁.center := (vsub_vadd _ _).symm
          _ = (C₂'.center -ᵥ C₁.center) +ᵥ C₁.center := by rw [hd_eq]
          _ = C₂'.center := vsub_vadd _ _
      exact hne (center_injective_of_isPairwiseIntersecting hF h2F h2'F hc)
    -- Radical-axis power identity: `P_{C₂}(x) = (1 - lam) P_{C₁}(x) + lam P_{C₂'}(x)`.
    have hrad_id : ∀ x : Plane,
        dist x C₂.center ^ 2 - C₂.radius ^ 2 =
          (1 - lam) * (dist x C₁.center ^ 2 - C₁.radius ^ 2) +
            lam * (dist x C₂'.center ^ 2 - C₂'.radius ^ 2) := by
      intro x
      have hdiff : ∀ (C : Circle), M ∈ (C : Set Plane) →
          (dist x C.center ^ 2 - C.radius ^ 2) - (dist x C₁.center ^ 2 - C₁.radius ^ 2) =
            -2 * @inner ℝ Plane _ (x -ᵥ M) (C.center -ᵥ C₁.center) := by
        intro C hMC
        have hM1_sq : ‖M -ᵥ C₁.center‖ ^ 2 = C₁.radius ^ 2 := by
          rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hM1)
        have hMC_sq : ‖M -ᵥ C.center‖ ^ 2 = C.radius ^ 2 := by
          rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hMC)
        have h1 : x -ᵥ C₁.center = (x -ᵥ M) + (M -ᵥ C₁.center) := (vsub_add_vsub_cancel _ _ _).symm
        have hC : x -ᵥ C.center = (x -ᵥ M) + (M -ᵥ C.center) := (vsub_add_vsub_cancel _ _ _).symm
        rw [dist_eq_norm_vsub, dist_eq_norm_vsub, h1, hC, ← hM1_sq, ← hMC_sq,
          norm_add_sq_real, norm_add_sq_real]
        have hsub : (M -ᵥ C.center) - (M -ᵥ C₁.center) = -(C.center -ᵥ C₁.center) := by
          simp [vsub_eq_sub]
        have hin : @inner ℝ Plane _ (x -ᵥ M) (M -ᵥ C.center) -
            @inner ℝ Plane _ (x -ᵥ M) (M -ᵥ C₁.center) =
            -@inner ℝ Plane _ (x -ᵥ M) (C.center -ᵥ C₁.center) := by
          rw [← inner_sub_right, hsub, inner_neg_right]
        linarith
      have h2 := hdiff C₂ hM2
      have h2' := hdiff C₂' hM2'
      rw [hd_eq, real_inner_smul_right] at h2
      linear_combination h2 - lam * h2'
    -- Any crossing circle `C` of `C₁` meets `ball C₁`.
    have hex_arc : ∀ {C : Circle}, AreCrossingCircles C₁ C →
        ∃ x : Plane, x ∈ (C : Set Plane) ∧ x ∈ Metric.ball C₁.center C₁.radius := by
      intro C hcross
      obtain ⟨_, hCr, hlt_abs, _⟩ := areCrossingCircles_iff.mp hcross
      set d := dist C₁.center C.center
      have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hlt_abs
      set e := (1 / d) • (C₁.center -ᵥ C.center)
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hd_pos)),
          ← dist_eq_norm_vsub, one_div_mul_cancel (ne_of_gt hd_pos)]
      set x := C.radius • e +ᵥ C.center
      refine ⟨x, ?_, ?_⟩
      · change dist x C.center = C.radius
        rw [dist_eq_norm_vsub]; simp only [x, vadd_vsub, norm_smul,
          Real.norm_of_nonneg (le_of_lt hCr), he, mul_one]
      · rw [Metric.mem_ball, dist_eq_norm_vsub]
        have hv : x -ᵥ C₁.center = (C.radius - d) • e := by
          have hCA : C.center -ᵥ C₁.center = (-d) • e := by
            have h1 : C₁.center -ᵥ C.center = d • e := by
              simp only [e, smul_smul, mul_one_div, div_self (ne_of_gt hd_pos), one_smul]
            rw [← neg_vsub_eq_vsub_rev, h1, neg_smul]
          calc x -ᵥ C₁.center = C.radius • e + (C.center -ᵥ C₁.center) := vadd_vsub_assoc _ _ _
            _ = C.radius • e + (-d) • e := by rw [hCA]
            _ = (C.radius - d) • e := by rw [← add_smul]; congr 1
        rw [hv, norm_smul, Real.norm_eq_abs, he, mul_one]
        rw [abs_lt] at hlt_abs ⊢
        exact ⟨by linarith, by linarith⟩
    have hr₂ : 0 < C₂.radius := (areCrossingCircles_iff.mp hcr).2.1
    have hr₂' : 0 < C₂'.radius := (areCrossingCircles_iff.mp hcr').2.1
    rcases lt_or_gt_of_ne hlam_ne1 with hlam_lt | hlam_gt
    · obtain ⟨x, hx2', hx1⟩ := hex_arc hcr'
      have h1_neg : dist x C₁.center ^ 2 - C₁.radius ^ 2 < 0 :=
        sub_neg.mpr ((sq_lt_sq₀ dist_nonneg (le_of_lt hr₁)).mpr (Metric.mem_ball.mp hx1))
      have h2'_zero : dist x C₂'.center ^ 2 - C₂'.radius ^ 2 = 0 := by
        rw [Metric.mem_sphere.mp hx2', sub_self]
      have h2_lt : dist x C₂.center ^ 2 < C₂.radius ^ 2 := by
        have h2_neg : dist x C₂.center ^ 2 - C₂.radius ^ 2 < 0 := by
          rw [hrad_id x, h2'_zero, mul_zero, add_zero]
          exact mul_neg_of_pos_of_neg (sub_pos.mpr hlam_lt) h1_neg
        linarith
      have hx_b2 : x ∈ Metric.ball C₂.center C₂.radius :=
        Metric.mem_ball.mpr ((sq_lt_sq₀ dist_nonneg (le_of_lt hr₂)).mp h2_lt)
      exact Set.disjoint_left.mp (hl.disjoint_openLens h2'F hl'.ne.symm (Ne.symm hne))
        hx2' ⟨hx1, hx_b2⟩
    · obtain ⟨x, hx2, hx1⟩ := hex_arc hcr
      have h1_neg : dist x C₁.center ^ 2 - C₁.radius ^ 2 < 0 :=
        sub_neg.mpr ((sq_lt_sq₀ dist_nonneg (le_of_lt hr₁)).mpr (Metric.mem_ball.mp hx1))
      have h2_zero : dist x C₂.center ^ 2 - C₂.radius ^ 2 = 0 := by
        rw [Metric.mem_sphere.mp hx2, sub_self]
      have h2'_lt : dist x C₂'.center ^ 2 < C₂'.radius ^ 2 := by
        have hid := hrad_id x
        rw [h2_zero] at hid
        have hmul_pos : 0 < (1 - lam) * (dist x C₁.center ^ 2 - C₁.radius ^ 2) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hlam_gt) h1_neg
        have hlam_mul_neg : lam * (dist x C₂'.center ^ 2 - C₂'.radius ^ 2) < 0 := by linarith
        have h2'_neg : dist x C₂'.center ^ 2 - C₂'.radius ^ 2 < 0 :=
          ((mul_neg_iff.mp hlam_mul_neg).resolve_right
            fun h ↦ not_lt_of_ge (le_of_lt h.1) hlam_pos).2
        linarith
      have hx_b2' : x ∈ Metric.ball C₂'.center C₂'.radius :=
        Metric.mem_ball.mpr ((sq_lt_sq₀ dist_nonneg (le_of_lt hr₂')).mp h2'_lt)
      exact Set.disjoint_left.mp (hl'.disjoint_openLens h2F hl.ne.symm hne) hx2 ⟨hx1, hx_b2'⟩
  · exact h_gt_contra h2'F h2F hl'.ne.symm (Ne.symm hne) hM2' hM2 hl hpos2' hgt

/-- In a clockwise strictly convex quadrilateral `(A₁, A₂, A₃, A₄)` whose circles satisfy
`AreExternallyTouching C₁ C₃` at `M ∈ C₁ ∩ C₃`, the triples `(A₁, A₂, M)` and `(A₃, A₄, M)` are
both strictly clockwise (`areaForm < 0`). -/
private lemma clockwise_at_touchingPoint_of_quad {C₁ C₂ C₃ C₄ : Circle} {M : Plane}
    (hcw : (⟨![C₁.center, C₂.center, C₃.center, C₄.center]⟩ :
      Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation)
    (ht13 : AreExternallyTouching C₁ C₃)
    (hM1 : M ∈ (C₁ : Set Plane)) (hM3 : M ∈ (C₃ : Set Plane)) :
    stdPlaneOrientation.areaForm (C₂.center -ᵥ C₁.center) (M -ᵥ C₁.center) < 0 ∧
      stdPlaneOrientation.areaForm (C₄.center -ᵥ C₃.center) (M -ᵥ C₃.center) < 0 := by
  have hM_eq : M = ht13.touchingPoint := by
    have hmem : M ∈ (C₁ : Set Plane) ∩ C₃ := ⟨hM1, hM3⟩
    rwa [ht13.inter_eq_singleton, mem_singleton_iff] at hmem
  have hneg : (⟨![C₁.center, C₂.center, C₃.center, C₄.center]⟩ :
      Polygon Plane 4).IsStrictlyPosConvex (-stdPlaneOrientation) := by
    have h := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
      stdPlaneOrientation (⟨![C₁.center, C₂.center, C₃.center, C₄.center]⟩ :
        Polygon Plane 4).reverse).mpr hcw
    rwa [Polygon.reverse_reverse] at h
  have h02 := hneg.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
  have h20 := hneg.vertex_mem_openEdgeHalfPlane 2 0 (by decide) (by decide)
  simp only [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    Orientation.areaForm_neg_orientation, LinearMap.neg_apply, neg_pos,
    Fin.isValue, finRotate_apply, Fin.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02 h20
  obtain ⟨hr₁, hr₃, _⟩ := areExternallyTouching_iff.mp ht13
  have hden : 0 < C₁.radius + C₃.radius := by linarith
  have hv1 :
      M -ᵥ C₁.center = (C₁.radius / (C₁.radius + C₃.radius)) • (C₃.center -ᵥ C₁.center) := by
    rw [hM_eq, AreExternallyTouching.touchingPoint_def, AffineMap.lineMap_apply, vadd_vsub]
  have hv3 :
      M -ᵥ C₃.center = (C₃.radius / (C₁.radius + C₃.radius)) • (C₁.center -ᵥ C₃.center) := by
    rw [hM_eq, AreExternallyTouching.touchingPoint_def, AffineMap.lineMap_apply, vadd_vsub_assoc]
    ext i
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hden]; ring
  refine ⟨?_, ?_⟩
  · rw [hv1, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (div_pos hr₁ hden) h02
  · rw [hv3, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (div_pos hr₃ hden) h20

/-! ### 2. Proof of the `2n - 2` Upper Bound (Section 3, Theorem 1 `\label{theorem:lenses}`) -/

/-- For any finite pairwise intersecting family `F` with `NoNestedDiscs F` and interior-only
collinear vertices on edges of `circleGraph F`, we have `lensCount F ≤ 2 * F.card - 2`. -/
private lemma lenses_upper_bound_of_collinear_sbtw {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    (h_sbtw : ∀ {u v w : F}, (circleGraph F).Adj u v → w ≠ u → w ≠ v →
      Collinear ℝ ({centerPlacement F u, centerPlacement F v, centerPlacement F w} : Set Plane) →
      Sbtw ℝ (centerPlacement F u) (centerPlacement F w) (centerPlacement F v)) :
    lensCount F ≤ 2 * F.card - 2 := by
  classical
  -- Fix a strict total order on `Sym2 F` via `Fintype.equivFin (Sym2 F)`.
  let idx : Sym2 F ≃ Fin (Fintype.card (Sym2 F)) := Fintype.equivFin (Sym2 F)
  let ltE : Sym2 F → Sym2 F → Prop := fun e f ↦ idx e < idx f
  -- Delete a red edge `e` iff there exists an avoiding partner `f` with `ltE f e`.
  let delRed : Finset (Sym2 F) :=
    (redGraph F).edgeFinset.filter fun e ↦
      ∃ f : Sym2 F, PaperLib.SimpleGraph.AreAvoidingEdges (circleGraph F) (centerPlacement F) e f ∧
        ltE f e
  let G' : SimpleGraph F :=
    SimpleGraph.fromEdgeSet (((circleGraph F).edgeFinset \ delRed : Finset (Sym2 F)) : Set (Sym2 F))
  have hG'_le : G' ≤ circleGraph F := by
    intro u v huv
    have hmem : s(u, v) ∈ (circleGraph F).edgeFinset \ delRed :=
      (SimpleGraph.fromEdgeSet_adj _).mp huv |>.1
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp hmem).1
  have hG'_edgeFinset : G'.edgeFinset = (circleGraph F).edgeFinset \ delRed := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, and_iff_left_iff_imp]
    intro he hdiag
    exact (circleGraph F).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he.1) hdiag
  -- 1. `G'` has no avoiding edges.
  have hG'_no_avoid : ¬ PaperLib.SimpleGraph.HasAvoidingEdges G' (centerPlacement F) := by
    intro hav
    obtain ⟨e, f, hef⟩ := (PaperLib.SimpleGraph.hasAvoidingEdges_def G' (centerPlacement F)).mp hav
    have hef_G : PaperLib.SimpleGraph.AreAvoidingEdges (circleGraph F) (centerPlacement F) e f := by
      obtain ⟨a, b, c, d, rfl, rfl, hab, hcd, hav_s⟩ :=
        PaperLib.SimpleGraph.areAvoidingEdges_iff.mp hef
      exact PaperLib.SimpleGraph.areAvoidingEdges_iff.mpr
        ⟨a, b, c, d, rfl, rfl, hG'_le hab, hG'_le hcd, hav_s⟩
    have he_in : e ∈ G'.edgeFinset := by
      obtain ⟨a, b, _, _, rfl, _, hab, _, _⟩ := PaperLib.SimpleGraph.areAvoidingEdges_iff.mp hef
      exact SimpleGraph.mem_edgeFinset.mpr hab
    have hf_in : f ∈ G'.edgeFinset := by
      obtain ⟨_, _, c, d, _, rfl, _, hcd, _⟩ := PaperLib.SimpleGraph.areAvoidingEdges_iff.mp hef
      exact SimpleGraph.mem_edgeFinset.mpr hcd
    rw [hG'_edgeFinset, Finset.mem_sdiff] at he_in hf_in
    obtain ⟨c₁, c₂, c₃, c₄, _, hc12, hc34, _, _, _, _, _, _, _, hl12, hl34⟩ :=
      avoidingEdges_characterization hF hnest hef_G
    have he_red : e ∈ (redGraph F).edgeFinset := by
      rw [← hc12, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, redGraph_adj]; exact hl12
    have hf_red : f ∈ (redGraph F).edgeFinset := by
      rw [← hc34, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, redGraph_adj]; exact hl34
    have hef_ne : e ≠ f := fun h ↦ by
      subst h; exact PaperLib.SimpleGraph.not_areAvoidingEdges_self _ _ _ hef
    rcases lt_or_gt_of_ne (idx.injective.ne hef_ne) with hlt | hgt
    · exact hf_in.2 (Finset.mem_filter.mpr ⟨hf_red, e, hef_G.symm, hlt⟩)
    · exact he_in.2 (Finset.mem_filter.mpr ⟨he_red, f, hef_G, hgt⟩)
  -- 2. Injective charging map `φ : delRed → (blueGraph F).edgeFinset`.
  have h_del_le_blue : delRed.card ≤ (blueGraph F).edgeFinset.card := by
    have h_witness : ∀ e : Sym2 F, e ∈ delRed →
        ∃ b : Sym2 F, b ∈ (blueGraph F).edgeFinset ∧
          ∃ (c₁ c₂ c₃ c₄ : F) (M : Plane),
            s(c₁, c₂) = e ∧ s(c₁, c₃) = b ∧ ltE s(c₃, c₄) e ∧
            PaperLib.SimpleGraph.AreAvoidingEdges (circleGraph F) (centerPlacement F) e s(c₃, c₄) ∧
            (⟨![c₁.1.center, c₂.1.center, c₃.1.center, c₄.1.center]⟩ :
              Polygon Plane 4).reverse.IsStrictlyPosConvex stdPlaneOrientation ∧
            M ∈ (c₁.1 : Set Plane) ∧ M ∈ (c₂.1 : Set Plane) ∧
            M ∈ (c₃.1 : Set Plane) ∧ M ∈ (c₄.1 : Set Plane) ∧
            AreExternallyTouching c₁.1 c₃.1 ∧ AreExternallyTouching c₂.1 c₄.1 ∧
            IsLensIn F c₁.1 c₂.1 ∧ IsLensIn F c₃.1 c₄.1 := by
      intro e he
      obtain ⟨_, f, hef, hfe_lt⟩ := Finset.mem_filter.mp he
      obtain ⟨c₁, c₂, c₃, c₄, M, hc12, hc34, hcw, hM1, hM2, hM3, hM4, ht13, ht24, hl12, hl34⟩ :=
        avoidingEdges_characterization hF hnest hef
      refine ⟨s(c₁, c₃),
        SimpleGraph.mem_edgeFinset.mpr (blueGraph_adj.mpr ht13),
        c₁, c₂, c₃, c₄, M, hc12, rfl, hc34.symm ▸ hfe_lt, hc34.symm ▸ hef,
        hcw, hM1, hM2, hM3, hM4, ht13, ht24, hl12, hl34⟩
    let φ : Sym2 F → Sym2 F := fun e ↦
      if h : e ∈ delRed then (h_witness e h).choose else e
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe] at he ⊢
      simp only [φ, he, ↓reduceDIte]
      exact (h_witness e he).choose_spec.1
    · intro e₁ he₁ e₂ he₂ hφ
      simp only [Finset.mem_coe] at he₁ he₂
      simp only [φ, he₁, he₂, ↓reduceDIte] at hφ
      obtain ⟨_, a₁, a₂, a₃, a₄, M₁, ha12, ha13, ha_lt, _, hcw₁, hMa1, hMa2, hMa3, hMa4,
        ht13₁, _, hla12, hla34⟩ := (h_witness e₁ he₁).choose_spec
      obtain ⟨_, b₁, b₂, b₃, b₄, M₂, hb12, hb13, hb_lt, _, hcw₂, hMb1, hMb2, hMb3, hMb4,
        ht13₂, _, hlb12, hlb34⟩ := (h_witness e₂ he₂).choose_spec
      have hdiag : s(a₁, a₃) = s(b₁, b₃) := ha13.trans (hφ.trans hb13.symm)
      obtain ⟨hωa12, hωa34⟩ := clockwise_at_touchingPoint_of_quad hcw₁ ht13₁ hMa1 hMa3
      obtain ⟨hωb12, hωb34⟩ := clockwise_at_touchingPoint_of_quad hcw₂ ht13₂ hMb1 hMb3
      rcases Sym2.eq_iff.mp hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hM_eq : M₁ = M₂ := by
          have hm1 : M₁ ∈ (a₁.1 : Set Plane) ∩ a₃.1 := ⟨hMa1, hMa3⟩
          have hm2 : M₂ ∈ (a₁.1 : Set Plane) ∩ a₃.1 := ⟨hMb1, hMb3⟩
          rw [ht13₁.inter_eq_singleton, mem_singleton_iff] at hm1 hm2
          exact hm1.trans hm2.symm
        subst hM_eq
        have ha2_eq : a₂ = b₂ := Subtype.ext
          (unique_clockwise_lens_at_point hF hMa1 hMa2 hMb2 hla12 hlb12 hωa12 hωb12)
        rw [← ha12, ← hb12, ha2_eq]
      · exfalso
        have hM_eq : M₁ = M₂ := by
          have hm1 : M₁ ∈ (a₁.1 : Set Plane) ∩ a₃.1 := ⟨hMa1, hMa3⟩
          have hm2 : M₂ ∈ (a₁.1 : Set Plane) ∩ a₃.1 := ⟨hMb3, hMb1⟩
          rw [ht13₁.inter_eq_singleton, mem_singleton_iff] at hm1 hm2
          exact hm1.trans hm2.symm
        subst hM_eq
        have ha2_b4 : a₂ = b₄ := Subtype.ext
          (unique_clockwise_lens_at_point hF hMa1 hMa2 hMb4 hla12 hlb34 hωa12 hωb34)
        have ha4_b2 : a₄ = b₂ := Subtype.ext
          (unique_clockwise_lens_at_point hF hMa3 hMa4 hMb2 hla34 hlb12 hωa34 hωb12)
        have he2_eq : s(a₃, a₄) = e₂ := by rw [ha4_b2, hb12]
        have he1_eq : s(a₁, b₄) = e₁ := by rw [← ha2_b4, ha12]
        rw [he2_eq] at ha_lt
        rw [he1_eq] at hb_lt
        exact lt_asymm ha_lt hb_lt
  -- 3. Combine `(redGraph F).edgeFinset.card ≤ G'.edgeFinset.card` with KLV on `G'`.
  have hdisj_ef : Disjoint (redGraph F).edgeFinset (blueGraph F).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e hred hblue
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at hred hblue
    have hinf : (redGraph F ⊓ blueGraph F).Adj u v := ⟨hred, hblue⟩
    rw [disjoint_iff.mp (disjoint_redGraph_blueGraph F)] at hinf
    exact hinf
  have hunion_ef :
      (circleGraph F).edgeFinset = (redGraph F).edgeFinset ∪ (blueGraph F).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      circleGraph_adj, redGraph_adj, blueGraph_adj]
  have hdel_sub : delRed ⊆ (circleGraph F).edgeFinset :=
    (Finset.filter_subset _ _).trans (hunion_ef ▸ Finset.subset_union_left)
  have hcard_G' : (redGraph F).edgeFinset.card ≤ G'.edgeFinset.card := by
    rw [hG'_edgeFinset, Finset.card_sdiff_of_subset hdel_sub, hunion_ef,
      Finset.card_union_of_disjoint hdisj_ef]
    omega
  have hklv := PaperLib.SimpleGraph.ncard_edgeSet_le_two_mul_sub_two_of_forall_collinear_sbtw
    (G := G') (centerPlacement_injective hF) hG'_no_avoid
    (fun u v w huv hwu hwv hcol ↦ h_sbtw (hG'_le huv) hwu hwv hcol)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← G'.coe_edgeFinset, Set.ncard_coe_finset] at hklv
  rw [← ncard_edgeSet_redGraph_eq_lensCount, ← (redGraph F).coe_edgeFinset, Set.ncard_coe_finset]
  exact hcard_G'.trans hklv

/-- For every finite family `F` of pairwise intersecting circles in the plane, the arrangement
$\mathcal{A}(\mathcal{F})$ has at most `2 * F.card - 2` lenses. -/
theorem lenses_upper_bound (F : Finset Circle) (hF : IsPairwiseIntersecting F) :
    lensCount F ≤ 2 * F.card - 2 := by
  classical
  by_cases hcard : F.card ≤ 1
  · have hemp : lensPairs F = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with | _ A B =>
      rw [mem_lensPairs_iff]
      intro hl
      obtain ⟨hA, hB, hcr, _⟩ := isLensIn_iff.mp hl
      have h2 : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hcr.ne⟩
      omega
    rw [lensCount_def, hemp, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨F₁, hF₁_sub, hF₁_pi, hF₁_nest, hF₁_lens⟩ := exists_noNestedDiscs_subfamily F hF
    obtain ⟨F', hF'_card, hF'_pi, hF'_nest, hF'_lens, _, hF'_sbtw⟩ :=
      exists_inversion_collinear_sbtw F₁ hF₁_pi hF₁_nest
    have hbound := lenses_upper_bound_of_collinear_sbtw hF'_pi hF'_nest
      (fun {_ _ _} huv hwu hwv hcol ↦ hF'_sbtw huv hwu hwv hcol)
    have hcard_le : F₁.card ≤ F.card := Finset.card_le_card hF₁_sub
    omega

/-- Signed-integer form of `lenses_upper_bound` for every nonempty family `F`. -/
theorem lenses_upper_bound_int (F : Finset Circle) (hF : IsPairwiseIntersecting F)
    (hne : F.Nonempty) :
    (lensCount F : ℤ) ≤ 2 * (F.card : ℤ) - 2 := by
  have h1 : 1 ≤ F.card := Finset.card_pos.mpr hne
  have hnat := lenses_upper_bound F hF
  omega

/-! ### 3. Tightness for All `n ≥ 4` and Combined Theorem 1 (`\label{theorem:lenses}`) -/

/-- For every `n ≥ 4`, `tightFamily n` is a family of `n` pairwise intersecting circles in the
plane with exact lens count `2 * n - 2`. -/
theorem lenses_tight_for_ge_four {n : ℕ} (hn : 4 ≤ n) :
    (tightFamily n).card = n ∧
      IsPairwiseIntersecting (tightFamily n) ∧
      lensCount (tightFamily n) = 2 * n - 2 := by
  have hcard := tightFamily_card hn
  have hpi := isPairwiseIntersecting_tightFamily hn
  refine ⟨hcard, hpi, le_antisymm ?_ (two_mul_sub_two_le_lensCount_tightFamily hn)⟩
  simpa [hcard] using lenses_upper_bound (tightFamily n) hpi

/-- Every finite family `F` of pairwise intersecting circles in the plane determines at most
`2 * F.card - 2` lenses, and this bound is attained for every `n ≥ 4`. -/
theorem theorem_lenses :
    (∀ F : Finset Circle, IsPairwiseIntersecting F → lensCount F ≤ 2 * F.card - 2) ∧
      (∀ n : ℕ, 4 ≤ n → ∃ F : Finset Circle,
        F.card = n ∧ IsPairwiseIntersecting F ∧ lensCount F = 2 * n - 2) :=
  ⟨fun F hF ↦ lenses_upper_bound F hF,
    fun n hn ↦ ⟨tightFamily n, lenses_tight_for_ge_four hn⟩⟩

end Papers.arxiv_2403_05270

end
