module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Angle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Hyperbolic Geodesics in the Poincaré Upper Half-Plane

This module formalizes the geometric facts about Poincaré upper half-plane geodesics used in
Section 1 and Appendix A of Renata Kallosh and Andrei Linde, *Landscape of Modular Cosmology*:

1. **Geodesic completeness of `ℍ` versus incompleteness of `ModularGroup.fd`**: `ℍ` is complete
   (`upperHalfPlane_complete`), every geodesic `geodesicLine g : ℝ → ℍ` is a globally defined
   unit-speed isometry extending indefinitely in both directions (`exists_geodesicLine_connecting`,
   `geodesicLine_extends_indefinitely`, `tendsto_im_vertical_geodesic_atBot`), whereas every point
   of `ModularGroup.fd` lies on a geodesic exiting `ModularGroup.fd` in finite distance
   (`fundamentalDomain_not_geodesically_complete`, `fundamentalDomain_interior_exits_lower_arc`,
   `forall_mem_fd_exists_geodesic_exit`).
2. **Classification of geodesics**: A subset `S : Set ℍ` is the range of a geodesic iff it is
   either a vertical ray `{z : ℍ | z.re = x₀}` or a semicircle `{z : ℍ | ‖z - m‖² = r²}` (`0 < r`)
   centered on and orthogonal to the real axis (`range_geodesicLine_vertical_or_semicircle`,
   `exists_geodesicLine_range_eq_iff`, `semicircle_tangent_orthogonal_real`).
3. **Symmetry, Möbius invariance, and angles**: The inversion `z ↦ -1/z` (`ModularGroup.S` /
   `pslS`) is an isometry preserving geodesics (`inversion_symmetry_preserves_geodesics`); every
   `g : PSL(2, ℝ)` / `SL(2, ℝ)` maps vertical lines and semicircles to vertical lines and
   semicircles (`psl2R_preserves_geodesics`, `mobius_maps_imaginary_axis_to_vertical_or_semicircle`,
   `sl2R_smul_imaginary_axis_of_*`); and Möbius maps preserve geodesic angles
   (`geodesic_tangent_angle_invariant`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open Filter Matrix.ProjectiveSpecialLinearGroup TauCeti TauCeti.UpperHalfPlane UpperHalfPlane
open scoped MatrixGroups Pointwise Real Topology

/-! ### 1. Geodesic Completeness of `ℍ` vs. Incompleteness of `ModularGroup.fd` -/

/-- The Poincaré upper half-plane `ℍ` is a complete metric space (via `ProperSpace ℍ`). -/
theorem upperHalfPlane_complete : CompleteSpace ℍ := inferInstance

/-- Any two points `z w : ℍ` are joined by a globally defined unit-speed geodesic. -/
theorem exists_geodesicLine_connecting (z w : ℍ) :
    ∃ g : PSL(2, ℝ),
      Isometry (geodesicLine g) ∧ geodesicLine g 0 = z ∧ geodesicLine g (dist z w) = w :=
  let ⟨g, hz, hw⟩ := exists_geodesicLine_zero_eq_and_dist_eq z w
  ⟨g, isometry_geodesicLine g, hz, hw⟩

/-- Every geodesic `geodesicLine g` attains arbitrarily large distance in both directions. -/
theorem geodesicLine_extends_indefinitely (g : PSL(2, ℝ)) (R : ℝ) :
    (∃ t : ℝ, 0 < t ∧ R < dist (geodesicLine g 0) (geodesicLine g t)) ∧
      (∃ t : ℝ, t < 0 ∧ R < dist (geodesicLine g 0) (geodesicLine g t)) := by
  refine ⟨⟨max R 0 + 1, by positivity, ?_⟩, ⟨-(max R 0 + 1), by linarith [le_max_right R 0], ?_⟩⟩
  all_goals
    rw [dist_geodesicLine, zero_sub]
    simp only [abs_neg, neg_neg, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]

/-- Vertical geodesics remain in `ℍ` for all `t : ℝ` while approaching `y = 0` as `t → -∞`. -/
theorem tendsto_im_vertical_geodesic_atBot (A : ℍ) :
    Tendsto (fun t : ℝ ↦ (geodesicLine (toPoint A) t).im) atBot (𝓝 0) := by
  simpa [show (fun t : ℝ ↦ (geodesicLine (toPoint A) t).im) = fun t ↦ A.im * Real.exp t from
    funext (im_geodesicLine_toPoint A)] using tendsto_const_nhds.mul Real.tendsto_exp_atBot

/-- `ModularGroup.fd` is not geodesically complete: starting at `i ∈ ModularGroup.fd`, the
vertical geodesic exits `ModularGroup.fd` at finite distance. -/
theorem fundamentalDomain_not_geodesically_complete :
    ∃ (z : ℍ) (g : PSL(2, ℝ)) (t : ℝ),
      z ∈ ModularGroup.fd ∧ geodesicLine g 0 = z ∧ geodesicLine g t ∉ ModularGroup.fd := by
  refine ⟨UpperHalfPlane.I, 1, -1, ModularGroup.I_mem_fd, by simp [geodesicLine_zero], fun hm ↦ ?_⟩
  have hle : 1 ≤ Real.exp (-1) ^ 2 := by
    simpa [geodesicLine_one_apply, UpperHalfPlane.coe_mk, Complex.normSq_mk, sq] using hm.1
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith [Real.exp_pos (-1)]

/-- A geodesic starting in `ModularGroup.fdo` crosses the lower arc at `i` and exits
`ModularGroup.fd` at finite distance. -/
theorem fundamentalDomain_interior_exits_lower_arc :
    let z₀ : ℍ := UpperHalfPlane.mk ⟨0, 2⟩ two_pos
    let g : PSL(2, ℝ) := toPoint z₀
    z₀ ∈ ModularGroup.fdo ∧ geodesicLine g 0 = z₀ ∧
      geodesicLine g (-Real.log 2) = UpperHalfPlane.I ∧ geodesicLine g (-2) ∉ ModularGroup.fd := by
  intro z₀ g
  refine ⟨⟨by rw [UpperHalfPlane.coe_mk, Complex.normSq_mk]; norm_num, by simp [z₀]⟩,
    by rw [geodesicLine_zero, toPoint_smul_I], UpperHalfPlane.ext_re_im (by simp [g, z₀])
      (by simp [g, z₀, Real.exp_neg, Real.exp_log two_pos]), fun hmem ↦ ?_⟩
  have h4 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hmem
  have him : (geodesicLine g (-2)).im = 2 * Real.exp (-2) := im_geodesicLine_toPoint z₀ (-2)
  have hlt : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [him] at h4; nlinarith [Real.exp_pos (-2)]

/-- Every point of `ModularGroup.fd` lies on a geodesic exiting `ModularGroup.fd` in finite
distance. -/
theorem forall_mem_fd_exists_geodesic_exit (z : ℍ) (hz : z ∈ ModularGroup.fd) :
    ∃ (g : PSL(2, ℝ)) (t : ℝ),
      t < 0 ∧ geodesicLine g 0 = z ∧ geodesicLine g t ∉ ModularGroup.fd := by
  have h1 : 1 < 4 * z.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  refine ⟨toPoint z, -Real.log (4 * z.im), neg_lt_zero.mpr (Real.log_pos h1),
    by rw [geodesicLine_zero, toPoint_smul_I], fun hm ↦ ?_⟩
  have h4 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hm
  have him : (geodesicLine (toPoint z) (-Real.log (4 * z.im))).im = 1 / 4 := by
    rw [im_geodesicLine_toPoint, Real.exp_neg, Real.exp_log (by positivity)]
    have hz0 : z.im ≠ 0 := z.im_ne_zero; field_simp
  rw [him] at h4; norm_num at h4

/-! ### 2. Classification of Geodesics: Vertical Rays and Semicircles -/

/-- A subset of `ℍ` is a vertical geodesic if it equals `{z : ℍ | z.re = x₀}` for `x₀ : ℝ`. -/
def IsVerticalGeodesic (S : Set ℍ) : Prop := ∃ x₀ : ℝ, S = {z : ℍ | z.re = x₀}

/-- Definitional equation for `IsVerticalGeodesic`. -/
theorem isVerticalGeodesic_def (S : Set ℍ) :
    IsVerticalGeodesic S = ∃ x₀ : ℝ, S = {z : ℍ | z.re = x₀} := by rfl

/-- Membership characterization of `IsVerticalGeodesic`. -/
@[simp] theorem isVerticalGeodesic_iff (S : Set ℍ) :
    IsVerticalGeodesic S ↔ ∃ x₀ : ℝ, S = {z : ℍ | z.re = x₀} := by rfl

/-- A subset of `ℍ` is a semicircle geodesic if it equals `{z : ℍ | ‖z - m‖² = r²}` (`0 < r`). -/
def IsSemicircleGeodesic (S : Set ℍ) : Prop :=
  ∃ (m r : ℝ), 0 < r ∧ S = {z : ℍ | Complex.normSq ((z : ℂ) - m) = r ^ 2}

/-- Definitional equation for `IsSemicircleGeodesic`. -/
theorem isSemicircleGeodesic_def (S : Set ℍ) :
    IsSemicircleGeodesic S =
      ∃ (m r : ℝ), 0 < r ∧ S = {z : ℍ | Complex.normSq ((z : ℂ) - m) = r ^ 2} := by rfl

/-- Membership characterization of `IsSemicircleGeodesic`. -/
@[simp] theorem isSemicircleGeodesic_iff (S : Set ℍ) :
    IsSemicircleGeodesic S ↔
      ∃ (m r : ℝ), 0 < r ∧ S = {z : ℍ | Complex.normSq ((z : ℂ) - m) = r ^ 2} := by rfl

/-- No geodesic subset is both a vertical line and a semicircle centered on the real axis. -/
theorem not_isVerticalGeodesic_and_isSemicircleGeodesic {S : Set ℍ} :
    ¬(IsVerticalGeodesic S ∧ IsSemicircleGeodesic S) := by
  rintro ⟨⟨x₀, rfl⟩, ⟨m, r, hr, hS⟩⟩
  have hz : UpperHalfPlane.mk ⟨x₀, r + 1⟩ (by linarith) ∈ {w : ℍ | w.re = x₀} := rfl
  rw [hS] at hz
  simp only [Set.mem_ofPred_eq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hz
  nlinarith [sq_nonneg (x₀ - m)]

/-- The image of `geodesicLine (toPoint A)` is the vertical ray `{z : ℍ | z.re = A.re}`. -/
theorem range_geodesicLine_toPoint (A : ℍ) :
    Set.range (geodesicLine (toPoint A)) = {z : ℍ | z.re = A.re} := by
  ext z
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ re_geodesicLine_toPoint A t, fun hz ↦ ⟨Real.log (z.im / A.im),
    UpperHalfPlane.ext_re_im (by rw [re_geodesicLine_toPoint, hz]) ?_⟩⟩
  rw [im_geodesicLine_toPoint, Real.exp_log (div_pos z.im_pos A.im_pos),
    mul_div_cancel₀ _ A.im_ne_zero]

/-- Every geodesic line `geodesicLine g` in `ℍ` has image either a vertical ray or a semicircle
centered on the real axis. -/
theorem range_geodesicLine_vertical_or_semicircle (g : PSL(2, ℝ)) :
    IsVerticalGeodesic (Set.range (geodesicLine g)) ∨
      IsSemicircleGeodesic (Set.range (geodesicLine g)) := by
  set z := geodesicLine g 0
  set w := geodesicLine g 1
  have hzw : z ≠ w := (geodesicLine_injective g).ne zero_ne_one
  have hrng : Set.range (geodesicLine g) = Set.range (geodesicLine (geodesicBetween z w)) :=
    (range_geodesicLine_geodesicBetween_of_mem ⟨0, rfl⟩ ⟨1, rfl⟩ hzw).symm
  by_cases hre : z.re = w.re
  · refine Or.inl ⟨z.re, ?_⟩
    rcases lt_trichotomy z.im w.im with him | him | him
    · rw [hrng, geodesicBetween_eq_toPoint_of_re_eq hre him, range_geodesicLine_toPoint]
    · exact absurd (UpperHalfPlane.ext_re_im hre him) hzw
    · rw [hrng, ← range_geodesicLine_geodesicBetween_swap,
        geodesicBetween_eq_toPoint_of_re_eq hre.symm him, range_geodesicLine_toPoint, hre]
  · let m := UpperHalfPlane.circleCenter z w
    let r := Real.sqrt (Complex.normSq ((z : ℂ) - m))
    have hns : 0 < Complex.normSq ((z : ℂ) - m) := Complex.normSq_pos.mpr fun h0 ↦
      z.im_ne_zero <| by
        simpa [Complex.sub_im] using congrArg Complex.im h0
    refine Or.inr ⟨m, r, Real.sqrt_pos.mpr hns, Set.ext fun u ↦ ?_⟩
    change u ∈ Set.range (geodesicLine g) ↔ Complex.normSq ((u : ℂ) - m) = r ^ 2
    rw [hrng, mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre]
    dsimp only [m, r]; rw [Real.sq_sqrt hns.le]

/-- Every vertical ray `{z : ℍ | z.re = x₀}` is the image of an explicit geodesic line. -/
theorem exists_geodesicLine_of_isVerticalGeodesic {S : Set ℍ} (hS : IsVerticalGeodesic S) :
    ∃ g : PSL(2, ℝ), Set.range (geodesicLine g) = S := by
  obtain ⟨x₀, rfl⟩ := hS
  exact ⟨toPoint (UpperHalfPlane.mk ⟨x₀, 1⟩ one_pos), by rw [range_geodesicLine_toPoint]; rfl⟩

/-- Every semicircle `{z : ℍ | ‖z - m‖² = r²}` (`0 < r`) centered on `ℝ` is the image of an
explicit geodesic line. -/
theorem exists_geodesicLine_of_isSemicircleGeodesic {S : Set ℍ} (hS : IsSemicircleGeodesic S) :
    ∃ g : PSL(2, ℝ), Set.range (geodesicLine g) = S := by
  obtain ⟨m, r, hr, rfl⟩ := hS
  let P : ℍ := UpperHalfPlane.mk ⟨m, r⟩ hr
  let Q : ℍ := UpperHalfPlane.mk ⟨m + 3 / 5 * r, 4 / 5 * r⟩ (by positivity)
  have hPQ : P.re ≠ Q.re := by change m ≠ m + 3 / 5 * r; linarith
  have hP : Complex.normSq ((P : ℂ) - m) = r ^ 2 := by
    simp [P, Complex.normSq_apply]; ring
  have hQ : Complex.normSq ((Q : ℂ) - m) = r ^ 2 := by
    simp [Q, Complex.normSq_apply]; ring
  refine ⟨geodesicBetween P Q, Set.ext fun z ↦ ?_⟩
  change z ∈ Set.range (geodesicLine (geodesicBetween P Q)) ↔ Complex.normSq ((z : ℂ) - m) = r ^ 2
  rw [mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hPQ,
    circleCenter_eq_of_normSq_eq hPQ (hP.trans hQ.symm), hP]

/-- Complete geometric classification: a subset `S : Set ℍ` is the image of a geodesic line iff it
is a vertical ray or a semicircle centered on the real axis. -/
theorem exists_geodesicLine_range_eq_iff (S : Set ℍ) :
    (∃ g : PSL(2, ℝ), Set.range (geodesicLine g) = S) ↔
      IsVerticalGeodesic S ∨ IsSemicircleGeodesic S :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ range_geodesicLine_vertical_or_semicircle g,
    fun h ↦ h.elim exists_geodesicLine_of_isVerticalGeodesic
      exists_geodesicLine_of_isSemicircleGeodesic⟩

/-- The circle `{z : ℂ | ‖z - m‖² = r²}` meets the real axis at `m - r` and `m + r`, and at each
real endpoint its tangent `I * (x - m)` is purely imaginary (orthogonal to `ℝ`). -/
theorem semicircle_tangent_orthogonal_real {m r x : ℝ} (hr : 0 < r) :
    (Complex.normSq ((x : ℂ) - m) = r ^ 2 ↔ x = m - r ∨ x = m + r) ∧
      (Complex.normSq ((x : ℂ) - m) = r ^ 2 →
        (Complex.I * ((x : ℂ) - m)).re = 0 ∧ Complex.I * ((x : ℂ) - m) ≠ 0) := by
  have hns : Complex.normSq ((x : ℂ) - m) = (x - m) ^ 2 := by
    simp [Complex.normSq_apply, sq]
  refine ⟨?_, fun hx ↦ ⟨by simp, mul_ne_zero Complex.I_ne_zero fun h0 ↦ ?_⟩⟩
  · rw [hns, sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨by rintro (h | h) <;> [right; left] <;> linarith,
      by rintro (rfl | rfl) <;> [right; left] <;> ring⟩
  · rw [h0, Complex.normSq_zero] at hx; nlinarith

/-- Along any vertical geodesic, the velocity vector is purely imaginary (orthogonal to `ℝ`). -/
theorem vertical_geodesic_velocity_orthogonal_real {g : PSL(2, ℝ)} {x₀ : ℝ}
    (hS : Set.range (geodesicLine g) = {z : ℍ | z.re = x₀}) (t : ℝ) :
    (velocity g t).re = 0 := by
  have hconst : (fun s : ℝ ↦ (geodesicLine g s : ℂ).re) = fun _ ↦ x₀ :=
    funext fun s ↦ (hS ▸ Set.mem_range_self s : geodesicLine g s ∈ {z : ℍ | z.re = x₀})
  have hd : HasDerivAt (fun s : ℝ ↦ (geodesicLine g s : ℂ).re) (velocity g t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coe_geodesicLine g t)
  rw [hconst] at hd; exact hd.unique (hasDerivAt_const t x₀)

/-- Along any semicircle geodesic, the velocity is orthogonal to the radial vector from `(m, 0)`. -/
theorem semicircle_geodesic_velocity_orthogonal_radial {g : PSL(2, ℝ)} {m r : ℝ}
    (hS : Set.range (geodesicLine g) = {z : ℍ | Complex.normSq ((z : ℂ) - m) = r ^ 2}) (t : ℝ) :
    ((geodesicLine g t).re - m) * (velocity g t).re + (geodesicLine g t).im * (velocity g t).im =
      0 := by
  have hconst : (fun s : ℝ ↦ ((geodesicLine g s).re - m) ^ 2 + (geodesicLine g s).im ^ 2) =
      fun _ ↦ r ^ 2 := funext fun s ↦ by
    have hs : geodesicLine g s ∈ Set.range (geodesicLine g) := ⟨s, rfl⟩
    rw [hS] at hs; simpa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq] using hs
  have hre : HasDerivAt (fun s : ℝ ↦ (geodesicLine g s).re - m) (velocity g t).re t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coe_geodesicLine g t)).sub_const m
  have him : HasDerivAt (fun s : ℝ ↦ (geodesicLine g s).im) (velocity g t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coe_geodesicLine g t)
  have hd : HasDerivAt (fun _ : ℝ ↦ r ^ 2)
      (2 * ((geodesicLine g t).re - m) ^ (2 - 1) * (velocity g t).re +
        2 * (geodesicLine g t).im ^ (2 - 1) * (velocity g t).im) t :=
    hconst ▸ (hre.pow 2).add (him.pow 2)
  have h0 := hd.unique (hasDerivAt_const t (r ^ 2))
  norm_num at h0; linarith

/-! ### 3. Inversion Symmetry, Möbius Invariance, and Geodesic Angles -/

/-- `PSL(2, ℝ)` maps vertical and semicircle geodesics to vertical and semicircle geodesics,
acting on `geodesicLine g` by left multiplication `h * g`. -/
theorem psl2R_preserves_geodesics (h : PSL(2, ℝ)) {S : Set ℍ}
    (hS : IsVerticalGeodesic S ∨ IsSemicircleGeodesic S) :
    IsVerticalGeodesic (h • S) ∨ IsSemicircleGeodesic (h • S) := by
  obtain ⟨g, rfl⟩ := (exists_geodesicLine_range_eq_iff S).mpr hS
  rw [smul_range_geodesicLine]; exact range_geodesicLine_vertical_or_semicircle (h * g)

/-- Every `h : SL(2, ℝ)` maps vertical and semicircle geodesics to vertical and semicircle
geodesics. -/
theorem sl2R_preserves_geodesics (h : SL(2, ℝ)) {S : Set ℍ}
    (hS : IsVerticalGeodesic S ∨ IsSemicircleGeodesic S) :
    IsVerticalGeodesic (h • S) ∨ IsSemicircleGeodesic (h • S) :=
  (Matrix.SpecialLinearGroup.pslMk_smul_set h S).symm ▸ psl2R_preserves_geodesics (h : PSL(2, ℝ)) hS

/-- The inversion `f(z) = -1/z` (`ModularGroup.S`) is a hyperbolic isometry and maps hyperbolic
geodesics to hyperbolic geodesics. -/
theorem inversion_symmetry_preserves_geodesics :
    (∀ z : ℍ, ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹) ∧
      Isometry (fun z : ℍ ↦ ModularGroup.S • z) ∧
      ∀ S : Set ℍ, (IsVerticalGeodesic S ∨ IsSemicircleGeodesic S) →
        IsVerticalGeodesic (ModularGroup.S • S) ∨ IsSemicircleGeodesic (ModularGroup.S • S) := by
  refine ⟨fun z ↦ by rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg],
    by simpa only [show (fun z : ℍ ↦ ModularGroup.S • z) = fun z : ℍ ↦ pslS • z from
      funext fun z ↦ (pslS_smul z).symm] using isometry_smul ℍ pslS, fun S hS ↦ ?_⟩
  have hS_set : ModularGroup.S • S = pslS • S := Set.ext fun z ↦ by
    simp only [Set.mem_smul_set]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h ▸ pslS_smul w⟩,
      fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h ▸ (pslS_smul w).symm⟩⟩
  rw [hS_set]; exact psl2R_preserves_geodesics pslS hS

/-- Every Möbius transformation `g : PSL(2, ℝ)` maps the imaginary axis `{z : ℍ | z.re = 0}` to
either a vertical line or a semicircle orthogonal to the real axis. -/
theorem mobius_maps_imaginary_axis_to_vertical_or_semicircle (g : PSL(2, ℝ)) :
    IsVerticalGeodesic (g • {z : ℍ | z.re = 0}) ∨
      IsSemicircleGeodesic (g • {z : ℍ | z.re = 0}) := by
  rw [← range_geodesicLine]; exact range_geodesicLine_vertical_or_semicircle g

/-- Explicit image of the imaginary axis under `A : SL(2, ℝ)` when `A 1 0 = 0` (vertical line). -/
theorem sl2R_smul_imaginary_axis_of_c_eq_zero {A : SL(2, ℝ)} (hc : A 1 0 = 0) :
    A • {z : ℍ | z.re = 0} = {z : ℍ | z.re = A 0 1 / A 1 1} := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    have hd := A.det_coe; rw [Matrix.det_fin_two, hc] at hd; linarith
  have hd_ne : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [← Matrix.SpecialLinearGroup.pslMk_smul_set, ← range_geodesicLine]; ext z
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk, hc, UpperHalfPlane.coe_re]
  simp only [Set.mem_ofPred_eq, mul_zero, neg_zero, zero_mul, zero_add, add_zero, hdet, one_mul]
  rw [show A 0 0 * A 0 1 = A 0 1 / A 1 1 by field_simp; linear_combination A 0 1 * hdet,
    sub_eq_zero]

/-- Explicit image of the imaginary axis under `A : SL(2, ℝ)` when `A 1 1 = 0` (vertical line). -/
theorem sl2R_smul_imaginary_axis_of_d_eq_zero {A : SL(2, ℝ)} (hd : A 1 1 = 0) :
    A • {z : ℍ | z.re = 0} = {z : ℍ | z.re = A 0 0 / A 1 0} := by
  have hdet : A 0 1 * A 1 0 = -1 := by
    have hdet' := A.det_coe; rw [Matrix.det_fin_two, hd] at hdet'; linarith
  have hc_ne : A 1 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdet; norm_num at hdet
  rw [← Matrix.SpecialLinearGroup.pslMk_smul_set, ← range_geodesicLine]; ext z
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk, hd, UpperHalfPlane.coe_re]
  simp only [Set.mem_ofPred_eq, mul_zero, neg_zero, zero_mul, zero_add, hdet]
  rw [show -(1 : ℝ) * z.re - A 0 0 * A 0 1 = A 0 0 / A 1 0 - z.re by
    field_simp; linear_combination -A 0 0 * hdet, sub_eq_zero, eq_comm]

private lemma semicircle_sideForm_algebra {a b c d x y : ℝ}
    (hdet : a * d - b * c = 1) (hc : c ≠ 0) (hd : d ≠ 0) :
    -(c * d) * ((x - (a * d + b * c) / (2 * (c * d))) ^ 2 + y ^ 2 - (1 / (2 * |c * d|)) ^ 2) =
      -(c * d) * (x ^ 2 + y ^ 2) + (a * d + b * c) * x - a * b := by
  have hcd : c * d ≠ 0 := mul_ne_zero hc hd
  have habs : |c * d| ^ 2 = (c * d) ^ 2 := sq_abs _
  rw [div_pow, mul_pow, habs, one_pow]; field_simp
  linear_combination -(hdet * (a * d - b * c + 1))

/-- Explicit image of the imaginary axis under `A : SL(2, ℝ)` when `A 1 0 ≠ 0` and `A 1 1 ≠ 0`
(semicircle orthogonal to the real axis). -/
theorem sl2R_smul_imaginary_axis_of_ne_zero {A : SL(2, ℝ)} (hc : A 1 0 ≠ 0) (hd : A 1 1 ≠ 0) :
    A • {z : ℍ | z.re = 0} =
      {z : ℍ |
        Complex.normSq
            ((z : ℂ) - (((A 0 0 * A 1 1 + A 0 1 * A 1 0) / (2 * (A 1 0 * A 1 1)) : ℝ) : ℂ)) =
          (1 / (2 * |A 1 0 * A 1 1|)) ^ 2} := by
  have hcd : A 1 0 * A 1 1 ≠ 0 := mul_ne_zero hc hd
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.det_coe
  rw [← Matrix.SpecialLinearGroup.pslMk_smul_set, ← range_geodesicLine]; ext z
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk, Set.mem_ofPred_eq,
    UpperHalfPlane.coe_re]
  have halg := semicircle_sideForm_algebra hdet hc hd (x := z.re) (y := z.im)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq] at halg ⊢
  rw [← halg, mul_eq_zero, neg_eq_zero, or_iff_right hcd, sub_eq_zero]

/-- Möbius transformations preserve the angle between tangent vectors at any intersection point
`geodesicLine g₁ t₁ = geodesicLine g₂ t₂`. -/
theorem geodesic_tangent_angle_invariant (h g₁ g₂ : PSL(2, ℝ)) {t₁ t₂ : ℝ}
    (hint : geodesicLine g₁ t₁ = geodesicLine g₂ t₂) :
    InnerProductGeometry.angle (velocity (h * g₁) t₁) (velocity (h * g₂) t₂) =
      InnerProductGeometry.angle (velocity g₁ t₁) (velocity g₂ t₂) := by
  have hv (k : PSL(2, ℝ)) (t : ℝ) :
      velocity k t = velocity (k * ↑(Matrix.SpecialLinearGroup.dilation t)) 0 := by
    rw [velocity_mul_dilation, add_zero]
  have h0 : geodesicLine (g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁)) 0 =
      geodesicLine (g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)) 0 := by
    simpa [geodesicLine_mul_dilation] using hint
  rw [hv (h * g₁) t₁, hv (h * g₂) t₂, mul_assoc, mul_assoc, hv g₁ t₁, hv g₂ t₂,
    ← geodesicAngle_def, ← geodesicAngle_def]
  exact geodesicAngle_mul h _ _ h0

/-- Concrete intersection examples: at `i`, the vertical imaginary axis meets the unit semicircle
`rotation (π / 4)` orthogonally, and two rotated semicircles meet at an explicit angle. -/
theorem geodesic_intersection_examples :
    geodesicLine (1 : PSL(2, ℝ)) 0 =
        geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (π / 4))) 0 ∧
      geodesicAngle 1 (↑(Matrix.SpecialLinearGroup.rotation (π / 4))) = π / 2 ∧
      geodesicAngle (↑(Matrix.SpecialLinearGroup.rotation (π / 8)))
        (↑(Matrix.SpecialLinearGroup.rotation (-π / 8))) = π / 2 := by
  refine ⟨by simp [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I], ?_, ?_⟩
  · rw [geodesicAngle_one_rotation (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]),
      abs_of_pos (by positivity)]; ring
  · have heq : π / 8 - (-π / 8) = π / 4 := by ring
    have hle : |π / 8 - (-π / 8)| ≤ π / 2 := by
      rw [heq, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
    rw [geodesicAngle_rotation_rotation hle, heq, abs_of_pos (by positivity)]; ring

end Papers.arxiv_2411_07552
