module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Wedge Color-Swap Duality, Planar Rotation, and Safe Rotation Offsets

Provides the geometric foundations for the Section 1 and Section 7 corollaries of
Glazenburg–van der Horst–Peters–Speckmann–Staals (*"Robust Bichromatic Classification using Two
Lines"*, `arXiv:2401.02897`, `main.tex:241-248, 297-303, 870-872`):

- Exact topological color-swap duality (`DoubleWedge.flip`, `HalfPlane.flip`,
  `kB_doubleWedge_eq_kR_flip`, `kR_doubleWedge_eq_kB_flip`, `GeneralPosition.symm`).
- Planar rotation of points, lines, and double wedges (`rotPt`, `Line.rotate`,
  `DoubleWedge.rotate`, `kR_rotate`, `kB_rotate`), opening-angle characterization
  (`Line.angle`, `DoubleWedge.interiorAngle`, `exists_bowtie_angle_interval`), and a compiling
  counterexample (`alpha_interiorAngle_only_counterexample`) showing that bounding
  `W.interiorAngle ≥ α * π` alone (without bounding `W.flip.interiorAngle`) does not guarantee a
  bowtie copy among rotations `i * α * π`.
- `O(n²)` general-position-safe base-offset algorithm (`safeRotationOffsetM`,
  `generalPosition_rotPt_of_safe`).
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Exact Color-Swap Duality for Halfplanes and Double Wedges -/

/-- Flips a halfplane between `.upper` and `.lower`, keeping the same bounding line. -/
@[expose]
def HalfPlane.flip (H : HalfPlane) : HalfPlane where
  line := H.line
  side := match H.side with
    | .upper => .lower
    | .lower => .upper

/-- Flipping a halfplane twice returns the original halfplane. -/
@[simp]
theorem HalfPlane.flip_flip (H : HalfPlane) : H.flip.flip = H := by
  cases H with
  | mk l s => cases s <;> rfl

/-- Exact complement duality for halfplanes: `H.regionᶜ = interior H.flip.region`. -/
theorem HalfPlane.compl_region_eq_interior_flip (H : HalfPlane) :
    H.regionᶜ = interior H.flip.region := by
  rw [HalfPlane.interior_region]
  cases hs : H.side with
  | upper => simp [HalfPlane.region_of_upper, HalfPlane.flip, hs, Line.compl_upperHalf]
  | lower => simp [HalfPlane.region_of_lower, HalfPlane.flip, hs, Line.compl_lowerHalf]

/-- Blue outliers of `H` equal red outliers of `H.flip`. -/
theorem kB_halfPlane_eq_kR_flip (B : Finset (ℝ × ℝ)) (H : HalfPlane) :
    kB B H.region = kR B H.flip.region := by
  rw [kB_eq_card, kR_eq_card]
  congr 1; ext b
  rw [mem_blueOutliers, mem_redOutliers, H.isClosed_region.isOpen_compl.interior_eq,
    H.compl_region_eq_interior_flip]

/-- Red outliers of `H` equal blue outliers of `H.flip`. -/
theorem kR_halfPlane_eq_kB_flip (R : Finset (ℝ × ℝ)) (H : HalfPlane) :
    kR R H.region = kB R H.flip.region := by
  rw [kB_halfPlane_eq_kR_flip, HalfPlane.flip_flip]

/-- Flips a double wedge between `.bowtie` and `.hourglass`, keeping the same bounding lines. -/
@[expose]
def DoubleWedge.flip (W : DoubleWedge) : DoubleWedge where
  line1 := W.line1
  line2 := W.line2
  slope_lt := W.slope_lt
  kind := match W.kind with
    | .bowtie => .hourglass
    | .hourglass => .bowtie

/-- First bounding line of `W.flip`. -/
@[simp]
theorem DoubleWedge.flip_line1 (W : DoubleWedge) : W.flip.line1 = W.line1 := rfl

/-- Second bounding line of `W.flip`. -/
@[simp]
theorem DoubleWedge.flip_line2 (W : DoubleWedge) : W.flip.line2 = W.line2 := rfl

/-- Flipping a bowtie yields an hourglass. -/
theorem DoubleWedge.flip_kind_of_bowtie {W : DoubleWedge} (h : W.kind = .bowtie) :
    W.flip.kind = .hourglass := by simp [DoubleWedge.flip, h]

/-- Flipping an hourglass yields a bowtie. -/
theorem DoubleWedge.flip_kind_of_hourglass {W : DoubleWedge} (h : W.kind = .hourglass) :
    W.flip.kind = .bowtie := by simp [DoubleWedge.flip, h]

/-- Flipping a double wedge twice returns the original double wedge. -/
@[simp]
theorem DoubleWedge.flip_flip (W : DoubleWedge) : W.flip.flip = W := by
  cases W with
  | mk l1 l2 sl kd =>
    cases kd <;> rfl

/-- Sign-product characterization of `DoubleWedge.region`. -/
theorem DoubleWedge.mem_region_iff_signedVal (W : DoubleWedge) (p : ℝ × ℝ) :
    p ∈ W.region ↔ match W.kind with
      | .bowtie => W.line1.signedVal p * W.line2.signedVal p ≤ 0
      | .hourglass => 0 ≤ W.line1.signedVal p * W.line2.signedVal p := by
  cases hk : W.kind with
  | bowtie =>
    simp only [DoubleWedge.region_of_bowtie, hk, eastRegion_eq_inter, westRegion_eq_inter,
      Set.mem_union,
      Set.mem_inter_iff,
      Line.mem_upperHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
    · intro h
      rcases le_total 0 (W.line1.signedVal p) with h1 | h1
      · rcases le_total (W.line2.signedVal p) 0 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · have hz : W.line1.signedVal p * W.line2.signedVal p = 0 :=
            le_antisymm h (mul_nonneg h1 h2)
          rcases mul_eq_zero.mp hz with h0 | h0
          · exact Or.inr ⟨le_of_eq h0, h2⟩
          · exact Or.inl ⟨h1, le_of_eq h0⟩
      · rcases le_total 0 (W.line2.signedVal p) with h2 | h2
        · exact Or.inr ⟨h1, h2⟩
        · have hz : W.line1.signedVal p * W.line2.signedVal p = 0 :=
            le_antisymm h (mul_nonneg_of_nonpos_of_nonpos h1 h2)
          rcases mul_eq_zero.mp hz with h0 | h0
          · exact Or.inl ⟨le_of_eq h0.symm, h2⟩
          · exact Or.inr ⟨h1, le_of_eq h0.symm⟩
  | hourglass =>
    simp only [DoubleWedge.region_of_hourglass, hk, northRegion_eq_inter, southRegion_eq_inter,
      Set.mem_union,
      Set.mem_inter_iff,
      Line.mem_upperHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
    · intro h
      rcases le_total 0 (W.line1.signedVal p) with h1 | h1
      · rcases le_total 0 (W.line2.signedVal p) with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · have hz : W.line1.signedVal p * W.line2.signedVal p = 0 :=
            le_antisymm (mul_nonpos_of_nonneg_of_nonpos h1 h2) h
          rcases mul_eq_zero.mp hz with h0 | h0
          · exact Or.inr ⟨le_of_eq h0, h2⟩
          · exact Or.inl ⟨h1, le_of_eq h0.symm⟩
      · rcases le_total (W.line2.signedVal p) 0 with h2 | h2
        · exact Or.inr ⟨h1, h2⟩
        · have hz : W.line1.signedVal p * W.line2.signedVal p = 0 :=
            le_antisymm (mul_nonpos_of_nonpos_of_nonneg h1 h2) h
          rcases mul_eq_zero.mp hz with h0 | h0
          · exact Or.inl ⟨le_of_eq h0.symm, h2⟩
          · exact Or.inr ⟨h1, le_of_eq h0⟩

/-- Sign-product characterization of `interior W.region`. -/
theorem DoubleWedge.mem_interior_region_iff_signedVal (W : DoubleWedge) (p : ℝ × ℝ) :
    p ∈ interior W.region ↔ match W.kind with
      | .bowtie => W.line1.signedVal p * W.line2.signedVal p < 0
      | .hourglass => 0 < W.line1.signedVal p * W.line2.signedVal p := by
  rw [W.interior_region]
  cases hk : W.kind with
  | bowtie =>
    simp only [Set.mem_union, Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
      Line.mem_openLowerHalf_iff_signedVal]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
    · intro h
      rcases lt_trichotomy (W.line1.signedVal p) 0 with h1 | h1 | h1
      · exact Or.inr ⟨h1, by nlinarith⟩
      · rw [h1, zero_mul] at h; exact absurd h (lt_irrefl 0)
      · exact Or.inl ⟨h1, by nlinarith⟩
  | hourglass =>
    simp only [Set.mem_union, Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
      Line.mem_openLowerHalf_iff_signedVal]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
    · intro h
      rcases lt_trichotomy (W.line1.signedVal p) 0 with h1 | h1 | h1
      · exact Or.inr ⟨h1, by nlinarith⟩
      · rw [h1, zero_mul] at h; exact absurd h (lt_irrefl 0)
      · exact Or.inl ⟨h1, by nlinarith⟩

/-- Exact topological duality: the complement of `W.region` equals `interior W.flip.region`. -/
theorem DoubleWedge.compl_region_eq_interior_flip (W : DoubleWedge) :
    W.regionᶜ = interior W.flip.region := by
  ext p
  rw [Set.mem_compl_iff, W.mem_region_iff_signedVal, W.flip.mem_interior_region_iff_signedVal]
  cases hk : W.kind <;> simp [DoubleWedge.flip, hk]

/-- Exact color-swap identity for `kB`: blue outliers of `W` equal red outliers of `W.flip`. -/
theorem kB_doubleWedge_eq_kR_flip (B : Finset (ℝ × ℝ)) (W : DoubleWedge) :
    kB B W.region = kR B W.flip.region := by
  rw [kB_eq_card, kR_eq_card]
  congr 1; ext b
  rw [mem_blueOutliers, mem_redOutliers, W.isClosed_region.isOpen_compl.interior_eq,
    W.compl_region_eq_interior_flip]

/-- Exact color-swap identity for `kR`: red outliers of `W` equal blue outliers of `W.flip`. -/
theorem kR_doubleWedge_eq_kB_flip (R : Finset (ℝ × ℝ)) (W : DoubleWedge) :
    kR R W.region = kB R W.flip.region := by
  rw [kB_doubleWedge_eq_kR_flip, DoubleWedge.flip_flip]

/-- `GeneralPosition` is symmetric in `B` and `R`. -/
theorem GeneralPosition.symm {B R : Finset (ℝ × ℝ)} (hgp : GeneralPosition B R) :
    GeneralPosition R B where
  disjoint := hgp.disjoint.symm
  three_le_card := by rw [Finset.union_comm]; exact hgp.three_le_card
  distinctX := by rw [Finset.union_comm]; exact hgp.distinctX
  distinctY := by rw [Finset.union_comm]; exact hgp.distinctY
  noThreeCollinear := by rw [Finset.union_comm]; exact hgp.noThreeCollinear

/-! ### Section 2: Planar Rotation and Opening Angles -/

/-- Counterclockwise planar rotation of `p` by angle `θ`. -/
@[expose]
noncomputable def rotPt (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- Rotating by `0` is the identity. -/
@[simp]
theorem rotPt_zero (p : ℝ × ℝ) : rotPt 0 p = p := by
  ext <;> simp [rotPt]

/-- Composition of planar rotations. -/
theorem rotPt_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : rotPt (θ₁ + θ₂) p = rotPt θ₁ (rotPt θ₂ p) := by
  ext <;> simp only [rotPt, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse rotation cancels `rotPt θ`. -/
@[simp]
theorem rotPt_neg_cancel (θ : ℝ) (p : ℝ × ℝ) : rotPt (-θ) (rotPt θ p) = p := by
  rw [← rotPt_add, neg_add_cancel, rotPt_zero]

/-- `rotPt θ` cancels `rotPt (-θ)`. -/
@[simp]
theorem rotPt_cancel_neg (θ : ℝ) (p : ℝ × ℝ) : rotPt θ (rotPt (-θ) p) = p := by
  rw [← rotPt_add, add_neg_cancel, rotPt_zero]

/-- `rotPt θ` is injective. -/
theorem rotPt_injective (θ : ℝ) : Function.Injective (rotPt θ) := by
  intro p q h
  have := congrArg (rotPt (-θ)) h
  simpa using this

/-- `rotPt θ` preserves the 2D orientation determinant `orient2D`. -/
theorem orient2D_rotPt (θ : ℝ) (p q r : ℝ × ℝ) :
    orient2D (rotPt θ p) (rotPt θ q) (rotPt θ r) = orient2D p q r := by
  unfold rotPt; simp only [orient2D_eq_det]
  have h1 : ((q.1 * Real.cos θ - q.2 * Real.sin θ) - (p.1 * Real.cos θ - p.2 * Real.sin θ)) *
      ((r.1 * Real.sin θ + r.2 * Real.cos θ) - (p.1 * Real.sin θ + p.2 * Real.cos θ)) -
      ((q.1 * Real.sin θ + q.2 * Real.cos θ) - (p.1 * Real.sin θ + p.2 * Real.cos θ)) *
      ((r.1 * Real.cos θ - r.2 * Real.sin θ) - (p.1 * Real.cos θ - p.2 * Real.sin θ)) =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
      ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, one_mul]

/-- Direction angle `ℓ.angle ∈ [-π/2, π/2)` of a `Line` (`-π/2` for vertical, `arctan a` for
slope `a`). -/
@[expose]
noncomputable def Line.angle : Line → ℝ
  | .vert _ => -(Real.pi / 2)
  | .nonVert a _ => Real.arctan a

/-- Inclination angle of a vertical line. -/
@[simp]
theorem Line.angle_vert (c : ℝ) : (Line.vert c).angle = -(Real.pi / 2) := rfl

/-- Inclination angle of a non-vertical line. -/
@[simp]
theorem Line.angle_nonVert (a b : ℝ) : (Line.nonVert a b).angle = Real.arctan a := rfl

/-- `-(π / 2) ≤ ℓ.angle < π / 2` for every line `ℓ`. -/
theorem Line.angle_bounds (ℓ : Line) : -(Real.pi / 2) ≤ ℓ.angle ∧ ℓ.angle < Real.pi / 2 := by
  cases ℓ with
  | vert _ =>
    simp only [Line.angle, le_refl, true_and]
    linarith [Real.pi_pos]
  | nonVert a _ =>
    exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan a), Real.arctan_lt_pi_div_two a⟩

/-- `ℓ₁.slopeVal < ℓ₂.slopeVal` implies `ℓ₁.angle < ℓ₂.angle`. -/
theorem Line.angle_lt_of_slopeVal_lt {ℓ₁ ℓ₂ : Line} (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    ℓ₁.angle < ℓ₂.angle := by
  cases ℓ₁ with
  | vert _ =>
    cases ℓ₂ with
    | vert _ => simp at h
    | nonVert a₂ _ => exact Real.neg_pi_div_two_lt_arctan a₂
  | nonVert a₁ _ =>
    cases ℓ₂ with
    | vert _ => simp at h
    | nonVert a₂ _ =>
      exact Real.arctan_strictMono (WithBot.coe_lt_coe.mp h)

/-- Opening (interior) angle `∈ (0, π)` of a double wedge `W`. -/
@[expose]
noncomputable def DoubleWedge.interiorAngle (W : DoubleWedge) : ℝ :=
  match W.kind with
  | .bowtie => W.line2.angle - W.line1.angle
  | .hourglass => Real.pi - (W.line2.angle - W.line1.angle)

/-- Opening angle of a bowtie double wedge. -/
theorem DoubleWedge.interiorAngle_of_bowtie {W : DoubleWedge} (h : W.kind = .bowtie) :
    W.interiorAngle = W.line2.angle - W.line1.angle := by simp [DoubleWedge.interiorAngle, h]

/-- Opening angle of an hourglass double wedge. -/
theorem DoubleWedge.interiorAngle_of_hourglass {W : DoubleWedge} (h : W.kind = .hourglass) :
    W.interiorAngle = Real.pi - (W.line2.angle - W.line1.angle) := by
  simp [DoubleWedge.interiorAngle, h]

/-- The opening angles of `W` and `W.flip` sum to `π`. -/
theorem DoubleWedge.interiorAngle_add_flip (W : DoubleWedge) :
    W.interiorAngle + W.flip.interiorAngle = Real.pi := by
  cases hk : W.kind <;> simp [DoubleWedge.interiorAngle, DoubleWedge.flip, hk]

/-- Standard linear functional coefficients `(nx, ny, d)` with
`ℓ.signedVal p = nx * p.1 + ny * p.2 - d`. -/
noncomputable def Line.normalCoeff : Line → ℝ × ℝ × ℝ
  | .nonVert a b => (-a, 1, b)
  | .vert c => (1, 0, c)

private lemma Line.signedVal_eq_normalCoeff (ℓ : Line) (p : ℝ × ℝ) :
    ℓ.signedVal p = (ℓ.normalCoeff).1 * p.1 + (ℓ.normalCoeff).2.1 * p.2 - (ℓ.normalCoeff).2.2 := by
  cases ℓ with
  | nonVert a b => simp only [Line.signedVal_nonVert, Line.normalCoeff]; ring
  | vert c => simp only [Line.signedVal_vert, Line.normalCoeff]; ring

private lemma Line.normalCoeff_sq_pos (ℓ : Line) :
    0 < (ℓ.normalCoeff).1 ^ 2 + (ℓ.normalCoeff).2.1 ^ 2 := by
  cases ℓ with
  | nonVert a _ => simp only [Line.normalCoeff]; positivity
  | vert _ => simp only [Line.normalCoeff]; norm_num

/-- Nonzero sign/scale factor relating `(ℓ.rotate θ).signedVal (rotPt θ p)` to `ℓ.signedVal p`. -/
noncomputable def Line.rotateScale (θ : ℝ) (ℓ : Line) : ℝ :=
  let (nx, ny, _) := ℓ.normalCoeff
  let nx' := nx * Real.cos θ - ny * Real.sin θ
  let ny' := nx * Real.sin θ + ny * Real.cos θ
  if ny' ≠ 0 then 1 / ny' else 1 / nx'

/-- Rotates a `Line` counterclockwise by angle `θ`. -/
noncomputable def Line.rotate (θ : ℝ) (ℓ : Line) : Line :=
  let (nx, ny, d) := ℓ.normalCoeff
  let nx' := nx * Real.cos θ - ny * Real.sin θ
  let ny' := nx * Real.sin θ + ny * Real.cos θ
  if ny' ≠ 0 then .nonVert (-nx' / ny') (d / ny') else .vert (d / nx')

private lemma rotNormal_sq_eq (nx ny θ : ℝ) :
    (nx * Real.cos θ - ny * Real.sin θ) ^ 2 + (nx * Real.sin θ + ny * Real.cos θ) ^ 2 =
      nx ^ 2 + ny ^ 2 := by
  have h1 : (nx * Real.cos θ - ny * Real.sin θ) ^ 2 + (nx * Real.sin θ + ny * Real.cos θ) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (nx ^ 2 + ny ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, one_mul]

private lemma Line.rotateScale_ne_zero (θ : ℝ) (ℓ : Line) : ℓ.rotateScale θ ≠ 0 := by
  unfold Line.rotateScale; dsimp only
  set c := ℓ.normalCoeff
  have hpos := ℓ.normalCoeff_sq_pos
  have hsq := rotNormal_sq_eq c.1 c.2.1 θ
  split_ifs with hny
  · exact one_div_ne_zero hny
  · push Not at hny
    have hnx : c.1 * Real.cos θ - c.2.1 * Real.sin θ ≠ 0 := by
      intro h0; rw [h0, hny] at hsq; norm_num at hsq; linarith
    exact one_div_ne_zero hnx

/-- Signed-value equivariance of `Line.rotate`. -/
theorem Line.signedVal_rotate (θ : ℝ) (ℓ : Line) (p : ℝ × ℝ) :
    (ℓ.rotate θ).signedVal (rotPt θ p) = ℓ.rotateScale θ * ℓ.signedVal p := by
  rw [ℓ.signedVal_eq_normalCoeff p]
  unfold Line.rotate Line.rotateScale; dsimp only
  set c := ℓ.normalCoeff
  have hpos := ℓ.normalCoeff_sq_pos
  have hsq := rotNormal_sq_eq c.1 c.2.1 θ
  have hdot : (c.1 * Real.cos θ - c.2.1 * Real.sin θ) * (rotPt θ p).1 +
      (c.1 * Real.sin θ + c.2.1 * Real.cos θ) * (rotPt θ p).2 = c.1 * p.1 + c.2.1 * p.2 := by
    unfold rotPt
    have h1 : (c.1 * Real.cos θ - c.2.1 * Real.sin θ) * (p.1 * Real.cos θ - p.2 * Real.sin θ) +
        (c.1 * Real.sin θ + c.2.1 * Real.cos θ) * (p.1 * Real.sin θ + p.2 * Real.cos θ) =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (c.1 * p.1 + c.2.1 * p.2) := by ring
    rw [h1, Real.cos_sq_add_sin_sq, one_mul]
  split_ifs with hny
  · simp only [Line.signedVal_nonVert]
    rw [← hdot]
    set ny' := c.1 * Real.sin θ + c.2.1 * Real.cos θ
    field_simp [hny]
    ring
  · push Not at hny
    have hnx : c.1 * Real.cos θ - c.2.1 * Real.sin θ ≠ 0 := by
      intro h0; rw [h0, hny] at hsq; norm_num at hsq; linarith
    simp only [Line.signedVal_vert]
    rw [hny, zero_mul, add_zero] at hdot
    rw [← hdot]
    field_simp [hnx]

private lemma Line.rotate_slopeVal_ne {ℓ₁ ℓ₂ : Line} (h : ℓ₁.slopeVal < ℓ₂.slopeVal) (θ : ℝ) :
    (ℓ₁.rotate θ).slopeVal ≠ (ℓ₂.rotate θ).slopeVal := by
  have hdet : (ℓ₁.normalCoeff).1 * (ℓ₂.normalCoeff).2.1 -
      (ℓ₁.normalCoeff).2.1 * (ℓ₂.normalCoeff).1 ≠ 0 := by
    cases ℓ₁ with
    | vert _ =>
      cases ℓ₂ with
      | vert _ => simp at h
      | nonVert a₂ _ => simp [Line.normalCoeff]
    | nonVert a₁ _ =>
      cases ℓ₂ with
      | vert _ => simp at h
      | nonVert a₂ _ =>
        have hlt : a₁ < a₂ := WithBot.coe_lt_coe.mp h
        simp only [Line.normalCoeff]; linarith
  set c₁ := ℓ₁.normalCoeff
  set c₂ := ℓ₂.normalCoeff
  set nx₁' := c₁.1 * Real.cos θ - c₁.2.1 * Real.sin θ
  set ny₁' := c₁.1 * Real.sin θ + c₁.2.1 * Real.cos θ
  set nx₂' := c₂.1 * Real.cos θ - c₂.2.1 * Real.sin θ
  set ny₂' := c₂.1 * Real.sin θ + c₂.2.1 * Real.cos θ
  have hdet' : nx₁' * ny₂' - ny₁' * nx₂' ≠ 0 := by
    have heq : nx₁' * ny₂' - ny₁' * nx₂' =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (c₁.1 * c₂.2.1 - c₁.2.1 * c₂.1) := by
      dsimp only [nx₁', ny₁', nx₂', ny₂']; ring
    rw [heq, Real.cos_sq_add_sin_sq, one_mul]; exact hdet
  unfold Line.rotate
  change (if ny₁' ≠ 0 then Line.nonVert (-nx₁' / ny₁') (c₁.2.2 / ny₁')
      else Line.vert (c₁.2.2 / nx₁')).slopeVal ≠
    (if ny₂' ≠ 0 then Line.nonVert (-nx₂' / ny₂') (c₂.2.2 / ny₂')
      else Line.vert (c₂.2.2 / nx₂')).slopeVal
  split_ifs with h1 h2 h2
  · simp only [Line.slopeVal_nonVert, ne_eq, WithBot.coe_inj]
    intro heq
    have hmul : (-nx₁') * ny₂' = (-nx₂') * ny₁' := (div_eq_div_iff h1 h2).mp heq
    exact hdet' (by linarith)
  · simp
  · simp
  · push Not at h1 h2
    rw [h1, h2] at hdet'; simp at hdet'

/-- Rotates a `DoubleWedge` counterclockwise by angle `θ`, preserving exact planar membership and
interior membership. -/
noncomputable def DoubleWedge.rotate (θ : ℝ) (W : DoubleWedge) : DoubleWedge :=
  let ℓ₁' := W.line1.rotate θ
  let ℓ₂' := W.line2.rotate θ
  let k' := if W.line1.rotateScale θ * W.line2.rotateScale θ < 0 then W.flip.kind else W.kind
  if h : ℓ₁'.slopeVal < ℓ₂'.slopeVal then ⟨ℓ₁', ℓ₂', h, k'⟩
  else ⟨ℓ₂', ℓ₁', lt_of_le_of_ne (le_of_not_gt h) (Line.rotate_slopeVal_ne W.slope_lt θ).symm, k'⟩

/-- Exact equivariance of `DoubleWedge.rotate` on closed regions. -/
theorem DoubleWedge.mem_rotate_region (θ : ℝ) (W : DoubleWedge) (p : ℝ × ℝ) :
    rotPt θ p ∈ (W.rotate θ).region ↔ p ∈ W.region := by
  rw [(W.rotate θ).mem_region_iff_signedVal, W.mem_region_iff_signedVal]
  unfold DoubleWedge.rotate; dsimp only
  set c := W.line1.rotateScale θ * W.line2.rotateScale θ
  have hc_ne : c ≠ 0 := mul_ne_zero (W.line1.rotateScale_ne_zero θ) (W.line2.rotateScale_ne_zero θ)
  have hprod : (W.line1.rotate θ).signedVal (rotPt θ p) *
      (W.line2.rotate θ).signedVal (rotPt θ p) =
      c * (W.line1.signedVal p * W.line2.signedVal p) := by
    rw [W.line1.signedVal_rotate θ p, W.line2.signedVal_rotate θ p]; dsimp only [c]; ring
  have hprod' : (W.line2.rotate θ).signedVal (rotPt θ p) *
      (W.line1.rotate θ).signedVal (rotPt θ p) =
      c * (W.line1.signedVal p * W.line2.signedVal p) := by rw [mul_comm, hprod]
  split_ifs with hlt hc <;> dsimp only <;>
    (first | rw [hprod] | rw [hprod']) <;>
    (cases hk : W.kind <;> simp only [DoubleWedge.flip, hk] <;>
      (rcases lt_or_gt_of_ne hc_ne with hcn | hcp <;> constructor <;> intro h <;> nlinarith))

/-- Exact equivariance of `DoubleWedge.rotate` on open interiors. -/
theorem DoubleWedge.mem_interior_rotate_region (θ : ℝ) (W : DoubleWedge) (p : ℝ × ℝ) :
    rotPt θ p ∈ interior (W.rotate θ).region ↔ p ∈ interior W.region := by
  rw [(W.rotate θ).mem_interior_region_iff_signedVal, W.mem_interior_region_iff_signedVal]
  unfold DoubleWedge.rotate; dsimp only
  set c := W.line1.rotateScale θ * W.line2.rotateScale θ
  have hc_ne : c ≠ 0 := mul_ne_zero (W.line1.rotateScale_ne_zero θ) (W.line2.rotateScale_ne_zero θ)
  have hprod : (W.line1.rotate θ).signedVal (rotPt θ p) *
      (W.line2.rotate θ).signedVal (rotPt θ p) =
      c * (W.line1.signedVal p * W.line2.signedVal p) := by
    rw [W.line1.signedVal_rotate θ p, W.line2.signedVal_rotate θ p]; dsimp only [c]; ring
  have hprod' : (W.line2.rotate θ).signedVal (rotPt θ p) *
      (W.line1.rotate θ).signedVal (rotPt θ p) =
      c * (W.line1.signedVal p * W.line2.signedVal p) := by rw [mul_comm, hprod]
  split_ifs with hlt hc <;> dsimp only <;>
    (first | rw [hprod] | rw [hprod']) <;>
    (cases hk : W.kind <;> simp only [DoubleWedge.flip, hk] <;>
      (rcases lt_or_gt_of_ne hc_ne with hcn | hcp <;> constructor <;> intro h <;> nlinarith))

/-- `kR` is invariant under simultaneous rotation of `R` and `W`. -/
theorem kR_rotate (θ : ℝ) (R : Finset (ℝ × ℝ)) (W : DoubleWedge) :
    kR (R.image (rotPt θ)) (W.rotate θ).region = kR R W.region := by
  rw [kR_eq_card, kR_eq_card]
  have him : redOutliers (R.image (rotPt θ)) (W.rotate θ).region =
      (redOutliers R W.region).image (rotPt θ) := by
    ext q
    simp only [mem_redOutliers, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, (W.mem_interior_rotate_region θ p).mp hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (W.mem_interior_rotate_region θ p).mpr hq⟩
  rw [him, Finset.card_image_of_injective _ (rotPt_injective θ)]

/-- `kB` is invariant under simultaneous rotation of `B` and `W`. -/
theorem kB_rotate (θ : ℝ) (B : Finset (ℝ × ℝ)) (W : DoubleWedge) :
    kB (B.image (rotPt θ)) (W.rotate θ).region = kB B W.region := by
  rw [kB_eq_card, kB_eq_card]
  have him : blueOutliers (B.image (rotPt θ)) (W.rotate θ).region =
      (blueOutliers B W.region).image (rotPt θ) := by
    ext q
    simp only [mem_blueOutliers_of_isClosed (W.rotate θ).isClosed_region,
      mem_blueOutliers_of_isClosed W.isClosed_region, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, fun hm ↦ hq ((W.mem_rotate_region θ p).mpr hm)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun hm ↦ hq ((W.mem_rotate_region θ p).mp hm)⟩
  rw [him, Finset.card_image_of_injective _ (rotPt_injective θ)]

private lemma Line.rotNy_eq_scale_cos (θ : ℝ) (ℓ : Line) :
    ∃ s : ℝ, 0 < s ∧
      (ℓ.normalCoeff).1 * Real.sin θ + (ℓ.normalCoeff).2.1 * Real.cos θ =
        s * Real.cos (ℓ.angle + θ) := by
  cases ℓ with
  | vert _ =>
    refine ⟨1, one_pos, ?_⟩
    simp only [Line.normalCoeff, Line.angle, one_mul, zero_mul, add_zero, neg_add_eq_sub,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add]
  | nonVert a _ =>
    refine ⟨Real.sqrt (1 + a ^ 2), Real.sqrt_pos.mpr (by positivity), ?_⟩
    have hsq : Real.sqrt (1 + a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    simp only [Line.normalCoeff, Line.angle, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
    field_simp [hsq]; ring

/-- When `cos (W.line1.angle + θ) * cos (W.line2.angle + θ) > 0`, `W.rotate θ` preserves
`W.kind`. -/
theorem DoubleWedge.rotate_kind_of_cos_mul_pos {θ : ℝ} {W : DoubleWedge}
    (hpos : 0 < Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ)) :
    (W.rotate θ).kind = W.kind := by
  obtain ⟨s₁, hs₁, hny₁⟩ := W.line1.rotNy_eq_scale_cos θ
  obtain ⟨s₂, hs₂, hny₂⟩ := W.line2.rotNy_eq_scale_cos θ
  have hc1 : Real.cos (W.line1.angle + θ) ≠ 0 :=
    fun h ↦ by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hc2 : Real.cos (W.line2.angle + θ) ≠ 0 :=
    fun h ↦ by rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hne1 : (W.line1.normalCoeff).1 * Real.sin θ + (W.line1.normalCoeff).2.1 * Real.cos θ ≠ 0 :=
    by rw [hny₁]; exact mul_ne_zero (ne_of_gt hs₁) hc1
  have hne2 : (W.line2.normalCoeff).1 * Real.sin θ + (W.line2.normalCoeff).2.1 * Real.cos θ ≠ 0 :=
    by rw [hny₂]; exact mul_ne_zero (ne_of_gt hs₂) hc2
  have hprod_pos : 0 < W.line1.rotateScale θ * W.line2.rotateScale θ := by
    unfold Line.rotateScale; dsimp only
    rw [hny₁, hny₂]
    have h1 : s₁ * Real.cos (W.line1.angle + θ) ≠ 0 := mul_ne_zero (ne_of_gt hs₁) hc1
    have h2 : s₂ * Real.cos (W.line2.angle + θ) ≠ 0 := mul_ne_zero (ne_of_gt hs₂) hc2
    split_ifs
    have hden : 0 < s₁ * Real.cos (W.line1.angle + θ) * (s₂ * Real.cos (W.line2.angle + θ)) := by
      have : s₁ * Real.cos (W.line1.angle + θ) * (s₂ * Real.cos (W.line2.angle + θ)) =
          (s₁ * s₂) * (Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ)) := by ring
      rw [this]; exact mul_pos (mul_pos hs₁ hs₂) hpos
    rw [one_div_mul_one_div]; exact one_div_pos.mpr hden
  unfold DoubleWedge.rotate; dsimp only
  split_ifs <;> first | rfl | linarith

/-- When `cos (W.line1.angle + θ) * cos (W.line2.angle + θ) < 0`, `W.rotate θ` flips `W.kind`. -/
theorem DoubleWedge.rotate_kind_of_cos_mul_neg {θ : ℝ} {W : DoubleWedge}
    (hneg : Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ) < 0) :
    (W.rotate θ).kind = W.flip.kind := by
  obtain ⟨s₁, hs₁, hny₁⟩ := W.line1.rotNy_eq_scale_cos θ
  obtain ⟨s₂, hs₂, hny₂⟩ := W.line2.rotNy_eq_scale_cos θ
  have hc1 : Real.cos (W.line1.angle + θ) ≠ 0 :=
    fun h ↦ by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
  have hc2 : Real.cos (W.line2.angle + θ) ≠ 0 :=
    fun h ↦ by rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
  have hprod_neg : W.line1.rotateScale θ * W.line2.rotateScale θ < 0 := by
    unfold Line.rotateScale; dsimp only
    rw [hny₁, hny₂]
    have h1 : s₁ * Real.cos (W.line1.angle + θ) ≠ 0 := mul_ne_zero (ne_of_gt hs₁) hc1
    have h2 : s₂ * Real.cos (W.line2.angle + θ) ≠ 0 := mul_ne_zero (ne_of_gt hs₂) hc2
    split_ifs
    have hden : s₁ * Real.cos (W.line1.angle + θ) * (s₂ * Real.cos (W.line2.angle + θ)) < 0 := by
      have : s₁ * Real.cos (W.line1.angle + θ) * (s₂ * Real.cos (W.line2.angle + θ)) =
          (s₁ * s₂) * (Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ)) := by ring
      rw [this]; exact mul_neg_of_pos_of_neg (mul_pos hs₁ hs₂) hneg
    rw [one_div_mul_one_div]; exact one_div_neg.mpr hden
  unfold DoubleWedge.rotate; dsimp only
  split_ifs <;> rfl

private lemma cos_neg_of_Ioo_pi_div_two {x : ℝ} (h1 : Real.pi / 2 < x) (h2 : x < 3 * Real.pi / 2) :
    Real.cos x < 0 := by
  have hsub : x - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hpos := Real.cos_pos_of_mem_Ioo hsub
  have hpi : Real.cos x = -Real.cos (x - Real.pi) := by
    have := Real.cos_add_int_mul_pi (x - Real.pi) 1
    simp only [Int.cast_one, one_mul, sub_add_cancel, zpow_one, neg_one_mul] at this
    exact this
  linarith

/-- Every double wedge `W` has an open angle interval `(a, b)` of width `W.flip.interiorAngle`
such that any rotation `θ` with `θ + k * π ∈ (a, b)` (for some `k : ℤ`) turns `W` into a
`.bowtie`. -/
theorem exists_bowtie_angle_interval (W : DoubleWedge) :
    ∃ a b : ℝ, b - a = W.flip.interiorAngle ∧
      ∀ (θ : ℝ) (k : ℤ), a < θ + (k : ℝ) * Real.pi → θ + (k : ℝ) * Real.pi < b →
        (W.rotate θ).kind = .bowtie := by
  have h12 := Line.angle_lt_of_slopeVal_lt W.slope_lt
  have hb1 := W.line1.angle_bounds
  have hb2 := W.line2.angle_bounds
  cases hk : W.kind with
  | bowtie =>
    refine ⟨Real.pi / 2 - W.line1.angle, 3 * Real.pi / 2 - W.line2.angle, ?_, fun θ k ha hb ↦ ?_⟩
    · simp only [DoubleWedge.interiorAngle, DoubleWedge.flip, hk]; ring
    · have hc1 : Real.cos (W.line1.angle + (θ + (k : ℝ) * Real.pi)) < 0 :=
        cos_neg_of_Ioo_pi_div_two (by linarith) (by linarith)
      have hc2 : Real.cos (W.line2.angle + (θ + (k : ℝ) * Real.pi)) < 0 :=
        cos_neg_of_Ioo_pi_div_two (by linarith) (by linarith)
      have hmul : 0 < Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ) := by
        have h1 : Real.cos (W.line1.angle + (θ + (k : ℝ) * Real.pi)) =
            (-1 : ℝ) ^ k * Real.cos (W.line1.angle + θ) := by
          rw [← add_assoc]; exact Real.cos_add_int_mul_pi _ k
        have h2 : Real.cos (W.line2.angle + (θ + (k : ℝ) * Real.pi)) =
            (-1 : ℝ) ^ k * Real.cos (W.line2.angle + θ) := by
          rw [← add_assoc]; exact Real.cos_add_int_mul_pi _ k
        have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
        have hp : 0 < Real.cos (W.line1.angle + (θ + (k : ℝ) * Real.pi)) *
            Real.cos (W.line2.angle + (θ + (k : ℝ) * Real.pi)) :=
          mul_pos_of_neg_of_neg hc1 hc2
        rw [h1, h2] at hp
        have hre : ((-1 : ℝ) ^ k * Real.cos (W.line1.angle + θ)) *
            ((-1 : ℝ) ^ k * Real.cos (W.line2.angle + θ)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ)) := by ring
        rw [hre, hsq, one_mul] at hp; exact hp
      rw [DoubleWedge.rotate_kind_of_cos_mul_pos hmul, hk]
  | hourglass =>
    refine ⟨Real.pi / 2 - W.line2.angle, Real.pi / 2 - W.line1.angle, ?_, fun θ k ha hb ↦ ?_⟩
    · simp only [DoubleWedge.interiorAngle, DoubleWedge.flip, hk]; ring
    · have hc1 : 0 < Real.cos (W.line1.angle + (θ + (k : ℝ) * Real.pi)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hc2 : Real.cos (W.line2.angle + (θ + (k : ℝ) * Real.pi)) < 0 :=
        cos_neg_of_Ioo_pi_div_two (by linarith) (by linarith)
      have hmul : Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ) < 0 := by
        have h1 : Real.cos (W.line1.angle + (θ + (k : ℝ) * Real.pi)) =
            (-1 : ℝ) ^ k * Real.cos (W.line1.angle + θ) := by
          rw [← add_assoc]; exact Real.cos_add_int_mul_pi _ k
        have h2 : Real.cos (W.line2.angle + (θ + (k : ℝ) * Real.pi)) =
            (-1 : ℝ) ^ k * Real.cos (W.line2.angle + θ) := by
          rw [← add_assoc]; exact Real.cos_add_int_mul_pi _ k
        have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
        have hp : Real.cos (W.line1.angle + (θ + (k : ℝ) * Real.pi)) *
            Real.cos (W.line2.angle + (θ + (k : ℝ) * Real.pi)) < 0 :=
          mul_neg_of_pos_of_neg hc1 hc2
        rw [h1, h2] at hp
        have hre : ((-1 : ℝ) ^ k * Real.cos (W.line1.angle + θ)) *
            ((-1 : ℝ) ^ k * Real.cos (W.line2.angle + θ)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (Real.cos (W.line1.angle + θ) * Real.cos (W.line2.angle + θ)) := by ring
        rw [hre, hsq, one_mul] at hp; exact hp
      rw [DoubleWedge.rotate_kind_of_cos_mul_neg hmul]
      simp [DoubleWedge.flip, hk]

/-- **Counterexample (`main.tex:297-303`)**: Lower-bounding `W.interiorAngle ≥ α * π` alone
(without bounding the exterior/complement opening angle `W.flip.interiorAngle = π -
W.interiorAngle`) does not guarantee that some rotation `i * α * π` (`i ∈ ℤ`) turns `W` into a
bowtie. For `α = 1 / 2`, the hourglass bounded by `y = (1/2)x` and `y = 2x` has
`W.interiorAngle > π / 2`, yet remains an `.hourglass` under every rotation `i * (π / 2)`. -/
theorem alpha_interiorAngle_only_counterexample :
    ∃ W : DoubleWedge,
      (1 / 2 : ℝ) * Real.pi < W.interiorAngle ∧
      ∀ i : ℤ, (W.rotate ((i : ℝ) * ((1 / 2 : ℝ) * Real.pi))).kind = .hourglass := by
  let W : DoubleWedge := ⟨.nonVert (1 / 2) 0, .nonVert 2 0,
    WithBot.coe_lt_coe.mpr (by norm_num), .hourglass⟩
  refine ⟨W, ?_, fun i ↦ ?_⟩
  · have h1 : (0 : ℝ) < Real.arctan (1 / 2) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)
    have h2 : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
    simp only [W, DoubleWedge.interiorAngle, Line.angle]
    linarith
  · have hcos1 : 0 < Real.cos (Real.arctan (1 / 2)) := Real.cos_arctan_pos (1 / 2)
    have hcos2 : 0 < Real.cos (Real.arctan 2) := Real.cos_arctan_pos 2
    have hsin1 : 0 < Real.sin (Real.arctan (1 / 2)) := Real.sin_arctan_pos.mpr (by norm_num)
    have hsin2 : 0 < Real.sin (Real.arctan 2) := Real.sin_arctan_pos.mpr (by norm_num)
    have hmul : 0 < Real.cos (W.line1.angle + (i : ℝ) * ((1 / 2 : ℝ) * Real.pi)) *
        Real.cos (W.line2.angle + (i : ℝ) * ((1 / 2 : ℝ) * Real.pi)) := by
      rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : ((k + k : ℤ) : ℝ) * ((1 / 2 : ℝ) * Real.pi) = (k : ℝ) * Real.pi := by
          push_cast; ring
        rw [heq]
        simp only [W, Line.angle, Real.cos_add_int_mul_pi]
        have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
        have hre : ((-1 : ℝ) ^ k * Real.cos (Real.arctan (1 / 2))) *
            ((-1 : ℝ) ^ k * Real.cos (Real.arctan 2)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (Real.cos (Real.arctan (1 / 2)) * Real.cos (Real.arctan 2)) := by ring
        rw [hre, hsq, one_mul]; exact mul_pos hcos1 hcos2
      · have heq : ((2 * k + 1 : ℤ) : ℝ) * ((1 / 2 : ℝ) * Real.pi) =
            Real.pi / 2 + (k : ℝ) * Real.pi := by push_cast; ring
        rw [heq]
        simp only [W, Line.angle, ← add_assoc, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
        have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
        have hre : ((-1 : ℝ) ^ k * -Real.sin (Real.arctan (1 / 2))) *
            ((-1 : ℝ) ^ k * -Real.sin (Real.arctan 2)) =
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (Real.sin (Real.arctan (1 / 2)) * Real.sin (Real.arctan 2)) := by ring
        rw [hre, hsq, one_mul]; exact mul_pos hsin1 hsin2
    exact DoubleWedge.rotate_kind_of_cos_mul_pos hmul

/-! ### Section 3: General-Position-Safe Rotation Offset (`O(n²)` preprocessing) -/

/-- Canonical angle `β ∈ (-π/2, π/2]` where `rotPt θ p` and `rotPt θ q` share an `x`-coordinate. -/
noncomputable def badAngleX (p q : ℝ × ℝ) : ℝ :=
  if q.2 - p.2 = 0 then Real.pi / 2 else Real.arctan ((q.1 - p.1) / (q.2 - p.2))

/-- Canonical angle `β ∈ (-π/2, π/2]` where `rotPt θ p` and `rotPt θ q` share a `y`-coordinate. -/
noncomputable def badAngleY (p q : ℝ × ℝ) : ℝ :=
  if q.1 - p.1 = 0 then Real.pi / 2 else Real.arctan (-(q.2 - p.2) / (q.1 - p.1))

/-- Remainder of `β` modulo `δ > 0` in `[0, δ)`. -/
noncomputable def remMod (δ β : ℝ) : ℝ :=
  β - (⌊β / δ⌋ : ℝ) * δ

private lemma badAngleX_char {p q : ℝ × ℝ} (hne : p ≠ q) {θ : ℝ}
    (hx : (rotPt θ p).1 = (rotPt θ q).1) :
    ∃ k : ℤ, θ = badAngleX p q + (k : ℝ) * Real.pi := by
  unfold rotPt at hx; dsimp only at hx
  have hlin : (q.1 - p.1) * Real.cos θ - (q.2 - p.2) * Real.sin θ = 0 := by linarith
  unfold badAngleX
  split_ifs with hdy
  · have hdx : q.1 - p.1 ≠ 0 := by
      intro h0; apply hne; ext <;> linarith
    rw [hdy, zero_mul, sub_zero] at hlin
    have hcos0 : Real.cos θ = 0 := (mul_eq_zero.mp hlin).resolve_left hdx
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    exact ⟨k, by linarith⟩
  · have hcos_ne : Real.cos θ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub, neg_eq_zero] at hlin
      have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp hlin).resolve_left hdy
      have := Real.sin_sq_add_cos_sq θ
      rw [hsin0, h0] at this; norm_num at this
    have htan : Real.tan θ = (q.1 - p.1) / (q.2 - p.2) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_ne hdy]; linarith
    have htan_eq : Real.tan θ = Real.tan (Real.arctan ((q.1 - p.1) / (q.2 - p.2))) := by
      rw [Real.tan_arctan]; exact htan
    have hsin_sub : Real.sin (θ - Real.arctan ((q.1 - p.1) / (q.2 - p.2))) = 0 := by
      rw [Real.sin_sub]
      have hc2 : Real.cos (Real.arctan ((q.1 - p.1) / (q.2 - p.2))) ≠ 0 :=
        ne_of_gt (Real.cos_arctan_pos _)
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan_eq
      have hcross := (div_eq_div_iff hcos_ne hc2).mp htan_eq
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
    exact ⟨k, by linarith⟩

private lemma badAngleY_char {p q : ℝ × ℝ} (hne : p ≠ q) {θ : ℝ}
    (hy : (rotPt θ p).2 = (rotPt θ q).2) :
    ∃ k : ℤ, θ = badAngleY p q + (k : ℝ) * Real.pi := by
  unfold rotPt at hy; dsimp only at hy
  have hlin : (q.1 - p.1) * Real.sin θ + (q.2 - p.2) * Real.cos θ = 0 := by linarith
  unfold badAngleY
  split_ifs with hdx
  · have hdy : q.2 - p.2 ≠ 0 := by
      intro h0; apply hne; ext <;> linarith
    rw [hdx, zero_mul, zero_add] at hlin
    have hcos0 : Real.cos θ = 0 := (mul_eq_zero.mp hlin).resolve_left hdy
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    exact ⟨k, by linarith⟩
  · have hcos_ne : Real.cos θ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hlin
      have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp hlin).resolve_left hdx
      have := Real.sin_sq_add_cos_sq θ
      rw [hsin0, h0] at this; norm_num at this
    have htan : Real.tan θ = -(q.2 - p.2) / (q.1 - p.1) := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_ne hdx]; linarith
    have htan_eq : Real.tan θ = Real.tan (Real.arctan (-(q.2 - p.2) / (q.1 - p.1))) := by
      rw [Real.tan_arctan]; exact htan
    have hsin_sub : Real.sin (θ - Real.arctan (-(q.2 - p.2) / (q.1 - p.1))) = 0 := by
      rw [Real.sin_sub]
      have hc2 : Real.cos (Real.arctan (-(q.2 - p.2) / (q.1 - p.1))) ≠ 0 :=
        ne_of_gt (Real.cos_arctan_pos _)
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan_eq
      have hcross := (div_eq_div_iff hcos_ne hc2).mp htan_eq
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
    exact ⟨k, by linarith⟩

private lemma offset_avoids_badAngle {M : ℕ} (hM : 0 < M) {φ β : ℝ}
    (hφ0 : 0 < φ) (hφ_lt : φ < Real.pi / M)
    (havoid : 0 < remMod (Real.pi / M) β → φ < remMod (Real.pi / M) β)
    (j : ℕ) (k : ℤ) :
    φ + (j : ℝ) * (Real.pi / M) ≠ β + (k : ℝ) * Real.pi := by
  intro heq
  set δ := Real.pi / M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hδ : 0 < δ := div_pos Real.pi_pos hM_pos
  have hpi : Real.pi = (M : ℝ) * δ := by dsimp only [δ]; field_simp [ne_of_gt hM_pos]
  have hrem_eq : φ = remMod δ β := by
    have hdiff : β - φ = (((j : ℤ) - k * (M : ℤ) : ℤ) : ℝ) * δ := by
      push_cast; rw [hpi] at heq; linarith
    have hfl : ⌊β / δ⌋ = (j : ℤ) - k * (M : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hδ]; linarith
      · rw [div_lt_iff₀ hδ]; linarith
    unfold remMod; rw [hfl]; linarith
  have hpos : 0 < remMod δ β := by linarith
  have hlt := havoid hpos
  linarith

/-- Inner loop updating minimum positive `remMod δ` over `(p, q)` for `q ∈ Q`. -/
noncomputable def minRemInnerM (δ : ℝ) (p : ℝ × ℝ) (Q : List (ℝ × ℝ)) (cur : ℝ) : TimeM ℕ ℝ :=
  match Q with
  | [] => pure cur
  | q :: rest => do
    tick1
    let cur1 :=
      if decProp (p ≠ q) then
        let u1 := remMod δ (badAngleX p q)
        let u2 := remMod δ (badAngleY p q)
        let c1 := if decProp (0 < u1 ∧ u1 < cur) then u1 else cur
        if decProp (0 < u2 ∧ u2 < c1) then u2 else c1
      else cur
    minRemInnerM δ p rest cur1

/-- Outer loop updating minimum positive `remMod δ` over all ordered pairs `(p, q) ∈ P × Q`. -/
noncomputable def minRemOuterM (δ : ℝ) (P Q : List (ℝ × ℝ)) (cur : ℝ) : TimeM ℕ ℝ :=
  match P with
  | [] => pure cur
  | p :: rest => do
    tick1
    let cur1 ← minRemInnerM δ p Q cur
    minRemOuterM δ rest Q cur1

/-- Computes a base rotation offset `φ ∈ (0, δ)` in `O(|P|²)` time avoiding all vertical and
horizontal alignments of `P` across every rotation `φ + j * δ` (`δ = π / M`). -/
noncomputable def safeRotationOffsetM (δ : ℝ) (P : List (ℝ × ℝ)) : TimeM ℕ ℝ := do
  let m ← minRemOuterM δ P P δ
  pure (m / 2)

private lemma minRemInnerM_spec {δ : ℝ} (p : ℝ × ℝ) (Q : List (ℝ × ℝ)) {cur : ℝ} (hcur : 0 < cur) :
    let res := minRemInnerM δ p Q cur
    0 < res.ret ∧ res.ret ≤ cur ∧
    (∀ q ∈ Q, p ≠ q →
      (0 < remMod δ (badAngleX p q) → res.ret ≤ remMod δ (badAngleX p q)) ∧
      (0 < remMod δ (badAngleY p q) → res.ret ≤ remMod δ (badAngleY p q))) ∧
    res.time = Q.length := by
  induction Q generalizing cur with
  | nil => simp [minRemInnerM, hcur]
  | cons q rest ih =>
    dsimp only; unfold minRemInnerM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    set cur1 :=
      if decProp (p ≠ q) then
        let u1 := remMod δ (badAngleX p q)
        let u2 := remMod δ (badAngleY p q)
        let c1 := if decProp (0 < u1 ∧ u1 < cur) then u1 else cur
        if decProp (0 < u2 ∧ u2 < c1) then u2 else c1
      else cur
    have hcur1 : 0 < cur1 ∧ cur1 ≤ cur ∧
        (p ≠ q →
          (0 < remMod δ (badAngleX p q) → cur1 ≤ remMod δ (badAngleX p q)) ∧
          (0 < remMod δ (badAngleY p q) → cur1 ≤ remMod δ (badAngleY p q))) := by
      dsimp only [cur1]
      by_cases hne : p ≠ q
      · simp only [(decProp_eq_true _).mpr hne, ↓reduceIte]
        set u1 := remMod δ (badAngleX p q)
        set u2 := remMod δ (badAngleY p q)
        set c1 := if decProp (0 < u1 ∧ u1 < cur) then u1 else cur
        have hc1 : 0 < c1 ∧ c1 ≤ cur ∧ (0 < u1 → c1 ≤ u1) := by
          dsimp only [c1]; by_cases h1 : 0 < u1 ∧ u1 < cur
          · simp only [(decProp_eq_true _).mpr h1, ↓reduceIte]
            exact ⟨h1.1, le_of_lt h1.2, fun _ ↦ le_rfl⟩
          · simp only [(decProp_eq_false _).mpr h1, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hcur, le_rfl, fun hu1 ↦ by push Not at h1; exact h1 hu1⟩
        by_cases h2 : 0 < u2 ∧ u2 < c1
        · simp only [(decProp_eq_true _).mpr h2, ↓reduceIte]
          exact ⟨h2.1, le_trans (le_of_lt h2.2) hc1.2.1, fun _ ↦
            ⟨fun hu1 ↦ le_trans (le_of_lt h2.2) (hc1.2.2 hu1), fun _ ↦ le_rfl⟩⟩
        · simp only [(decProp_eq_false _).mpr h2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hc1.1, hc1.2.1, fun _ ↦
            ⟨hc1.2.2, fun hu2 ↦ by push Not at h2; exact h2 hu2⟩⟩
      · simp only [(decProp_eq_false _).mpr hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hcur, le_rfl, fun h ↦ absurd h hne⟩
    obtain ⟨hr_pos, hr_le, hr_all, hr_t⟩ := ih hcur1.1
    refine ⟨hr_pos, le_trans hr_le hcur1.2.1, fun q' hq' hne' ↦ ?_, by omega⟩
    rcases List.mem_cons.mp hq' with rfl | hrest
    · exact ⟨fun h ↦ le_trans hr_le ((hcur1.2.2 hne').1 h),
        fun h ↦ le_trans hr_le ((hcur1.2.2 hne').2 h)⟩
    · exact hr_all q' hrest hne'

private lemma minRemOuterM_spec {δ : ℝ} (P Q : List (ℝ × ℝ)) {cur : ℝ} (hcur : 0 < cur) :
    let res := minRemOuterM δ P Q cur
    0 < res.ret ∧ res.ret ≤ cur ∧
    (∀ p ∈ P, ∀ q ∈ Q, p ≠ q →
      (0 < remMod δ (badAngleX p q) → res.ret ≤ remMod δ (badAngleX p q)) ∧
      (0 < remMod δ (badAngleY p q) → res.ret ≤ remMod δ (badAngleY p q))) ∧
    res.time = P.length * (Q.length + 1) := by
  induction P generalizing cur with
  | nil => simp [minRemOuterM, hcur]
  | cons p rest ih =>
    dsimp only; unfold minRemOuterM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    obtain ⟨h1_pos, h1_le, h1_all, h1_t⟩ := minRemInnerM_spec (δ := δ) p Q hcur
    obtain ⟨hr_pos, hr_le, hr_all, hr_t⟩ := ih h1_pos
    refine ⟨hr_pos, le_trans hr_le h1_le, fun p' hp' q hq hne ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hp' with rfl | hrest
      · exact ⟨fun h ↦ le_trans hr_le ((h1_all q hq hne).1 h),
          fun h ↦ le_trans hr_le ((h1_all q hq hne).2 h)⟩
      · exact hr_all p' hrest q hq hne
    · rw [h1_t, hr_t]; ring

/-- Specification of `safeRotationOffsetM`: produces `φ ∈ (0, δ)` avoiding all positive bad-angle
remainders in `O(|P|²)` time. -/
theorem safeRotationOffsetM_spec {δ : ℝ} (hδ : 0 < δ) (P : List (ℝ × ℝ)) :
    let res := safeRotationOffsetM δ P
    0 < res.ret ∧ res.ret < δ ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (0 < remMod δ (badAngleX p q) → res.ret < remMod δ (badAngleX p q)) ∧
      (0 < remMod δ (badAngleY p q) → res.ret < remMod δ (badAngleY p q))) ∧
    res.time = P.length * (P.length + 1) := by
  dsimp only; unfold safeRotationOffsetM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
  obtain ⟨hm_pos, hm_le, hm_all, hm_t⟩ := minRemOuterM_spec (δ := δ) P P hδ
  refine ⟨by linarith, by linarith, fun p hp q hq hne ↦ ?_, hm_t⟩
  exact ⟨fun h ↦ by linarith [(hm_all p hp q hq hne).1 h],
    fun h ↦ by linarith [(hm_all p hp q hq hne).2 h]⟩

/-- Every rotation `φ + j * (π / M)` with a safe offset `φ` preserves `GeneralPosition`. -/
theorem generalPosition_rotPt_of_safe {B R : List (ℝ × ℝ)}
    (hgp : GeneralPosition B.toFinset R.toFinset)
    {M : ℕ} (hM : 0 < M) {φ : ℝ} (hφ0 : 0 < φ) (hφ_lt : φ < Real.pi / M)
    (havoid : ∀ p ∈ B ++ R, ∀ q ∈ B ++ R, p ≠ q →
      (0 < remMod (Real.pi / M) (badAngleX p q) → φ < remMod (Real.pi / M) (badAngleX p q)) ∧
      (0 < remMod (Real.pi / M) (badAngleY p q) → φ < remMod (Real.pi / M) (badAngleY p q)))
    (j : ℕ) :
    let θ := φ + (j : ℝ) * (Real.pi / M)
    GeneralPosition (B.map (rotPt θ)).toFinset (R.map (rotPt θ)).toFinset := by
  intro θ
  have himB : (B.map (rotPt θ)).toFinset = B.toFinset.image (rotPt θ) := by ext x; simp
  have himR : (R.map (rotPt θ)).toFinset = R.toFinset.image (rotPt θ) := by ext x; simp
  have himU : (B.map (rotPt θ)).toFinset ∪ (R.map (rotPt θ)).toFinset =
      (B.toFinset ∪ R.toFinset).image (rotPt θ) := by
    rw [himB, himR, Finset.image_union]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [himB, himR, Finset.disjoint_left]
    intro x hxB hxR
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hxR
    have hpq : q = p := rotPt_injective θ heq
    subst hpq
    exact Finset.disjoint_left.mp hgp.disjoint hp hq
  · rw [himU, Finset.card_image_of_injective _ (rotPt_injective θ)]
    exact hgp.three_le_card
  · intro x hx y hy hxy heqx
    rw [himU] at hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h ↦ hxy (congrArg (rotPt θ) h)
    have hp_m : p ∈ B ++ R := by simpa [Finset.mem_union] using hp
    have hq_m : q ∈ B ++ R := by simpa [Finset.mem_union] using hq
    obtain ⟨k, hk⟩ := badAngleX_char hpq heqx
    exact offset_avoids_badAngle hM hφ0 hφ_lt (havoid p hp_m q hq_m hpq).1 j k hk
  · intro x hx y hy hxy heqy
    rw [himU] at hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h ↦ hxy (congrArg (rotPt θ) h)
    have hp_m : p ∈ B ++ R := by simpa [Finset.mem_union] using hp
    have hq_m : q ∈ B ++ R := by simpa [Finset.mem_union] using hq
    obtain ⟨k, hk⟩ := badAngleY_char hpq heqy
    exact offset_avoids_badAngle hM hφ0 hφ_lt (havoid p hp_m q hq_m hpq).2 j k hk
  · intro x hx y hy z hz hxy hxz hyz hcol
    rw [himU] at hx hy hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    have hpq : p ≠ q := fun h ↦ hxy (congrArg (rotPt θ) h)
    have hpr : p ≠ r := fun h ↦ hxz (congrArg (rotPt θ) h)
    have hqr : q ≠ r := fun h ↦ hyz (congrArg (rotPt θ) h)
    rw [collinear_iff_orient2D_eq_zero, orient2D_rotPt, ← collinear_iff_orient2D_eq_zero] at hcol
    exact hgp.noThreeCollinear p hp q hq r hr hpq hpr hqr hcol

end Papers.arxiv_2401_02897
