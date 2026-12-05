module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.HalfspaceDepth.Basic

/-!
# Gnomonic Projection and Angular Halfspace Depth

Formalization of Section 2 and Appendix A.1 of Stanislav Nagy and Petra Laketa,
*Theoretical properties of angular halfspace depth* (`arXiv:2402.08285v1`).

We establish the correspondence between angular halfspace depth on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` and generalized / signed Euclidean halfspace
depth on `EuclideanSpace ℝ (Fin (d - 1))` via the gnomonic projection onto the tangent hyperplane
at the standard pole `e_d`.

## Main declarations

* `eLast`, `spherePlus`, `sphereMinus`, `sphereZero`, `gnomonicPlane`: standard pole `e_d`, open
  northern/southern hemispheres, equator, and tangent hyperplane.
* `dropLastCoord`, `appendCoord`, `gnomonic`, `gnomonicPlusInv`, `gnomonicMinusInv`,
  `gnomonicPlusHomeomorph`, `gnomonicMinusHomeomorph`: coordinate projections and gnomonic
  bijections/homeomorphisms.
* `gnomonicPosMeasure`, `gnomonicNegMeasure`, `gnomonicSignedMeasure`: projected positive,
  negative, and signed Borel measures on `EuclideanSpace ℝ (Fin (d - 1))`.
* `gnomonicHalfspace`, `measureReal_closedHemisphere_eq_gnomonic_sub`: correspondence between
  origin halfspaces `H_{0,u}` and generalized halfspaces `G_u`.
* `angularHalfspaceDepth_eq_gnomonic_generalizedHalfspace` and
  `angularHalfspaceDepth_eq_gnomonic_signedHalfspaceDepth`: Theorem 1 and the `d = 1` obstruction
  `isEmpty_closedHalfspace_subtype_dimOne`.

## Source correspondence

* `arxiv.tex`:
  - Section 2: `\label{eq: zero equator}`,
    `\label{eq: negative smoothness}`.
  - Appendix A.1: `\label{eq: pm halfspace}`, `\label{eq: pm}`.

## Formalization notes

See `Papers/arxiv_2402_08285/README.md` (`## Formalization Notes`) for Theorem 1 signed-depth
dimensional scope (`2 ≤ d`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

/-! ### 1. Standard Pole, Hemispheres, Equator, and Tangent Hyperplane -/

section PoleAndHemispheres

/-- The `d`-th canonical unit vector `e_d` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
noncomputable def eLast (d : ℕ) [NeZero d] : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ 1, by simp⟩

/-- Ambient coercion of `eLast d` to `EuclideanSpace ℝ (Fin d)`. -/
theorem coe_eLast (d : ℕ) [NeZero d] :
    (eLast d : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ 1 := (rfl)

/-- Inner product with `eLast d` on the right extracts the last coordinate. -/
theorem inner_eLast_right (d : ℕ) [NeZero d] (y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ = y ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ := by
  rw [coe_eLast, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

/-- Inner product with `eLast d` on the left extracts the last coordinate. -/
theorem inner_eLast_left (d : ℕ) [NeZero d] (y : EuclideanSpace ℝ (Fin d)) :
    ⟪(eLast d : EuclideanSpace ℝ (Fin d)), y⟫ = y ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ := by
  rw [coe_eLast, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The open northern hemisphere `{y | 0 < ⟪y, e_d⟫}` around `eLast d`. -/
noncomputable def spherePlus (d : ℕ) [NeZero d] :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Metric.openHemisphere (eLast d : EuclideanSpace ℝ (Fin d))

theorem spherePlus_def (d : ℕ) [NeZero d] :
    spherePlus d = Metric.openHemisphere (eLast d : EuclideanSpace ℝ (Fin d)) := (rfl)

@[simp, grind =]
theorem mem_spherePlus {d : ℕ} [NeZero d] {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    x ∈ spherePlus d ↔
      0 < ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [spherePlus_def, Metric.mem_openHemisphere]

/-- The open southern hemisphere `{y | ⟪y, e_d⟫ < 0}` around `-eLast d`. -/
noncomputable def sphereMinus (d : ℕ) [NeZero d] :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Metric.openHemisphere (-(eLast d : EuclideanSpace ℝ (Fin d)))

theorem sphereMinus_def (d : ℕ) [NeZero d] :
    sphereMinus d = Metric.openHemisphere (-(eLast d : EuclideanSpace ℝ (Fin d))) := (rfl)

@[simp, grind =]
theorem mem_sphereMinus {d : ℕ} [NeZero d] {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    x ∈ sphereMinus d ↔
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ < 0 := by
  rw [sphereMinus_def, Metric.mem_openHemisphere, inner_neg_right, neg_pos]

/-- The equator `{y | ⟪y, e_d⟫ = 0}` orthogonal to `eLast d`. -/
noncomputable def sphereZero (d : ℕ) [NeZero d] :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  TauCeti.sphereEquator (eLast d : EuclideanSpace ℝ (Fin d))

theorem sphereZero_def (d : ℕ) [NeZero d] :
    sphereZero d = TauCeti.sphereEquator (eLast d : EuclideanSpace ℝ (Fin d)) := (rfl)

@[simp, grind =]
theorem mem_sphereZero {d : ℕ} [NeZero d] {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    x ∈ sphereZero d ↔
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
  rw [sphereZero_def, TauCeti.mem_sphereEquator]

/-- `spherePlus d` is open on the unit sphere. -/
theorem isOpen_spherePlus (d : ℕ) [NeZero d] : IsOpen (spherePlus d) := by
  rw [spherePlus_def]; exact Metric.isOpen_openHemisphere _

/-- `sphereMinus d` is open on the unit sphere. -/
theorem isOpen_sphereMinus (d : ℕ) [NeZero d] : IsOpen (sphereMinus d) := by
  rw [sphereMinus_def]; exact Metric.isOpen_openHemisphere _

/-- `sphereZero d` is closed on the unit sphere. -/
theorem isClosed_sphereZero (d : ℕ) [NeZero d] : IsClosed (sphereZero d) := by
  rw [sphereZero_def]; exact TauCeti.isClosed_sphereEquator _

/-- `spherePlus d` is Borel measurable. -/
theorem measurableSet_spherePlus (d : ℕ) [NeZero d] : MeasurableSet (spherePlus d) :=
  (isOpen_spherePlus d).measurableSet

/-- `sphereMinus d` is Borel measurable. -/
theorem measurableSet_sphereMinus (d : ℕ) [NeZero d] : MeasurableSet (sphereMinus d) :=
  (isOpen_sphereMinus d).measurableSet

/-- `sphereZero d` is Borel measurable. -/
theorem measurableSet_sphereZero (d : ℕ) [NeZero d] : MeasurableSet (sphereZero d) :=
  (isClosed_sphereZero d).measurableSet

/-- The open northern and southern hemispheres are disjoint. -/
theorem disjoint_spherePlus_sphereMinus (d : ℕ) [NeZero d] :
    Disjoint (spherePlus d) (sphereMinus d) :=
  Set.disjoint_left.2 fun _ hx₁ hx₂ ↦
    lt_asymm (mem_spherePlus.1 hx₁) (mem_sphereMinus.1 hx₂)

/-- `spherePlus d` is disjoint from the equator `sphereZero d`. -/
theorem disjoint_spherePlus_sphereZero (d : ℕ) [NeZero d] :
    Disjoint (spherePlus d) (sphereZero d) :=
  Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ (mem_spherePlus.1 hx₁).ne' (mem_sphereZero.1 hx₂)

/-- `sphereMinus d` is disjoint from the equator `sphereZero d`. -/
theorem disjoint_sphereMinus_sphereZero (d : ℕ) [NeZero d] :
    Disjoint (sphereMinus d) (sphereZero d) :=
  Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ (mem_sphereMinus.1 hx₁).ne (mem_sphereZero.1 hx₂)

/-- `spherePlus d`, `sphereMinus d`, and `sphereZero d` cover the unit sphere. -/
theorem spherePlus_union_sphereMinus_union_sphereZero (d : ℕ) [NeZero d] :
    spherePlus d ∪ sphereMinus d ∪ sphereZero d = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_spherePlus, mem_sphereMinus, mem_sphereZero, Set.mem_univ,
    iff_true]
  rcases lt_trichotomy ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : _)⟫ 0 with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · exact Or.inl (Or.inl h)

/-- `spherePlus d ∪ sphereMinus d` is the complement of `sphereZero d`. -/
theorem spherePlus_union_sphereMinus_eq_compl_sphereZero (d : ℕ) [NeZero d] :
    spherePlus d ∪ sphereMinus d = (sphereZero d)ᶜ := by
  ext x
  simp only [Set.mem_union, Set.mem_compl_iff, mem_spherePlus, mem_sphereMinus, mem_sphereZero]
  exact ⟨fun h ha ↦ by rcases h with h | h <;> linarith, fun h ↦ (lt_or_gt_of_ne h).symm⟩

theorem neg_mem_spherePlus_iff {d : ℕ} [NeZero d]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    -x ∈ spherePlus d ↔ x ∈ sphereMinus d := by
  simp [coe_neg_sphere, inner_neg_left]

theorem neg_mem_sphereMinus_iff {d : ℕ} [NeZero d]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    -x ∈ sphereMinus d ↔ x ∈ spherePlus d := by
  simp [coe_neg_sphere, inner_neg_left]

theorem neg_mem_sphereZero_iff {d : ℕ} [NeZero d]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    -x ∈ sphereZero d ↔ x ∈ sphereZero d := by
  simp [coe_neg_sphere, inner_neg_left]

/-- The affine hyperplane `{y | ⟪y, e_d⟫ = 1}` tangent to the unit sphere at `eLast d`. -/
noncomputable def gnomonicPlane (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ = 1}

theorem gnomonicPlane_def (d : ℕ) [NeZero d] :
    gnomonicPlane d = {y | ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ = 1} := (rfl)

@[simp, grind =]
theorem mem_gnomonicPlane {d : ℕ} [NeZero d] {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ gnomonicPlane d ↔ ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ = 1 := Iff.rfl

end PoleAndHemispheres

/-! ### 2. Coordinate Projections and Gnomonic Projection -/

section CoordinatesAndGnomonic

/-- The continuous linear projection dropping the last coordinate of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dropLastCoord (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) where
  toFun y := WithLp.toLp 2 (fun i : Fin (d - 1) ↦ y (Fin.castLE (Nat.sub_le d 1) i))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin (d - 1) ↦ ℝ)).comp
    (continuous_pi fun i ↦
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (Fin.castLE (Nat.sub_le d 1) i))

@[simp, grind =]
theorem dropLastCoord_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) :
    dropLastCoord d y i = y (Fin.castLE (Nat.sub_le d 1) i) := (rfl)

/-- Append a last coordinate `c : ℝ` to `z : EuclideanSpace ℝ (Fin (d - 1))`. -/
noncomputable def appendCoord (d : ℕ) (z : EuclideanSpace ℝ (Fin (d - 1))) (c : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if h : j.1 < d - 1 then z ⟨j.1, h⟩ else c)

theorem appendCoord_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d - 1))) (c : ℝ) (j : Fin d) :
    appendCoord d z c j = if h : j.1 < d - 1 then z ⟨j.1, h⟩ else c := (rfl)

@[simp]
theorem appendCoord_apply_castSucc (d : ℕ) (z : EuclideanSpace ℝ (Fin (d - 1)))
    (c : ℝ) (i : Fin (d - 1)) :
    appendCoord d z c (Fin.castLE (Nat.sub_le d 1) i) = z i := by
  rw [appendCoord_apply]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

@[simp]
theorem appendCoord_apply_last (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) (c : ℝ) :
    appendCoord d z c ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ = c := by
  rw [appendCoord_apply]
  split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl

@[simp, grind =]
theorem dropLastCoord_appendCoord (d : ℕ) (z : EuclideanSpace ℝ (Fin (d - 1))) (c : ℝ) :
    dropLastCoord d (appendCoord d z c) = z := by
  ext i; simp

@[simp]
theorem appendCoord_dropLastCoord (d : ℕ) [NeZero d] (y : EuclideanSpace ℝ (Fin d)) :
    appendCoord d (dropLastCoord d y) ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ = y := by
  ext j
  rw [inner_eLast_right, appendCoord_apply]
  split_ifs with hj
  · have hj' : Fin.castLE (Nat.sub_le d 1) ⟨j.1, hj⟩ = j := Fin.ext rfl
    rw [dropLastCoord_apply, hj']
  · have hjd : j.1 = d - 1 := by have := j.2; have := NeZero.pos d; omega
    have hj' : ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ = j := Fin.ext hjd.symm
    rw [hj']

/-- Inner product of coordinate-appended vectors splits into the `(d - 1)`-dimensional inner
product plus the product of the last coordinates. -/
theorem inner_appendCoord (d : ℕ) [NeZero d] (z₁ z₂ : EuclideanSpace ℝ (Fin (d - 1)))
    (c₁ c₂ : ℝ) :
    ⟪appendCoord d z₁ c₁, appendCoord d z₂ c₂⟫ = ⟪z₁, z₂⟫ + c₁ * c₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let e : Fin (d - 1 + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel NeZero.one_le)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : e (Fin.castSucc i) = Fin.castLE (Nat.sub_le d 1) i := Fin.ext rfl
    rw [he, appendCoord_apply_castSucc, appendCoord_apply_castSucc]
  · have he : e (Fin.last (d - 1)) = ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ := Fin.ext rfl
    rw [he, appendCoord_apply_last, appendCoord_apply_last, RCLike.inner_apply,
      RCLike.conj_to_real, mul_comm]

/-- Squared norm of an appended vector equals `‖z‖ ^ 2 + c ^ 2`. -/
theorem norm_sq_appendCoord (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) (c : ℝ) :
    ‖appendCoord d z c‖ ^ 2 = ‖z‖ ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_appendCoord, real_inner_self_eq_norm_sq]
  ring

/-- Inner product in `EuclideanSpace ℝ (Fin d)` decomposes along `dropLastCoord d` and
`eLast d`. -/
theorem inner_eq_inner_dropLastCoord_add (d : ℕ) [NeZero d] (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪y₁, y₂⟫ = ⟪dropLastCoord d y₁, dropLastCoord d y₂⟫ +
      ⟪y₁, (eLast d : EuclideanSpace ℝ (Fin d))⟫ *
        ⟪y₂, (eLast d : EuclideanSpace ℝ (Fin d))⟫ := by
  conv_lhs => rw [← appendCoord_dropLastCoord d y₁, ← appendCoord_dropLastCoord d y₂]
  exact inner_appendCoord d (dropLastCoord d y₁) (dropLastCoord d y₂) _ _

/-- Squared norm in `EuclideanSpace ℝ (Fin d)` decomposes along `dropLastCoord d` and
`eLast d`. -/
theorem norm_sq_eq_norm_sq_dropLastCoord_add (d : ℕ) [NeZero d]
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ 2 = ‖dropLastCoord d y‖ ^ 2 + ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_inner_dropLastCoord_add,
    real_inner_self_eq_norm_sq]
  ring

/-- `dropLastCoord d` is a `1`-Lipschitz linear contraction. -/
theorem norm_dropLastCoord_le (d : ℕ) [NeZero d] (y : EuclideanSpace ℝ (Fin d)) :
    ‖dropLastCoord d y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_norm_sq_dropLastCoord_add d y]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Inner product of `appendCoord d z 1` with any vector `y`. -/
theorem inner_appendCoord_one_left (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1)))
    (y : EuclideanSpace ℝ (Fin d)) :
    ⟪appendCoord d z 1, y⟫ =
      ⟪z, dropLastCoord d y⟫ + ⟪y, (eLast d : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [inner_eq_inner_dropLastCoord_add, dropLastCoord_appendCoord, inner_eLast_right,
    appendCoord_apply_last, one_mul, real_inner_comm (eLast d : EuclideanSpace ℝ (Fin d)) y]

/-- The **gnomonic projection** from the unit sphere to `EuclideanSpace ℝ (Fin (d - 1))`,
defined by dividing the first `d - 1` coordinates by `⟪x, e_d⟫` (totalized to `0` on the
equator). -/
noncomputable def gnomonic (d : ℕ) [NeZero d]
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin (d - 1)) :=
  ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹ •
    dropLastCoord d (x : EuclideanSpace ℝ (Fin d))

theorem gnomonic_def (d : ℕ) [NeZero d] :
    gnomonic d = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹ •
        dropLastCoord d (x : EuclideanSpace ℝ (Fin d)) := (rfl)

theorem gnomonic_apply (d : ℕ) [NeZero d]
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gnomonic d x =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹ •
        dropLastCoord d (x : EuclideanSpace ℝ (Fin d)) := (rfl)

/-- Antipodal points on the unit sphere have the same gnomonic projection. -/
@[simp]
theorem gnomonic_neg (d : ℕ) [NeZero d]
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gnomonic d (-x) = gnomonic d x := by
  simp only [gnomonic_apply, coe_neg_sphere, inner_neg_left, map_neg, inv_neg, smul_neg,
    neg_smul, neg_neg]

/-- `gnomonic d` is Borel measurable on the unit sphere. -/
theorem measurable_gnomonic (d : ℕ) [NeZero d] : Measurable (gnomonic d) := by
  rw [gnomonic_def]
  have h1 : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹ :=
    (continuous_subtype_val.inner continuous_const).measurable.inv
  have h2 : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      dropLastCoord d (x : EuclideanSpace ℝ (Fin d)) :=
    ((dropLastCoord d).continuous.comp continuous_subtype_val).measurable
  exact h1.smul h2

/-- `gnomonic d` is continuous on `spherePlus d`. -/
theorem continuousOn_gnomonic_spherePlus (d : ℕ) [NeZero d] :
    ContinuousOn (gnomonic d) (spherePlus d) := by
  rw [gnomonic_def]
  have hinv : ContinuousOn (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹)
      (spherePlus d) :=
    (continuous_subtype_val.inner continuous_const).continuousOn.inv₀
      fun x hx ↦ (mem_spherePlus.1 hx).ne'
  exact hinv.smul ((dropLastCoord d).continuous.comp continuous_subtype_val).continuousOn

/-- `gnomonic d` is continuous on `sphereMinus d`. -/
theorem continuousOn_gnomonic_sphereMinus (d : ℕ) [NeZero d] :
    ContinuousOn (gnomonic d) (sphereMinus d) := by
  rw [gnomonic_def]
  have hinv : ContinuousOn (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹)
      (sphereMinus d) :=
    (continuous_subtype_val.inner continuous_const).continuousOn.inv₀
      fun x hx ↦ (mem_sphereMinus.1 hx).ne
  exact hinv.smul ((dropLastCoord d).continuous.comp continuous_subtype_val).continuousOn

/-- Lifting `gnomonic d x` back to `gnomonicPlane d` recovers `⟪x, e_d⟫⁻¹ • x` off the equator.
-/
theorem appendCoord_gnomonic_one (d : ℕ) [NeZero d]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ ≠ 0) :
    appendCoord d (gnomonic d x) 1 =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹ •
        (x : EuclideanSpace ℝ (Fin d)) := by
  ext j
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases hj : j.1 < d - 1
  · have hj' : j = Fin.castLE (Nat.sub_le d 1) ⟨j.1, hj⟩ := Fin.ext rfl
    rw [hj', appendCoord_apply_castSucc, gnomonic_apply, PiLp.smul_apply, smul_eq_mul,
      dropLastCoord_apply]
  · have hjd : j.1 = d - 1 := by have := j.2; have := NeZero.pos d; omega
    have hj' : j = ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ := Fin.ext hjd
    rw [hj', appendCoord_apply_last, ← inner_eLast_right d (x : EuclideanSpace ℝ (Fin d))]
    exact (inv_mul_cancel₀ hx).symm

/-- For every `x`, `appendCoord d (gnomonic d x) 1` lies on `gnomonicPlane d`. -/
theorem appendCoord_gnomonic_one_mem_gnomonicPlane (d : ℕ) [NeZero d]
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    appendCoord d (gnomonic d x) 1 ∈ gnomonicPlane d := by
  rw [mem_gnomonicPlane, inner_eLast_right, appendCoord_apply_last]

private lemma sqrt_norm_sq_add_one_pos {d : ℕ} (z : EuclideanSpace ℝ (Fin (d - 1))) :
    0 < Real.sqrt (‖z‖ ^ 2 + 1) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos)

/-- Inverse of `gnomonic d` onto the open northern hemisphere `spherePlus d`. -/
noncomputable def gnomonicPlusInv (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin (d - 1))) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨(Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • appendCoord d z 1, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (sqrt_norm_sq_add_one_pos z).le)]
    have hnorm : ‖appendCoord d z 1‖ = Real.sqrt (‖z‖ ^ 2 + 1) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_appendCoord, one_pow]
    rw [hnorm, inv_mul_cancel₀ (sqrt_norm_sq_add_one_pos z).ne']⟩

theorem gnomonicPlusInv_def (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) :
    gnomonicPlusInv d z = ⟨(Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • appendCoord d z 1, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (sqrt_norm_sq_add_one_pos z).le)]
      have hnorm : ‖appendCoord d z 1‖ = Real.sqrt (‖z‖ ^ 2 + 1) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_appendCoord, one_pow]
      rw [hnorm, inv_mul_cancel₀ (sqrt_norm_sq_add_one_pos z).ne']⟩ := (rfl)

@[simp, grind =]
theorem coe_gnomonicPlusInv_apply (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) :
    (gnomonicPlusInv d z : EuclideanSpace ℝ (Fin d)) =
      (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • appendCoord d z 1 := (rfl)

/-- `gnomonicPlusInv d` maps into `spherePlus d`. -/
theorem gnomonicPlusInv_mem_spherePlus (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin (d - 1))) : gnomonicPlusInv d z ∈ spherePlus d := by
  rw [mem_spherePlus, coe_gnomonicPlusInv_apply, real_inner_smul_left, inner_eLast_right,
    appendCoord_apply_last, mul_one]
  exact inv_pos.2 (sqrt_norm_sq_add_one_pos z)

/-- `gnomonicPlusInv d` is continuous. -/
theorem continuous_gnomonicPlusInv (d : ℕ) [NeZero d] : Continuous (gnomonicPlusInv d) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦ appendCoord d z 1) =
      fun z ↦ WithLp.toLp 2 (fun j : Fin d ↦ if h : j.1 < d - 1 then z ⟨j.1, h⟩ else 1) := by
    funext z; ext j; exact appendCoord_apply d z 1 j
  have happ : Continuous fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦ appendCoord d z 1 := by
    rw [heq]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j.1 < d - 1
    · simpa [hj] using PiLp.continuous_apply 2 (fun _ : Fin (d - 1) ↦ ℝ) ⟨j.1, hj⟩
    · simpa [hj] using
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (1 : ℝ))
  have hsc : Continuous fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦
      (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ :=
    (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)).inv₀
      fun z ↦ (sqrt_norm_sq_add_one_pos z).ne'
  exact Continuous.subtype_mk (hsc.smul happ) _

/-- `gnomonicPlusInv d` is Borel measurable. -/
theorem measurable_gnomonicPlusInv (d : ℕ) [NeZero d] : Measurable (gnomonicPlusInv d) :=
  (continuous_gnomonicPlusInv d).measurable

/-- Inverse of `gnomonic d` onto the open southern hemisphere `sphereMinus d`. -/
noncomputable def gnomonicMinusInv (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin (d - 1))) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  -gnomonicPlusInv d z

theorem gnomonicMinusInv_def (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) :
    gnomonicMinusInv d z = -gnomonicPlusInv d z := (rfl)

@[simp, grind =]
theorem coe_gnomonicMinusInv_apply (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) :
    (gnomonicMinusInv d z : EuclideanSpace ℝ (Fin d)) =
      -((Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • appendCoord d z 1) := (rfl)

/-- `gnomonicMinusInv d` maps into `sphereMinus d`. -/
theorem gnomonicMinusInv_mem_sphereMinus (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin (d - 1))) : gnomonicMinusInv d z ∈ sphereMinus d := by
  rw [gnomonicMinusInv_def, neg_mem_sphereMinus_iff]
  exact gnomonicPlusInv_mem_spherePlus d z

/-- `gnomonicMinusInv d` is continuous. -/
theorem continuous_gnomonicMinusInv (d : ℕ) [NeZero d] : Continuous (gnomonicMinusInv d) :=
  (continuous_gnomonicPlusInv d).neg

/-- `gnomonicMinusInv d` is Borel measurable. -/
theorem measurable_gnomonicMinusInv (d : ℕ) [NeZero d] : Measurable (gnomonicMinusInv d) :=
  (continuous_gnomonicMinusInv d).measurable

@[simp, grind =]
theorem gnomonic_gnomonicPlusInv (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) :
    gnomonic d (gnomonicPlusInv d z) = z := by
  have hpos := sqrt_norm_sq_add_one_pos z
  rw [gnomonic_apply, coe_gnomonicPlusInv_apply, real_inner_smul_left, inner_eLast_right,
    appendCoord_apply_last, mul_one, inv_inv, map_smul, dropLastCoord_appendCoord, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

@[simp, grind =]
theorem gnomonic_gnomonicMinusInv (d : ℕ) [NeZero d] (z : EuclideanSpace ℝ (Fin (d - 1))) :
    gnomonic d (gnomonicMinusInv d z) = z := by
  rw [gnomonicMinusInv_def, gnomonic_neg, gnomonic_gnomonicPlusInv]

@[simp]
theorem gnomonicPlusInv_gnomonic {d : ℕ} [NeZero d]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ spherePlus d) :
    gnomonicPlusInv d (gnomonic d x) = x := by
  have hc : 0 < ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ :=
    mem_spherePlus.1 hx
  set c := ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫
  have hnorm_sq : ‖gnomonic d x‖ ^ 2 + 1 = (c⁻¹) ^ 2 := by
    calc ‖gnomonic d x‖ ^ 2 + 1 = ‖gnomonic d x‖ ^ 2 + 1 ^ 2 := by norm_num
      _ = ‖appendCoord d (gnomonic d x) 1‖ ^ 2 := (norm_sq_appendCoord d (gnomonic d x) 1).symm
      _ = (c⁻¹) ^ 2 := by
        rw [appendCoord_gnomonic_one d hc.ne', norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hc.le), norm_eq_of_mem_sphere x, mul_one]
  have hsqrt : Real.sqrt (‖gnomonic d x‖ ^ 2 + 1) = c⁻¹ := by
    rw [hnorm_sq, Real.sqrt_sq (inv_nonneg.2 hc.le)]
  apply Subtype.ext
  rw [coe_gnomonicPlusInv_apply, hsqrt, inv_inv, appendCoord_gnomonic_one d hc.ne', smul_smul,
    mul_inv_cancel₀ hc.ne', one_smul]

@[simp]
theorem gnomonicMinusInv_gnomonic {d : ℕ} [NeZero d]
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ sphereMinus d) :
    gnomonicMinusInv d (gnomonic d x) = x := by
  have hnx : -x ∈ spherePlus d := neg_mem_spherePlus_iff.2 hx
  have h := gnomonicPlusInv_gnomonic hnx
  rw [gnomonic_neg] at h
  rw [gnomonicMinusInv_def, h, neg_neg]

/-- Homeomorphism between `spherePlus d` and `EuclideanSpace ℝ (Fin (d - 1))` via `gnomonic d`.
-/
noncomputable def gnomonicPlusHomeomorph (d : ℕ) [NeZero d] :
    spherePlus d ≃ₜ EuclideanSpace ℝ (Fin (d - 1)) where
  toFun x := gnomonic d x.1
  invFun z := ⟨gnomonicPlusInv d z, gnomonicPlusInv_mem_spherePlus d z⟩
  left_inv x := Subtype.ext (gnomonicPlusInv_gnomonic x.2)
  right_inv z := gnomonic_gnomonicPlusInv d z
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_gnomonic_spherePlus d)
  continuous_invFun := (continuous_gnomonicPlusInv d).subtype_mk _

@[simp]
theorem gnomonicPlusHomeomorph_apply (d : ℕ) [NeZero d] (x : spherePlus d) :
    gnomonicPlusHomeomorph d x = gnomonic d x.1 := (rfl)

@[simp]
theorem gnomonicPlusHomeomorph_symm_apply (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin (d - 1))) :
    ((gnomonicPlusHomeomorph d).symm z :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = gnomonicPlusInv d z := (rfl)

/-- Homeomorphism between `sphereMinus d` and `EuclideanSpace ℝ (Fin (d - 1))` via `gnomonic d`.
-/
noncomputable def gnomonicMinusHomeomorph (d : ℕ) [NeZero d] :
    sphereMinus d ≃ₜ EuclideanSpace ℝ (Fin (d - 1)) where
  toFun x := gnomonic d x.1
  invFun z := ⟨gnomonicMinusInv d z, gnomonicMinusInv_mem_sphereMinus d z⟩
  left_inv x := Subtype.ext (gnomonicMinusInv_gnomonic x.2)
  right_inv z := gnomonic_gnomonicMinusInv d z
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_gnomonic_sphereMinus d)
  continuous_invFun := (continuous_gnomonicMinusInv d).subtype_mk _

@[simp]
theorem gnomonicMinusHomeomorph_apply (d : ℕ) [NeZero d] (x : sphereMinus d) :
    gnomonicMinusHomeomorph d x = gnomonic d x.1 := (rfl)

@[simp]
theorem gnomonicMinusHomeomorph_symm_apply (d : ℕ) [NeZero d]
    (z : EuclideanSpace ℝ (Fin (d - 1))) :
    ((gnomonicMinusHomeomorph d).symm z :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = gnomonicMinusInv d z := (rfl)

end CoordinatesAndGnomonic

/-! ### 3. Projected Positive, Negative, and Signed Measures -/

section ProjectedMeasures

/-- Pushforward of the restriction of `P` to `spherePlus d` under `gnomonic d` (`P_+`). -/
noncomputable def gnomonicPosMeasure (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Measure (EuclideanSpace ℝ (Fin (d - 1))) :=
  (P.restrict (spherePlus d)).map (gnomonic d)

theorem gnomonicPosMeasure_def (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    gnomonicPosMeasure d P = (P.restrict (spherePlus d)).map (gnomonic d) := (rfl)

/-- Pushforward of the restriction of `P` to `sphereMinus d` under `gnomonic d` (`P_-`). -/
noncomputable def gnomonicNegMeasure (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Measure (EuclideanSpace ℝ (Fin (d - 1))) :=
  (P.restrict (sphereMinus d)).map (gnomonic d)

theorem gnomonicNegMeasure_def (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    gnomonicNegMeasure d P = (P.restrict (sphereMinus d)).map (gnomonic d) := (rfl)

scoped instance instIsFiniteMeasureGnomonicPosMeasure (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P] :
    IsFiniteMeasure (gnomonicPosMeasure d P) := by
  rw [gnomonicPosMeasure_def]; infer_instance

scoped instance instIsFiniteMeasureGnomonicNegMeasure (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P] :
    IsFiniteMeasure (gnomonicNegMeasure d P) := by
  rw [gnomonicNegMeasure_def]; infer_instance

theorem gnomonicPosMeasure_apply (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {B : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hB : MeasurableSet B) :
    gnomonicPosMeasure d P B = P {y ∈ spherePlus d | gnomonic d y ∈ B} := by
  rw [gnomonicPosMeasure_def, Measure.map_apply (measurable_gnomonic d) hB,
    Measure.restrict_apply (hB.preimage (measurable_gnomonic d)), Set.inter_comm]
  rfl

theorem gnomonicPosMeasure_real_apply (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {B : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hB : MeasurableSet B) :
    (gnomonicPosMeasure d P).real B = P.real {y ∈ spherePlus d | gnomonic d y ∈ B} := by
  simp only [measureReal_def, gnomonicPosMeasure_apply d P hB]

theorem gnomonicNegMeasure_apply (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {B : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hB : MeasurableSet B) :
    gnomonicNegMeasure d P B = P {y ∈ sphereMinus d | gnomonic d y ∈ B} := by
  rw [gnomonicNegMeasure_def, Measure.map_apply (measurable_gnomonic d) hB,
    Measure.restrict_apply (hB.preimage (measurable_gnomonic d)), Set.inter_comm]
  rfl

theorem gnomonicNegMeasure_real_apply (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    {B : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hB : MeasurableSet B) :
    (gnomonicNegMeasure d P).real B = P.real {y ∈ sphereMinus d | gnomonic d y ∈ B} := by
  simp only [measureReal_def, gnomonicNegMeasure_apply d P hB]

@[simp]
theorem gnomonicPosMeasure_real_univ (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (gnomonicPosMeasure d P).real Set.univ = P.real (spherePlus d) := by
  rw [gnomonicPosMeasure_real_apply d P MeasurableSet.univ]
  simp only [Set.mem_univ, and_true, Set.ofPred_mem_eq]

@[simp]
theorem gnomonicNegMeasure_real_univ (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (gnomonicNegMeasure d P).real Set.univ = P.real (sphereMinus d) := by
  rw [gnomonicNegMeasure_real_apply d P MeasurableSet.univ]
  simp only [Set.mem_univ, and_true, Set.ofPred_mem_eq]

/-- The gnomonic signed measure `P_± = P_+ - P_-` on `EuclideanSpace ℝ (Fin (d - 1))`. -/
noncomputable def gnomonicSignedMeasure (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P] :
    SignedMeasure (EuclideanSpace ℝ (Fin (d - 1))) :=
  (gnomonicPosMeasure d P).toSignedMeasure - (gnomonicNegMeasure d P).toSignedMeasure

theorem gnomonicSignedMeasure_def (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P] :
    gnomonicSignedMeasure d P =
      (gnomonicPosMeasure d P).toSignedMeasure -
        (gnomonicNegMeasure d P).toSignedMeasure := (rfl)

/-- Evaluation of `gnomonicSignedMeasure d P` on any Borel measurable set `B`. -/
theorem gnomonicSignedMeasure_apply (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P]
    {B : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hB : MeasurableSet B) :
    gnomonicSignedMeasure d P B =
      P.real {y ∈ spherePlus d | gnomonic d y ∈ B} -
        P.real {y ∈ sphereMinus d | gnomonic d y ∈ B} := by
  rw [gnomonicSignedMeasure_def, _root_.sub_apply,
    Measure.toSignedMeasure_apply_measurable hB, Measure.toSignedMeasure_apply_measurable hB,
    gnomonicPosMeasure_real_apply d P hB, gnomonicNegMeasure_real_apply d P hB]

end ProjectedMeasures

/-! ### 4. Origin Halfspaces and Generalized Halfspaces -/

section HalfspaceBridge

/-- The generalized halfspace `G_u ⊆ ℝ^{d-1}` corresponding to the origin halfspace `H_{0,u}`
intersected with the tangent hyperplane `gnomonicPlane d`. -/
noncomputable def gnomonicHalfspace (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {z | 0 ≤ ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫}

theorem gnomonicHalfspace_def (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gnomonicHalfspace d u =
      {z | 0 ≤ ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫} := (rfl)

@[simp, grind =]
theorem mem_gnomonicHalfspace {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {z : EuclideanSpace ℝ (Fin (d - 1))} :
    z ∈ gnomonicHalfspace d u ↔ 0 ≤ ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫ :=
  Iff.rfl

/-- Explicit inner-product inequality characterizing `gnomonicHalfspace d u` in `ℝ^{d-1}`. -/
theorem mem_gnomonicHalfspace_iff {d : ℕ} [NeZero d]
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {z : EuclideanSpace ℝ (Fin (d - 1))} :
    z ∈ gnomonicHalfspace d u ↔
      -⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ ≤
        ⟪z, dropLastCoord d (u : EuclideanSpace ℝ (Fin d))⟫ := by
  rw [mem_gnomonicHalfspace, inner_appendCoord_one_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every `gnomonicHalfspace d u` is closed in `EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem isClosed_gnomonicHalfspace (d : ℕ) [NeZero d]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsClosed (gnomonicHalfspace d u) := by
  have heq : gnomonicHalfspace d u =
      {z : EuclideanSpace ℝ (Fin (d - 1)) |
        -⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ ≤
          ⟪z, dropLastCoord d (u : EuclideanSpace ℝ (Fin d))⟫} := by
    ext z; exact mem_gnomonicHalfspace_iff
  rw [heq]
  exact isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- Every `gnomonicHalfspace d u` is Borel measurable. -/
theorem measurableSet_gnomonicHalfspace (d : ℕ) [NeZero d]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    MeasurableSet (gnomonicHalfspace d u) :=
  (isClosed_gnomonicHalfspace d u).measurableSet

/-- Every `gnomonicHalfspace d u` is a generalized halfspace in `EuclideanSpace ℝ (Fin (d - 1))`.
-/
theorem isGeneralizedHalfspace_gnomonicHalfspace (d : ℕ) [NeZero d]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Metric.IsGeneralizedHalfspace (gnomonicHalfspace d u) := by
  rw [Metric.isGeneralizedHalfspace_iff_exists_inner_le]
  refine ⟨dropLastCoord d (u : EuclideanSpace ℝ (Fin d)),
    -⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫, ?_⟩
  ext z; exact mem_gnomonicHalfspace_iff

@[simp]
theorem gnomonicHalfspace_eLast (d : ℕ) [NeZero d] :
    gnomonicHalfspace d (eLast d) = Set.univ := by
  ext z; simp [inner_eLast_right]

@[simp]
theorem gnomonicHalfspace_neg_eLast (d : ℕ) [NeZero d] :
    gnomonicHalfspace d (-eLast d) = ∅ := by
  ext z; simp [coe_neg_sphere, inner_neg_right, inner_eLast_right]

private lemma dropLastCoord_ne_zero_of_ne_eLast {d : ℕ} [NeZero d]
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hne : u ≠ eLast d)
    (hne_neg : u ≠ -eLast d) :
    dropLastCoord d (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
  intro h0
  have hsq : ⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ ^ 2 = 1 := by
    have h1 := norm_sq_eq_norm_sq_dropLastCoord_add d (u : EuclideanSpace ℝ (Fin d))
    rw [norm_eq_of_mem_sphere u, one_pow, h0, norm_zero, sq, zero_mul, zero_add] at h1
    exact h1.symm
  rcases sq_eq_one_iff.1 hsq with hpos | hneg
  · apply hne; apply Subtype.ext
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere u)
      (norm_eq_of_mem_sphere (eLast d))).1 hpos
  · apply hne_neg; apply Subtype.ext; rw [coe_neg_sphere]
    have hnorm : ‖-(eLast d : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      rw [norm_neg, norm_eq_of_mem_sphere (eLast d)]
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere u) hnorm).1
      (by rw [inner_neg_right, hneg, neg_neg])

/-- For `u ∉ {eLast d, -eLast d}`, `gnomonicHalfspace d u` is a proper closed halfspace. -/
theorem gnomonicHalfspace_eq_closedHalfspace {d : ℕ} [NeZero d]
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hne : u ≠ eLast d)
    (hne_neg : u ≠ -eLast d) :
    ∃ (y : EuclideanSpace ℝ (Fin (d - 1)))
      (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1),
      gnomonicHalfspace d u = Metric.closedHalfspace y (v : EuclideanSpace ℝ (Fin (d - 1))) := by
  set w := dropLastCoord d (u : EuclideanSpace ℝ (Fin d))
  have hw0 : w ≠ 0 := dropLastCoord_ne_zero_of_ne_eLast hne hne_neg
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 :=
    ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le), inv_mul_cancel₀ hwn.ne'])⟩
  let y : EuclideanSpace ℝ (Fin (d - 1)) :=
    (-⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ / ‖w‖) •
      (v : EuclideanSpace ℝ (Fin (d - 1)))
  refine ⟨y, v, ?_⟩
  ext z
  rw [mem_gnomonicHalfspace_iff, Metric.mem_closedHalfspace]
  have hy : ⟪y, (v : EuclideanSpace ℝ (Fin (d - 1)))⟫ =
      -⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ / ‖w‖ := by
    simp only [y, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v,
      one_pow, mul_one]
  have hz : ⟪z, (v : EuclideanSpace ℝ (Fin (d - 1)))⟫ = ‖w‖⁻¹ * ⟪z, w⟫ := by
    simp only [v, real_inner_smul_right]
  rw [hy, hz, div_eq_inv_mul]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.2 hwn.le),
    fun h ↦ le_of_mul_le_mul_left h (inv_pos.2 hwn)⟩

/-- The topological interior of `gnomonicHalfspace d u` is `{z | 0 < ⟪appendCoord d z 1, u⟫}`.
-/
theorem interior_gnomonicHalfspace (d : ℕ) [NeZero d]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    interior (gnomonicHalfspace d u) =
      {z | 0 < ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫} := by
  by_cases hw : dropLastCoord d (u : EuclideanSpace ℝ (Fin d)) = 0
  · have hsq :
        ⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ ^ 2 = 1 := by
      have h1 := norm_sq_eq_norm_sq_dropLastCoord_add d (u : EuclideanSpace ℝ (Fin d))
      rw [norm_eq_of_mem_sphere u, one_pow, hw, norm_zero, sq, zero_mul, zero_add] at h1
      exact h1.symm
    rcases sq_eq_one_iff.1 hsq with hpos | hneg
    · have hue : u = eLast d := Subtype.ext <|
        (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere u)
          (norm_eq_of_mem_sphere (eLast d))).1 hpos
      subst hue; ext z; simp [inner_eLast_right]
    · have hue : u = -eLast d := Subtype.ext <| by
        rw [coe_neg_sphere]
        have hnorm : ‖-(eLast d : EuclideanSpace ℝ (Fin d))‖ = 1 := by
          rw [norm_neg, norm_eq_of_mem_sphere (eLast d)]
        exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere u) hnorm).1
          (by rw [inner_neg_right, hneg, neg_neg])
      subst hue; ext z; simp [coe_neg_sphere, inner_neg_right, inner_eLast_right]
  · set w := dropLastCoord d (u : EuclideanSpace ℝ (Fin d))
    have hwn_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦
        ⟪z, w⟫ + ⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ :=
      (continuous_id.inner continuous_const).add continuous_const
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d - 1)) |
        0 < ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫} := by
      have heq : {z : EuclideanSpace ℝ (Fin (d - 1)) |
          0 < ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫} =
          {z | 0 < ⟪z, w⟫ +
            ⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫} := by
        ext z; simp only [Set.mem_ofPred_eq, inner_appendCoord_one_left, w]
      rw [heq]; exact isOpen_lt continuous_const hcont
    refine Set.Subset.antisymm (fun z hz ↦ ?_)
      (interior_maximal (fun _ hz ↦ mem_gnomonicHalfspace.2 (le_of_lt hz)) hopen)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set t : ℝ := ε / (2 * ‖w‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hwn)
    have hdist : dist (z - t • w) z < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖w‖ = ε / 2 := by dsimp only [t]; field_simp
        _ < ε := half_lt_self hε
    have hmem := mem_gnomonicHalfspace.1 (interior_subset (hball hdist))
    rw [inner_appendCoord_one_left] at hmem
    rw [Set.mem_ofPred_eq, inner_appendCoord_one_left]
    have hsub : ⟪z - t • w, w⟫ = ⟪z, w⟫ - t * ‖w‖ ^ 2 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hsub] at hmem
    have htw : 0 < t * ‖w‖ ^ 2 := mul_pos ht_pos hwn_sq
    change 0 < ⟪z, w⟫ + ⟪(u : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫
    linarith

/-- Complement of `interior (gnomonicHalfspace d u)` is `gnomonicHalfspace d (-u)`. -/
theorem compl_interior_gnomonicHalfspace (d : ℕ) [NeZero d]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (interior (gnomonicHalfspace d u))ᶜ = gnomonicHalfspace d (-u) := by
  ext z
  rw [Set.mem_compl_iff, interior_gnomonicHalfspace, mem_gnomonicHalfspace, Set.mem_ofPred_eq,
    coe_neg_sphere, inner_neg_right, not_lt, Left.nonneg_neg_iff]

/-- Frontier of `gnomonicHalfspace d u` is `{z | ⟪appendCoord d z 1, u⟫ = 0}`. -/
theorem frontier_gnomonicHalfspace (d : ℕ) [NeZero d]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    frontier (gnomonicHalfspace d u) =
      {z | ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫ = 0} := by
  rw [(isClosed_gnomonicHalfspace d u).frontier_eq, interior_gnomonicHalfspace]
  ext z
  simp only [Set.mem_sdiff, mem_gnomonicHalfspace, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every generalized halfspace in `EuclideanSpace ℝ (Fin (d - 1))` arises as
`gnomonicHalfspace d u` for some `u` on the unit sphere in `ℝ^d`. -/
theorem exists_gnomonicHalfspace_eq_of_isGeneralizedHalfspace {d : ℕ} [NeZero d]
    {H : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hH : Metric.IsGeneralizedHalfspace H) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, gnomonicHalfspace d u = H := by
  rcases Metric.isGeneralizedHalfspace_iff.1 hH with rfl | rfl | ⟨y, v, rfl⟩
  · exact ⟨-eLast d, gnomonicHalfspace_neg_eLast d⟩
  · exact ⟨eLast d, gnomonicHalfspace_eLast d⟩
  · let w : EuclideanSpace ℝ (Fin d) :=
      appendCoord d (v : EuclideanSpace ℝ (Fin (d - 1)))
        (-⟪y, (v : EuclideanSpace ℝ (Fin (d - 1)))⟫)
    have hwn_sq : 1 ≤ ‖w‖ ^ 2 := by
      dsimp only [w]
      rw [norm_sq_appendCoord, norm_eq_of_mem_sphere v, one_pow]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hwn_sq; linarith
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le), inv_mul_cancel₀ hwn.ne'])⟩
    refine ⟨u, ?_⟩
    ext z
    rw [mem_gnomonicHalfspace, Metric.mem_closedHalfspace]
    have hu : ⟪appendCoord d z 1, (u : EuclideanSpace ℝ (Fin d))⟫ =
        ‖w‖⁻¹ * (⟪z, (v : EuclideanSpace ℝ (Fin (d - 1)))⟫ -
          ⟪y, (v : EuclideanSpace ℝ (Fin (d - 1)))⟫) := by
      change ⟪appendCoord d z 1, ‖w‖⁻¹ • w⟫ = _
      rw [real_inner_smul_right]
      congr 1
      dsimp only [w]
      rw [inner_appendCoord, one_mul, sub_eq_add_neg]
    rw [hu, mul_nonneg_iff_of_pos_left (inv_pos.2 hwn), sub_nonneg]

/-- Equivalence between `gnomonic d x ∈ gnomonicHalfspace d u` and
`x ∈ Metric.closedHemisphere u` for `x ∈ spherePlus d`. -/
theorem gnomonic_mem_gnomonicHalfspace_of_mem_spherePlus {d : ℕ} [NeZero d]
    {u x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ spherePlus d) :
    gnomonic d x ∈ gnomonicHalfspace d u ↔
      x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) := by
  have hc : 0 < ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ :=
    mem_spherePlus.1 hx
  rw [mem_gnomonicHalfspace, Metric.mem_closedHemisphere, appendCoord_gnomonic_one d hc.ne',
    real_inner_smul_left, mul_nonneg_iff_of_pos_left (inv_pos.2 hc)]

/-- Equivalence between `gnomonic d x ∈ gnomonicHalfspace d (-u)` and
`x ∈ Metric.closedHemisphere u` for `x ∈ sphereMinus d`. -/
theorem gnomonic_mem_gnomonicHalfspace_neg_of_mem_sphereMinus {d : ℕ} [NeZero d]
    {u x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ sphereMinus d) :
    gnomonic d x ∈ gnomonicHalfspace d (-u) ↔
      x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) := by
  have hc : ⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ < 0 :=
    mem_sphereMinus.1 hx
  have hneg : 0 < -⟪(x : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫⁻¹ :=
    neg_pos.2 (inv_lt_zero.2 hc)
  rw [mem_gnomonicHalfspace, Metric.mem_closedHemisphere, appendCoord_gnomonic_one d hc.ne,
    coe_neg_sphere, inner_neg_right, real_inner_smul_left, ← neg_mul,
    mul_nonneg_iff_of_pos_left hneg]

/-- The `gnomonicNegMeasure d P`-mass of `frontier (gnomonicHalfspace d u)` equals
`P (TauCeti.sphereEquator u ∩ sphereMinus d)`. -/
theorem gnomonicNegMeasure_frontier_gnomonicHalfspace (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gnomonicNegMeasure d P (frontier (gnomonicHalfspace d u)) =
      P (TauCeti.sphereEquator (u : EuclideanSpace ℝ (Fin d)) ∩ sphereMinus d) := by
  rw [gnomonicNegMeasure_apply d P isClosed_frontier.measurableSet]
  congr 1; ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, TauCeti.mem_sphereEquator,
    frontier_gnomonicHalfspace]
  refine ⟨fun ⟨hy, hfr⟩ ↦ ⟨?_, hy⟩, fun ⟨hyu, hy⟩ ↦ ⟨hy, ?_⟩⟩
  · have hc : ⟪(y : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ < 0 :=
      mem_sphereMinus.1 hy
    rw [appendCoord_gnomonic_one d hc.ne, real_inner_smul_left, mul_eq_zero] at hfr
    exact hfr.resolve_left (inv_ne_zero hc.ne)
  · have hc : ⟪(y : EuclideanSpace ℝ (Fin d)), (eLast d : EuclideanSpace ℝ (Fin d))⟫ < 0 :=
      mem_sphereMinus.1 hy
    rw [appendCoord_gnomonic_one d hc.ne, real_inner_smul_left, hyu, mul_zero]

/-- Decomposition of `P.real (Metric.closedHemisphere u)` into `P_+ (G_u) + P_- (G_{-u})` when
`P (sphereZero d) = 0`. -/
theorem measureReal_closedHemisphere_eq_gnomonic {d : ℕ} [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P]
    (hzero : P (sphereZero d) = 0) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    P.real (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))) =
      (gnomonicPosMeasure d P).real (gnomonicHalfspace d u) +
        (gnomonicNegMeasure d P).real (gnomonicHalfspace d (-u)) := by
  have hH_meas : MeasurableSet (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))) :=
    (Metric.isClosed_closedHemisphere _).measurableSet
  have hzero_inter :
      P.real (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereZero d) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null Set.inter_subset_right hzero
  have hsplit :
      Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) =
        (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ spherePlus d) ∪
          (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereMinus d) ∪
          (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereZero d) := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
      spherePlus_union_sphereMinus_union_sphereZero, Set.inter_univ]
  have hdisj₁ :
      Disjoint (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ spherePlus d)
        (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereMinus d) :=
    (disjoint_spherePlus_sphereMinus d).mono Set.inter_subset_right Set.inter_subset_right
  have hdisj₂ :
      Disjoint
        ((Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ spherePlus d) ∪
          (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereMinus d))
        (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereZero d) :=
    Disjoint.union_left
      ((disjoint_spherePlus_sphereZero d).mono Set.inter_subset_right Set.inter_subset_right)
      ((disjoint_sphereMinus_sphereZero d).mono Set.inter_subset_right Set.inter_subset_right)
  have hp_eq :
      Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ spherePlus d =
        {y ∈ spherePlus d | gnomonic d y ∈ gnomonicHalfspace d u} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hyu, hy⟩ ↦ ⟨hy, (gnomonic_mem_gnomonicHalfspace_of_mem_spherePlus hy).2 hyu⟩,
      fun ⟨hy, hyg⟩ ↦ ⟨(gnomonic_mem_gnomonicHalfspace_of_mem_spherePlus hy).1 hyg, hy⟩⟩
  have hm_eq :
      Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) ∩ sphereMinus d =
        {y ∈ sphereMinus d | gnomonic d y ∈ gnomonicHalfspace d (-u)} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hyu, hy⟩ ↦ ⟨hy, (gnomonic_mem_gnomonicHalfspace_neg_of_mem_sphereMinus hy).2 hyu⟩,
      fun ⟨hy, hyg⟩ ↦ ⟨(gnomonic_mem_gnomonicHalfspace_neg_of_mem_sphereMinus hy).1 hyg, hy⟩⟩
  rw [hsplit, measureReal_union hdisj₂ (hH_meas.inter (measurableSet_sphereZero d)),
    hzero_inter, add_zero, measureReal_union hdisj₁ (hH_meas.inter (measurableSet_sphereMinus d)),
    hp_eq, hm_eq, gnomonicPosMeasure_real_apply d P (measurableSet_gnomonicHalfspace d u),
    gnomonicNegMeasure_real_apply d P (measurableSet_gnomonicHalfspace d (-u))]

/-- Signed-difference formula for `P.real (Metric.closedHemisphere u)` in terms of `G_u` and
`interior G_u` when `P (sphereZero d) = 0`. -/
theorem measureReal_closedHemisphere_eq_gnomonic_sub {d : ℕ} [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P]
    (hzero : P (sphereZero d) = 0) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    P.real (Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))) =
      P.real (sphereMinus d) +
        ((gnomonicPosMeasure d P).real (gnomonicHalfspace d u) -
          (gnomonicNegMeasure d P).real (interior (gnomonicHalfspace d u))) := by
  have hcompl := measureReal_add_measureReal_compl
    (μ := gnomonicNegMeasure d P) isOpen_interior.measurableSet
    (s := interior (gnomonicHalfspace d u))
  rw [compl_interior_gnomonicHalfspace, gnomonicNegMeasure_real_univ] at hcompl
  rw [measureReal_closedHemisphere_eq_gnomonic P hzero u]
  linarith

end HalfspaceBridge

/-! ### 5. Theorem 1: Gnomonic Representation of Angular Halfspace Depth -/

section MainTheorems

/-- Gnomonic representation of `angularHalfspaceDepth` over generalized halfspaces in `ℝ^{d-1}`,
valid for all `d ≥ 1` (`[NeZero d]`) whenever `P (sphereZero d) = 0` and `x ∈ spherePlus d`. -/
theorem angularHalfspaceDepth_eq_gnomonic_generalizedHalfspace
    (d : ℕ) [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P]
    (hzero : P (sphereZero d) = 0)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ spherePlus d) :
    ProbabilityTheory.angularHalfspaceDepth P x =
      P.real (sphereMinus d) +
        ⨅ H : {H : Set (EuclideanSpace ℝ (Fin (d - 1))) //
          Metric.IsGeneralizedHalfspace H ∧ gnomonic d x ∈ H},
          ((gnomonicPosMeasure d P).real H.1 -
            (gnomonicNegMeasure d P).real (interior H.1)) := by
  let f : Set (EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
    fun H ↦ (gnomonicPosMeasure d P).real H - (gnomonicNegMeasure d P).real (interior H)
  have hne_u : Nonempty {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 //
      x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))} :=
    ⟨⟨eLast d, Metric.mem_closedHemisphere.2 (mem_spherePlus.1 hx).le⟩⟩
  have hne_H : Nonempty {H : Set (EuclideanSpace ℝ (Fin (d - 1))) //
      Metric.IsGeneralizedHalfspace H ∧ gnomonic d x ∈ H} :=
    ⟨⟨Set.univ, Metric.isGeneralizedHalfspace_iff.2 (Or.inr (Or.inl rfl)), Set.mem_univ _⟩⟩
  have hbdd_u : BddBelow (Set.range fun u :
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 //
        x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d))} ↦
      P.real (Metric.closedHemisphere (u.1 : EuclideanSpace ℝ (Fin d)))) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  have hbdd_H : BddBelow (Set.range fun H :
      {H : Set (EuclideanSpace ℝ (Fin (d - 1))) //
        Metric.IsGeneralizedHalfspace H ∧ gnomonic d x ∈ H} ↦ f H.1) := by
    refine ⟨-(gnomonicNegMeasure d P).real Set.univ, Set.forall_mem_range.2 fun H ↦ ?_⟩
    have hpos : 0 ≤ (gnomonicPosMeasure d P).real H.1 := measureReal_nonneg
    have hneg : (gnomonicNegMeasure d P).real (interior H.1) ≤
        (gnomonicNegMeasure d P).real Set.univ := measureReal_mono (Set.subset_univ _)
    change -(gnomonicNegMeasure d P).real Set.univ ≤
      (gnomonicPosMeasure d P).real H.1 - (gnomonicNegMeasure d P).real (interior H.1)
    linarith
  rw [ProbabilityTheory.angularHalfspaceDepth_def]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add']
    refine le_ciInf fun H ↦ ?_
    obtain ⟨u, hu_eq⟩ := exists_gnomonicHalfspace_eq_of_isGeneralizedHalfspace H.2.1
    have hxu : x ∈ Metric.closedHemisphere (u : EuclideanSpace ℝ (Fin d)) :=
      (gnomonic_mem_gnomonicHalfspace_of_mem_spherePlus hx).1 (hu_eq.symm ▸ H.2.2)
    have hle := ciInf_le hbdd_u ⟨u, hxu⟩
    have heq := measureReal_closedHemisphere_eq_gnomonic_sub P hzero u
    dsimp only at hle ⊢
    rw [hu_eq] at heq
    linarith
  · refine le_ciInf fun u ↦ ?_
    have hmem : gnomonic d x ∈ gnomonicHalfspace d u.1 :=
      (gnomonic_mem_gnomonicHalfspace_of_mem_spherePlus hx).2 u.2
    have hle := ciInf_le hbdd_H
      ⟨gnomonicHalfspace d u.1, isGeneralizedHalfspace_gnomonicHalfspace d u.1, hmem⟩
    have heq := measureReal_closedHemisphere_eq_gnomonic_sub P hzero u.1
    dsimp only at hle ⊢
    linarith

/-- Gnomonic representation of `angularHalfspaceDepth` via `signedHalfspaceDepth` in
`EuclideanSpace ℝ (Fin (d - 1))` for `2 ≤ d` under southern-equator smoothness. -/
theorem angularHalfspaceDepth_eq_gnomonic_signedHalfspaceDepth
    (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure P]
    (hzero : P (sphereZero d) = 0)
    (hsmooth : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      P (TauCeti.sphereEquator (u : EuclideanSpace ℝ (Fin d)) ∩ sphereMinus d) = 0)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hx : x ∈ spherePlus d) :
    ProbabilityTheory.angularHalfspaceDepth P x =
      P.real (sphereMinus d) +
        ProbabilityTheory.signedHalfspaceDepth (gnomonicSignedMeasure d P) (gnomonic d x) := by
  rw [angularHalfspaceDepth_eq_gnomonic_generalizedHalfspace d P hzero hx,
    ProbabilityTheory.signedHalfspaceDepth_def]
  congr 1
  have hval : ∀ H : Set (EuclideanSpace ℝ (Fin (d - 1))), Metric.IsGeneralizedHalfspace H →
      (gnomonicPosMeasure d P).real H - (gnomonicNegMeasure d P).real (interior H) =
        gnomonicSignedMeasure d P H := by
    intro H hH
    obtain ⟨u, rfl⟩ := exists_gnomonicHalfspace_eq_of_isGeneralizedHalfspace hH
    have hmeas : MeasurableSet (gnomonicHalfspace d u) := measurableSet_gnomonicHalfspace d u
    have hfr0 : gnomonicNegMeasure d P (frontier (gnomonicHalfspace d u)) = 0 := by
      rw [gnomonicNegMeasure_frontier_gnomonicHalfspace]; exact hsmooth u
    have hsdiff0 : (gnomonicNegMeasure d P).real
        (gnomonicHalfspace d u \ interior (gnomonicHalfspace d u)) = 0 := by
      rw [← (isClosed_gnomonicHalfspace d u).frontier_eq, measureReal_eq_zero_iff]
      exact hfr0
    have hneg_eq : (gnomonicNegMeasure d P).real (interior (gnomonicHalfspace d u)) =
        (gnomonicNegMeasure d P).real (gnomonicHalfspace d u) := by
      have hdiff := measureReal_sdiff (μ := gnomonicNegMeasure d P)
        (s₁ := gnomonicHalfspace d u) (s₂ := interior (gnomonicHalfspace d u))
        interior_subset isOpen_interior.measurableSet
      rw [hsdiff0] at hdiff
      linarith
    rw [hneg_eq, gnomonicSignedMeasure_apply d P hmeas, gnomonicPosMeasure_real_apply d P hmeas,
      gnomonicNegMeasure_real_apply d P hmeas]
  have hne_H : Nonempty {H : Set (EuclideanSpace ℝ (Fin (d - 1))) //
      Metric.IsGeneralizedHalfspace H ∧ gnomonic d x ∈ H} :=
    ⟨⟨Set.univ, Metric.isGeneralizedHalfspace_iff.2 (Or.inr (Or.inl rfl)), Set.mem_univ _⟩⟩
  have hbdd_H : BddBelow (Set.range fun H :
      {H : Set (EuclideanSpace ℝ (Fin (d - 1))) //
        Metric.IsGeneralizedHalfspace H ∧ gnomonic d x ∈ H} ↦
      (gnomonicPosMeasure d P).real H.1 - (gnomonicNegMeasure d P).real (interior H.1)) := by
    refine ⟨-(gnomonicNegMeasure d P).real Set.univ, Set.forall_mem_range.2 fun H ↦ ?_⟩
    have hpos : 0 ≤ (gnomonicPosMeasure d P).real H.1 := measureReal_nonneg
    have hneg : (gnomonicNegMeasure d P).real (interior H.1) ≤
        (gnomonicNegMeasure d P).real Set.univ := measureReal_mono (Set.subset_univ _)
    linarith
  have hbdd_S := ProbabilityTheory.signedHalfspaceDepth_bddBelow
    (gnomonicSignedMeasure d P) (gnomonic d x)
  have hd_sub : 0 < d - 1 := by omega
  let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 :=
    ⟨EuclideanSpace.single ⟨0, hd_sub⟩ 1, by simp⟩
  have hne_S : Nonempty {H : Set (EuclideanSpace ℝ (Fin (d - 1))) //
      (∃ y : EuclideanSpace ℝ (Fin (d - 1)),
        ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          H = Metric.closedHalfspace y (v : EuclideanSpace ℝ (Fin (d - 1)))) ∧
      gnomonic d x ∈ H} :=
    ⟨⟨Metric.closedHalfspace (gnomonic d x) (v₀ : EuclideanSpace ℝ (Fin (d - 1))),
      ⟨gnomonic d x, v₀, rfl⟩, Metric.mem_closedHalfspace.2 le_rfl⟩⟩
  refine le_antisymm (le_ciInf fun H ↦ ?_) (le_ciInf fun H ↦ ?_)
  · obtain ⟨⟨y, v, heq⟩, hxH⟩ := H.2
    have hgen : Metric.IsGeneralizedHalfspace H.1 :=
      Metric.isGeneralizedHalfspace_iff.2 (Or.inr (Or.inr ⟨y, v, heq⟩))
    rw [← hval H.1 hgen]
    exact ciInf_le hbdd_H ⟨H.1, hgen, hxH⟩
  · rw [hval H.1 H.2.1]
    rcases Metric.isGeneralizedHalfspace_iff.1 H.2.1 with h_eq | h_eq | ⟨y, v, heq⟩
    · exact absurd (h_eq ▸ H.2.2) (Set.notMem_empty _)
    · rw [h_eq]
      let u₀ : EuclideanSpace ℝ (Fin (d - 1)) := (v₀ : EuclideanSpace ℝ (Fin (d - 1)))
      let H_seq : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1))) := fun n ↦
        Metric.closedHalfspace (gnomonic d x - (n : ℝ) • u₀) u₀
      have hu₀_norm : ‖u₀‖ = 1 := norm_eq_of_mem_sphere v₀
      have hH_mem : ∀ n : ℕ, gnomonic d x ∈ H_seq n := fun n ↦ by
        rw [Metric.mem_closedHalfspace, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hH_mono : Monotone H_seq := fun m n hmn z hz ↦ by
        rw [Metric.mem_closedHalfspace, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one] at hz ⊢
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
        linarith
      have hH_meas : ∀ n : ℕ, MeasurableSet (H_seq n) := fun n ↦ by
        have heq : H_seq n =
            {z | ⟪gnomonic d x - (n : ℝ) • u₀, u₀⟫ ≤ ⟪z, u₀⟫} :=
          Metric.closedHalfspace_def _ _
        rw [heq]
        exact (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
      have hH_union : (⋃ n : ℕ, H_seq n) = Set.univ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge ⟪gnomonic d x - z, u₀⟫
        refine ⟨n, ?_⟩
        rw [Metric.mem_closedHalfspace, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]
        rw [inner_sub_left] at hn
        linarith
      have htend : Tendsto (fun n ↦ gnomonicSignedMeasure d P (H_seq n)) atTop
          (𝓝 (gnomonicSignedMeasure d P Set.univ)) := by
        rw [← hH_union]
        exact VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat hH_mono hH_meas
      have hle_seq : ∀ n : ℕ,
          (⨅ G : {G : Set (EuclideanSpace ℝ (Fin (d - 1))) //
            (∃ y : EuclideanSpace ℝ (Fin (d - 1)),
              ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
                G = Metric.closedHalfspace y (v : EuclideanSpace ℝ (Fin (d - 1)))) ∧
            gnomonic d x ∈ G}, gnomonicSignedMeasure d P G.1) ≤
            gnomonicSignedMeasure d P (H_seq n) := fun n ↦
        ciInf_le hbdd_S ⟨H_seq n, ⟨_, v₀, rfl⟩, hH_mem n⟩
      exact ge_of_tendsto htend (Eventually.of_forall hle_seq)
    · exact ciInf_le hbdd_S ⟨H.1, ⟨y, v, heq⟩, H.2.2⟩

/-- In dimension `d = 1`, the target unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 - 1))) 1` is empty. -/
theorem isEmpty_sphere_euclideanFinZero :
    IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 - 1))) 1) :=
  ⟨fun v ↦ by
    have hv0 : (v : EuclideanSpace ℝ (Fin (1 - 1))) = 0 := by
      ext i; exact absurd i.2 (Nat.not_lt_zero i.1)
    have h1 := norm_eq_of_mem_sphere v
    simp [hv0] at h1⟩

/-- In dimension `d = 1`, there are no proper closed halfspaces with a unit normal in `ℝ^0`,
so the infimum defining ordinary signed halfspace depth `hD(ξ(x); P_±)` is taken over an empty
index set (unlike the generalized-halfspace formula over `∅` and `ℝ^{d-1}`, which holds for all
`d ≥ 1`). -/
theorem isEmpty_closedHalfspace_subtype_dimOne (z : EuclideanSpace ℝ (Fin (1 - 1))) :
    IsEmpty {H : Set (EuclideanSpace ℝ (Fin (1 - 1))) //
      (∃ y : EuclideanSpace ℝ (Fin (1 - 1)),
        ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 - 1))) 1,
          H = Metric.closedHalfspace y (v : EuclideanSpace ℝ (Fin (1 - 1)))) ∧ z ∈ H} :=
  ⟨fun H ↦ isEmpty_sphere_euclideanFinZero.false H.2.1.choose_spec.choose⟩

end MainTheorems

end Papers.arxiv_2402_08285
