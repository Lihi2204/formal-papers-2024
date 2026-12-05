module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 50th Annual USA
   Mathematical Olympiad", arXiv:2406.09518 (v1), https://arxiv.org/abs/2406.09518. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Problem 2: Alternating Walks in a Planar Cubic Park (USAMO 2021)

This module formalizes Problem 2 (proposed by Zoran Sunic) from Bela Bajnok's
*Report on the 50th Annual USA Mathematical Olympiad* (`arXiv:2406.09518v1`, Section "Problem 2").

## Problem Statement

A planar park consists of junctions and trails in the Euclidean plane such that:
- each trail joins two distinct junctions,
- each junction is the endpoint of exactly three trails,
- trails intersect only at their endpoints, and
- no two trails join the same pair of junctions.

A visitor starts at a junction, walks along an incident trail, turns left at its end, turns
right at the next junction, and continues alternating left and right turns until returning to
the starting junction. The maximum number of times she can enter any junction during her walk
is **3**.

## Main Results

- `CubicRotationSystem` & `PlanarStraightLineCubicPark`: combinatorial rotation systems on
  3-regular simple graphs and the geometric bridge from non-crossing straight-line planar
  embeddings in `EuclideanSpace ℝ (Fin 2)` via counterclockwise ray angles (`Complex.arg`).
- `turnDart_injective` & `turnDart_symm_of_turnDart_flip`: reversibility of same-direction and
  opposite-direction alternating steps.
- `edge_traversal_card_le_two`: no trail is traversed more than twice during the walk.
- `usamo2021_problem2_upper_bound`: every junction is entered at most `3` times.
- `usamo2021_problem2_achievable`: explicit 10-junction straight-line planar park and 16-step
  closed alternating walk entering junction `A` (`0 : Fin 10`) exactly `3` times.

All declarations live in `namespace Papers.«arxiv-2406.09518»` under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2406_09518

open SimpleGraph

/-! ### Turns and Combinatorial Planar Cubic Parks -/

/-- Direction of turn at a junction along an alternating walk. -/
inductive Turn where
  | left
  | right
  deriving DecidableEq, Repr

/-- Opposite turn direction (`left ↔ right`). -/
def Turn.flip : Turn → Turn
  | .left => .right
  | .right => .left

@[simp]
theorem Turn.flip_left : Turn.left.flip = .right := rfl

@[simp]
theorem Turn.flip_right : Turn.right.flip = .left := rfl

@[simp]
theorem Turn.flip_flip (t : Turn) : t.flip.flip = t := by
  cases t <;> rfl

theorem Turn.flip_injective : Function.Injective Turn.flip := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- A combinatorial rotation system on a 3-regular simple graph `G`: at every junction `v`,
`rot v` specifies the cyclic counterclockwise ordering (a 3-cycle) of the three incident
trails. -/
structure CubicRotationSystem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Each junction is the endpoint of exactly three trails. -/
  isRegular : G.IsRegularOfDegree 3
  /-- Cyclic counterclockwise permutation of the three trails incident to each junction. -/
  rot : ∀ v : V, Equiv.Perm (G.neighborSet v)
  /-- At every junction, `rot v` is a single 3-cycle on the three incident trails. -/
  isThreeCycle : ∀ v : V, (rot v).IsThreeCycle

section RotationSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem CubicRotationSystem.card_neighborSet (R : CubicRotationSystem G) (v : V) :
    Fintype.card (G.neighborSet v) = 3 := by
  rw [G.card_neighborSet_eq_degree, R.isRegular v]

theorem CubicRotationSystem.rot_ne_self (R : CubicRotationSystem G) (v : V)
    (x : G.neighborSet v) : R.rot v x ≠ x := by
  intro hx
  have hnotmem : x ∉ (R.rot v).support := by
    rw [Equiv.Perm.mem_support, not_not]
    exact hx
  have hsub : (R.rot v).support ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun huniv ↦ hnotmem (huniv (Finset.mem_univ x))⟩
  have hlt := Finset.card_lt_card hsub
  rw [(R.isThreeCycle v).card_support, Finset.card_univ, R.card_neighborSet v] at hlt
  omega

theorem CubicRotationSystem.rot_symm_ne_self (R : CubicRotationSystem G) (v : V)
    (x : G.neighborSet v) : (R.rot v).symm x ≠ x := by
  intro hx
  exact R.rot_ne_self v x ((R.rot v).symm_apply_eq.mp hx).symm

/-- Given a dart `d` arriving at `d.snd` from `d.fst`, `turnDart R t d` is the outgoing dart
from `d.snd` obtained by turning `t` (`left` = first edge clockwise from incoming backward ray,
i.e. `(R.rot d.snd).symm`; `right` = first edge counterclockwise, i.e. `R.rot d.snd`). -/
def turnDart (R : CubicRotationSystem G) (t : Turn) (d : G.Dart) : G.Dart :=
  let back : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
  let next : G.neighborSet d.snd := match t with
    | .left => (R.rot d.snd).symm back
    | .right => R.rot d.snd back
  G.dartOfNeighborSet d.snd next

@[simp]
theorem turnDart_fst (R : CubicRotationSystem G) (t : Turn) (d : G.Dart) :
    (turnDart R t d).fst = d.snd :=
  rfl

theorem turnDart_ne_symm (R : CubicRotationSystem G) (t : Turn) (d : G.Dart) :
    turnDart R t d ≠ d.symm := by
  intro h
  have hsnd : (turnDart R t d).snd = d.fst := congrArg (fun x : G.Dart ↦ x.snd) h
  cases t with
  | left => exact R.rot_symm_ne_self d.snd ⟨d.fst, d.adj.symm⟩ (Subtype.ext hsnd)
  | right => exact R.rot_ne_self d.snd ⟨d.fst, d.adj.symm⟩ (Subtype.ext hsnd)

/-- Same-direction step backward (Bajnok, p. 63): if two darts `d₁, d₂` yield the same dart
after making the same turn `t`, then `d₁ = d₂`. -/
theorem turnDart_injective (R : CubicRotationSystem G) (t : Turn) :
    Function.Injective (turnDart R t) := by
  intro d₁ d₂ h
  have hv : d₁.snd = d₂.snd := congrArg (fun x : G.Dart ↦ x.fst) h
  obtain ⟨⟨u₁, v₁⟩, hadj₁⟩ := d₁
  obtain ⟨⟨u₂, v₂⟩, hadj₂⟩ := d₂
  change v₁ = v₂ at hv
  subst hv
  have hsnd : (turnDart R t ⟨(u₁, v₁), hadj₁⟩).snd = (turnDart R t ⟨(u₂, v₁), hadj₂⟩).snd :=
    congrArg (fun x : G.Dart ↦ x.snd) h
  cases t with
  | left =>
    have hback : (⟨u₁, hadj₁.symm⟩ : G.neighborSet v₁) = ⟨u₂, hadj₂.symm⟩ :=
      (R.rot v₁).symm.injective (Subtype.ext hsnd)
    exact Dart.ext _ _ (Prod.ext (congrArg Subtype.val hback) rfl)
  | right =>
    have hback : (⟨u₁, hadj₁.symm⟩ : G.neighborSet v₁) = ⟨u₂, hadj₂.symm⟩ :=
      (R.rot v₁).injective (Subtype.ext hsnd)
    exact Dart.ext _ _ (Prod.ext (congrArg Subtype.val hback) rfl)

/-- Opposite-direction step reversibility (Bajnok, p. 63): if turning `t.flip` at the end of
`d₁` produces `d₂`, then turning `t` at the end of `d₂.symm` produces `d₁.symm`. -/
theorem turnDart_symm_of_turnDart_flip (R : CubicRotationSystem G) (t : Turn) {d₁ d₂ : G.Dart}
    (h : turnDart R t.flip d₁ = d₂) : turnDart R t d₂.symm = d₁.symm := by
  obtain ⟨⟨u₁, v₁⟩, hadj₁⟩ := d₁
  obtain ⟨⟨u₂, v₂⟩, hadj₂⟩ := d₂
  have hfst : v₁ = u₂ := congrArg (fun x : G.Dart ↦ x.fst) h
  subst hfst
  have hsnd : (turnDart R t.flip ⟨(u₁, v₁), hadj₁⟩).snd = v₂ :=
    congrArg (fun x : G.Dart ↦ x.snd) h
  ext
  · rfl
  · cases t with
    | left =>
      have hrot : R.rot v₁ ⟨u₁, hadj₁.symm⟩ = ⟨v₂, hadj₂⟩ := Subtype.ext hsnd
      exact congrArg Subtype.val ((R.rot v₁).symm_apply_eq.mpr hrot.symm)
    | right =>
      have hrot : (R.rot v₁).symm ⟨u₁, hadj₁.symm⟩ = ⟨v₂, hadj₂⟩ := Subtype.ext hsnd
      exact congrArg Subtype.val
        ((congrArg (R.rot v₁) hrot).symm.trans ((R.rot v₁).apply_symm_apply _))

end RotationSystem

/-! ### Geometric Bridge: Planar Straight-Line Cubic Park -/

/-- A straight-line planar cubic park in `EuclideanSpace ℝ (Fin 2)`: junctions are distinct
points `pos v`, each junction has degree `3`, no junction lies in the interior of any trail
segment, and open segments of distinct trails are disjoint. -/
structure PlanarStraightLineCubicPark {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Each junction is the endpoint of exactly three trails. -/
  isRegular : G.IsRegularOfDegree 3
  /-- Planar coordinates of the junctions. -/
  pos : V → EuclideanSpace ℝ (Fin 2)
  /-- Distinct junctions occupy distinct points in the plane. -/
  pos_injective : Function.Injective pos
  /-- No junction lies on the open segment of any trail. -/
  noVertexOnEdge : ∀ {u v w : V}, G.Adj u v → pos w ∉ openSegment ℝ (pos u) (pos v)
  /-- Open segments of distinct trails are disjoint. -/
  disjointOpenEdges : ∀ {u₁ v₁ u₂ v₂ : V}, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    Disjoint (openSegment ℝ (pos u₁) (pos v₁)) (openSegment ℝ (pos u₂) (pos v₂))

section GeometricBridge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No two distinct trails meeting at a junction `v` point in the exact same ray direction. -/
theorem PlanarStraightLineCubicPark.noPositiveRayCollinearity
    (P : PlanarStraightLineCubicPark G) (v : V) {w₁ w₂ : G.neighborSet v} (hne : w₁ ≠ w₂)
    {t : ℝ} (ht : 0 < t) : P.pos w₂.1 - P.pos v ≠ t • (P.pos w₁.1 - P.pos v) := by
  intro hcol
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hmem : P.pos w₂.1 ∈ openSegment ℝ (P.pos v) (P.pos w₁.1) := by
      rw [openSegment_eq_image]
      refine ⟨t, ⟨ht, ht1⟩, ?_⟩
      ext i
      have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hcol
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
      linarith
    exact P.noVertexOnEdge w₁.2 hmem
  · rw [one_smul] at hcol
    have hpos : P.pos w₂.1 = P.pos w₁.1 := sub_left_inj.mp hcol
    exact hne (Subtype.ext (P.pos_injective hpos).symm)
  · have hmem : P.pos w₁.1 ∈ openSegment ℝ (P.pos v) (P.pos w₂.1) := by
      rw [openSegment_eq_image]
      refine ⟨t⁻¹, ⟨inv_pos.mpr ht, inv_lt_one_of_one_lt₀ ht1⟩, ?_⟩
      ext i
      have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hcol
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
      have htne : t ≠ 0 := ne_of_gt ht
      have hmul : t⁻¹ * t = 1 := inv_mul_cancel₀ htne
      calc
        (1 - t⁻¹) * (P.pos v) i + t⁻¹ * (P.pos w₂.1) i
          = (P.pos v) i + t⁻¹ * ((P.pos w₂.1) i - (P.pos v) i) := by ring
        _ = (P.pos v) i + (t⁻¹ * t) * ((P.pos w₁.1) i - (P.pos v) i) := by rw [hi]; ring
        _ = (P.pos w₁.1) i := by rw [hmul]; ring
    exact P.noVertexOnEdge w₂.2 hmem

/-- Complex representation of the outgoing ray from `v` toward neighbor `w`. -/
noncomputable def PlanarStraightLineCubicPark.rayComplex
    (P : PlanarStraightLineCubicPark G) (v : V) (w : G.neighborSet v) : ℂ :=
  ⟨(P.pos w.1 - P.pos v) 0, (P.pos w.1 - P.pos v) 1⟩

/-- Counterclockwise angle in `(-π, π]` of the outgoing ray from `v` toward neighbor `w`. -/
noncomputable def PlanarStraightLineCubicPark.rayAngle
    (P : PlanarStraightLineCubicPark G) (v : V) (w : G.neighborSet v) : ℝ :=
  Complex.arg (P.rayComplex v w)

theorem PlanarStraightLineCubicPark.rayComplex_ne_zero
    (P : PlanarStraightLineCubicPark G) (v : V) (w : G.neighborSet v) :
    P.rayComplex v w ≠ 0 := by
  intro h
  have h0 : (P.pos w.1 - P.pos v) 0 = 0 := congrArg Complex.re h
  have h1 : (P.pos w.1 - P.pos v) 1 = 0 := congrArg Complex.im h
  have heq : P.pos w.1 = P.pos v := by
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  exact w.2.ne.symm (P.pos_injective heq)

theorem PlanarStraightLineCubicPark.rayAngle_injective
    (P : PlanarStraightLineCubicPark G) (v : V) :
    Function.Injective (P.rayAngle v) := by
  intro w₁ w₂ harg
  by_contra hne
  set z₁ := P.rayComplex v w₁
  set z₂ := P.rayComplex v w₂
  have hz₁ : z₁ ≠ 0 := P.rayComplex_ne_zero v w₁
  have hz₂ : z₂ ≠ 0 := P.rayComplex_ne_zero v w₂
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  set t : ℝ := ‖z₁‖ / ‖z₂‖
  have ht : 0 < t := div_pos hn₁ hn₂
  have hz_eq : z₁ = (t : ℂ) * z₂ := by
    calc
      z₁ = ↑‖z₁‖ * (Complex.cos ↑(Complex.arg z₁) + Complex.sin ↑(Complex.arg z₁) * Complex.I) :=
        (Complex.norm_mul_cos_add_sin_mul_I z₁).symm
      _ = ↑‖z₁‖ * (Complex.cos ↑(Complex.arg z₂) + Complex.sin ↑(Complex.arg z₂) * Complex.I) := by
        rw [show Complex.arg z₁ = Complex.arg z₂ from harg]
      _ = (t : ℂ) * (↑‖z₂‖ *
            (Complex.cos ↑(Complex.arg z₂) + Complex.sin ↑(Complex.arg z₂) * Complex.I)) := by
        have hcast : (t : ℂ) * ↑‖z₂‖ = ↑‖z₁‖ := by
          norm_cast
          exact div_mul_cancel₀ _ (ne_of_gt hn₂)
        rw [← mul_assoc, hcast]
      _ = (t : ℂ) * z₂ := by rw [Complex.norm_mul_cos_add_sin_mul_I z₂]
  have hcol : P.pos w₁.1 - P.pos v = t • (P.pos w₂.1 - P.pos v) := by
    ext i
    fin_cases i
    · have hre := congrArg Complex.re hz_eq
      simpa [z₁, z₂, PlanarStraightLineCubicPark.rayComplex] using hre
    · have him := congrArg Complex.im hz_eq
      simpa [z₁, z₂, PlanarStraightLineCubicPark.rayComplex] using him
  exact P.noPositiveRayCollinearity v (Ne.symm hne) ht hcol

private theorem permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x y : α) :
    e.permCongr (Equiv.swap x y) = Equiv.swap (e x) (e y) := by
  ext z
  by_cases hzx : z = e x
  · subst hzx
    simp
  · by_cases hzy : z = e y
    · subst hzy
      simp
    · have h1 : e.symm z ≠ x := fun h ↦ hzx (e.symm_apply_eq.mp h)
      have h2 : e.symm z ≠ y := fun h ↦ hzy (e.symm_apply_eq.mp h)
      simp [Equiv.permCongr_apply, Equiv.swap_apply_of_ne_of_ne, hzx, hzy, h1, h2]

/-- Given an injective map `f : α → ℝ` on a 3-element type `α`, `cyclicOrder3` is the 3-cycle
advancing elements in strictly increasing cyclic `f`-order (`a ↦ b ↦ c ↦ a` when
`f a < f b < f c`). -/
noncomputable def cyclicOrder3 {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {f : α → ℝ} (hf : Function.Injective f) : Equiv.Perm α := by
  let S : Finset ℝ := Finset.univ.image f
  have hS : S.card = 3 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcard]
  let o : Fin 3 ≃o S := S.orderIsoOfFin hS
  let eImg : α ≃ S :=
    { toFun := fun a ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
      invFun := fun s ↦ Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun a ↦
        hf (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ a)))).2
      right_inv := fun s ↦
        Subtype.ext (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  let e : Fin 3 ≃ α := o.toEquiv.trans eImg.symm
  exact e.permCongr (Equiv.swap 0 2 * Equiv.swap 0 1)

theorem cyclicOrder3_isThreeCycle {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 3) {f : α → ℝ} (hf : Function.Injective f) :
    (cyclicOrder3 hcard hf).IsThreeCycle := by
  dsimp only [cyclicOrder3]
  set S : Finset ℝ := Finset.univ.image f
  have hS : S.card = 3 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcard]
  set o : Fin 3 ≃o S := S.orderIsoOfFin hS
  set eImg : α ≃ S :=
    { toFun := fun a ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩
      invFun := fun s ↦ Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun a ↦
        hf (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ a)))).2
      right_inv := fun s ↦
        Subtype.ext (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  set e : Fin 3 ≃ α := o.toEquiv.trans eImg.symm
  rw [Equiv.permCongr_mul, permCongr_swap_eq, permCongr_swap_eq]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))

theorem cyclicOrder3_eq_of_strictMono {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {f : α → ℝ} (hf : Function.Injective f) {a b c : α}
    (hab : f a < f b) (hbc : f b < f c) :
    cyclicOrder3 hcard hf a = b ∧ cyclicOrder3 hcard hf b = c ∧ cyclicOrder3 hcard hf c = a := by
  dsimp only [cyclicOrder3]
  set S : Finset ℝ := Finset.univ.image f
  have hS : S.card = 3 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, hcard]
  set o : Fin 3 ≃o S := S.orderIsoOfFin hS
  set eImg : α ≃ S :=
    { toFun := fun x ↦ ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
      invFun := fun s ↦ Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun x ↦
        hf (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ x)))).2
      right_inv := fun s ↦
        Subtype.ext (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  set e : Fin 3 ≃ α := o.toEquiv.trans eImg.symm
  have hfe : ∀ i : Fin 3, f (e i) = (o i).1 := by
    intro i
    have h1 : eImg (e i) = o i := eImg.apply_symm_apply (o i)
    exact congrArg Subtype.val h1
  set i := e.symm a
  set j := e.symm b
  set k := e.symm c
  have hi : e i = a := e.apply_symm_apply a
  have hj : e j = b := e.apply_symm_apply b
  have hk : e k = c := e.apply_symm_apply c
  have hij : i < j := by
    rw [← o.lt_iff_lt]
    change (o i).1 < (o j).1
    rw [← hfe i, ← hfe j, hi, hj]
    exact hab
  have hjk : j < k := by
    rw [← o.lt_iff_lt]
    change (o j).1 < (o k).1
    rw [← hfe j, ← hfe k, hj, hk]
    exact hbc
  have hi0 : i = 0 := by omega
  have hj1 : j = 1 := by omega
  have hk2 : k = 2 := by omega
  have ha0 : e 0 = a := hi0 ▸ hi
  have hb1 : e 1 = b := hj1 ▸ hj
  have hc2 : e 2 = c := hk2 ▸ hk
  refine ⟨?_, ?_, ?_⟩
  · rw [← ha0, ← hb1, Equiv.permCongr_apply, e.symm_apply_apply]
    rfl
  · rw [← hb1, ← hc2, Equiv.permCongr_apply, e.symm_apply_apply]
    rfl
  · rw [← hc2, ← ha0, Equiv.permCongr_apply, e.symm_apply_apply]
    rfl

/-- Induces the counterclockwise `CubicRotationSystem` from a `PlanarStraightLineCubicPark`
by ordering the three outgoing trail rays at each junction by increasing `Complex.arg`. -/
noncomputable def PlanarStraightLineCubicPark.toRotationSystem
    (P : PlanarStraightLineCubicPark G) : CubicRotationSystem G where
  isRegular := P.isRegular
  rot v :=
    cyclicOrder3 (by rw [G.card_neighborSet_eq_degree, P.isRegular v]) (P.rayAngle_injective v)
  isThreeCycle v :=
    cyclicOrder3_isThreeCycle
      (by rw [G.card_neighborSet_eq_degree, P.isRegular v]) (P.rayAngle_injective v)

theorem PlanarStraightLineCubicPark.rot_eq_of_rayAngle_lt
    (P : PlanarStraightLineCubicPark G) (v : V) {a b c : G.neighborSet v}
    (hab : P.rayAngle v a < P.rayAngle v b) (hbc : P.rayAngle v b < P.rayAngle v c) :
    P.toRotationSystem.rot v a = b ∧ P.toRotationSystem.rot v b = c ∧
      P.toRotationSystem.rot v c = a :=
  cyclicOrder3_eq_of_strictMono
    (by rw [G.card_neighborSet_eq_degree, P.isRegular v]) (P.rayAngle_injective v) hab hbc

end GeometricBridge

/-! ### Alternating Closed Walks and Upper Bound (`≤ 3` Junction Entries) -/

/-- Turn direction at step `k` (`k = 0` is the left turn at the end of the first trail). -/
def turnAt : ℕ → Turn
  | 0 => .left
  | k + 1 => (turnAt k).flip

@[simp]
theorem turnAt_zero : turnAt 0 = .left := rfl

@[simp]
theorem turnAt_succ (k : ℕ) : turnAt (k + 1) = (turnAt k).flip := rfl

theorem turnAt_succ_eq_iff (m n : ℕ) : turnAt (m + 1) = turnAt (n + 1) ↔ turnAt m = turnAt n := by
  simp only [turnAt_succ]
  exact Turn.flip_injective.eq_iff

/-- A closed alternating walk in a planar cubic park `(G, R)`: the visitor starts at a junction
`(walk 0).fst`, walks along `L ≥ 1` trails, alternates left and right turns at consecutive
junctions (`turnAt 0 = .left`, `turnAt 1 = .right`, ...), and terminates upon first returning
to `(walk 0).fst`. -/
structure AlternatingClosedWalk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : CubicRotationSystem G) where
  /-- Number of trail traversals in the closed walk. -/
  length : ℕ
  /-- The walk traverses at least one trail. -/
  length_pos : 0 < length
  /-- The `k`-th oriented trail traversed (`k : Fin length`). -/
  walk : Fin length → G.Dart
  /-- At each interior junction, the visitor alternates left and right turns. -/
  step_turn : ∀ (k : ℕ) (hk : k + 1 < length),
    walk ⟨k + 1, hk⟩ = turnDart R (turnAt k) (walk ⟨k, Nat.lt_of_succ_lt hk⟩)
  /-- The walk returns to the starting junction at the end of the final trail. -/
  closed : (walk ⟨length - 1, Nat.sub_lt length_pos Nat.one_pos⟩).snd = (walk ⟨0, length_pos⟩).fst
  /-- The visitor stops the first time she returns to the starting junction. -/
  first_return : ∀ (k : ℕ) (hk : k + 1 < length),
    (walk ⟨k, Nat.lt_of_succ_lt hk⟩).snd ≠ (walk ⟨0, length_pos⟩).fst

section WalkUpperBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : CubicRotationSystem G}

theorem AlternatingClosedWalk.step_adj (w : AlternatingClosedWalk R) (k : ℕ)
    (hk : k + 1 < w.length) :
    (w.walk ⟨k, Nat.lt_of_succ_lt hk⟩).snd = (w.walk ⟨k + 1, hk⟩).fst := by
  rw [w.step_turn k hk, turnDart_fst]

/-- The number of times the visitor enters junction `v` during her closed walk. -/
def junctionEntries (w : AlternatingClosedWalk R) (v : V) : ℕ :=
  (Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).snd = v).card

/-- Because the visitor stops upon first returning to her starting junction, the first trail
`e₀` can only appear at step `0` or at the final step `length - 1` (Bajnok, p. 63). -/
theorem AlternatingClosedWalk.edge_eq_first_edge_boundary (w : AlternatingClosedWalk R)
    (k : ℕ) (hk : k < w.length)
    (he : (w.walk ⟨k, hk⟩).edge = (w.walk ⟨0, w.length_pos⟩).edge) :
    k = 0 ∨ k = w.length - 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨hk0, hklast⟩ := hne
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_succ : k + 1 < w.length := by omega
  have hmem : (w.walk ⟨0, w.length_pos⟩).fst ∈ (w.walk ⟨k, hk⟩).edge := by
    rw [he]
    exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp hmem with hfst | hsnd
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hadj := w.step_adj k' hk
    exact w.first_return k' hk (hadj.trans hfst.symm)
  · exact w.first_return k hk_succ hsnd.symm

private theorem walk_step_turn_of_eq (w : AlternatingClosedWalk R) (k m : ℕ)
    (hm : m < w.length) (hmk : m = k + 1) :
    w.walk ⟨m, hm⟩ = turnDart R (turnAt k) (w.walk ⟨k, by omega⟩) := by
  subst hmk
  exact w.step_turn k hm

/-- The first and last steps of a closed alternating walk cannot traverse the same trail with
the same outgoing turn direction. -/
private theorem AlternatingClosedWalk.not_first_last_same_edge_same_turn
    (w : AlternatingClosedWalk R) (hn : w.length - 1 < w.length)
    (hedge : (w.walk ⟨0, w.length_pos⟩).edge = (w.walk ⟨w.length - 1, hn⟩).edge)
    (hturn : turnAt 0 = turnAt (w.length - 1)) : False := by
  have hsymm_end : w.walk ⟨0, w.length_pos⟩ = (w.walk ⟨w.length - 1, hn⟩).symm := by
    rcases G.dart_edge_eq_iff (w.walk ⟨0, w.length_pos⟩) (w.walk ⟨w.length - 1, hn⟩) |>.mp
      hedge with hsame | hopp
    · exfalso
      have hfst : (w.walk ⟨0, w.length_pos⟩).fst = (w.walk ⟨w.length - 1, hn⟩).fst :=
        congrArg (fun x : G.Dart ↦ x.fst) hsame
      exact (w.walk ⟨w.length - 1, hn⟩).fst_ne_snd (hfst.symm.trans w.closed.symm)
    · exact hopp
  have hpair : ∀ k : ℕ, (hk1 : k < w.length) → (hk2 : w.length - 1 - k < w.length) →
      w.walk ⟨k, hk1⟩ = (w.walk ⟨w.length - 1 - k, hk2⟩).symm ∧
      turnAt k = turnAt (w.length - 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro hk1 hk2
      have h0 : (⟨0, hk1⟩ : Fin w.length) = ⟨0, w.length_pos⟩ := rfl
      have hlast : (⟨w.length - 1 - 0, hk2⟩ : Fin w.length) = ⟨w.length - 1, hn⟩ :=
        Fin.ext (Nat.sub_zero _)
      rw [h0, hlast]
      exact ⟨hsymm_end, hturn⟩
    | succ k ih =>
      intro hk1 hk2
      have hk1' : k < w.length := Nat.lt_of_succ_lt hk1
      have hk2' : w.length - 1 - k < w.length :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt w.length_pos Nat.one_pos)
      obtain ⟨hd_prev, ht_prev⟩ := ih hk1' hk2'
      have hsub_eq : w.length - 1 - k = (w.length - 1 - (k + 1)) + 1 := by omega
      have h1 : turnAt (w.length - 1 - k) = (turnAt (w.length - 1 - (k + 1))).flip := by
        conv_lhs => rw [hsub_eq]
        exact turnAt_succ _
      have ht_curr : turnAt (k + 1) = turnAt (w.length - 1 - (k + 1)) := by
        rw [turnAt_succ, ht_prev, h1, Turn.flip_flip]
      have hd_curr : w.walk ⟨k + 1, hk1⟩ = (w.walk ⟨w.length - 1 - (k + 1), hk2⟩).symm := by
        have hflip : turnAt (w.length - 1 - (k + 1)) = (turnAt k).flip := by
          rw [ht_prev, h1, Turn.flip_flip]
        have hstep_k : w.walk ⟨k + 1, hk1⟩ = turnDart R (turnAt k) (w.walk ⟨k, hk1'⟩) :=
          w.step_turn k hk1
        have hstep_r : w.walk ⟨w.length - 1 - k, hk2'⟩ =
            turnDart R (turnAt (w.length - 1 - (k + 1))) (w.walk ⟨w.length - 1 - (k + 1), hk2⟩) :=
          walk_step_turn_of_eq w (w.length - 1 - (k + 1)) (w.length - 1 - k) hk2' hsub_eq
        have hstep_r' : turnDart R (turnAt k).flip
            (w.walk ⟨w.length - 1 - (k + 1), hk2⟩) = w.walk ⟨w.length - 1 - k, hk2'⟩ := by
          rw [← hflip]
          exact hstep_r.symm
        have hrev := turnDart_symm_of_turnDart_flip R (turnAt k) hstep_r'
        rw [hstep_k, hd_prev, hrev]
      exact ⟨hd_curr, ht_curr⟩
  let k := (w.length - 1) / 2
  have hk1 : k < w.length := by omega
  have hk2 : w.length - 1 - k < w.length := by omega
  obtain ⟨hd_mid, ht_mid⟩ := hpair k hk1 hk2
  by_cases heven : k = w.length - 1 - k
  · have hidx : (⟨k, hk1⟩ : Fin w.length) = ⟨w.length - 1 - k, hk2⟩ := Fin.ext heven
    rw [hidx] at hd_mid
    exact (w.walk ⟨w.length - 1 - k, hk2⟩).symm_ne hd_mid.symm
  · have hodd : w.length - 1 - k = k + 1 := by omega
    rw [hodd, turnAt_succ] at ht_mid
    cases htk : turnAt k <;> simp [htk, Turn.flip] at ht_mid

/-- Core minimal-index contradiction (Bajnok, p. 63): no trail can be traversed at two distinct
steps `m < n` with the same outgoing turn direction `turnAt m = turnAt n`. -/
theorem AlternatingClosedWalk.not_same_edge_same_turn (w : AlternatingClosedWalk R) :
    ∀ (m : ℕ) (hm : m < w.length) (n : ℕ) (hn : n < w.length),
      m < n → (w.walk ⟨m, hm⟩).edge = (w.walk ⟨n, hn⟩).edge → turnAt m = turnAt n → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm n hn hmn hedge hturn
    by_cases he0 : (w.walk ⟨m, hm⟩).edge = (w.walk ⟨0, w.length_pos⟩).edge
    · have hm_bnd := w.edge_eq_first_edge_boundary m hm he0
      have hn_bnd := w.edge_eq_first_edge_boundary n hn (hedge.symm.trans he0)
      have hm0 : m = 0 := by omega
      have hnlast : n = w.length - 1 := by omega
      subst hm0 hnlast
      exact w.not_first_last_same_edge_same_turn hn hedge hturn
    · have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_zero : m = 0 := by omega
        subst hm_zero
        exact he0 rfl
      have hn_succ : n + 1 < w.length := by
        by_contra hn_ge
        have hn_last : n = w.length - 1 := by omega
        have hmem_n : (w.walk ⟨0, w.length_pos⟩).fst ∈ (w.walk ⟨n, hn⟩).edge := by
          have hnfin : (⟨n, hn⟩ : Fin w.length) =
              ⟨w.length - 1, Nat.sub_lt w.length_pos Nat.one_pos⟩ :=
            Fin.ext hn_last
          rw [hnfin, ← w.closed]
          exact Sym2.mem_mk_right _ _
        have he_m_0 : (w.walk ⟨m, hm⟩).edge = (w.walk ⟨0, w.length_pos⟩).edge := by
          rcases Sym2.mem_iff.mp (hedge ▸ hmem_n) with hfst | hsnd
          · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            exact absurd (w.step_adj m' hm |>.trans hfst.symm) (w.first_return m' hm)
          · have hm_succ : m + 1 < w.length := by omega
            exact absurd hsnd.symm (w.first_return m hm_succ)
        exact he0 he_m_0
      have hm_eq : m = (m - 1) + 1 := by omega
      have hn_eq : n = (n - 1) + 1 := by omega
      have hturn_prev : turnAt (m - 1) = turnAt (n - 1) := by
        apply (turnAt_succ_eq_iff (m - 1) (n - 1)).mp
        rw [← hm_eq, ← hn_eq]
        exact hturn
      rcases G.dart_edge_eq_iff (w.walk ⟨m, hm⟩) (w.walk ⟨n, hn⟩) |>.mp hedge with hsame | hopp
      · have hstep_m := walk_step_turn_of_eq w (m - 1) m hm hm_eq
        have hstep_n := walk_step_turn_of_eq w (n - 1) n hn hn_eq
        rw [hstep_m, hstep_n, hturn_prev] at hsame
        have hd_eq := turnDart_injective R (turnAt (n - 1)) hsame
        exact ih (m - 1) (by omega) (by omega) (n - 1) (by omega) (by omega)
          (congrArg Dart.edge hd_eq) hturn_prev
      · have hstep_m := walk_step_turn_of_eq w (m - 1) m hm hm_eq
        have hstep_n := w.step_turn n hn_succ
        have hflip : turnAt (m - 1) = (turnAt n).flip := by
          have hm1 : turnAt (m - 1 + 1) = (turnAt (m - 1)).flip := turnAt_succ (m - 1)
          rw [← hm_eq] at hm1
          rw [← hturn, hm1, Turn.flip_flip]
        have hstep_m' : turnDart R (turnAt n).flip
            (w.walk ⟨m - 1, by omega⟩) = w.walk ⟨m, hm⟩ := by
          rw [← hflip]
          exact hstep_m.symm
        have hrev := turnDart_symm_of_turnDart_flip R (turnAt n) hstep_m'
        have hd_opp : w.walk ⟨n + 1, hn_succ⟩ = (w.walk ⟨m - 1, by omega⟩).symm := by
          rw [hstep_n]
          have hsymm_mn : (w.walk ⟨m, hm⟩).symm = w.walk ⟨n, hn⟩ := by
            rw [hopp, Dart.symm_symm]
          rwa [hsymm_mn] at hrev
        have hturn_opp : turnAt (m - 1) = turnAt (n + 1) := by
          rw [turnAt_succ, hflip]
        have hedge_opp :
            (w.walk ⟨m - 1, by omega⟩).edge = (w.walk ⟨n + 1, hn_succ⟩).edge := by
          rw [hd_opp, Dart.edge_symm]
        exact ih (m - 1) (by omega) (by omega) (n + 1) hn_succ (by omega) hedge_opp hturn_opp

/-- No trail in the park can be traversed more than twice during the visitor's walk
(Bajnok, p. 63). -/
theorem AlternatingClosedWalk.edge_traversal_card_le_two (w : AlternatingClosedWalk R)
    (e : Sym2 V) :
    (Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).edge = e).card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
  rw [Finset.mem_filter] at ha hb hc
  have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hac' : a.1 ≠ c.1 := Fin.val_ne_of_ne hac
  have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
  have hcontra : ∀ (i j k : Fin w.length),
      (w.walk i).edge = e → (w.walk j).edge = e → (w.walk k).edge = e →
      i.1 < j.1 → j.1 < k.1 → False := by
    intro i j k hei hej hek hij hjk
    cases hti : turnAt i.1 <;> cases htj : turnAt j.1 <;> cases htk : turnAt k.1
    · exact w.not_same_edge_same_turn i.1 i.2 j.1 j.2 hij (hei.trans hej.symm) (hti.trans htj.symm)
    · exact w.not_same_edge_same_turn i.1 i.2 j.1 j.2 hij (hei.trans hej.symm) (hti.trans htj.symm)
    · exact w.not_same_edge_same_turn i.1 i.2 k.1 k.2 (hij.trans hjk) (hei.trans hek.symm)
        (hti.trans htk.symm)
    · exact w.not_same_edge_same_turn j.1 j.2 k.1 k.2 hjk (hej.trans hek.symm) (htj.trans htk.symm)
    · exact w.not_same_edge_same_turn j.1 j.2 k.1 k.2 hjk (hej.trans hek.symm) (htj.trans htk.symm)
    · exact w.not_same_edge_same_turn i.1 i.2 k.1 k.2 (hij.trans hjk) (hei.trans hek.symm)
        (hti.trans htk.symm)
    · exact w.not_same_edge_same_turn i.1 i.2 j.1 j.2 hij (hei.trans hej.symm) (hti.trans htj.symm)
    · exact w.not_same_edge_same_turn i.1 i.2 j.1 j.2 hij (hei.trans hej.symm) (hti.trans htj.symm)
  rcases lt_trichotomy a.1 b.1 with hab1 | hab2 | hab3
  · rcases lt_trichotomy b.1 c.1 with hbc1 | hbc2 | hbc3
    · exact hcontra a b c ha.2 hb.2 hc.2 hab1 hbc1
    · exact hbc' hbc2
    · rcases lt_trichotomy a.1 c.1 with hac1 | hac2 | hac3
      · exact hcontra a c b ha.2 hc.2 hb.2 hac1 hbc3
      · exact hac' hac2
      · exact hcontra c a b hc.2 ha.2 hb.2 hac3 hab1
  · exact hab' hab2
  · rcases lt_trichotomy a.1 c.1 with hac1 | hac2 | hac3
    · exact hcontra b a c hb.2 ha.2 hc.2 hab3 hac1
    · exact hac' hac2
    · rcases lt_trichotomy b.1 c.1 with hbc1 | hbc2 | hbc3
      · exact hcontra b c a hb.2 hc.2 ha.2 hbc1 hac3
      · exact hbc' hbc2
      · exact hcontra c b a hc.2 hb.2 ha.2 hbc3 hab3

/-- The number of arrivals at any junction `v` equals the number of departures from `v`. -/
theorem AlternatingClosedWalk.junctionEntries_eq_exits (w : AlternatingClosedWalk R) (v : V) :
    junctionEntries w v =
      (Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).fst = v).card := by
  unfold junctionEntries
  refine Finset.card_bij
    (fun (k : Fin w.length) _ ↦
      (⟨(k.1 + 1) % w.length, Nat.mod_lt _ w.length_pos⟩ : Fin w.length))
    ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hlast : k.1 + 1 < w.length
    · have hmod : (k.1 + 1) % w.length = k.1 + 1 := Nat.mod_eq_of_lt hlast
      have hfin : (⟨(k.1 + 1) % w.length, Nat.mod_lt _ w.length_pos⟩ : Fin w.length) =
          ⟨k.1 + 1, hlast⟩ := Fin.ext hmod
      rw [hfin, ← w.step_adj k.1 hlast]
      exact hk.2
    · have hkeq : k.1 = w.length - 1 := by omega
      have hmod : (k.1 + 1) % w.length = 0 := by
        rw [show k.1 + 1 = w.length by omega, Nat.mod_self]
      have hfin : (⟨(k.1 + 1) % w.length, Nat.mod_lt _ w.length_pos⟩ : Fin w.length) =
          ⟨0, w.length_pos⟩ := Fin.ext hmod
      have hkfin : k = ⟨w.length - 1, Nat.sub_lt w.length_pos Nat.one_pos⟩ := Fin.ext hkeq
      rw [hfin, ← w.closed, ← hkfin]
      exact hk.2
  · intro k₁ _ k₂ _ heq
    have hmod : (k₁.1 + 1) % w.length = (k₂.1 + 1) % w.length := congrArg Fin.val heq
    have hlt1 := k₁.2
    have hlt2 := k₂.2
    by_cases h1 : k₁.1 + 1 < w.length <;> by_cases h2 : k₂.1 + 1 < w.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1, show k₂.1 + 1 = w.length by omega, Nat.mod_self] at hmod
      omega
    · rw [show k₁.1 + 1 = w.length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod
      omega
    · exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_filter] at hm
    by_cases hm0 : m.1 = 0
    · refine ⟨⟨w.length - 1, Nat.sub_lt w.length_pos Nat.one_pos⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmfin : m = ⟨0, w.length_pos⟩ := Fin.ext hm0
        rw [w.closed, ← hmfin]
        exact hm.2
      · apply Fin.ext
        dsimp
        rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self, hm0]
    · refine ⟨⟨m.1 - 1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsucc : (m.1 - 1) + 1 < w.length := by omega
        have hmfin : m = ⟨(m.1 - 1) + 1, hsucc⟩ := by
          apply Fin.ext
          dsimp
          omega
        rw [w.step_adj (m.1 - 1) hsucc, ← hmfin]
        exact hm.2
      · apply Fin.ext
        dsimp
        rw [show m.1 - 1 + 1 = m.1 by omega, Nat.mod_eq_of_lt m.2]

/-- **USAMO 2021 Problem 2 (Upper Bound)**: during a closed alternating walk in a planar cubic
park, the visitor enters any junction `v` at most `3` times. -/
theorem usamo2021_problem2_upper_bound (w : AlternatingClosedWalk R) (v : V) :
    junctionEntries w v ≤ 3 := by
  let S_in := Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).snd = v
  let S_out := Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).fst = v
  let S_inc := Finset.univ.filter fun k : Fin w.length ↦ v ∈ (w.walk k).edge
  have hdisj : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter] at hk1 hk2
    exact (w.walk k).fst_ne_snd (hk2.2.trans hk1.2.symm)
  have hunion : S_in ∪ S_out = S_inc := by
    ext k
    simp only [S_in, S_out, S_inc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Dart.edge, Sym2.mem_iff, eq_comm]
    tauto
  have hdouble : 2 * junctionEntries w v = S_inc.card := by
    have hin : junctionEntries w v = S_in.card := rfl
    have hout : junctionEntries w v = S_out.card := w.junctionEntries_eq_exits v
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hin, ← hout]
    omega
  have hsub_union : S_inc ⊆
      (Finset.univ : Finset (G.neighborSet v)).biUnion
        (fun u ↦ Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).edge = s(v, u.1)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_biUnion]
    rcases Sym2.mem_iff.mp hk.2 with hfst | hsnd
    · refine ⟨⟨(w.walk k).snd, hfst ▸ (w.walk k).adj⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change s((w.walk k).fst, (w.walk k).snd) = s(v, (w.walk k).snd)
      rw [hfst]
    · refine ⟨⟨(w.walk k).fst, hsnd ▸ (w.walk k).adj.symm⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change s((w.walk k).fst, (w.walk k).snd) = s(v, (w.walk k).fst)
      rw [hsnd, Sym2.eq_swap]
  have hbound : S_inc.card ≤ 6 := by
    calc
      S_inc.card ≤ ((Finset.univ : Finset (G.neighborSet v)).biUnion
          (fun u ↦ Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).edge = s(v, u.1))).card :=
        Finset.card_le_card hsub_union
      _ ≤ ∑ u ∈ (Finset.univ : Finset (G.neighborSet v)),
          (Finset.univ.filter fun k : Fin w.length ↦ (w.walk k).edge = s(v, u.1)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (Finset.univ : Finset (G.neighborSet v)), 2 :=
        Finset.sum_le_sum fun u _ ↦ w.edge_traversal_card_le_two s(v, u.1)
      _ = Fintype.card (G.neighborSet v) * 2 := by simp
      _ = 6 := by rw [R.card_neighborSet v]
  omega

end WalkUpperBound

/-! ### Explicit 10-Junction Straight-Line Park Achieving `3` Entries (Bajnok, Fig. 2) -/

section Achievability

/-- The 15 edges of the 10-junction planar park in Bajnok's solution (`fig-mo2-construct.pdf`),
with vertices `0..9` corresponding to `A, B, C, D, E, F, G, H, I, J`. -/
def exampleEdges : Finset (Sym2 (Fin 10)) :=
  { s(0, 1), s(0, 2), s(0, 7),
    s(1, 3), s(1, 9),
    s(2, 3), s(2, 4),
    s(3, 6),
    s(4, 5), s(4, 7),
    s(5, 6), s(5, 8),
    s(6, 9),
    s(7, 8),
    s(8, 9) }

/-- The 3-regular simple graph on `Fin 10` from Bajnok's construction. -/
def exampleGraph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet (exampleEdges : Set (Sym2 (Fin 10)))

instance : DecidableRel exampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (s(u, v) ∈ exampleEdges ∧ u ≠ v))

theorem exampleGraph_isRegular : exampleGraph.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- Integer coordinates in `ℤ × ℤ` of the 10 junctions `A=(0,4), B=(4,4), C=(1,3), D=(3,3),
E=(1,1), F=(2,1), G=(3,1), H=(0,0), I=(2,0), J=(4,0)`. -/
def exampleIntCoords : Fin 10 → ℤ × ℤ
  | 0 => (0, 4)
  | 1 => (4, 4)
  | 2 => (1, 3)
  | 3 => (3, 3)
  | 4 => (1, 1)
  | 5 => (2, 1)
  | 6 => (3, 1)
  | 7 => (0, 0)
  | 8 => (2, 0)
  | 9 => (4, 0)

/-- Real coordinates in `ℝ × ℝ` of the 10 junctions. -/
def exampleCoords (v : Fin 10) : ℝ × ℝ :=
  ((exampleIntCoords v).1, (exampleIntCoords v).2)

/-- Planar straight-line coordinates in `EuclideanSpace ℝ (Fin 2)` for `exampleGraph`. -/
noncomputable def examplePos (v : Fin 10) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(exampleCoords v).1, (exampleCoords v).2]

@[simp]
theorem examplePos_zero (v : Fin 10) : examplePos v 0 = (exampleCoords v).1 := rfl

@[simp]
theorem examplePos_one (v : Fin 10) : examplePos v 1 = (exampleCoords v).2 := rfl

theorem examplePos_injective : Function.Injective examplePos := by
  intro u v h
  have h0 : ((exampleIntCoords u).1 : ℝ) = (exampleIntCoords v).1 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have h1 : ((exampleIntCoords u).2 : ℝ) = (exampleIntCoords v).2 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  have hu : exampleIntCoords u = exampleIntCoords v :=
    Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)
  have hinj : ∀ a b : Fin 10, exampleIntCoords a = exampleIntCoords b → a = b := by decide
  exact hinj u v hu

/-- Boolean test certifying that integer `w` lies outside the open 1D segment `[a, b]`. -/
private def pointNotInOpenInterval (w a b : ℤ) : Bool :=
  if a = b then decide (w ≠ a)
  else decide (w ≤ min a b ∨ max a b ≤ w)

private theorem pointNotInOpenInterval_spec {w a b : ℤ}
    (h : pointNotInOpenInterval w a b = true) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (w : ℝ) ≠ (1 - t) * a + t * b := by
  unfold pointNotInOpenInterval at h
  split_ifs at h with hab
  · subst hab
    have hne : (w : ℝ) ≠ (a : ℝ) := Int.cast_injective.ne (of_decide_eq_true h)
    intro heq
    apply hne
    linarith
  · have hle : (w : ℝ) ≤ min (a : ℝ) (b : ℝ) ∨ max (a : ℝ) (b : ℝ) ≤ (w : ℝ) := by
      rcases of_decide_eq_true h with h1 | h2
      · left
        have h1' : (w : ℝ) ≤ ((min a b : ℤ) : ℝ) := Int.cast_le.mpr h1
        rwa [Int.cast_min] at h1'
      · right
        have h2' : ((max a b : ℤ) : ℝ) ≤ (w : ℝ) := Int.cast_le.mpr h2
        rwa [Int.cast_max] at h2'
    intro heq
    rcases le_or_gt (a : ℝ) (b : ℝ) with hab' | hab'
    · have hab_lt : (a : ℝ) < (b : ℝ) := lt_of_le_of_ne hab' (Int.cast_injective.ne hab)
      have hmin : min (a : ℝ) (b : ℝ) = a := min_eq_left hab'
      have hmax : max (a : ℝ) (b : ℝ) = b := max_eq_right hab'
      rw [hmin, hmax] at hle
      rcases hle with h1 | h2
      · have hpos : 0 < t * ((b : ℝ) - a) := mul_pos ht0 (sub_pos.mpr hab_lt)
        linarith
      · have hpos : 0 < (1 - t) * ((b : ℝ) - a) := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hab_lt)
        linarith
    · have hmin : min (a : ℝ) (b : ℝ) = b := min_eq_right (le_of_lt hab')
      have hmax : max (a : ℝ) (b : ℝ) = a := max_eq_left (le_of_lt hab')
      rw [hmin, hmax] at hle
      rcases hle with h1 | h2
      · have hpos : 0 < (1 - t) * ((a : ℝ) - b) := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hab')
        linarith
      · have hpos : 0 < t * ((a : ℝ) - b) := mul_pos ht0 (sub_pos.mpr hab')
        linarith

/-- Boolean test certifying that open 1D segments `(a₁, b₁)` and `(a₂, b₂)` are disjoint. -/
private def openIntervalDisjoint (a₁ b₁ a₂ b₂ : ℤ) : Bool :=
  if a₁ = b₁ then
    if a₂ = b₂ then decide (a₁ ≠ a₂)
    else decide (a₁ ≤ min a₂ b₂ ∨ max a₂ b₂ ≤ a₁)
  else if a₂ = b₂ then
    decide (a₂ ≤ min a₁ b₁ ∨ max a₁ b₁ ≤ a₂)
  else
    decide (max (min a₁ b₁) (min a₂ b₂) ≥ min (max a₁ b₁) (max a₂ b₂))

private theorem openIntervalDisjoint_spec {a₁ b₁ a₂ b₂ : ℤ}
    (h : openIntervalDisjoint a₁ b₁ a₂ b₂ = true)
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < 1) :
    (1 - t₁) * a₁ + t₁ * b₁ ≠ (1 - t₂) * a₂ + t₂ * b₂ := by
  unfold openIntervalDisjoint at h
  split_ifs at h with h1 h2 h2'
  · subst h1 h2
    have hne : (a₁ : ℝ) ≠ (a₂ : ℝ) := Int.cast_injective.ne (of_decide_eq_true h)
    intro heq
    apply hne
    linarith
  · subst h1
    have hp := pointNotInOpenInterval_spec (w := a₁) (a := a₂) (b := b₂)
      (by simp only [pointNotInOpenInterval, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]; exact h)
      ht₂0 ht₂1
    intro heq
    apply hp
    linarith
  · subst h2'
    have hp := pointNotInOpenInterval_spec (w := a₂) (a := a₁) (b := b₁)
      (by simp only [pointNotInOpenInterval, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)]; exact h)
      ht₁0 ht₁1
    intro heq
    apply hp
    linarith
  · have hbound :
        min (max (a₁ : ℝ) (b₁ : ℝ)) (max (a₂ : ℝ) (b₂ : ℝ)) ≤
          max (min (a₁ : ℝ) (b₁ : ℝ)) (min (a₂ : ℝ) (b₂ : ℝ)) := by
      have h' : ((min (max a₁ b₁) (max a₂ b₂) : ℤ) : ℝ) ≤
          ((max (min a₁ b₁) (min a₂ b₂) : ℤ) : ℝ) :=
        Int.cast_le.mpr (of_decide_eq_true h)
      simpa [Int.cast_min, Int.cast_max] using h'
    have hlt1 : min (a₁ : ℝ) (b₁ : ℝ) < (1 - t₁) * a₁ + t₁ * b₁ ∧
        (1 - t₁) * a₁ + t₁ * b₁ < max (a₁ : ℝ) (b₁ : ℝ) := by
      have h1_ne : (a₁ : ℝ) ≠ (b₁ : ℝ) := Int.cast_injective.ne h1
      rcases lt_or_gt_of_ne h1_ne with hab | hab
      · rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
        have hp1 : 0 < t₁ * ((b₁ : ℝ) - a₁) := mul_pos ht₁0 (sub_pos.mpr hab)
        have hp2 : 0 < (1 - t₁) * ((b₁ : ℝ) - a₁) := mul_pos (sub_pos.mpr ht₁1) (sub_pos.mpr hab)
        constructor <;> linarith
      · rw [min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
        have hp1 : 0 < (1 - t₁) * ((a₁ : ℝ) - b₁) := mul_pos (sub_pos.mpr ht₁1) (sub_pos.mpr hab)
        have hp2 : 0 < t₁ * ((a₁ : ℝ) - b₁) := mul_pos ht₁0 (sub_pos.mpr hab)
        constructor <;> linarith
    have hlt2 : min (a₂ : ℝ) (b₂ : ℝ) < (1 - t₂) * a₂ + t₂ * b₂ ∧
        (1 - t₂) * a₂ + t₂ * b₂ < max (a₂ : ℝ) (b₂ : ℝ) := by
      have h2_ne : (a₂ : ℝ) ≠ (b₂ : ℝ) := Int.cast_injective.ne h2'
      rcases lt_or_gt_of_ne h2_ne with hab | hab
      · rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
        have hp1 : 0 < t₂ * ((b₂ : ℝ) - a₂) := mul_pos ht₂0 (sub_pos.mpr hab)
        have hp2 : 0 < (1 - t₂) * ((b₂ : ℝ) - a₂) := mul_pos (sub_pos.mpr ht₂1) (sub_pos.mpr hab)
        constructor <;> linarith
      · rw [min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
        have hp1 : 0 < (1 - t₂) * ((a₂ : ℝ) - b₂) := mul_pos (sub_pos.mpr ht₂1) (sub_pos.mpr hab)
        have hp2 : 0 < t₂ * ((a₂ : ℝ) - b₂) := mul_pos ht₂0 (sub_pos.mpr hab)
        constructor <;> linarith
    intro heq
    rcases min_le_iff.mp hbound with hm1 | hm2
    · rcases le_max_iff.mp hm1 with h' | h' <;> linarith
    · rcases le_max_iff.mp hm2 with h' | h' <;> linarith

private theorem example_noVertexOnEdge_dec :
    ∀ u v w : Fin 10, exampleGraph.Adj u v →
      (pointNotInOpenInterval (exampleIntCoords w).1
          (exampleIntCoords u).1 (exampleIntCoords v).1 ||
        pointNotInOpenInterval (exampleIntCoords w).2
          (exampleIntCoords u).2 (exampleIntCoords v).2) = true := by
  decide

theorem example_noVertexOnEdge {u v w : Fin 10} (hadj : exampleGraph.Adj u v) :
    examplePos w ∉ openSegment ℝ (examplePos u) (examplePos v) := by
  rw [openSegment_eq_image]
  rintro ⟨t, ⟨ht0, ht1⟩, hpt⟩
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpt
  have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpt
  simp only [PiLp.add_apply, PiLp.smul_apply, examplePos_zero, examplePos_one,
    exampleCoords, smul_eq_mul] at hx hy
  rcases Bool.or_eq_true_iff.mp (example_noVertexOnEdge_dec u v w hadj) with hx' | hy'
  · exact pointNotInOpenInterval_spec hx' ht0 ht1 hx.symm
  · exact pointNotInOpenInterval_spec hy' ht0 ht1 hy.symm

private theorem example_disjointOpenEdges_dec :
    ∀ u₁ v₁ u₂ v₂ : Fin 10, exampleGraph.Adj u₁ v₁ → exampleGraph.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      (openIntervalDisjoint (exampleIntCoords u₁).1 (exampleIntCoords v₁).1
          (exampleIntCoords u₂).1 (exampleIntCoords v₂).1 ||
        openIntervalDisjoint (exampleIntCoords u₁).2 (exampleIntCoords v₁).2
          (exampleIntCoords u₂).2 (exampleIntCoords v₂).2) = true := by
  decide

theorem example_disjointOpenEdges {u₁ v₁ u₂ v₂ : Fin 10}
    (hadj₁ : exampleGraph.Adj u₁ v₁) (hadj₂ : exampleGraph.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint (openSegment ℝ (examplePos u₁) (examplePos v₁))
      (openSegment ℝ (examplePos u₂) (examplePos v₂)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [openSegment_eq_image] at hp₁ hp₂
  obtain ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ := hp₁
  obtain ⟨t₂, ⟨ht₂0, ht₂1⟩, hpt⟩ := hp₂
  have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hpt
  have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hpt
  simp only [PiLp.add_apply, PiLp.smul_apply, examplePos_zero, examplePos_one,
    exampleCoords, smul_eq_mul] at hx hy
  rcases Bool.or_eq_true_iff.mp
      (example_disjointOpenEdges_dec u₁ v₁ u₂ v₂ hadj₁ hadj₂ hne) with hx' | hy'
  · exact openIntervalDisjoint_spec hx' ht₁0 ht₁1 ht₂0 ht₂1 hx.symm
  · exact openIntervalDisjoint_spec hy' ht₁0 ht₁1 ht₂0 ht₂1 hy.symm

/-- The 10-junction planar straight-line cubic park from Bajnok's solution. -/
noncomputable def examplePark : PlanarStraightLineCubicPark exampleGraph where
  isRegular := exampleGraph_isRegular
  pos := examplePos
  pos_injective := examplePos_injective
  noVertexOnEdge := example_noVertexOnEdge
  disjointOpenEdges := example_disjointOpenEdges

private theorem neg_one_le_re_div_norm {z : ℂ} (hz : z ≠ 0) : -1 ≤ z.re / ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre := (abs_le.mp (Complex.abs_re_le_norm z)).1
  rw [le_div_iff₀ hn]
  linarith

private theorem re_div_norm_le_one {z : ℂ} (hz : z ≠ 0) : z.re / ‖z‖ ≤ 1 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre := (abs_le.mp (Complex.abs_re_le_norm z)).2
  rw [div_le_iff₀ hn]
  linarith

/-- Helper comparing `Complex.arg` of a lower-half-plane vector (`y < 0`) and an
upper-half-plane vector (`0 ≤ y`). -/
private theorem arg_lt_of_im_neg_of_im_nonneg {z₁ z₂ : ℂ} (hz₁ : z₁.im < 0) (hz₂ : 0 ≤ z₂.im) :
    Complex.arg z₁ < Complex.arg z₂ :=
  lt_of_lt_of_le ((Complex.arg_neg_iff).mpr hz₁) ((Complex.arg_nonneg_iff).mpr hz₂)

/-- Helper comparing `Complex.arg` of two lower-half-plane vectors (`z₁.im < 0`, `z₂.im < 0`)
via their real parts and norms: `z₁.re / ‖z₁‖ < z₂.re / ‖z₂‖ → arg z₁ < arg z₂`. -/
private theorem arg_lt_of_im_neg {z₁ z₂ : ℂ} (hz₁ : z₁.im < 0) (hz₂ : z₂.im < 0)
    (hcos : z₁.re / ‖z₁‖ < z₂.re / ‖z₂‖) :
    Complex.arg z₁ < Complex.arg z₂ := by
  have hne₁ : z₁ ≠ 0 := fun h ↦ hz₁.ne (congrArg Complex.im h)
  have hne₂ : z₂ ≠ 0 := fun h ↦ hz₂.ne (congrArg Complex.im h)
  rw [Complex.arg_of_im_neg hz₁, Complex.arg_of_im_neg hz₂, neg_lt_neg_iff]
  exact Real.arccos_lt_arccos (neg_one_le_re_div_norm hne₁) hcos (re_div_norm_le_one hne₂)

/-- Helper comparing `Complex.arg` of two nonzero upper-half-plane vectors (`0 ≤ z₁.im`,
`0 ≤ z₂.im`) via `z₂.re / ‖z₂‖ < z₁.re / ‖z₁‖ → arg z₁ < arg z₂`. -/
private theorem arg_lt_of_im_nonneg {z₁ z₂ : ℂ} (hz₁_im : 0 ≤ z₁.im) (hz₂_im : 0 ≤ z₂.im)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hcos : z₂.re / ‖z₂‖ < z₁.re / ‖z₁‖) :
    Complex.arg z₁ < Complex.arg z₂ := by
  rw [Complex.arg_of_im_nonneg_of_ne_zero hz₁_im hz₁,
    Complex.arg_of_im_nonneg_of_ne_zero hz₂_im hz₂]
  exact Real.arccos_lt_arccos (neg_one_le_re_div_norm hz₂) hcos (re_div_norm_le_one hz₁)

/-- Evaluates `rayComplex examplePark v w` to its concrete `(dx, dy) : ℂ`. -/
private theorem example_rayComplex_eq (v : Fin 10) (w : exampleGraph.neighborSet v) :
    examplePark.rayComplex v w =
      ⟨(exampleCoords w.1).1 - (exampleCoords v).1, (exampleCoords w.1).2 - (exampleCoords v).2⟩ :=
  rfl

/-- Concrete helper to build a neighbor in `exampleGraph`. -/
def mkNbr (v w : Fin 10) (h : exampleGraph.Adj v w := by decide) :
    exampleGraph.neighborSet v :=
  ⟨w, h⟩

/-- Concrete helper to build a dart in `exampleGraph`. -/
def mkDart (u v : Fin 10) (h : exampleGraph.Adj u v := by decide) :
    exampleGraph.Dart :=
  ⟨(u, v), h⟩

/-- The 16-step dart sequence `C → A → H → I → F → G → D → B → A → H → E → F → G → J → B → A → C`
from Bajnok's solution (`MO_MathMag_09_16.tex`, lines 131–132). -/
def exampleWalkSeq : Fin 16 → exampleGraph.Dart
  | ⟨0, _⟩ => mkDart 2 0
  | ⟨1, _⟩ => mkDart 0 7
  | ⟨2, _⟩ => mkDart 7 8
  | ⟨3, _⟩ => mkDart 8 5
  | ⟨4, _⟩ => mkDart 5 6
  | ⟨5, _⟩ => mkDart 6 3
  | ⟨6, _⟩ => mkDart 3 1
  | ⟨7, _⟩ => mkDart 1 0
  | ⟨8, _⟩ => mkDart 0 7
  | ⟨9, _⟩ => mkDart 7 4
  | ⟨10, _⟩ => mkDart 4 5
  | ⟨11, _⟩ => mkDart 5 6
  | ⟨12, _⟩ => mkDart 6 9
  | ⟨13, _⟩ => mkDart 9 1
  | ⟨14, _⟩ => mkDart 1 0
  | ⟨_, _⟩ => mkDart 0 2

private theorem norm_complex_eq_sqrt (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  ring_nf

private theorem example_rot_0 :
    let rot := examplePark.toRotationSystem.rot 0
    rot (mkNbr 0 7) = mkNbr 0 2 ∧ rot (mkNbr 0 2) = mkNbr 0 1 ∧ rot (mkNbr 0 1) = mkNbr 0 7 := by
  refine examplePark.rot_eq_of_rayAngle_lt 0 ?_ ?_
  · refine arg_lt_of_im_neg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr]) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
  · exact arg_lt_of_im_neg_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])

private theorem example_rot_1 :
    let rot := examplePark.toRotationSystem.rot 1
    rot (mkNbr 1 3) = mkNbr 1 9 ∧ rot (mkNbr 1 9) = mkNbr 1 0 ∧ rot (mkNbr 1 0) = mkNbr 1 3 := by
  refine examplePark.rot_eq_of_rayAngle_lt 1 ?_ ?_
  · refine arg_lt_of_im_neg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr]) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
    exact div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) (by positivity)
  · exact arg_lt_of_im_neg_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])

private theorem example_rot_3 :
    let rot := examplePark.toRotationSystem.rot 3
    rot (mkNbr 3 6) = mkNbr 3 1 ∧ rot (mkNbr 3 1) = mkNbr 3 2 ∧ rot (mkNbr 3 2) = mkNbr 3 6 := by
  refine examplePark.rot_eq_of_rayAngle_lt 3 ?_ ?_
  · exact arg_lt_of_im_neg_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 3 (mkNbr 3 1))
      (examplePark.rayComplex_ne_zero 3 (mkNbr 3 2)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
    have hneg : (-2 : ℝ) / Real.sqrt 4 < 0 :=
      div_neg_of_neg_of_pos (show (-2 : ℝ) < 0 by norm_num) (by positivity)
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    exact hneg.trans hpos

private theorem example_rot_4 :
    let rot := examplePark.toRotationSystem.rot 4
    rot (mkNbr 4 7) = mkNbr 4 5 ∧ rot (mkNbr 4 5) = mkNbr 4 2 ∧ rot (mkNbr 4 2) = mkNbr 4 7 := by
  refine examplePark.rot_eq_of_rayAngle_lt 4 ?_ ?_
  · exact arg_lt_of_im_neg_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 4 (mkNbr 4 5))
      (examplePark.rayComplex_ne_zero 4 (mkNbr 4 2)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]

private theorem example_rot_5 :
    let rot := examplePark.toRotationSystem.rot 5
    rot (mkNbr 5 8) = mkNbr 5 6 ∧ rot (mkNbr 5 6) = mkNbr 5 4 ∧ rot (mkNbr 5 4) = mkNbr 5 8 := by
  refine examplePark.rot_eq_of_rayAngle_lt 5 ?_ ?_
  · exact arg_lt_of_im_neg_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 5 (mkNbr 5 6))
      (examplePark.rayComplex_ne_zero 5 (mkNbr 5 4)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]

private theorem example_rot_6 :
    let rot := examplePark.toRotationSystem.rot 6
    rot (mkNbr 6 9) = mkNbr 6 3 ∧ rot (mkNbr 6 3) = mkNbr 6 5 ∧ rot (mkNbr 6 5) = mkNbr 6 9 := by
  refine examplePark.rot_eq_of_rayAngle_lt 6 ?_ ?_
  · exact arg_lt_of_im_neg_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 6 (mkNbr 6 3))
      (examplePark.rayComplex_ne_zero 6 (mkNbr 6 5)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]

private theorem example_rot_7 :
    let rot := examplePark.toRotationSystem.rot 7
    rot (mkNbr 7 8) = mkNbr 7 4 ∧ rot (mkNbr 7 4) = mkNbr 7 0 ∧ rot (mkNbr 7 0) = mkNbr 7 8 := by
  refine examplePark.rot_eq_of_rayAngle_lt 7 ?_ ?_
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 7 (mkNbr 7 8))
      (examplePark.rayComplex_ne_zero 7 (mkNbr 7 4)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
    rw [lt_div_iff₀ (by positivity)]
    have hinv : (Real.sqrt 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h4pos : 0 < Real.sqrt 4 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (Real.sqrt 2)⁻¹ * Real.sqrt 4 < 1 * Real.sqrt 4 :=
      mul_lt_mul_of_pos_right hinv h4pos
    linarith
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 7 (mkNbr 7 4))
      (examplePark.rayComplex_ne_zero 7 (mkNbr 7 0)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]

private theorem example_rot_8 :
    let rot := examplePark.toRotationSystem.rot 8
    rot (mkNbr 8 9) = mkNbr 8 5 ∧ rot (mkNbr 8 5) = mkNbr 8 7 ∧ rot (mkNbr 8 7) = mkNbr 8 9 := by
  refine examplePark.rot_eq_of_rayAngle_lt 8 ?_ ?_
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 8 (mkNbr 8 9))
      (examplePark.rayComplex_ne_zero 8 (mkNbr 8 5)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 8 (mkNbr 8 5))
      (examplePark.rayComplex_ne_zero 8 (mkNbr 8 7)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
    exact div_neg_of_neg_of_pos (show (-2 : ℝ) < 0 by norm_num) (by positivity)

private theorem example_rot_9 :
    let rot := examplePark.toRotationSystem.rot 9
    rot (mkNbr 9 1) = mkNbr 9 6 ∧ rot (mkNbr 9 6) = mkNbr 9 8 ∧ rot (mkNbr 9 8) = mkNbr 9 1 := by
  refine examplePark.rot_eq_of_rayAngle_lt 9 ?_ ?_
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 9 (mkNbr 9 1))
      (examplePark.rayComplex_ne_zero 9 (mkNbr 9 6)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
    have hsq : (2 : ℝ) < Real.sqrt 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · refine arg_lt_of_im_nonneg
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (by norm_num [example_rayComplex_eq, exampleCoords, exampleIntCoords, mkNbr])
      (examplePark.rayComplex_ne_zero 9 (mkNbr 9 6))
      (examplePark.rayComplex_ne_zero 9 (mkNbr 9 8)) ?_
    rw [example_rayComplex_eq, example_rayComplex_eq]
    norm_num [exampleCoords, exampleIntCoords, mkNbr, norm_complex_eq_sqrt]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 : Real.sqrt 4 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- The 16-step dart sequence returns to its starting junction `C` (`2 : Fin 10`). -/
theorem exampleWalkSeq_closed :
    (exampleWalkSeq ⟨15, by decide⟩).snd = (exampleWalkSeq ⟨0, by decide⟩).fst := by
  decide

/-- The 16-step dart sequence does not visit `C` (`2 : Fin 10`) prior to its final step. -/
theorem exampleWalkSeq_first_return (k : Fin 15) :
    (exampleWalkSeq ⟨k.1, by omega⟩).snd ≠ (exampleWalkSeq ⟨0, by decide⟩).fst := by
  fin_cases k <;> decide

private theorem exampleWalkSeq_entries_zero :
    (Finset.univ.filter fun k : Fin 16 ↦ (exampleWalkSeq k).snd = 0).card = 3 := by
  decide

/-- The explicit 16-step closed alternating walk in `examplePark`. -/
noncomputable def exampleClosedWalk : AlternatingClosedWalk examplePark.toRotationSystem where
  length := 16
  length_pos := by decide
  walk := exampleWalkSeq
  step_turn k hk := by
    have h0 := example_rot_0
    have h1 := example_rot_1
    have h3 := example_rot_3
    have h4 := example_rot_4
    have h5 := example_rot_5
    have h6 := example_rot_6
    have h7 := example_rot_7
    have h8 := example_rot_8
    have h9 := example_rot_9
    have hk15 : k < 15 := by omega
    interval_cases k
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 0).symm_apply_eq.mpr
        h0.1.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h7.2.2).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 8).symm_apply_eq.mpr
        h8.2.1.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h5.1).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 6).symm_apply_eq.mpr
        h6.2.1.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h3.1).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 1).symm_apply_eq.mpr
        h1.2.2.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h0.2.2).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 7).symm_apply_eq.mpr
        h7.2.1.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h4.1).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 5).symm_apply_eq.mpr
        h5.2.1.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h6.2.2).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 9).symm_apply_eq.mpr
        h9.1.symm)).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val h1.2.1).symm
    · apply Dart.ext; refine Prod.ext rfl ?_
      exact (congrArg Subtype.val ((examplePark.toRotationSystem.rot 0).symm_apply_eq.mpr
        h0.2.1.symm)).symm
  closed := exampleWalkSeq_closed
  first_return k hk := exampleWalkSeq_first_return ⟨k, by omega⟩

/-- **USAMO 2021 Problem 2 (Achievability)**: in the 10-junction planar straight-line cubic
park `examplePark`, the 16-step closed alternating walk `exampleClosedWalk` enters junction
`A` (`0 : Fin 10`) exactly `3` times. -/
theorem usamo2021_problem2_achievable :
    junctionEntries exampleClosedWalk 0 = 3 :=
  exampleWalkSeq_entries_zero

end Achievability

end Papers.arxiv_2406_09518
