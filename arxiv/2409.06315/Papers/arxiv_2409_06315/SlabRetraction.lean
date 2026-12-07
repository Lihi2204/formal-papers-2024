module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06315.Domination
public import Papers.arxiv_2409_06315.SlabComplex

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Slab Step Retractions and Upper Homotopy Equivalence

For a right-angled Artin group `Γ.RightAngledArtinGroup` with nonnegative weights `n : V → ℕ`,
connected living subgraph `livingGraph Γ φ`, and $1$-dominating living vertex set
`IsOneDominating Γ (livingVerts Γ φ)`, this module introduces the slab retraction frame
`SlabRetractionFrame`, constructs the combinatorial upward and downward step retractions
`stepRetractUpFG` and `stepRetractDownFG` together with the iterated retraction `slabRetractFG`
onto the base slab `[0, 3 * maxWeight n]`, defines the finite and cycle-augmented base relator sets
`slabFiniteRelators` and `slabCycleRelators`, and proves the upward homotopy-equivalence lemmas
`mk_incl_stepRetractUpFG` and `stepRetractUpFG_mem_normalClosure`. All declarations live inside
`namespace Papers.arxiv_2409_06315`.

## Main declarations

* `SlabRetractionFrame`, `SlabRetractionFrame.pos_of_living`,
  `SlabRetractionFrame.mem_livingVerts_iff_pos`, `SlabRetractionFrame.maxWeight_pos`,
  `exists_slabRetractionFrame`:
  retraction frame (base living vertex, base spanning tree, living-graph walks to the base vertex,
  and living neighbors of dead vertices) and its existence from surjectivity, connectivity, and
  $0$-domination.
* `elbowUpFG`, `pushUpFG`, `stepRetractUpFG`, `elbowDownFG`, `pushDownFG`, `stepRetractDownFG`:
  corner elbows, walk-push words, and single-step top/bottom free-group retractions.
* `slabRetractUpFromFG`, `slabRetractUpFG`, `slabRetractDownFG`, `slabRetractFG`,
  `slabFiniteRelators`, `finite_slabFiniteRelators`, `slabCycleRelators`:
  iterated retractions onto `[0, 3 * maxWeight n]` and the finite and cycle-augmented relator
  families.
* `mk_incl_pushUpFG`, `mk_incl_stepRetractUpFG`, `stepRetractUpFG_mem_normalClosure`:
  upward step homotopy-equivalence lemmas under `IsOneDominating`.

## Source correspondence

Anchors refer to `main.tex`:

* Theorem 3.14 (lines 797--915) and Theorem 3.16 (lines 930--950): `SlabRetractionFrame`,
  `exists_slabRetractionFrame`, `elbowUpFG`, `pushUpFG`,
  `stepRetractUpFG`, `elbowDownFG`, `pushDownFG`, `stepRetractDownFG`, `slabRetractFG`,
  `slabFiniteRelators`, `finite_slabFiniteRelators`, `slabCycleRelators`,
  `mk_incl_stepRetractUpFG`, `stepRetractUpFG_mem_normalClosure` (used in `SlabPresentation.lean`
  to prove the cycle and finite slab presentations).

## Formalization Notes

* **Discrepancy 1 (lines 168 & 495)**: Connectedness of every dead vertex's living link in
  `IsOneDominating Γ (livingVerts Γ φ)` is essential to transport the chosen living neighbor
  `deadNeighbor v` along a living-link walk in mixed living-dead (`LD`/`DL`) critical squares and to
  join a common living neighbor in dead-dead (`DD`) critical squares.
* **Discrepancy 3 (lines 797--950)**: `slabCycleRelators` and `slabFiniteRelators` express the base
  slab `[0, 3 * maxWeight n]` relations directly on `SlabEdge n 0 (3 * maxWeight n)`, avoiding the
  telescoping collapse of the literal word formula before Reidemeister rewriting.
-/

public section

namespace Papers.arxiv_2409_06315

open TauCeti SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### 1. Retraction frame, corner elbows, walk-push words, and step retractions -/

section RetractDefs

variable {V : Type*} [Fintype V]

/-- Geometric retraction frame for retracting slabs toward `[0, 3 * maxWeight n]`:
a base living vertex `u₀`, a base spanning tree `T`, walks `pathToBase u` in `livingGraph Γ φ` from
each living vertex `u` to `u₀` (trivial at `u₀`), and a living neighbor `deadNeighbor d` for each
dead vertex `d ∉ livingVerts Γ φ`. -/
structure SlabRetractionFrame (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) (n : V → ℕ) where
  /-- Base living vertex `u₀`. -/
  u₀ : livingVerts Γ φ
  /-- Weight compatibility `vertexWeight Γ φ v = n v`. -/
  weight_eq : ∀ v, vertexWeight Γ φ v = (n v : ℤ)
  /-- Base slab spanning tree on `[0, 3 * maxWeight n]`. -/
  tree : BaseSlabTree n
  /-- Chosen walk in `livingGraph Γ φ` from `u` to `u₀`. -/
  pathToBase : ∀ u : livingVerts Γ φ, (livingGraph Γ φ).Walk u u₀
  /-- Basepoint normalization `pathToBase u₀ = .nil`. -/
  pathToBase_u₀ : pathToBase u₀ = .nil
  /-- Chosen living neighbor for each dead vertex `d ∉ livingVerts Γ φ`. -/
  deadNeighbor : ∀ d : V, d ∉ livingVerts Γ φ → livingVerts Γ φ
  /-- Adjacency between each dead vertex `d` and `deadNeighbor d`. -/
  adj_deadNeighbor : ∀ (d : V) (hd : d ∉ livingVerts Γ φ), Γ.Adj d (deadNeighbor d hd).1

/-- Every living vertex has strictly positive weight `0 < n u.1` under `SlabRetractionFrame`. -/
theorem SlabRetractionFrame.pos_of_living {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) (u : livingVerts Γ φ) : 0 < n u.1 := by
  have hne : vertexWeight Γ φ u.1 ≠ 0 := mem_livingVerts_iff_vertexWeight_ne_zero.mp u.2
  rw [D.weight_eq u.1] at hne; omega

/-- A vertex belongs to `livingVerts Γ φ` iff `0 < n v` under `SlabRetractionFrame`. -/
theorem SlabRetractionFrame.mem_livingVerts_iff_pos {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) {v : V} : v ∈ livingVerts Γ φ ↔ 0 < n v := by
  rw [mem_livingVerts_iff_vertexWeight_ne_zero, D.weight_eq v]; omega

/-- Positivity `0 < maxWeight n` whenever `SlabRetractionFrame` exists. -/
theorem SlabRetractionFrame.maxWeight_pos {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) : 0 < maxWeight n :=
  maxWeight_pos_of_exists_pos ⟨D.u₀.1, D.pos_of_living D.u₀⟩

/-- Existence of `SlabRetractionFrame` from surjectivity of `φ`, nonnegative weights,
connectedness of `livingGraph Γ φ`, and $0$-domination `IsZeroDominating Γ (livingVerts Γ φ)`. -/
theorem exists_slabRetractionFrame (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) {n : V → ℕ}
    (hsurj : Function.Surjective φ) (hn : ∀ v, vertexWeight Γ φ v = (n v : ℤ))
    (hconn : (livingGraph Γ φ).Connected) (hdom0 : IsZeroDominating Γ (livingVerts Γ φ)) :
    Nonempty (SlabRetractionFrame Γ φ n) := by
  classical
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨g_raag, hg_raag⟩ := hsurj (Multiplicative.ofAdd 1)
  have hsurj_fg : ∃ g : FreeGroup V,
      charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd 1 := by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective (commutatorRelators Γ)
      (presentedGroupEquiv Γ g_raag)
    have hlift : FreeGroup.lift Γ.raagGen w = g_raag := by
      apply (presentedGroupEquiv Γ).injective
      have hc : (presentedGroupEquiv Γ).toMonoidHom.comp (FreeGroup.lift Γ.raagGen) =
          PresentedGroup.mk (commutatorRelators Γ) := by
        apply FreeGroup.ext_hom; intro v
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of,
          presentedGroupEquiv_raagGen]; rfl
      have hcw := DFunLike.congr_fun hc w
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw] using hcw
    have hch : charLift (fun v ↦ (n v : ℤ)) = φ.comp (FreeGroup.lift Γ.raagGen) := by
      apply FreeGroup.ext_hom; intro v; simp [← ofAdd_vertexWeight, hn v]
    exact ⟨w, by rw [hch, MonoidHom.comp_apply, hlift, hg_raag]⟩
  obtain ⟨T⟩ := exists_baseSlabTree n hsurj_fg
  exact ⟨{
    u₀ := u₀
    weight_eq := hn
    tree := T
    pathToBase := fun u ↦
      if h : u = u₀ then h ▸ .nil else Classical.choice (hconn.preconnected u u₀)
    pathToBase_u₀ := dite_eq_left rfl
    deadNeighbor := fun d hd ↦
      ⟨Classical.choose ((isZeroDominating_iff.mp hdom0) d hd),
        (Classical.choose_spec ((isZeroDominating_iff.mp hdom0) d hd)).1⟩
    adj_deadNeighbor := fun d hd ↦
      (Classical.choose_spec ((isZeroDominating_iff.mp hdom0) d hd)).2 }⟩

/-- Upper corner elbow word at ceiling `b` (for `a ≤ 0` and `3 * M ≤ b`) along an edge `x ~ y` of
`livingGraph Γ φ`: `e(b + 1 - n x - n y, y)⁻¹ * e(b + 1 - n x - n y, x)`. -/
@[expose] def elbowUpFG {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ} (_ : (livingGraph Γ φ).Adj x y) :
    FreeGroup (SlabEdge n a b) :=
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  (FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) y.1
      (by omega) (by omega)))⁻¹ *
    FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) x.1
      (by omega) (by omega))

/-- Definitional unfolding of `elbowUpFG`. -/
theorem elbowUpFG_def {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ} (hadj : (livingGraph Γ φ).Adj x y) :
    elbowUpFG D ha hb hadj =
      (FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) y.1
        (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)
        (by have := D.pos_of_living x; omega)))⁻¹ *
      FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) x.1
        (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)
        (by have := D.pos_of_living y; omega)) := rfl

/-- Upper walk-push word `pushUpFG` along a walk `w` in `livingGraph Γ φ`. -/
@[expose] def pushUpFG {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) :
    ∀ {u v : livingVerts Γ φ}, (livingGraph Γ φ).Walk u v → FreeGroup (SlabEdge n a b)
  | _, _, .nil => 1
  | _, _, .cons hadj p => elbowUpFG D ha hb hadj * pushUpFG D ha hb p

@[simp, grind =] theorem pushUpFG_nil {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (u : livingVerts Γ φ) :
    pushUpFG D ha hb (.nil : (livingGraph Γ φ).Walk u u) = 1 := rfl

@[simp, grind =] theorem pushUpFG_cons {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v w : livingVerts Γ φ}
    (hadj : (livingGraph Γ φ).Adj u v) (p : (livingGraph Γ φ).Walk v w) :
    pushUpFG D ha hb (.cons hadj p) = elbowUpFG D ha hb hadj * pushUpFG D ha hb p := rfl

@[simp, grind =] theorem pushUpFG_append {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v w : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) (q : (livingGraph Γ φ).Walk v w) :
    pushUpFG D ha hb (p.append q) = pushUpFG D ha hb p * pushUpFG D ha hb q := by
  induction p with
  | nil => simp
  | cons hadj p ih => simp [Walk.cons_append, ih, mul_assoc]

theorem elbowUpFG_symm {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ}
    (hadj : (livingGraph Γ φ).Adj x y) :
    elbowUpFG D ha hb hadj.symm = (elbowUpFG D ha hb hadj)⁻¹ := by
  dsimp [elbowUpFG]
  have hsub : b + 1 - (n y.1 : ℤ) - (n x.1 : ℤ) = b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ) := by omega
  have he1 : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n y.1 : ℤ) - (n x.1 : ℤ)) x.1
      (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)
      (by have := D.pos_of_living y; omega) =
    mkSlabEdge (n := n) (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) x.1
      (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)
      (by have := D.pos_of_living y; omega) := Subtype.ext (Prod.ext hsub rfl)
  have he2 : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n y.1 : ℤ) - (n x.1 : ℤ)) y.1
      (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)
      (by have := D.pos_of_living x; omega) =
    mkSlabEdge (n := n) (b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)) y.1
      (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)
      (by have := D.pos_of_living x; omega) := Subtype.ext (Prod.ext hsub rfl)
  rw [he1, he2]; group

@[simp, grind =] theorem pushUpFG_reverse {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) :
    pushUpFG D ha hb p.reverse = (pushUpFG D ha hb p)⁻¹ := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [Walk.reverse_cons, pushUpFG_append, pushUpFG_cons, pushUpFG_cons, pushUpFG_nil, mul_one,
      ih, elbowUpFG_symm, mul_inv_rev]

@[simp] theorem slabInclFG_pushUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b a' : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (ha' : a' ≤ a)
    {u v : livingVerts Γ φ} (w : (livingGraph Γ φ).Walk u v) :
    slabInclFG ha' (le_refl b) (pushUpFG D ha hb w) =
      pushUpFG D (le_trans ha' ha) hb w := by
  induction w with
  | nil => simp [pushUpFG_nil D]
  | cons hadj p ih => simp [pushUpFG_cons D, elbowUpFG, ih]

/-- Single-step ceiling retraction `FreeGroup (SlabEdge n a (b + 1)) →* FreeGroup (SlabEdge n a b)`
(for `a ≤ 0` and `3 * M ≤ b`). -/
@[expose] noncomputable def stepRetractUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) :
    FreeGroup (SlabEdge n a (b + 1)) →* FreeGroup (SlabEdge n a b) :=
  FreeGroup.lift fun e ↦
    if h_old : e.1.1 + (n e.1.2 : ℤ) ≤ b then
      FreeGroup.of (mkSlabEdge e.1.1 e.1.2 e.2.1 h_old)
    else if h_pos : 0 < n e.1.2 then
      pushUpFG D ha hb (D.pathToBase ⟨e.1.2, D.mem_livingVerts_iff_pos.mpr h_pos⟩)
    else
      let hd : e.1.2 ∉ livingVerts Γ φ := fun hm ↦ h_pos (D.pos_of_living ⟨e.1.2, hm⟩)
      let u_d := D.deadNeighbor e.1.2 hd
      have hu1 := D.pos_of_living u_d; have huM := natCast_le_maxWeight n u_d.1
      have hn0 : n e.1.2 = 0 := by omega
      (pushUpFG D ha hb (D.pathToBase u_d))⁻¹ *
        FreeGroup.of (mkSlabEdge (b + 1 - (n u_d.1 : ℤ)) e.1.2
          (by omega) (by rw [hn0]; omega)) *
        pushUpFG D ha hb (D.pathToBase u_d)

/-- Lower corner elbow word at floor `a` (for `a ≤ 0` and `3 * M ≤ b`) along `x ~ y` in
`livingGraph Γ φ`: `e(a - 1 + n x, y) * e(a - 1 + n y, x)⁻¹`. -/
@[expose] def elbowDownFG {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ} (_ : (livingGraph Γ φ).Adj x y) :
    FreeGroup (SlabEdge n a b) :=
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  FreeGroup.of (mkSlabEdge (a - 1 + (n x.1 : ℤ)) y.1 (by omega) (by omega)) *
    (FreeGroup.of (mkSlabEdge (a - 1 + (n y.1 : ℤ)) x.1 (by omega) (by omega)))⁻¹

/-- Definitional unfolding of `elbowDownFG`. -/
theorem elbowDownFG_def {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ} (hadj : (livingGraph Γ φ).Adj x y) :
    elbowDownFG D ha hb hadj =
      FreeGroup.of (mkSlabEdge (a - 1 + (n x.1 : ℤ)) y.1
        (by have := D.pos_of_living x; omega)
        (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)) *
      (FreeGroup.of (mkSlabEdge (a - 1 + (n y.1 : ℤ)) x.1
        (by have := D.pos_of_living y; omega)
        (by have := natCast_le_maxWeight n x.1; have := natCast_le_maxWeight n y.1; omega)))⁻¹ :=
  rfl

/-- Lower walk-push word `pushDownFG` along a walk `w` in `livingGraph Γ φ`. -/
@[expose] def pushDownFG {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) :
    ∀ {u v : livingVerts Γ φ}, (livingGraph Γ φ).Walk u v → FreeGroup (SlabEdge n a b)
  | _, _, .nil => 1
  | _, _, .cons hadj p => elbowDownFG D ha hb hadj * pushDownFG D ha hb p

@[simp, grind =] theorem pushDownFG_nil {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (u : livingVerts Γ φ) :
    pushDownFG D ha hb (.nil : (livingGraph Γ φ).Walk u u) = 1 := rfl

@[simp, grind =] theorem pushDownFG_cons {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v w : livingVerts Γ φ}
    (hadj : (livingGraph Γ φ).Adj u v) (p : (livingGraph Γ φ).Walk v w) :
    pushDownFG D ha hb (.cons hadj p) = elbowDownFG D ha hb hadj * pushDownFG D ha hb p := rfl

@[simp, grind =] theorem pushDownFG_append {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v w : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) (q : (livingGraph Γ φ).Walk v w) :
    pushDownFG D ha hb (p.append q) = pushDownFG D ha hb p * pushDownFG D ha hb q := by
  induction p with
  | nil => simp
  | cons hadj p ih => simp [Walk.cons_append, ih, mul_assoc]

theorem elbowDownFG_symm {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ}
    (hadj : (livingGraph Γ φ).Adj x y) :
    elbowDownFG D ha hb hadj.symm = (elbowDownFG D ha hb hadj)⁻¹ := by
  rw [elbowDownFG_def D, elbowDownFG_def D]; group

@[simp, grind =] theorem pushDownFG_reverse {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) :
    pushDownFG D ha hb p.reverse = (pushDownFG D ha hb p)⁻¹ := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [Walk.reverse_cons, pushDownFG_append, pushDownFG_cons, pushDownFG_cons, pushDownFG_nil,
      mul_one, ih, elbowDownFG_symm, mul_inv_rev]

@[simp] theorem slabInclFG_pushDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b b' : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (hb' : b ≤ b')
    {u v : livingVerts Γ φ} (w : (livingGraph Γ φ).Walk u v) :
    slabInclFG (le_refl a) hb' (pushDownFG D ha hb w) =
      pushDownFG D ha (le_trans hb hb') w := by
  induction w with
  | nil => simp [pushDownFG_nil D]
  | cons hadj p ih => simp [pushDownFG_cons D, elbowDownFG, ih]

/-- Single-step floor retraction `FreeGroup (SlabEdge n (a - 1) b) →* FreeGroup (SlabEdge n a b)`
(for `a ≤ 0` and `3 * M ≤ b`). -/
@[expose] noncomputable def stepRetractDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) :
    FreeGroup (SlabEdge n (a - 1) b) →* FreeGroup (SlabEdge n a b) :=
  FreeGroup.lift fun e ↦
    if h_old : a ≤ e.1.1 then
      FreeGroup.of (mkSlabEdge e.1.1 e.1.2 h_old e.2.2)
    else if h_pos : 0 < n e.1.2 then
      (pushDownFG D ha hb (D.pathToBase ⟨e.1.2, D.mem_livingVerts_iff_pos.mpr h_pos⟩))⁻¹
    else
      let hd : e.1.2 ∉ livingVerts Γ φ := fun hm ↦ h_pos (D.pos_of_living ⟨e.1.2, hm⟩)
      let u_d := D.deadNeighbor e.1.2 hd
      have hu1 := D.pos_of_living u_d; have huM := natCast_le_maxWeight n u_d.1
      have hn0 : n e.1.2 = 0 := by omega
      (pushDownFG D ha hb (D.pathToBase u_d))⁻¹ *
        FreeGroup.of (mkSlabEdge (a - 1 + (n u_d.1 : ℤ)) e.1.2
          (by omega) (by rw [hn0]; omega)) *
        pushDownFG D ha hb (D.pathToBase u_d)

/-- Generator evaluation of `stepRetractDownFG` on an interior edge `a ≤ e.1.1`. -/
theorem stepRetractDownFG_of_old {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (e : SlabEdge n (a - 1) b) (h_old : a ≤ e.1.1) :
    stepRetractDownFG D ha hb (FreeGroup.of e) =
      FreeGroup.of (mkSlabEdge e.1.1 e.1.2 h_old e.2.2) := by
  have _ := D.weight_eq
  rw [stepRetractDownFG, FreeGroup.lift_apply_of, dite_eq_left h_old]

/-- Generator evaluation of `stepRetractDownFG` on a boundary living edge `¬ a ≤ e.1.1`,
`0 < n e.1.2`. -/
theorem stepRetractDownFG_of_living {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (e : SlabEdge n (a - 1) b) (h_old : ¬ a ≤ e.1.1) (h_pos : 0 < n e.1.2) :
    stepRetractDownFG D ha hb (FreeGroup.of e) =
      (pushDownFG D ha hb (D.pathToBase ⟨e.1.2, D.mem_livingVerts_iff_pos.mpr h_pos⟩))⁻¹ := by
  have _ := D.weight_eq
  rw [stepRetractDownFG, FreeGroup.lift_apply_of, dite_eq_right h_old, dite_eq_left h_pos]

/-- Generator evaluation of `stepRetractDownFG` on a boundary dead edge `¬ a ≤ e.1.1`,
`¬ 0 < n e.1.2`. -/
theorem stepRetractDownFG_of_dead {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (e : SlabEdge n (a - 1) b) (h_old : ¬ a ≤ e.1.1) (h_pos : ¬ 0 < n e.1.2) :
    stepRetractDownFG D ha hb (FreeGroup.of e) =
      let hd : e.1.2 ∉ livingVerts Γ φ := fun hm ↦ h_pos (D.pos_of_living ⟨e.1.2, hm⟩)
      let u_d := D.deadNeighbor e.1.2 hd
      (pushDownFG D ha hb (D.pathToBase u_d))⁻¹ *
        FreeGroup.of (mkSlabEdge (a - 1 + (n u_d.1 : ℤ)) e.1.2
          (by have := D.pos_of_living u_d; omega)
          (by have := natCast_le_maxWeight n u_d.1; omega)) *
        pushDownFG D ha hb (D.pathToBase u_d) := by
  rw [stepRetractDownFG, FreeGroup.lift_apply_of, dite_eq_right h_old, dite_eq_right h_pos]

/-- Left-inverse property `stepRetractUpFG ∘ slabInclFG = id`. -/
@[simp] theorem stepRetractUpFG_slabInclFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (w : FreeGroup (SlabEdge n a b)) :
    stepRetractUpFG D ha hb (slabInclFG (le_refl a) (by omega) w) = w := by
  have hc : (stepRetractUpFG D ha hb).comp (slabInclFG (le_refl a) (by omega)) =
      MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro e
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, slabInclFG_of, stepRetractUpFG,
      FreeGroup.lift_apply_of]
    have hold : (slabEdgeIncl (le_refl a) (by omega : b ≤ b + 1) e).1.1 +
        (n (slabEdgeIncl (le_refl a) (by omega : b ≤ b + 1) e).1.2 : ℤ) ≤ b := e.2.2
    rw [dite_eq_left hold]
    exact congrArg FreeGroup.of (Subtype.ext rfl)
  exact DFunLike.congr_fun hc w

/-- Left-inverse property `stepRetractDownFG ∘ slabInclFG = id`. -/
@[simp] theorem stepRetractDownFG_slabInclFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (w : FreeGroup (SlabEdge n a b)) :
    stepRetractDownFG D ha hb (slabInclFG (by omega) (le_refl b) w) = w := by
  have hc : (stepRetractDownFG D ha hb).comp (slabInclFG (by omega) (le_refl b)) =
      MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro e
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, slabInclFG_of, stepRetractDownFG,
      FreeGroup.lift_apply_of]
    have hold : a ≤ (slabEdgeIncl (by omega : a - 1 ≤ a) (le_refl b) e).1.1 := e.2.1
    rw [dite_eq_left hold]
    exact congrArg FreeGroup.of (Subtype.ext rfl)
  exact DFunLike.congr_fun hc w

/-- Compatibility of `stepRetractUpFG` with lowering the floor from `a` to `a' ≤ a`. -/
theorem slabInclFG_stepRetractUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a a' b : ℤ} (ha : a ≤ 0) (ha' : a' ≤ a) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (w : FreeGroup (SlabEdge n a (b + 1))) :
    slabInclFG ha' (le_refl b) (stepRetractUpFG D ha hb w) =
      stepRetractUpFG D (le_trans ha' ha) hb (slabInclFG ha' (le_refl (b + 1)) w) := by
  have hc : (slabInclFG ha' (le_refl b)).comp (stepRetractUpFG D ha hb) =
      (stepRetractUpFG D (le_trans ha' ha) hb).comp (slabInclFG ha' (le_refl (b + 1))) := by
    apply FreeGroup.ext_hom; intro e
    simp only [MonoidHom.comp_apply, slabInclFG_of, stepRetractUpFG, FreeGroup.lift_apply_of,
      slabEdgeIncl_val]
    by_cases hold : e.1.1 + (n e.1.2 : ℤ) ≤ b
    · rw [dite_eq_left hold, dite_eq_left hold, slabInclFG_of]
      exact congrArg FreeGroup.of (Subtype.ext rfl)
    · rw [dite_eq_right hold, dite_eq_right hold]
      by_cases hpos : 0 < n e.1.2
      · rw [dite_eq_left hpos, dite_eq_left hpos, slabInclFG_pushUpFG]; rfl
      · rw [dite_eq_right hpos, dite_eq_right hpos, map_mul, map_mul, map_inv,
          slabInclFG_pushUpFG, slabInclFG_of]; rfl
  exact DFunLike.congr_fun hc w

/-- Compatibility of `stepRetractDownFG` with raising the ceiling from `b` to `b' ≥ b`. -/
theorem slabInclFG_stepRetractDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b b' : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (hb' : b ≤ b')
    (w : FreeGroup (SlabEdge n (a - 1) b)) :
    slabInclFG (le_refl a) hb' (stepRetractDownFG D ha hb w) =
      stepRetractDownFG D ha (le_trans hb hb') (slabInclFG (le_refl (a - 1)) hb' w) := by
  have hc : (slabInclFG (le_refl a) hb').comp (stepRetractDownFG D ha hb) =
      (stepRetractDownFG D ha (le_trans hb hb')).comp (slabInclFG (le_refl (a - 1)) hb') := by
    apply FreeGroup.ext_hom; intro e
    simp only [MonoidHom.comp_apply, slabInclFG_of, stepRetractDownFG, FreeGroup.lift_apply_of,
      slabEdgeIncl_val]
    by_cases hold : a ≤ e.1.1
    · rw [dite_eq_left hold, dite_eq_left hold, slabInclFG_of]
      exact congrArg FreeGroup.of (Subtype.ext rfl)
    · rw [dite_eq_right hold, dite_eq_right hold]
      by_cases hpos : 0 < n e.1.2
      · rw [dite_eq_left hpos, dite_eq_left hpos, map_inv, slabInclFG_pushDownFG]; rfl
      · rw [dite_eq_right hpos, dite_eq_right hpos, map_mul, map_mul, map_inv,
          slabInclFG_pushDownFG, slabInclFG_of]; rfl
  exact DFunLike.congr_fun hc w

/-- Iterated ceiling retraction from `[a, 3 * M + k]` down to `[a, 3 * M]`. -/
@[expose] noncomputable def slabRetractUpFromFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (a : ℤ) (ha : a ≤ 0) :
    ∀ k : ℕ, FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ) + k)) →*
      FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ)))
  | 0 => slabInclFG (le_refl a) (by omega)
  | k + 1 =>
    (slabRetractUpFromFG D a ha k).comp
      ((stepRetractUpFG D ha (b := 3 * (maxWeight n : ℤ) + k) (by omega)).comp
        (slabInclFG (le_refl a) (by omega)))

/-- Base case `k = 0` of `slabRetractUpFromFG`. -/
theorem slabRetractUpFromFG_zero {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (a : ℤ) (ha : a ≤ 0) (w : FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ) + (0 : ℕ)))) :
    slabRetractUpFromFG D a ha 0 w = slabInclFG (le_refl a) (by omega) w := rfl

/-- Step case `k + 1` of `slabRetractUpFromFG`. -/
theorem slabRetractUpFromFG_succ {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (a : ℤ) (ha : a ≤ 0) (k : ℕ)
    (w : FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ) + (k + 1 : ℕ)))) :
    slabRetractUpFromFG D a ha (k + 1) w =
      slabRetractUpFromFG D a ha k
        (stepRetractUpFG D ha (b := 3 * (maxWeight n : ℤ) + k) (by omega)
          (slabInclFG (le_refl a) (by omega) w)) := by
  change (slabRetractUpFromFG D a ha k).comp _ w = _
  rfl

/-- Iterated ceiling retraction on `[0, 3 * M + k] → [0, 3 * M]`. -/
noncomputable abbrev slabRetractUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k : ℕ) : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ) + k)) →*
      FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ))) :=
  slabRetractUpFromFG D 0 (le_refl 0) k

/-- Definitional equation for `slabRetractUpFG`. -/
theorem slabRetractUpFG_def {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k : ℕ) : slabRetractUpFG D k = slabRetractUpFromFG D 0 (le_refl 0) k := rfl

/-- Iterated floor retraction on `[-k, 3 * M] → [0, 3 * M]`. -/
@[expose] noncomputable def slabRetractDownFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n) :
    ∀ k : ℕ, FreeGroup (SlabEdge n (-(k : ℤ)) (3 * (maxWeight n : ℤ))) →*
      FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))
  | 0 => slabInclFG (by omega) (le_refl _)
  | k + 1 =>
    (slabRetractDownFG D k).comp
      ((stepRetractDownFG D (a := -(k : ℤ)) (by omega) (le_refl _)).comp
        (slabInclFG (by omega) (le_refl _)))

/-- Base case `k = 0` of `slabRetractDownFG`. -/
theorem slabRetractDownFG_zero {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (w : FreeGroup (SlabEdge n (-(0 : ℕ) : ℤ) (3 * (maxWeight n : ℤ)))) :
    slabRetractDownFG D 0 w = slabInclFG (by omega) (le_refl _) w := rfl

/-- Step case `k + 1` of `slabRetractDownFG`. -/
theorem slabRetractDownFG_succ {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k : ℕ) (w : FreeGroup (SlabEdge n (-((k + 1 : ℕ) : ℤ)) (3 * (maxWeight n : ℤ)))) :
    slabRetractDownFG D (k + 1) w =
      slabRetractDownFG D k
        (stepRetractDownFG D (a := -(k : ℤ)) (by omega) (le_refl _)
          (slabInclFG (by omega) (le_refl _) w)) := by
  change (slabRetractDownFG D k).comp _ w = _
  rfl

/-- Full two-sided retraction from `[-k₁, 3 * M + k₂]` onto `[0, 3 * M]`: first retract the ceiling
from `3 * M + k₂` to `3 * M`, then retract the floor from `-k₁` to `0`. -/
@[expose] noncomputable def slabRetractFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k₁ k₂ : ℕ) :
    FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂)) →*
      FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ))) :=
  (slabRetractDownFG D k₁).comp (slabRetractUpFromFG D (-(k₁ : ℤ)) (by omega) k₂)

/-- Evaluation of `slabRetractFG`. -/
theorem slabRetractFG_apply {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k₁ k₂ : ℕ) (w : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))) :
    slabRetractFG D k₁ k₂ w =
      slabRetractDownFG D k₁ (slabRetractUpFromFG D (-(k₁ : ℤ)) (by omega) k₂ w) := rfl

/-- Compatibility of `slabRetractUpFromFG` with lowering the floor from `a` to `a' ≤ a`. -/
theorem slabInclFG_slabRetractUpFromFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a a' : ℤ} (ha : a ≤ 0) (ha' : a' ≤ a) (k : ℕ)
    (w : FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ) + k))) :
    slabInclFG ha' (le_refl _) (slabRetractUpFromFG D a ha k w) =
      slabRetractUpFromFG D a' (le_trans ha' ha) k (slabInclFG ha' (le_refl _) w) := by
  induction k with
  | zero =>
    simp only [slabRetractUpFromFG_zero D]
    have h1 := slabInclFG_comp (n := n) (a₁ := a) (b₁ := 3 * (maxWeight n : ℤ) + (0 : ℕ))
      (a₂ := a) (b₂ := 3 * (maxWeight n : ℤ)) (a₃ := a') (b₃ := 3 * (maxWeight n : ℤ))
      (le_refl a) (by omega) ha' (le_refl _)
    have h2 := slabInclFG_comp (n := n) (a₁ := a) (b₁ := 3 * (maxWeight n : ℤ) + (0 : ℕ))
      (a₂ := a') (b₂ := 3 * (maxWeight n : ℤ) + (0 : ℕ)) (a₃ := a') (b₃ := 3 * (maxWeight n : ℤ))
      ha' (le_refl _) (le_refl a') (by omega)
    exact DFunLike.congr_fun (h1.trans h2.symm) w
  | succ k ih =>
    simp only [slabRetractUpFromFG_succ D]
    rw [ih, slabInclFG_stepRetractUpFG D]; congr 2
    have h1 := slabInclFG_comp (n := n) (a₁ := a) (b₁ := 3 * (maxWeight n : ℤ) + (k + 1 : ℕ))
      (a₂ := a) (b₂ := 3 * (maxWeight n : ℤ) + k + 1)
      (a₃ := a') (b₃ := 3 * (maxWeight n : ℤ) + k + 1)
      (le_refl a) (by omega) ha' (le_refl _)
    have h2 := slabInclFG_comp (n := n) (a₁ := a) (b₁ := 3 * (maxWeight n : ℤ) + (k + 1 : ℕ))
      (a₂ := a') (b₂ := 3 * (maxWeight n : ℤ) + (k + 1 : ℕ))
      (a₃ := a') (b₃ := 3 * (maxWeight n : ℤ) + k + 1)
      ha' (le_refl _) (le_refl a') (by omega)
    exact DFunLike.congr_fun (h1.trans h2.symm) w

/-- Left-inverse property `slabRetractUpFromFG D a ha k ∘ slabInclFG = id`. -/
lemma slabRetractUpFromFG_slabInclFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (a : ℤ) (ha : a ≤ 0) (k : ℕ) (z : FreeGroup (SlabEdge n a (3 * (maxWeight n : ℤ)))) :
    slabRetractUpFromFG D a ha k (slabInclFG (le_refl a) (by omega) z) = z := by
  induction k with
  | zero =>
    simp only [slabRetractUpFromFG_zero D]
    have hc : (slabInclFG (n := n) (a := a) (b := 3 * (maxWeight n : ℤ) + (0 : ℕ))
        (a' := a) (b' := 3 * (maxWeight n : ℤ)) (le_refl a) (by omega)).comp
        (slabInclFG (a := a) (b := 3 * (maxWeight n : ℤ))
          (a' := a) (b' := 3 * (maxWeight n : ℤ) + (0 : ℕ)) (le_refl a) (by omega)) =
        MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro e; exact congrArg FreeGroup.of (Subtype.ext rfl)
    exact DFunLike.congr_fun hc z
  | succ k ih =>
    simp only [slabRetractUpFromFG_succ D]
    have heq : slabInclFG (n := n) (a := a) (b := 3 * (maxWeight n : ℤ) + (k + 1 : ℕ))
        (a' := a) (b' := 3 * (maxWeight n : ℤ) + k + 1) (le_refl a) (by omega)
        (slabInclFG (a := a) (b := 3 * (maxWeight n : ℤ))
          (a' := a) (b' := 3 * (maxWeight n : ℤ) + (k + 1 : ℕ)) (le_refl a) (by omega) z) =
        slabInclFG (a := a) (b := 3 * (maxWeight n : ℤ) + k)
          (a' := a) (b' := 3 * (maxWeight n : ℤ) + k + 1) (le_refl a) (by omega)
          (slabInclFG (a := a) (b := 3 * (maxWeight n : ℤ))
            (a' := a) (b' := 3 * (maxWeight n : ℤ) + k) (le_refl a) (by omega) z) := by
      have h1 := slabInclFG_comp (n := n) (a₁ := a) (b₁ := 3 * (maxWeight n : ℤ))
        (a₂ := a) (b₂ := 3 * (maxWeight n : ℤ) + (k + 1 : ℕ))
        (a₃ := a) (b₃ := 3 * (maxWeight n : ℤ) + k + 1)
        (le_refl a) (by omega) (le_refl a) (by omega)
      have h2 := slabInclFG_comp (n := n) (a₁ := a) (b₁ := 3 * (maxWeight n : ℤ))
        (a₂ := a) (b₂ := 3 * (maxWeight n : ℤ) + k)
        (a₃ := a) (b₃ := 3 * (maxWeight n : ℤ) + k + 1)
        (le_refl a) (by omega) (le_refl a) (by omega)
      exact DFunLike.congr_fun (h1.trans h2.symm) z
    rw [heq, stepRetractUpFG_slabInclFG D, ih]

/-- Left-inverse property `slabRetractDownFG D k ∘ slabInclFG = id`. -/
lemma slabRetractDownFG_slabInclFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k : ℕ) (z : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))) :
    slabRetractDownFG D k (slabInclFG (by omega) (le_refl _) z) = z := by
  induction k with
  | zero =>
    simp only [slabRetractDownFG_zero D]
    have hc : (slabInclFG (n := n) (a := -(0 : ℕ)) (b := 3 * (maxWeight n : ℤ))
        (a' := 0) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _)).comp
        (slabInclFG (a := 0) (b := 3 * (maxWeight n : ℤ))
          (a' := -(0 : ℕ)) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _)) =
        MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro e; exact congrArg FreeGroup.of (Subtype.ext rfl)
    exact DFunLike.congr_fun hc z
  | succ k ih =>
    simp only [slabRetractDownFG_succ D]
    have heq : slabInclFG (n := n) (a := -((k + 1 : ℕ) : ℤ)) (b := 3 * (maxWeight n : ℤ))
        (a' := -(k : ℤ) - 1) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _)
        (slabInclFG (a := 0) (b := 3 * (maxWeight n : ℤ))
          (a' := -((k + 1 : ℕ) : ℤ)) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _) z) =
        slabInclFG (a := -(k : ℤ)) (b := 3 * (maxWeight n : ℤ))
          (a' := -(k : ℤ) - 1) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _)
          (slabInclFG (a := 0) (b := 3 * (maxWeight n : ℤ))
            (a' := -(k : ℤ)) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _) z) := by
      have h1 := slabInclFG_comp (n := n) (a₁ := 0) (b₁ := 3 * (maxWeight n : ℤ))
        (a₂ := -((k + 1 : ℕ) : ℤ)) (b₂ := 3 * (maxWeight n : ℤ))
        (a₃ := -(k : ℤ) - 1) (b₃ := 3 * (maxWeight n : ℤ))
        (by omega) (le_refl _) (by omega) (le_refl _)
      have h2 := slabInclFG_comp (n := n) (a₁ := 0) (b₁ := 3 * (maxWeight n : ℤ))
        (a₂ := -(k : ℤ)) (b₂ := 3 * (maxWeight n : ℤ))
        (a₃ := -(k : ℤ) - 1) (b₃ := 3 * (maxWeight n : ℤ))
        (by omega) (le_refl _) (by omega) (le_refl _)
      exact DFunLike.congr_fun (h1.trans h2.symm) z
    rw [heq, stepRetractDownFG_slabInclFG D, ih]

/-- Left-inverse property `slabRetractFG D k₁ k₂ ∘ slabInclFG = id` on `[0, 3 * M]`. -/
@[simp] theorem slabRetractFG_slabInclFG_base {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (k₁ k₂ : ℕ) (w : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))) :
    slabRetractFG D k₁ k₂ (slabInclFG (by omega) (by omega) w) = w := by
  simp only [slabRetractFG_apply D]
  have hsplit : slabInclFG (n := n) (a := 0) (b := 3 * (maxWeight n : ℤ))
      (a' := -(k₁ : ℤ)) (b' := 3 * (maxWeight n : ℤ) + k₂)
      (by omega) (by omega) w =
      slabInclFG (a := -(k₁ : ℤ)) (b := 3 * (maxWeight n : ℤ))
        (a' := -(k₁ : ℤ)) (b' := 3 * (maxWeight n : ℤ) + k₂) (le_refl _) (by omega)
        (slabInclFG (a := 0) (b := 3 * (maxWeight n : ℤ))
          (a' := -(k₁ : ℤ)) (b' := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _) w) := by
    have hc := slabInclFG_comp (n := n) (a₁ := 0) (b₁ := 3 * (maxWeight n : ℤ))
      (a₂ := -(k₁ : ℤ)) (b₂ := 3 * (maxWeight n : ℤ))
      (a₃ := -(k₁ : ℤ)) (b₃ := 3 * (maxWeight n : ℤ) + k₂)
      (by omega) (le_refl _) (le_refl _) (by omega)
    exact (DFunLike.congr_fun hc w).symm
  rw [hsplit, slabRetractUpFromFG_slabInclFG D, slabRetractDownFG_slabInclFG D]

/-- Finite relator set on the base slab `[0, 3 * maxWeight n]`: base tree edges and base commutator
squares. -/
@[expose] def slabFiniteRelators {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) :
    Set (FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))) :=
  slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) 0 (3 * (maxWeight n : ℤ))
    (le_refl 0) (le_refl _)

/-- Finiteness of `slabFiniteRelators D`. -/
theorem finite_slabFiniteRelators {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) : (slabFiniteRelators D).Finite :=
  finite_slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) 0 (3 * (maxWeight n : ℤ))
    (le_refl 0) (le_refl _)

/-- Cycle-augmented relator set on `SlabEdge n 0 (3 * maxWeight n)`: `slabFiniteRelators D` together
with all retracted upper and lower closed-walk push words in `livingGraph Γ φ`. -/
@[expose] def slabCycleRelators {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (D : SlabRetractionFrame Γ φ n) :
    Set (FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ)))) :=
  slabFiniteRelators D ∪
    { r | ∃ (k : ℕ) (u : livingVerts Γ φ) (c : (livingGraph Γ φ).Walk u u),
      r = slabRetractUpFG D k
        (pushUpFG D (a := 0) (b := 3 * (maxWeight n : ℤ) + k) (le_refl 0) (by omega) c) } ∪
    { r | ∃ (k : ℕ) (u : livingVerts Γ φ) (c : (livingGraph Γ φ).Walk u u),
      r = slabRetractDownFG D k
        (pushDownFG D (a := -(k : ℤ)) (b := 3 * (maxWeight n : ℤ)) (by omega) (le_refl _) c) }

end RetractDefs

/-! ### 2. Homotopy-equivalence step lemmas under `IsOneDominating` -/

section StepSoundness

variable {V : Type*} [Fintype V]

/-- In `PresentedGroup (slabRelators ... a (b + 1))`, `slabInclFG (elbowUpFG b (x ~ y))` equals
`e(b + 1 - n x, x) * e(b + 1 - n y, y)⁻¹`. -/
lemma mk_incl_elbowUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {x y : livingVerts Γ φ}
    (hadj : (livingGraph Γ φ).Adj x y) :
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega))
      (slabInclFG (le_refl a) (by omega) (elbowUpFG D ha hb hadj)) =
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega))
      (FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) x.1
          (by have := natCast_le_maxWeight n x.1; omega) (by omega)) *
        (FreeGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) y.1
          (by have := natCast_le_maxWeight n y.1; omega) (by omega)))⁻¹) := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega)
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  let m := b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)
  have hsq : PresentedGroup.mk R
      (slabSquareWord m x.1 y.1 (by dsimp [m]; omega) (by dsimp [m]; omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨m, x.1, y.1, _, _, livingGraph_adj.mp hadj, rfl⟩)
  rw [slabSquareWord_def] at hsq
  have he_yv : mkSlabEdge (n := n) (a := a) (b := b + 1) (m + (n x.1 : ℤ)) y.1 (by dsimp [m]; omega)
      (by dsimp [m]; omega) =
      mkSlabEdge (n := n) (b + 1 - (n y.1 : ℤ)) y.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, m]; omega
    · rfl
  have he_xu : mkSlabEdge (n := n) (a := a) (b := b + 1) (m + (n y.1 : ℤ)) x.1 (by dsimp [m]; omega)
      (by dsimp [m]; omega) =
      mkSlabEdge (n := n) (b + 1 - (n x.1 : ℤ)) x.1 (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, m]; omega
    · rfl
  rw [he_yv, he_xu] at hsq
  simp only [elbowUpFG, map_mul, map_inv, slabInclFG_of, slabEdgeIncl_mkSlabEdge]
  change (PresentedGroup.of (mkSlabEdge m y.1 _ _))⁻¹ *
      PresentedGroup.of (mkSlabEdge m x.1 _ _) =
    PresentedGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) x.1 _ _) *
      (PresentedGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) y.1 _ _))⁻¹
  simp only [map_mul, map_inv] at hsq
  change PresentedGroup.of (mkSlabEdge m x.1 _ _) *
      PresentedGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) y.1 _ _) *
      (PresentedGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) x.1 _ _))⁻¹ *
      (PresentedGroup.of (mkSlabEdge m y.1 _ _))⁻¹ = 1 at hsq
  calc
    (PresentedGroup.of (mkSlabEdge m y.1 _ _))⁻¹ * PresentedGroup.of (mkSlabEdge m x.1 _ _)
      = (PresentedGroup.of (mkSlabEdge m y.1 _ _))⁻¹ *
          (PresentedGroup.of (mkSlabEdge m x.1 _ _) *
            PresentedGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) y.1 _ _) *
            (PresentedGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) x.1 _ _))⁻¹ *
            (PresentedGroup.of (mkSlabEdge m y.1 _ _))⁻¹)⁻¹ *
          PresentedGroup.of (mkSlabEdge m x.1 _ _) := by rw [hsq, inv_one, mul_one]
    _ = PresentedGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) x.1 _ _) *
          (PresentedGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) y.1 _ _))⁻¹ := by group

/-- Telescoping of `slabInclFG (pushUpFG b w)` along any walk `w : u → v` in `livingGraph Γ φ`
inside `PresentedGroup (slabRelators ... a (b + 1))`. -/
theorem mk_incl_pushUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {u v : livingVerts Γ φ}
    (w : (livingGraph Γ φ).Walk u v) :
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega))
      (slabInclFG (le_refl a) (by omega) (pushUpFG D ha hb w)) =
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega))
      (FreeGroup.of (mkSlabEdge (b + 1 - (n u.1 : ℤ)) u.1
          (by have := natCast_le_maxWeight n u.1; omega) (by omega)) *
        (FreeGroup.of (mkSlabEdge (b + 1 - (n v.1 : ℤ)) v.1
          (by have := natCast_le_maxWeight n v.1; omega) (by omega)))⁻¹) := by
  induction w with
  | nil => simp
  | @cons u x v hadj p ih =>
    rw [pushUpFG_cons, map_mul, map_mul, mk_incl_elbowUpFG D ha hb hadj, ih]
    simp only [← map_mul]; group

/-- Right-inverse homotopy identity `slabInclFG ∘ stepRetractUpFG = id` in
`PresentedGroup (slabRelators ... a (b + 1))`. -/
theorem mk_incl_stepRetractUpFG {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (w : FreeGroup (SlabEdge n a (b + 1))) :
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega))
      (slabInclFG (le_refl a) (by omega) (stepRetractUpFG D ha hb w)) =
    PresentedGroup.mk
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega)) w := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega)
  have hc : (PresentedGroup.mk R).comp
      ((slabInclFG (le_refl a) (by omega)).comp (stepRetractUpFG D ha hb)) =
      PresentedGroup.mk R := by
    apply FreeGroup.ext_hom; intro e
    simp only [MonoidHom.comp_apply, stepRetractUpFG, FreeGroup.lift_apply_of]
    by_cases hold : e.1.1 + (n e.1.2 : ℤ) ≤ b
    · rw [dite_eq_left hold, slabInclFG_of]
      exact congrArg (PresentedGroup.mk R ∘ FreeGroup.of) (Subtype.ext rfl)
    · rw [dite_eq_right hold]
      have htop : e.1.1 + (n e.1.2 : ℤ) = b + 1 := by have := e.2.2; omega
      by_cases hpos : 0 < n e.1.2
      · rw [dite_eq_left hpos, mk_incl_pushUpFG D ha hb]
        have htree_u₀ : PresentedGroup.mk R
            (FreeGroup.of (mkSlabEdge (b + 1 - (n D.u₀.1 : ℤ)) D.u₀.1
              (by have := natCast_le_maxWeight n D.u₀.1; omega) (by omega))) = 1 :=
          PresentedGroup.one_of_mem (Or.inl ⟨_, Or.inl (Or.inr ⟨⟨b + 1, by omega, le_rfl⟩, rfl⟩),
            rfl⟩)
        have he_eq : mkSlabEdge (n := n) (a := a) (b := b + 1) (b + 1 - (n e.1.2 : ℤ)) e.1.2
            (by have := natCast_le_maxWeight n e.1.2; omega) (by omega) = e := by
          apply Subtype.ext; apply Prod.ext
          · simp only [mkSlabEdge_val]; omega
          · rfl
        rw [map_mul, map_inv, htree_u₀, inv_one, mul_one, he_eq]
      · rw [dite_eq_right hpos]
        have hn0 : n e.1.2 = 0 := by omega
        have hm_eq : e.1.1 = b + 1 := by omega
        let hd : e.1.2 ∉ livingVerts Γ φ := fun hm ↦ hpos (D.pos_of_living ⟨e.1.2, hm⟩)
        let u_d := D.deadNeighbor e.1.2 hd
        have hadj_d : Γ.Adj u_d.1 e.1.2 := (D.adj_deadNeighbor e.1.2 hd).symm
        have htree_u₀ : PresentedGroup.mk R
            (FreeGroup.of (mkSlabEdge (b + 1 - (n D.u₀.1 : ℤ)) D.u₀.1
              (by have := natCast_le_maxWeight n D.u₀.1; omega) (by omega))) = 1 :=
          PresentedGroup.one_of_mem (Or.inl ⟨_, Or.inl (Or.inr ⟨⟨b + 1, by omega, le_rfl⟩, rfl⟩),
            rfl⟩)
        simp only [map_mul, map_inv]
        rw [mk_incl_pushUpFG D ha hb (D.pathToBase u_d), slabInclFG_of, slabEdgeIncl_mkSlabEdge]
        simp only [map_mul, map_inv]
        change (_ * (PresentedGroup.mk R (FreeGroup.of (mkSlabEdge (b + 1 - (n D.u₀.1 : ℤ)) D.u₀.1
          _ _)))⁻¹)⁻¹ * _ * (_ * (PresentedGroup.mk R (FreeGroup.of
            (mkSlabEdge (b + 1 - (n D.u₀.1 : ℤ)) D.u₀.1 _ _)))⁻¹) = _
        rw [htree_u₀, inv_one, mul_one]
        let m_d := b + 1 - (n u_d.1 : ℤ)
        have hsq : PresentedGroup.mk R
            (slabSquareWord m_d u_d.1 e.1.2
              (by dsimp [m_d]; have := natCast_le_maxWeight n u_d.1; omega)
              (by dsimp [m_d]; omega)) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨m_d, u_d.1, e.1.2, _, _, hadj_d, rfl⟩)
        rw [slabSquareWord_def] at hsq
        have he1 : mkSlabEdge (n := n) (a := a) (b := b + 1) (m_d + (n u_d.1 : ℤ)) e.1.2
            (by dsimp [m_d]; have := natCast_le_maxWeight n u_d.1; omega)
            (by dsimp [m_d]; omega) = e := by
          apply Subtype.ext; apply Prod.ext
          · simp only [mkSlabEdge_val, m_d]; omega
          · rfl
        have he2 : mkSlabEdge (n := n) (a := a) (b := b + 1) (m_d + (n e.1.2 : ℤ)) u_d.1
            (by dsimp [m_d]; have := natCast_le_maxWeight n u_d.1; omega)
            (by dsimp [m_d]; omega) =
            mkSlabEdge (n := n) m_d u_d.1
              (by dsimp [m_d]; have := natCast_le_maxWeight n u_d.1; omega)
              (by dsimp [m_d]; omega) := by
          apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
          · rfl
        rw [he1, he2] at hsq; simp only [map_mul, map_inv] at hsq
        change (PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _))⁻¹ *
            PresentedGroup.of (mkSlabEdge m_d e.1.2 _ _) *
            PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _) = PresentedGroup.of e
        change PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _) * PresentedGroup.of e *
            (PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _))⁻¹ *
            (PresentedGroup.of (mkSlabEdge m_d e.1.2 _ _))⁻¹ = 1 at hsq
        calc
          (PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _))⁻¹ *
              PresentedGroup.of (mkSlabEdge m_d e.1.2 _ _) *
              PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _)
            = (PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _))⁻¹ *
                (PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _) * PresentedGroup.of e *
                  (PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _))⁻¹ *
                  (PresentedGroup.of (mkSlabEdge m_d e.1.2 _ _))⁻¹) *
                PresentedGroup.of (mkSlabEdge m_d e.1.2 _ _) *
                PresentedGroup.of (mkSlabEdge m_d u_d.1 _ _) := by rw [hsq, mul_one]
          _ = PresentedGroup.of e := by group
  exact DFunLike.congr_fun hc w

/-- Transport of a dead-vertex edge `e(b + 1 - n x, d)` along a single edge `x ~ y` in the living
link of `d`. -/
lemma mk_dead_edge_shift_up_step {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    {a b : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) {d : V} (hd0 : n d = 0)
    {x y : livingVerts Γ φ} (hadj : (livingGraph Γ φ).Adj x y)
    (hdx : Γ.Adj d x.1) (hdy : Γ.Adj d y.1) :
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) d
        (by have := natCast_le_maxWeight n x.1; omega)
        (by have := D.pos_of_living x; omega))) =
    PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
      (elbowUpFG D ha hb hadj *
        FreeGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) d
          (by have := natCast_le_maxWeight n y.1; omega)
          (by have := D.pos_of_living y; omega)) *
        (elbowUpFG D ha hb hadj)⁻¹) := by
  set R := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb
  have hx1 := D.pos_of_living x; have hy1 := D.pos_of_living y
  have hxM := natCast_le_maxWeight n x.1; have hyM := natCast_le_maxWeight n y.1
  have hnd : (n d : ℤ) = 0 := by exact_mod_cast hd0
  let m := b + 1 - (n x.1 : ℤ) - (n y.1 : ℤ)
  have hsq_x : PresentedGroup.mk R
      (slabSquareWord m x.1 d (by dsimp [m]; omega) (by dsimp [m]; omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨m, x.1, d, _, _, hdx.symm, rfl⟩)
  have hsq_y : PresentedGroup.mk R
      (slabSquareWord m y.1 d (by dsimp [m]; omega) (by dsimp [m]; omega)) = 1 :=
    PresentedGroup.one_of_mem (Or.inr ⟨m, y.1, d, _, _, hdy.symm, rfl⟩)
  rw [slabSquareWord_def] at hsq_x hsq_y
  have hx_top : mkSlabEdge (n := n) (a := a) (b := b) (m + (n x.1 : ℤ)) d (by dsimp [m]; omega)
      (by dsimp [m]; omega) =
      mkSlabEdge (n := n) (b + 1 - (n y.1 : ℤ)) d (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, m]; omega
    · rfl
  have hy_top : mkSlabEdge (n := n) (a := a) (b := b) (m + (n y.1 : ℤ)) d (by dsimp [m]; omega)
      (by dsimp [m]; omega) =
      mkSlabEdge (n := n) (b + 1 - (n x.1 : ℤ)) d (by omega) (by omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val, m]; omega
    · rfl
  have hx_same : mkSlabEdge (n := n) (a := a) (b := b) (m + (n d : ℤ)) x.1 (by dsimp [m]; omega)
      (by dsimp [m]; omega) =
      mkSlabEdge (n := n) m x.1 (by dsimp [m]; omega) (by dsimp [m]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  have hy_same : mkSlabEdge (n := n) (a := a) (b := b) (m + (n d : ℤ)) y.1 (by dsimp [m]; omega)
      (by dsimp [m]; omega) =
      mkSlabEdge (n := n) m y.1 (by dsimp [m]; omega) (by dsimp [m]; omega) := by
    apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
    · rfl
  rw [hx_top, hx_same] at hsq_x; rw [hy_top, hy_same] at hsq_y
  simp only [elbowUpFG, map_mul, map_inv] at hsq_x hsq_y ⊢
  set ex := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) m x.1 (by dsimp [m]; omega)
    (by dsimp [m]; omega))
  set ey := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) m y.1 (by dsimp [m]; omega)
    (by dsimp [m]; omega))
  set edx := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n x.1 : ℤ)) d
    (by omega) (by omega))
  set edy := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n y.1 : ℤ)) d
    (by omega) (by omega))
  set edm := PresentedGroup.of (mkSlabEdge (n := n) (a := a) (b := b) m d (by dsimp [m]; omega)
    (by dsimp [m]; omega))
  change ex * edy * ex⁻¹ * edm⁻¹ = 1 at hsq_x
  change ey * edx * ey⁻¹ * edm⁻¹ = 1 at hsq_y
  change edx = ey⁻¹ * ex * edy * (ey⁻¹ * ex)⁻¹
  have h1 : edm = ex * edy * ex⁻¹ := by
    calc edm = (ex * edy * ex⁻¹ * edm⁻¹)⁻¹ * (ex * edy * ex⁻¹) := by group
      _ = ex * edy * ex⁻¹ := by rw [hsq_x, inv_one, one_mul]
  calc
    edx = ey⁻¹ * (ey * edx * ey⁻¹ * edm⁻¹) * edm * ey := by group
    _ = ey⁻¹ * edm * ey := by rw [hsq_y, mul_one]
    _ = ey⁻¹ * ex * edy * (ey⁻¹ * ex)⁻¹ := by rw [h1]; group

/-- Transport of a dead-vertex edge `e(b + 1 - n u, d)` along a living-link walk from `u` to `v`. -/
lemma exists_dead_edge_shift_up {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {d : V} (hd : d ∉ livingVerts Γ φ)
    (u v : livingVerts Γ φ) (hdu : Γ.Adj d u.1) (hdv : Γ.Adj d v.1) :
    ∃ q : (livingGraph Γ φ).Walk u v,
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (FreeGroup.of (mkSlabEdge (b + 1 - (n u.1 : ℤ)) d
          (by have := natCast_le_maxWeight n u.1; omega)
          (by have := D.pos_of_living u;
              have hd0 : n d = 0 := by
                by_contra hne; exact hd (D.mem_livingVerts_iff_pos.mpr (by omega))
              omega))) =
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushUpFG D ha hb q *
          FreeGroup.of (mkSlabEdge (b + 1 - (n v.1 : ℤ)) d
            (by have := natCast_le_maxWeight n v.1; omega)
            (by have := D.pos_of_living v;
                have hd0 : n d = 0 := by
                  by_contra hne; exact hd (D.mem_livingVerts_iff_pos.mpr (by omega))
                omega)) *
          (pushUpFG D ha hb q)⁻¹) := by
  have hd0 : n d = 0 := by
    by_contra hne; exact hd (D.mem_livingVerts_iff_pos.mpr (by omega))
  obtain ⟨w_lk⟩ := (isOneDominating_iff.mp hdom d hd).1.preconnected ⟨u.1, u.2, hdu⟩ ⟨v.1, v.2, hdv⟩
  let inclLk : Γ.induce {w ∈ livingVerts Γ φ | Γ.Adj d w} →g livingGraph Γ φ :=
    { toFun := fun z ↦ ⟨z.1, z.2.1⟩
      map_rel' := fun hadj ↦ livingGraph_adj.mpr hadj }
  have hwalk : ∀ {x y : {w ∈ livingVerts Γ φ | Γ.Adj d w}}
      (p : (Γ.induce {w ∈ livingVerts Γ φ | Γ.Adj d w}).Walk x y),
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (FreeGroup.of (mkSlabEdge (b + 1 - (n x.1 : ℤ)) d
          (by have := natCast_le_maxWeight n x.1; omega)
          (by have h := D.pos_of_living ⟨x.1, x.2.1⟩; dsimp at h; omega))) =
      PresentedGroup.mk (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb)
        (pushUpFG D ha hb (p.map inclLk) *
          FreeGroup.of (mkSlabEdge (b + 1 - (n y.1 : ℤ)) d
            (by have := natCast_le_maxWeight n y.1; omega)
            (by have h := D.pos_of_living ⟨y.1, y.2.1⟩; dsimp at h; omega)) *
          (pushUpFG D ha hb (p.map inclLk))⁻¹) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x y z hadj p ih =>
      have hadjL : (livingGraph Γ φ).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := livingGraph_adj.mpr hadj
      rw [Walk.map_cons, pushUpFG_cons,
        mk_dead_edge_shift_up_step D ha hb hd0 hadjL x.2.2 y.2.2]
      simp only [map_mul, map_inv] at ih ⊢; rw [ih]; group
  exact ⟨w_lk.map inclLk, hwalk w_lk⟩

/-- **Core upper step-retraction soundness**: into any group presentation `PresentedGroup R'` on
`SlabEdge n a b` that contains `slabRelators ... a b` and kills `pushUpFG D ha hb c` for all closed
walks `c` in `livingGraph Γ φ`, `stepRetractUpFG D ha hb` kills every relator in
`slabRelators ... a (b + 1)` (hence also its normal closure). -/
theorem stepRetractUpFG_mem_normalClosure {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ} (D : SlabRetractionFrame Γ φ n)
    (hdom : IsOneDominating Γ (livingVerts Γ φ)) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {R' : Set (FreeGroup (SlabEdge n a b))}
    (hR_sub : slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb ⊆
      Subgroup.normalClosure R')
    (hR_cyc : ∀ (u : livingVerts Γ φ) (c : (livingGraph Γ φ).Walk u u),
      pushUpFG D ha hb c ∈ Subgroup.normalClosure R')
    {x : FreeGroup (SlabEdge n a (b + 1))}
    (hx : x ∈ Subgroup.normalClosure
      (slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega))) :
    stepRetractUpFG D ha hb x ∈ Subgroup.normalClosure R' := by
  set R_ab := slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a b ha hb
  have hproj : ∀ {w₁ w₂ : FreeGroup (SlabEdge n a b)},
      PresentedGroup.mk R_ab w₁ = PresentedGroup.mk R_ab w₂ →
      PresentedGroup.mk R' w₁ = PresentedGroup.mk R' w₂ := fun {w₁ w₂} h ↦ by
    have hd : w₁⁻¹ * w₂ ∈ Subgroup.normalClosure R_ab := QuotientGroup.eq.mp h
    exact QuotientGroup.eq.mpr ((Subgroup.normalClosure_le_normal hR_sub) hd)
  have hkill_cyc : ∀ {u : livingVerts Γ φ} (c : (livingGraph Γ φ).Walk u u),
      PresentedGroup.mk R' (pushUpFG D ha hb c) = 1 := fun c ↦
    (QuotientGroup.eq_one_iff _).mpr (hR_cyc _ c)
  suffices hrel : ∀ r ∈ slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1)
      ha (by omega), PresentedGroup.mk R' (stepRetractUpFG D ha hb r) = 1 by
    have hsub : (stepRetractUpFG D ha hb) ''
        slabRelators Γ D.tree D.u₀.1 (D.pos_of_living D.u₀) a (b + 1) ha (by omega) ⊆
        Subgroup.normalClosure R' := by
      rintro _ ⟨r, hr, rfl⟩; exact (QuotientGroup.eq_one_iff _).mp (hrel r hr)
    exact (Subgroup.normalClosure_le_normal hsub)
      (Subgroup.comap_normalClosure_image_ge _ (stepRetractUpFG D ha hb) hx)
  intro r hr
  rcases hr with ⟨e, he, rfl⟩ | ⟨m, u, v, hlo, hhi, hadj, rfl⟩
  · rcases he with (⟨e₀, he₀, rfl⟩ | ⟨⟨k, hk1, hk2⟩, rfl⟩) | ⟨⟨k, hk1, hk2⟩, rfl⟩
    · have hold : (slabEdgeIncl ha (by omega : 3 * (maxWeight n : ℤ) ≤ b + 1) e₀).1.1 +
          (n (slabEdgeIncl ha (by omega : 3 * (maxWeight n : ℤ) ≤ b + 1) e₀).1.2 : ℤ) ≤ b :=
        le_trans e₀.2.2 hb
      simp only [stepRetractUpFG, FreeGroup.lift_apply_of, dite_eq_left hold]
      exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inl
        ⟨_, Or.inl (Or.inl ⟨e₀, he₀, Subtype.ext rfl⟩), rfl⟩))
    · by_cases hkb : k ≤ b
      · have hold : k - (n D.u₀.1 : ℤ) + (n D.u₀.1 : ℤ) ≤ b := by omega
        simp only [stepRetractUpFG, FreeGroup.lift_apply_of, mkSlabEdge_val, dite_eq_left hold]
        exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inl
          ⟨_, Or.inl (Or.inr ⟨⟨k, hk1, hkb⟩, Subtype.ext rfl⟩), rfl⟩))
      · have hk_eq : k = b + 1 := by omega
        subst hk_eq
        have hnot : ¬ (b + 1 - (n D.u₀.1 : ℤ) + (n D.u₀.1 : ℤ) ≤ b) := by omega
        have hpos : 0 < n D.u₀.1 := D.pos_of_living D.u₀
        simp only [stepRetractUpFG, FreeGroup.lift_apply_of, mkSlabEdge_val, dite_eq_right hnot,
          dite_eq_left hpos]
        have hu_eq : (⟨D.u₀.1, D.mem_livingVerts_iff_pos.mpr hpos⟩ : livingVerts Γ φ) = D.u₀ :=
          Subtype.ext rfl
        change PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase
          ⟨D.u₀.1, D.mem_livingVerts_iff_pos.mpr hpos⟩)) = 1
        rw [hu_eq, D.pathToBase_u₀, pushUpFG_nil, map_one]
    · have hold : k + (n D.u₀.1 : ℤ) ≤ b := by have := natCast_le_maxWeight n D.u₀.1; omega
      simp only [stepRetractUpFG, FreeGroup.lift_apply_of, mkSlabEdge_val, dite_eq_left hold]
      exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inl
        ⟨_, Or.inr ⟨⟨k, hk1, hk2⟩, Subtype.ext rfl⟩, rfl⟩))
  · by_cases hold_sq : m + (n u : ℤ) + (n v : ℤ) ≤ b
    · have hsq_eq : stepRetractUpFG D ha hb (slabSquareWord m u v hlo hhi) =
          slabSquareWord m u v hlo hold_sq := by
        rw [← slabInclFG_slabSquareWord (le_refl a) (by omega : b ≤ b + 1) m u v hlo hold_sq,
          stepRetractUpFG_slabInclFG]
      rw [hsq_eq]
      exact (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inr ⟨m, u, v, hlo, hold_sq, hadj, rfl⟩))
    · have hcrit : m + (n u : ℤ) + (n v : ℤ) = b + 1 := by omega
      have hLD : ∀ {m' : ℤ} {u' v' : V} (hlo' : a ≤ m')
          (hhi' : m' + (n u' : ℤ) + (n v' : ℤ) ≤ b + 1),
          m' + (n u' : ℤ) + (n v' : ℤ) = b + 1 → Γ.Adj u' v' →
          0 < n u' → n v' = 0 →
          PresentedGroup.mk R'
            (stepRetractUpFG D ha hb (slabSquareWord m' u' v' hlo' hhi')) = 1 := by
        intro m' u' v' hlo' hhi' hcrit' hadj' hu_pos hv0
        have hm'_eq : m' = b + 1 - (n u' : ℤ) := by omega
        let uL : livingVerts Γ φ := ⟨u', D.mem_livingVerts_iff_pos.mpr hu_pos⟩
        have hv_dead : v' ∉ livingVerts Γ φ := fun hm ↦ by
          have := D.pos_of_living ⟨v', hm⟩; dsimp at this; omega
        let u_d := D.deadNeighbor v' hv_dead
        obtain ⟨q, hq⟩ := exists_dead_edge_shift_up D hdom ha hb hv_dead uL u_d
          hadj'.symm (D.adj_deadNeighbor v' hv_dead)
        have he1_new : ¬ (m' + (n u' : ℤ) ≤ b) := by omega
        have he2_new : ¬ (m' + (n u' : ℤ) + (n v' : ℤ) ≤ b) := by omega
        have he2_npos : ¬ (0 < n v') := by omega
        have he3_new : ¬ (m' + (n v' : ℤ) + (n u' : ℤ) ≤ b) := by omega
        have he4_old : m' + (n v' : ℤ) ≤ b := by omega
        rw [slabSquareWord_def]
        simp only [map_mul, map_inv, stepRetractUpFG, FreeGroup.lift_apply_of, mkSlabEdge_val,
          dite_eq_right he1_new, dite_eq_left hu_pos, dite_eq_right he2_new,
          dite_eq_right he2_npos, dite_eq_right he3_new, dite_eq_left he4_old]
        have he4_eq : mkSlabEdge (n := n) (a := a) (b := b) m' v' hlo' he4_old =
            mkSlabEdge (n := n) (b + 1 - (n uL.1 : ℤ)) v'
              (by have := natCast_le_maxWeight n uL.1; omega)
              (by have := D.pos_of_living uL; omega) :=
          Subtype.ext (Prod.ext hm'_eq rfl)
        rw [he4_eq, hproj hq]; simp only [map_mul, map_inv]
        set pu := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase uL))
        set pd := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase u_d))
        set pq := PresentedGroup.mk R' (pushUpFG D ha hb q)
        set ed := PresentedGroup.mk R'
          (FreeGroup.of (mkSlabEdge (n := n) (b + 1 - (n u_d.1 : ℤ)) v'
            (by have := natCast_le_maxWeight n u_d.1; omega)
            (by have := D.pos_of_living u_d; rw [hv0]; omega)))
        let cyc : (livingGraph Γ φ).Walk u_d u_d :=
          (D.pathToBase u_d).append ((D.pathToBase uL).reverse.append q)
        have hpd_pu_pq : pd * pu⁻¹ * pq = 1 := by
          simpa [cyc, pushUpFG_append, pushUpFG_reverse, map_mul, map_inv, mul_assoc] using
            hkill_cyc cyc
        have heq_conj : pu * pd⁻¹ = pq := by
          calc pu * pd⁻¹ = pu * pd⁻¹ * (pd * pu⁻¹ * pq) := by rw [hpd_pu_pq, mul_one]
            _ = pq := by group
        have hinv : pd * pu⁻¹ = pq⁻¹ := by rw [← heq_conj]; group
        calc
          pu * (pd⁻¹ * ed * pd) * pu⁻¹ * (pq * ed * pq⁻¹)⁻¹
            = (pu * pd⁻¹) * ed * (pd * pu⁻¹) * pq * ed⁻¹ * pq⁻¹ := by group
          _ = pq * ed * pq⁻¹ * pq * ed⁻¹ * pq⁻¹ := by rw [heq_conj, hinv]
          _ = 1 := by group
      by_cases hu_pos : 0 < n u
      · by_cases hv_pos : 0 < n v
        · let uL : livingVerts Γ φ := ⟨u, D.mem_livingVerts_iff_pos.mpr hu_pos⟩
          let vL : livingVerts Γ φ := ⟨v, D.mem_livingVerts_iff_pos.mpr hv_pos⟩
          have hadjL : (livingGraph Γ φ).Adj uL vL := livingGraph_adj.mpr hadj
          have he1_old : m + (n u : ℤ) ≤ b := by omega
          have he2_new : ¬ (m + (n u : ℤ) + (n v : ℤ) ≤ b) := by omega
          have he3_new : ¬ (m + (n v : ℤ) + (n u : ℤ) ≤ b) := by omega
          have he4_old : m + (n v : ℤ) ≤ b := by omega
          rw [slabSquareWord_def]
          simp only [map_mul, map_inv, stepRetractUpFG, FreeGroup.lift_apply_of, mkSlabEdge_val,
            dite_eq_left he1_old, dite_eq_right he2_new, dite_eq_left hv_pos,
            dite_eq_right he3_new, dite_eq_left hu_pos, dite_eq_left he4_old]
          have hm_eq : m = b + 1 - (n uL.1 : ℤ) - (n vL.1 : ℤ) := by dsimp [uL, vL]; omega
          have helb : (FreeGroup.of (mkSlabEdge (a := a) (b := b) m v hlo he4_old))⁻¹ *
              FreeGroup.of (mkSlabEdge (a := a) (b := b) m u hlo he1_old) =
              elbowUpFG D ha hb hadjL := by
            dsimp [elbowUpFG]
            have h1 : mkSlabEdge (n := n) (a := a) (b := b) m v hlo he4_old =
                mkSlabEdge (n := n) (b + 1 - (n uL.1 : ℤ) - (n vL.1 : ℤ)) vL.1
                  (by have := natCast_le_maxWeight n uL.1;
                      have := natCast_le_maxWeight n vL.1; omega)
                  (by have := D.pos_of_living uL; omega) := Subtype.ext (Prod.ext hm_eq rfl)
            have h2 : mkSlabEdge (n := n) (a := a) (b := b) m u hlo he1_old =
                mkSlabEdge (n := n) (b + 1 - (n uL.1 : ℤ) - (n vL.1 : ℤ)) uL.1
                  (by have := natCast_le_maxWeight n uL.1;
                      have := natCast_le_maxWeight n vL.1; omega)
                  (by have := D.pos_of_living vL; omega) := Subtype.ext (Prod.ext hm_eq rfl)
            rw [h1, h2]
          let cyc : (livingGraph Γ φ).Walk uL uL :=
            (Walk.cons hadjL (D.pathToBase vL)).append (D.pathToBase uL).reverse
          have hcyc := hkill_cyc cyc
          rw [pushUpFG_append, pushUpFG_cons, pushUpFG_reverse, ← helb] at hcyc
          simp only [map_mul, map_inv] at hcyc
          set eu := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a := a) (b := b) m u hlo he1_old))
          set ev := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (a := a) (b := b) m v hlo he4_old))
          set pu := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase uL))
          set pv := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase vL))
          calc
            eu * pv * pu⁻¹ * ev⁻¹ = ev * ((ev⁻¹ * eu * pv) * pu⁻¹) * ev⁻¹ := by group
            _ = 1 := by rw [hcyc, mul_one, mul_inv_cancel]
        · exact hLD hlo hhi hcrit hadj hu_pos (by omega)
      · by_cases hv_pos : 0 < n v
        · rw [← inv_eq_one, ← map_inv, ← map_inv, inv_slabSquareWord]
          exact hLD hlo (by omega) (by omega) hadj.symm hv_pos (by omega)
        · have hu0 : n u = 0 := by omega
          have hv0 : n v = 0 := by omega
          have hu_dead : u ∉ livingVerts Γ φ := fun hm ↦ hu_pos (D.pos_of_living ⟨u, hm⟩)
          have hv_dead : v ∉ livingVerts Γ φ := fun hm ↦ hv_pos (D.pos_of_living ⟨v, hm⟩)
          obtain ⟨w_common, hw_mem, hwu, hwv⟩ :=
            (isOneDominating_iff.mp hdom u hu_dead).2 v hadj hv_dead
          let wL : livingVerts Γ φ := ⟨w_common, hw_mem⟩
          let u_du := D.deadNeighbor u hu_dead
          let u_dv := D.deadNeighbor v hv_dead
          obtain ⟨qu, hqu⟩ := exists_dead_edge_shift_up D hdom ha hb hu_dead wL u_du
            hwu (D.adj_deadNeighbor u hu_dead)
          obtain ⟨qv, hqv⟩ := exists_dead_edge_shift_up D hdom ha hb hv_dead wL u_dv
            hwv (D.adj_deadNeighbor v hv_dead)
          have hnot_u : ¬ (m + (n u : ℤ) ≤ b) := by omega
          have hnot_uv : ¬ (m + (n u : ℤ) + (n v : ℤ) ≤ b) := by omega
          have hnot_vu : ¬ (m + (n v : ℤ) + (n u : ℤ) ≤ b) := by omega
          have hnot_v : ¬ (m + (n v : ℤ) ≤ b) := by omega
          rw [slabSquareWord_def]
          simp only [map_mul, map_inv, stepRetractUpFG, FreeGroup.lift_apply_of, mkSlabEdge_val,
            dite_eq_right hnot_u, dite_eq_right hu_pos, dite_eq_right hnot_uv,
            dite_eq_right hv_pos, dite_eq_right hnot_vu, dite_eq_right hnot_v]
          let cyc_u : (livingGraph Γ φ).Walk wL wL :=
            qu.append ((D.pathToBase u_du).append (D.pathToBase wL).reverse)
          let cyc_v : (livingGraph Γ φ).Walk wL wL :=
            qv.append ((D.pathToBase u_dv).append (D.pathToBase wL).reverse)
          set pw := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase wL))
          set pdu := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase u_du))
          set pdv := PresentedGroup.mk R' (pushUpFG D ha hb (D.pathToBase u_dv))
          set pqu := PresentedGroup.mk R' (pushUpFG D ha hb qu)
          set pqv := PresentedGroup.mk R' (pushUpFG D ha hb qv)
          set edu := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (b + 1 - (n u_du.1 : ℤ)) u
              (by have := natCast_le_maxWeight n u_du.1; omega)
              (by have := D.pos_of_living u_du; rw [hu0]; omega)))
          set edv := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (b + 1 - (n u_dv.1 : ℤ)) v
              (by have := natCast_le_maxWeight n u_dv.1; omega)
              (by have := D.pos_of_living u_dv; rw [hv0]; omega)))
          set ewu := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (b + 1 - (n wL.1 : ℤ)) u
              (by have := natCast_le_maxWeight n wL.1; omega)
              (by have := D.pos_of_living wL; omega)))
          set ewv := PresentedGroup.mk R'
            (FreeGroup.of (mkSlabEdge (n := n) (b + 1 - (n wL.1 : ℤ)) v
              (by have := natCast_le_maxWeight n wL.1; omega)
              (by have := D.pos_of_living wL; omega)))
          have hqu' : ewu = pqu * edu * pqu⁻¹ := by simpa [map_mul, map_inv] using hproj hqu
          have hqv' : ewv = pqv * edv * pqv⁻¹ := by simpa [map_mul, map_inv] using hproj hqv
          have hcu : pqu * (pdu * pw⁻¹) = 1 := by
            simpa [cyc_u, pushUpFG_append, pushUpFG_reverse, map_mul, map_inv] using
              hkill_cyc cyc_u
          have hcv : pqv * (pdv * pw⁻¹) = 1 := by
            simpa [cyc_v, pushUpFG_append, pushUpFG_reverse, map_mul, map_inv] using
              hkill_cyc cyc_v
          have hpdu_eq : pdu⁻¹ = pw⁻¹ * pqu := by
            calc pdu⁻¹ = pw⁻¹ * (pqu * (pdu * pw⁻¹))⁻¹ * pqu := by group
              _ = pw⁻¹ * pqu := by rw [hcu, inv_one, mul_one]
          have hpdv_eq : pdv⁻¹ = pw⁻¹ * pqv := by
            calc pdv⁻¹ = pw⁻¹ * (pqv * (pdv * pw⁻¹))⁻¹ * pqv := by group
              _ = pw⁻¹ * pqv := by rw [hcv, inv_one, mul_one]
          have hconj_u : pdu⁻¹ * edu * pdu = pw⁻¹ * ewu * pw := by
            have hpdu2 : pdu = pqu⁻¹ * pw := by
              calc pdu = (pdu⁻¹)⁻¹ := by group
                _ = (pw⁻¹ * pqu)⁻¹ := by rw [hpdu_eq]
                _ = pqu⁻¹ * pw := by group
            rw [hpdu_eq, hpdu2, hqu']; group
          have hconj_v : pdv⁻¹ * edv * pdv = pw⁻¹ * ewv * pw := by
            have hpdv2 : pdv = pqv⁻¹ * pw := by
              calc pdv = (pdv⁻¹)⁻¹ := by group
                _ = (pw⁻¹ * pqv)⁻¹ := by rw [hpdv_eq]
                _ = pqv⁻¹ * pw := by group
            rw [hpdv_eq, hpdv2, hqv']; group
          have hsq_w : PresentedGroup.mk R'
              (slabSquareWord (b + 1 - (n wL.1 : ℤ)) u v
                (by have := natCast_le_maxWeight n wL.1; omega)
                (by have := D.pos_of_living wL; omega)) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hR_sub (Or.inr ⟨_, u, v, _, _, hadj, rfl⟩))
          rw [slabSquareWord_def] at hsq_w
          have hw1 : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n wL.1 : ℤ) + (n u : ℤ)) v
              (by have := natCast_le_maxWeight n wL.1; omega)
              (by have := D.pos_of_living wL; omega) =
              mkSlabEdge (n := n) (b + 1 - (n wL.1 : ℤ)) v
                (by have := natCast_le_maxWeight n wL.1; omega)
                (by have := D.pos_of_living wL; omega) := by
            apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
            · rfl
          have hw2 : mkSlabEdge (n := n) (a := a) (b := b) (b + 1 - (n wL.1 : ℤ) + (n v : ℤ)) u
              (by have := natCast_le_maxWeight n wL.1; omega)
              (by have := D.pos_of_living wL; omega) =
              mkSlabEdge (n := n) (b + 1 - (n wL.1 : ℤ)) u
                (by have := natCast_le_maxWeight n wL.1; omega)
                (by have := D.pos_of_living wL; omega) := by
            apply Subtype.ext; apply Prod.ext; · simp only [mkSlabEdge_val]; omega
            · rfl
          rw [hw1, hw2] at hsq_w; simp only [map_mul, map_inv] at hsq_w
          change ewu * ewv * ewu⁻¹ * ewv⁻¹ = 1 at hsq_w
          change (pdu⁻¹ * edu * pdu) * (pdv⁻¹ * edv * pdv) *
            (pdu⁻¹ * edu * pdu)⁻¹ * (pdv⁻¹ * edv * pdv)⁻¹ = 1
          rw [hconj_u, hconj_v]
          calc
            (pw⁻¹ * ewu * pw) * (pw⁻¹ * ewv * pw) *
                (pw⁻¹ * ewu * pw)⁻¹ * (pw⁻¹ * ewv * pw)⁻¹
              = pw⁻¹ * (ewu * ewv * ewu⁻¹ * ewv⁻¹) * pw := by group
            _ = 1 := by rw [hsq_w, mul_one, inv_mul_cancel]


end StepSoundness

end Papers.arxiv_2409_06315
