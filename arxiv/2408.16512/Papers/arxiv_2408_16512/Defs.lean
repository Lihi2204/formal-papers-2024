module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Brinkmann, "Generating Maps on
   Oriented Surfaces Using the Homomorphism Principle", arXiv:2408.16512,
   https://arxiv.org/abs/2408.16512, DOI: https://doi.org/10.1007/s00454-025-00734-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap

/-!
# Combinatorial Maps on Oriented Surfaces and the Homomorphism Principle

This module formalizes the foundational combinatorial map objects and isomorphism-reduction
principles for generating maps on oriented surfaces (`arXiv:2408.16512`): graph-isomorphism
pushforwards of rotation systems, angles and facial dart orbits, orientable surface genus and the
rational Euler–Poincaré formula, orientation-preserving and orientation-reversing map isomorphisms,
mirror and map-isomorphism quotients, map automorphism subgroups, and the homomorphism principle
across pairwise non-isomorphic underlying graphs, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16512.Iso.rotationSchemeEquiv`,
  `Papers.arxiv_2408_16512.Iso.rot_mapRotationScheme_apply`,
  `Papers.arxiv_2408_16512.Iso.mul_mapRotationScheme`,
  `Papers.arxiv_2408_16512.Iso.rev_mapRotationScheme`: pushforward action of graph isomorphisms
  on rotation systems.
* `Papers.arxiv_2408_16512.RotationScheme.IsAngle`,
  `Papers.arxiv_2408_16512.RotationScheme.Face`,
  `Papers.arxiv_2408_16512.RotationScheme.faceOf`,
  `Papers.arxiv_2408_16512.RotationScheme.card_face_eq_faceCount`: angles and facial dart orbits
  of a combinatorial map.
* `Papers.arxiv_2408_16512.RotationScheme.genus`,
  `Papers.arxiv_2408_16512.RotationScheme.two_mul_genus_int`,
  `Papers.arxiv_2408_16512.RotationScheme.eulerPoincare_connected`,
  `Papers.arxiv_2408_16512.RotationScheme.genus_rat_eq`,
  `Papers.arxiv_2408_16512.RotationScheme.genus_eq_zero_iff`: orientable genus and
  Euler–Poincaré formulas.
* `Papers.arxiv_2408_16512.RotationScheme.IsOrientPresIso`,
  `Papers.arxiv_2408_16512.RotationScheme.IsOrientRevIso`,
  `Papers.arxiv_2408_16512.RotationScheme.IsMapIsoWith`,
  `Papers.arxiv_2408_16512.RotationScheme.IsMapIso`,
  `Papers.arxiv_2408_16512.RotationScheme.MapIso`: orientation-preserving,
  orientation-reversing, and unoriented map isomorphisms.
* `Papers.arxiv_2408_16512.mirrorSetoid`,
  `Papers.arxiv_2408_16512.UnorientedRotationScheme`,
  `Papers.arxiv_2408_16512.mapIsoSetoid`, `Papers.arxiv_2408_16512.MapIsoClass`,
  `Papers.arxiv_2408_16512.RotationScheme.orientPresAutSubgroup`,
  `Papers.arxiv_2408_16512.RotationScheme.mapAutSubgroup`: quotients and automorphism subgroups
  on a fixed graph.
* `Papers.arxiv_2408_16512.RotationScheme.isMapIso_iff_aut_orbit`,
  `Papers.arxiv_2408_16512.FamilyMapSetoid`,
  `Papers.arxiv_2408_16512.homomorphismPrincipleEquiv`,
  `Papers.arxiv_2408_16512.homomorphismPrincipleGenusEquiv`,
  `Papers.arxiv_2408_16512.unorientedEquivMapIsoClassOfSubsingletonAut`: the homomorphism
  principle and its trivial-symmetry specialization.

## Source correspondence

* Section 1 (Introduction, mirror-unoriented embeddings on a fixed graph):
  `mirrorSetoid`, `UnorientedRotationScheme`.
* Section 2 (Basic Definitions: rotation systems, orientation-preserving and orientation-reversing
  isomorphisms, angles, faces, and genus $g = 1 - (|V| - |E| + |F|) / 2$):
  `RotationScheme.IsOrientPresIso`, `RotationScheme.IsOrientRevIso`, `RotationScheme.IsMapIso`,
  `RotationScheme.IsAngle`, `RotationScheme.Face`, `RotationScheme.genus`,
  `RotationScheme.genus_rat_eq`.
* Section 3 (The Algorithm, `\label{def:aut}`: graph-automorphism pushforward $\phi(M)$,
  homomorphism principle across pairwise non-isomorphic underlying graphs, prescribed-genus
  fibers, and trivial-automorphism specialization):
  `Iso.rot_mapRotationScheme_apply`, `RotationScheme.isMapIso_iff_aut_orbit`,
  `homomorphismPrincipleEquiv`, `homomorphismPrincipleGenusEquiv`,
  `RotationScheme.isMapIso_iff_eq_or_rev_of_subsingleton_aut`,
  `unorientedEquivMapIsoClassOfSubsingletonAut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16512

open SimpleGraph

/-! ### 1. Graph Isomorphism Pushforward Algebra on Rotation Systems -/

section IsoAlgebra

variable {V W : Type*}

private lemma mapRotationScheme_rot_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) :
    (e.mapRotationScheme R).rot = e.dartEquiv.permCongr R.rot := rfl

@[scoped simp, scoped grind =] lemma Iso.dartEquiv_refl {G : SimpleGraph V} (d : G.Dart) :
    (SimpleGraph.Iso.refl : G ≃g G).dartEquiv d = d :=
  Dart.ext _ _ (Prod.ext (SimpleGraph.Iso.dartEquiv_fst _ _) (SimpleGraph.Iso.dartEquiv_snd _ _))

@[scoped simp, scoped grind =] lemma Iso.dartEquiv_symm_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : e.dartEquiv.symm = e.symm.dartEquiv :=
  Equiv.ext fun d ↦ e.dartEquiv.symm_apply_eq.mpr <| Dart.ext _ _ (Prod.ext (by simp) (by simp))

@[scoped simp, scoped grind =] lemma Iso.dartEquiv_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (d : G₁.Dart) :
    SimpleGraph.Iso.dartEquiv (e₁.trans e₂) d = e₂.dartEquiv (e₁.dartEquiv d) :=
  Dart.ext _ _ (Prod.ext (by simp) (by simp))

@[scoped simp, scoped grind =] lemma Iso.symm_dartEquiv_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) : e.symm.dartEquiv (e.dartEquiv d) = d := by
  rw [← Iso.dartEquiv_trans]
  have h : e.trans e.symm = (SimpleGraph.Iso.refl : G ≃g G) := by
    ext v; exact e.symm_apply_apply v
  rw [h, Iso.dartEquiv_refl]

@[scoped simp, scoped grind =] lemma Iso.dartEquiv_symm_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (d : H.Dart) : e.dartEquiv (e.symm.dartEquiv d) = d :=
  Iso.symm_dartEquiv_apply e.symm d

@[scoped simp, scoped grind =] lemma Iso.rot_mapRotationScheme_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : G.RotationScheme) (d : H.Dart) :
    (e.mapRotationScheme R).rot d = e.dartEquiv (R.rot (e.symm.dartEquiv d)) := by
  rw [mapRotationScheme_rot_eq, Equiv.permCongr_apply, Iso.dartEquiv_symm_eq]

/-- Pushforward of `R` along `e` intertwines `R.rot` with `e.dartEquiv`. -/
@[scoped grind =] lemma Iso.rot_mapRotationScheme_dartEquiv {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : G.RotationScheme) (d : G.Dart) :
    (e.mapRotationScheme R).rot (e.dartEquiv d) = e.dartEquiv (R.rot d) := by
  rw [Iso.rot_mapRotationScheme_apply, Iso.symm_dartEquiv_apply]

@[scoped simp, scoped grind =] lemma Iso.mapRotationScheme_refl {G : SimpleGraph V}
    (R : G.RotationScheme) :
    (SimpleGraph.Iso.refl : G ≃g G).mapRotationScheme R = R := by
  ext d : 2; simp [Iso.rot_mapRotationScheme_apply]

@[scoped simp, scoped grind =] lemma Iso.one_mapRotationScheme {G : SimpleGraph V}
    (R : G.RotationScheme) :
    (1 : G ≃g G).mapRotationScheme R = R :=
  Iso.mapRotationScheme_refl R

/-- Pushing a rotation system forward along `e₁` and then `e₂` agrees with pushing forward along
`e₁.trans e₂`. -/
lemma Iso.mapRotationScheme_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (R : G₁.RotationScheme) :
    e₂.mapRotationScheme (e₁.mapRotationScheme R) =
      SimpleGraph.Iso.mapRotationScheme (e₁.trans e₂) R := by
  ext d : 2
  have hsymm : SimpleGraph.Iso.symm (e₁.trans e₂) = e₂.symm.trans e₁.symm := rfl
  rw [Iso.rot_mapRotationScheme_apply, Iso.rot_mapRotationScheme_apply,
    Iso.rot_mapRotationScheme_apply, hsymm, Iso.dartEquiv_trans, Iso.dartEquiv_trans]

/-- Graph automorphisms act on the left on rotation systems via `Iso.mapRotationScheme`:
`(g * h).mapRotationScheme R = g.mapRotationScheme (h.mapRotationScheme R)`. -/
lemma Iso.mul_mapRotationScheme {G : SimpleGraph V} (g h : G ≃g G) (R : G.RotationScheme) :
    (g * h).mapRotationScheme R = g.mapRotationScheme (h.mapRotationScheme R) :=
  (Iso.mapRotationScheme_trans h g R).symm

@[scoped simp, scoped grind =] lemma Iso.symm_mapRotationScheme {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : G.RotationScheme) :
    e.symm.mapRotationScheme (e.mapRotationScheme R) = R := by
  rw [Iso.mapRotationScheme_trans]
  have h : (e.trans e.symm : G ≃g G) = SimpleGraph.Iso.refl := by
    ext v; exact e.symm_apply_apply v
  rw [h, Iso.mapRotationScheme_refl]

@[scoped simp, scoped grind =] lemma Iso.mapRotationScheme_symm {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : H.RotationScheme) :
    e.mapRotationScheme (e.symm.mapRotationScheme R) = R :=
  Iso.symm_mapRotationScheme e.symm R

@[scoped simp, scoped grind =] lemma Iso.rev_mapRotationScheme {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : G.RotationScheme) :
    (e.mapRotationScheme R).rev = e.mapRotationScheme R.rev := by
  apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
  rw [SimpleGraph.RotationScheme.rev_rot, Iso.rot_mapRotationScheme_apply,
    SimpleGraph.RotationScheme.rev_rot, Equiv.Perm.inv_def, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq, Iso.rot_mapRotationScheme_apply, Iso.symm_dartEquiv_apply,
    Equiv.apply_symm_apply, Iso.dartEquiv_symm_apply]

/-- Equivalence between rotation systems on `G` and `H` induced by a graph isomorphism
`e : G ≃g H`. -/
def Iso.rotationSchemeEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.RotationScheme ≃ H.RotationScheme where
  toFun := e.mapRotationScheme
  invFun := e.symm.mapRotationScheme
  left_inv := Iso.symm_mapRotationScheme e
  right_inv := Iso.mapRotationScheme_symm e

lemma Iso.rotationSchemeEquiv_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Iso.rotationSchemeEquiv e =
      ⟨e.mapRotationScheme, e.symm.mapRotationScheme,
        Iso.symm_mapRotationScheme e, Iso.mapRotationScheme_symm e⟩ := rfl

@[simp, grind =] lemma Iso.rotationSchemeEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) :
    Iso.rotationSchemeEquiv e R = e.mapRotationScheme R := rfl

@[simp, grind =] lemma Iso.rotationSchemeEquiv_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : H.RotationScheme) :
    (Iso.rotationSchemeEquiv e).symm R = e.symm.mapRotationScheme R := rfl

end IsoAlgebra

/-! ### 2. Angles and Faces of a Combinatorial Map -/

section AnglesAndFaces

variable {V W : Type*}

private lemma compCount_eq_card (G : SimpleGraph V) :
    compCount G = Nat.card G.ConnectedComponent := rfl

private lemma isoCount_eq_card (G : SimpleGraph V) :
    isoCount G = Nat.card {v : V // ∀ w, ¬ G.Adj v w} := rfl

private lemma faceCount_eq_add {G : SimpleGraph V} (R : G.RotationScheme) :
    R.faceCount = permOrbitCount R.facePerm + isoCount G := rfl

/-- An ordered pair of darts `(d, d')` forms an *angle* of the combinatorial map `(G, R)` if
`d' = R.rot d.symm`, meaning `d'` immediately follows the reversal of `d` in the cyclic dart order
around the terminal vertex `d.snd`. -/
def RotationScheme.IsAngle {G : SimpleGraph V} (R : G.RotationScheme) (d d' : G.Dart) : Prop :=
  d' = R.rot d.symm

lemma RotationScheme.isAngle_def {G : SimpleGraph V} (R : G.RotationScheme) (d d' : G.Dart) :
    RotationScheme.IsAngle R d d' ↔ d' = R.rot d.symm := Iff.rfl

/-- `(d, d')` is an angle of `R` if and only if `R.facePerm d = d'`. -/
@[grind =] lemma RotationScheme.isAngle_iff_facePerm {G : SimpleGraph V} (R : G.RotationScheme)
    (d d' : G.Dart) : RotationScheme.IsAngle R d d' ↔ R.facePerm d = d' := by
  rw [RotationScheme.isAngle_def, SimpleGraph.RotationScheme.facePerm_apply, eq_comm]

/-- If `(d, d')` is an angle of `R`, then `d'` starts at the terminal vertex of `d`. -/
lemma RotationScheme.IsAngle.snd_eq_fst {G : SimpleGraph V} {R : G.RotationScheme}
    {d d' : G.Dart} (h : RotationScheme.IsAngle R d d') : d.snd = d'.fst := by
  rw [RotationScheme.isAngle_def] at h; rw [h, R.fst_rot]; rfl

@[simp, grind =] lemma RotationScheme.isAngle_rev_iff {G : SimpleGraph V}
    (R : G.RotationScheme) (d d' : G.Dart) :
    RotationScheme.IsAngle R.rev d d' ↔ RotationScheme.IsAngle R d'.symm d.symm := by
  rw [RotationScheme.isAngle_def, RotationScheme.isAngle_def, SimpleGraph.RotationScheme.rev_rot,
    Dart.symm_symm, Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq, eq_comm]

@[simp, grind =] lemma Iso.isAngle_mapRotationScheme_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) (d d' : G.Dart) :
    RotationScheme.IsAngle (e.mapRotationScheme R) (e.dartEquiv d) (e.dartEquiv d') ↔
      RotationScheme.IsAngle R d d' := by
  rw [RotationScheme.isAngle_def, RotationScheme.isAngle_def,
    SimpleGraph.Iso.dartEquiv_symm_dart, Iso.rot_mapRotationScheme_dartEquiv,
    e.dartEquiv.injective.eq_iff]

/-- The type of facial dart orbits of a rotation system `R`, defined as the quotient of `G.Dart` by
the same-cycle equivalence relation of `R.facePerm`. -/
def RotationScheme.Face {G : SimpleGraph V} (R : G.RotationScheme) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

lemma RotationScheme.Face_def {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.Face R = Quotient (Equiv.Perm.SameCycle.setoid R.facePerm) := rfl

/-- The facial orbit containing a given dart `d`. -/
def RotationScheme.faceOf {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    RotationScheme.Face R :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d

lemma RotationScheme.faceOf_def {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    RotationScheme.faceOf R d = Quotient.mk (Equiv.Perm.SameCycle.setoid R.facePerm) d := rfl

@[simp, grind =] lemma RotationScheme.faceOf_rot_symm {G : SimpleGraph V}
    (R : G.RotationScheme) (d : G.Dart) :
    RotationScheme.faceOf R (R.rot d.symm) = RotationScheme.faceOf R d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)

/-- Advancing along `R.facePerm` preserves the facial orbit `RotationScheme.faceOf R`. -/
@[grind =] lemma RotationScheme.faceOf_facePerm {G : SimpleGraph V}
    (R : G.RotationScheme) (d : G.Dart) :
    RotationScheme.faceOf R (R.facePerm d) = RotationScheme.faceOf R d :=
  RotationScheme.faceOf_rot_symm R d

/-- Two darts determine the same face of `R` if and only if they lie in the same cycle of
`R.facePerm`. -/
lemma RotationScheme.faceOf_eq_iff {G : SimpleGraph V} {R : G.RotationScheme} {d₁ d₂ : G.Dart} :
    RotationScheme.faceOf R d₁ = RotationScheme.faceOf R d₂ ↔ R.facePerm.SameCycle d₁ d₂ :=
  Quotient.eq

/-- A connected graph has exactly one connected component. -/
@[scoped simp] theorem compCount_eq_one_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    compCount G = 1 := by
  rw [compCount_eq_card]
  obtain ⟨v₀⟩ := hconn.nonempty
  have huniq : Unique G.ConnectedComponent :=
    { default := G.connectedComponentMk v₀
      uniq := fun c ↦ ConnectedComponent.ind
        (fun v ↦ ConnectedComponent.sound (hconn v v₀)) c }
  exact Nat.card_unique

/-- A connected graph on a nontrivial vertex type has zero isolated vertices. -/
theorem isoCount_eq_zero_of_connected_nontrivial {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) : isoCount G = 0 := by
  rw [isoCount_eq_card]
  have hemp : IsEmpty {v : V // ∀ w, ¬ G.Adj v w} := ⟨fun ⟨v, hv⟩ ↦ by
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v u
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ hadj _ => exact hv w hadj⟩
  exact Nat.card_of_isEmpty

/-- A connected graph with `2 ≤ Nat.card V` has zero isolated vertices. -/
theorem isoCount_eq_zero_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) : isoCount G = 0 := by
  have hnt : Nontrivial V := by
    by_contra hnot
    obtain ⟨v₀⟩ := hconn.nonempty
    have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
    have huniq : Unique V := ⟨⟨v₀⟩, fun v ↦ Subsingleton.elim v v₀⟩
    have hc1 : Nat.card V = 1 := Nat.card_unique
    omega
  exact isoCount_eq_zero_of_connected_nontrivial hconn

/-- On a connected graph with at least two vertices, `Nat.card (RotationScheme.Face R)` equals
`R.faceCount` because there are no isolated vertices. -/
theorem RotationScheme.card_face_eq_faceCount {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) (R : G.RotationScheme) :
    Nat.card (RotationScheme.Face R) = R.faceCount := by
  rw [faceCount_eq_add, permOrbitCount_def, ← RotationScheme.Face_def R,
    isoCount_eq_zero_of_connected_nontrivial hconn, add_zero]

end AnglesAndFaces

/-! ### 3. Genus of a Combinatorial Map -/

section Genus

variable {V W : Type*}

private lemma eulerChar_eq_alt {G : SimpleGraph V} (R : G.RotationScheme) :
    R.eulerChar = (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) := rfl

/-- Reversing the cyclic order at every vertex preserves the Euler characteristic. -/
theorem RotationScheme.eulerChar_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    R.rev.eulerChar = R.eulerChar := by
  rw [eulerChar_eq_alt, eulerChar_eq_alt, R.faceCount_rev]

/-- Orientable genus `g(G, R) = (2 c(G) - χ(G, R)) / 2` of a combinatorial map `(G, R)`. For finite
graphs, `2 c(G) - χ(G, R)` is nonnegative and even by Euler's inequality and parity, so the integer
division by `2` and conversion to `ℕ` are exact. -/
noncomputable def RotationScheme.genus {G : SimpleGraph V} (R : G.RotationScheme) : ℕ :=
  ((2 * (compCount G : ℤ) - R.eulerChar) / 2).toNat

lemma RotationScheme.genus_def {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.genus R = ((2 * (compCount G : ℤ) - R.eulerChar) / 2).toNat := rfl

/-- Exact integer Euler–Poincaré relation `2 g(G, R) = 2 c(G) - χ(G, R)` for any rotation system on
a finite graph. -/
theorem RotationScheme.two_mul_genus_int [Finite V] {G : SimpleGraph V} (R : G.RotationScheme) :
    2 * (RotationScheme.genus R : ℤ) = 2 * (compCount G : ℤ) - R.eulerChar := by
  obtain ⟨hle, ⟨k, hk⟩⟩ := R.eulerChar_le_and_even
  rw [RotationScheme.genus_def]; omega

/-- For a finite connected graph `G`, `2 g(G, R) = 2 - χ(G, R)`. -/
theorem RotationScheme.two_mul_genus_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R : G.RotationScheme) :
    2 * (RotationScheme.genus R : ℤ) = 2 - R.eulerChar := by
  rw [RotationScheme.two_mul_genus_int, compCount_eq_one_of_connected hconn]; ring

/-- Euler–Poincaré identity `|V| - |E| + |F| = 2 - 2g` for a combinatorial map on a finite
connected graph. -/
theorem RotationScheme.eulerPoincare_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R : G.RotationScheme) :
    (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) =
      2 - 2 * (RotationScheme.genus R : ℤ) := by
  have h := RotationScheme.two_mul_genus_connected hconn R
  rw [eulerChar_eq_alt] at h; omega

/-- Exact rational genus formula `g = 1 - (|V| - |E| + |F|) / 2` for a combinatorial map on a
finite connected graph. -/
theorem RotationScheme.genus_rat_eq [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (R : G.RotationScheme) :
    (RotationScheme.genus R : ℚ) =
      1 - ((Nat.card V : ℚ) - (Nat.card G.edgeSet : ℚ) + (R.faceCount : ℚ)) / 2 := by
  have h := congrArg (Int.cast (R := ℚ)) (RotationScheme.eulerPoincare_connected hconn R)
  push_cast at h; linarith

/-- On a finite graph, a rotation system has genus `0` if and only if it is a planar map. -/
@[simp, grind =] theorem RotationScheme.genus_eq_zero_iff [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) : RotationScheme.genus R = 0 ↔ IsPlanarMap R := by
  rw [isPlanarMap_iff]; have h := RotationScheme.two_mul_genus_int R; omega

@[simp, grind =] theorem RotationScheme.genus_rev {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.genus R.rev = RotationScheme.genus R := by
  rw [RotationScheme.genus_def, RotationScheme.genus_def, RotationScheme.eulerChar_rev]

@[simp, grind =] theorem Iso.genus_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (R : G.RotationScheme) :
    RotationScheme.genus (e.mapRotationScheme R) = RotationScheme.genus R := by
  rw [RotationScheme.genus_def, RotationScheme.genus_def, e.eulerChar_mapRotationScheme,
    e.compCount_eq]

end Genus

/-! ### 4. Map Isomorphisms, Mirror Equivalence, and Automorphism Groups -/

section MapIsomorphisms

variable {V W : Type*}

/-- A graph isomorphism `φ : G ≃g H` is an *orientation-preserving map isomorphism* from `(G, R)`
to `(H, R')` if `R'.rot (φ.dartEquiv d) = φ.dartEquiv (R.rot d)` for every dart `d` of `G`. -/
def RotationScheme.IsOrientPresIso {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) (φ : G ≃g H) : Prop :=
  ∀ d : G.Dart, R'.rot (φ.dartEquiv d) = φ.dartEquiv (R.rot d)

lemma RotationScheme.isOrientPresIso_def {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) (φ : G ≃g H) :
    RotationScheme.IsOrientPresIso R R' φ ↔
      ∀ d : G.Dart, R'.rot (φ.dartEquiv d) = φ.dartEquiv (R.rot d) :=
  Iff.rfl

/-- `φ : G ≃g H` is an orientation-preserving map isomorphism from `R` to `R'` if and only if
pushing `R` forward along `φ` yields `R'`. -/
theorem RotationScheme.isOrientPresIso_iff_mapRotationScheme {G : SimpleGraph V}
    {H : SimpleGraph W} {R : G.RotationScheme} {R' : H.RotationScheme} {φ : G ≃g H} :
    RotationScheme.IsOrientPresIso R R' φ ↔ φ.mapRotationScheme R = R' := by
  refine ⟨fun h ↦ SimpleGraph.RotationScheme.ext (Equiv.ext fun d ↦ ?_), ?_⟩
  · rw [Iso.rot_mapRotationScheme_apply, ← h (φ.symm.dartEquiv d), Iso.dartEquiv_symm_apply]
  · rintro rfl d; exact Iso.rot_mapRotationScheme_dartEquiv φ R d

/-- Pushing `R` forward along `φ` produces a map orientation-preservingly isomorphic to `R` via
`φ`. -/
theorem RotationScheme.IsOrientPresIso.mapRotationScheme_self {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (R : G.RotationScheme) :
    RotationScheme.IsOrientPresIso R (φ.mapRotationScheme R) φ :=
  RotationScheme.isOrientPresIso_iff_mapRotationScheme.mpr rfl

/-- A graph isomorphism `φ : G ≃g H` is an *orientation-reversing map isomorphism* from `(G, R)` to
`(H, R')` if `R'.rot (φ.dartEquiv d) = φ.dartEquiv (R.rot⁻¹ d)` for every dart `d` of `G`. -/
def RotationScheme.IsOrientRevIso {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) (φ : G ≃g H) : Prop :=
  ∀ d : G.Dart, R'.rot (φ.dartEquiv d) = φ.dartEquiv (R.rot⁻¹ d)

lemma RotationScheme.isOrientRevIso_def {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) (φ : G ≃g H) :
    RotationScheme.IsOrientRevIso R R' φ ↔
      ∀ d : G.Dart, R'.rot (φ.dartEquiv d) = φ.dartEquiv (R.rot⁻¹ d) :=
  Iff.rfl

/-- `φ` is an orientation-reversing map isomorphism from `R` to `R'` if and only if `φ` is an
orientation-preserving map isomorphism from `R.rev` to `R'`. -/
theorem RotationScheme.isOrientRevIso_iff_orientPres_rev {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} {φ : G ≃g H} :
    RotationScheme.IsOrientRevIso R R' φ ↔ RotationScheme.IsOrientPresIso R.rev R' φ := Iff.rfl

/-- `φ : G ≃g H` is an orientation-reversing map isomorphism from `R` to `R'` if and only if
`(φ.mapRotationScheme R).rev = R'`. -/
theorem RotationScheme.isOrientRevIso_iff_mapRotationScheme_rev {G : SimpleGraph V}
    {H : SimpleGraph W} {R : G.RotationScheme} {R' : H.RotationScheme} {φ : G ≃g H} :
    RotationScheme.IsOrientRevIso R R' φ ↔ (φ.mapRotationScheme R).rev = R' := by
  rw [RotationScheme.isOrientRevIso_iff_orientPres_rev,
    RotationScheme.isOrientPresIso_iff_mapRotationScheme, Iso.rev_mapRotationScheme]

/-- Equivalent inverse-rotation form `φ.dartEquiv (R.rot d) = R'.rot⁻¹ (φ.dartEquiv d)` of an
orientation-reversing map isomorphism. -/
theorem RotationScheme.isOrientRevIso_iff_apply_rot {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} {φ : G ≃g H} :
    RotationScheme.IsOrientRevIso R R' φ ↔
      ∀ d : G.Dart, φ.dartEquiv (R.rot d) = R'.rot⁻¹ (φ.dartEquiv d) := by
  constructor
  · intro h d
    have hd := h (R.rot d)
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hd
    rw [Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq]; exact hd.symm
  · intro h d
    have hd := h (R.rot⁻¹ d)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.Perm.inv_def,
      eq_comm, Equiv.symm_apply_eq] at hd
    rw [Equiv.Perm.inv_def]; exact hd.symm

/-- A graph isomorphism `φ : G ≃g H` is a *map isomorphism* from `(G, R)` to `(H, R')` if it is
either orientation-preserving or orientation-reversing. -/
def RotationScheme.IsMapIsoWith {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) (φ : G ≃g H) : Prop :=
  RotationScheme.IsOrientPresIso R R' φ ∨ RotationScheme.IsOrientRevIso R R' φ

lemma RotationScheme.isMapIsoWith_def {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) (φ : G ≃g H) :
    RotationScheme.IsMapIsoWith R R' φ ↔
      RotationScheme.IsOrientPresIso R R' φ ∨ RotationScheme.IsOrientRevIso R R' φ := Iff.rfl

/-- `φ : G ≃g H` is a map isomorphism from `R` to `R'` if and only if `R'` equals either
`φ.mapRotationScheme R` or `(φ.mapRotationScheme R).rev`. -/
theorem RotationScheme.isMapIsoWith_iff_mapRotationScheme {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} {φ : G ≃g H} :
    RotationScheme.IsMapIsoWith R R' φ ↔
      φ.mapRotationScheme R = R' ∨ (φ.mapRotationScheme R).rev = R' := by
  rw [RotationScheme.isMapIsoWith_def, RotationScheme.isOrientPresIso_iff_mapRotationScheme,
    RotationScheme.isOrientRevIso_iff_mapRotationScheme_rev]

/-- The identity graph isomorphism is a map isomorphism from `R` to itself. -/
theorem RotationScheme.IsMapIsoWith.refl {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.IsMapIsoWith R R SimpleGraph.Iso.refl :=
  Or.inl (RotationScheme.isOrientPresIso_iff_mapRotationScheme.mpr (Iso.mapRotationScheme_refl R))

/-- The inverse of a map isomorphism is a map isomorphism in the opposite direction. -/
theorem RotationScheme.IsMapIsoWith.symm {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} {φ : G ≃g H}
    (h : RotationScheme.IsMapIsoWith R R' φ) :
    RotationScheme.IsMapIsoWith R' R φ.symm := by
  rw [RotationScheme.isMapIsoWith_iff_mapRotationScheme] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inl (Iso.symm_mapRotationScheme φ R)
  · refine Or.inr ?_
    rw [← Iso.rev_mapRotationScheme, SimpleGraph.RotationScheme.rev_rev,
      Iso.symm_mapRotationScheme]

/-- Composition of two map isomorphisms is a map isomorphism. -/
theorem RotationScheme.IsMapIsoWith.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} {R₁ : G₁.RotationScheme} {R₂ : G₂.RotationScheme}
    {R₃ : G₃.RotationScheme} {φ₁ : G₁ ≃g G₂} {φ₂ : G₂ ≃g G₃}
    (h₁ : RotationScheme.IsMapIsoWith R₁ R₂ φ₁) (h₂ : RotationScheme.IsMapIsoWith R₂ R₃ φ₂) :
    RotationScheme.IsMapIsoWith R₁ R₃ (φ₁.trans φ₂) := by
  rw [RotationScheme.isMapIsoWith_iff_mapRotationScheme] at h₁ h₂ ⊢
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact Or.inl (Iso.mapRotationScheme_trans φ₁ φ₂ R₁).symm
  · exact Or.inr (by rw [← Iso.mapRotationScheme_trans])
  · exact Or.inr (by rw [← Iso.mapRotationScheme_trans, Iso.rev_mapRotationScheme])
  · exact Or.inl (by
      rw [← Iso.mapRotationScheme_trans, ← Iso.rev_mapRotationScheme,
        SimpleGraph.RotationScheme.rev_rev])

/-- Two combinatorial maps `(G, R)` and `(H, R')` are *map-isomorphic* if there exists a graph
isomorphism `φ : G ≃g H` that either preserves or reverses the cyclic dart order at every
vertex. -/
def RotationScheme.IsMapIso {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) : Prop :=
  ∃ φ : G ≃g H, RotationScheme.IsMapIsoWith R R' φ

lemma RotationScheme.isMapIso_def {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) :
    RotationScheme.IsMapIso R R' ↔ ∃ φ : G ≃g H, RotationScheme.IsMapIsoWith R R' φ := Iff.rfl

/-- Bundled isomorphism between two combinatorial maps `(G, R)` and `(H, R')`, consisting of an
underlying graph isomorphism `toIso : G ≃g H` that is orientation-preserving or
orientation-reversing. -/
@[ext]
structure RotationScheme.MapIso {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) where
  /-- Underlying graph isomorphism between `G` and `H`. -/
  toIso : G ≃g H
  /-- Proof that `toIso` either preserves or reverses cyclic dart orders at all vertices. -/
  isMapIsoWith : RotationScheme.IsMapIsoWith R R' toIso

/-- Identity bundled map isomorphism on `(G, R)`. -/
def RotationScheme.MapIso.refl {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.MapIso R R :=
  ⟨SimpleGraph.Iso.refl, RotationScheme.IsMapIsoWith.refl R⟩

lemma RotationScheme.MapIso.refl_def {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.MapIso.refl R = ⟨SimpleGraph.Iso.refl, RotationScheme.IsMapIsoWith.refl R⟩ :=
  rfl

@[simp, grind =] lemma RotationScheme.MapIso.toIso_refl {G : SimpleGraph V} (R : G.RotationScheme) :
    (RotationScheme.MapIso.refl R).toIso = SimpleGraph.Iso.refl := rfl

/-- Inverse of a bundled map isomorphism. -/
def RotationScheme.MapIso.symm {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme}
    (e : RotationScheme.MapIso R R') : RotationScheme.MapIso R' R :=
  ⟨e.toIso.symm, e.isMapIsoWith.symm⟩

lemma RotationScheme.MapIso.symm_def {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (e : RotationScheme.MapIso R R') :
    e.symm = ⟨e.toIso.symm, e.isMapIsoWith.symm⟩ := rfl

@[simp, grind =] lemma RotationScheme.MapIso.toIso_symm {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (e : RotationScheme.MapIso R R') :
    e.symm.toIso = e.toIso.symm := rfl

/-- Composition of two bundled map isomorphisms. -/
def RotationScheme.MapIso.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} {R₁ : G₁.RotationScheme} {R₂ : G₂.RotationScheme}
    {R₃ : G₃.RotationScheme} (e₁ : RotationScheme.MapIso R₁ R₂)
    (e₂ : RotationScheme.MapIso R₂ R₃) : RotationScheme.MapIso R₁ R₃ :=
  ⟨e₁.toIso.trans e₂.toIso, e₁.isMapIsoWith.trans e₂.isMapIsoWith⟩

lemma RotationScheme.MapIso.trans_def {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} {R₁ : G₁.RotationScheme}
    {R₂ : G₂.RotationScheme} {R₃ : G₃.RotationScheme}
    (e₁ : RotationScheme.MapIso R₁ R₂) (e₂ : RotationScheme.MapIso R₂ R₃) :
    e₁.trans e₂ = ⟨e₁.toIso.trans e₂.toIso, e₁.isMapIsoWith.trans e₂.isMapIsoWith⟩ := rfl

@[simp, grind =] lemma RotationScheme.MapIso.toIso_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} {R₁ : G₁.RotationScheme}
    {R₂ : G₂.RotationScheme} {R₃ : G₃.RotationScheme}
    (e₁ : RotationScheme.MapIso R₁ R₂) (e₂ : RotationScheme.MapIso R₂ R₃) :
    (e₁.trans e₂).toIso = e₁.toIso.trans e₂.toIso := rfl

/-- Map isomorphism is transitive. -/
theorem RotationScheme.IsMapIso.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} {R₁ : G₁.RotationScheme}
    {R₂ : G₂.RotationScheme} {R₃ : G₃.RotationScheme}
    (h₁ : RotationScheme.IsMapIso R₁ R₂) (h₂ : RotationScheme.IsMapIso R₂ R₃) :
    RotationScheme.IsMapIso R₁ R₃ :=
  let ⟨φ₁, hφ₁⟩ := h₁; let ⟨φ₂, hφ₂⟩ := h₂; ⟨φ₁.trans φ₂, hφ₁.trans hφ₂⟩

@[simp, grind =] theorem RotationScheme.nonempty_mapIso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (R : G.RotationScheme) (R' : H.RotationScheme) :
    Nonempty (RotationScheme.MapIso R R') ↔ RotationScheme.IsMapIso R R' :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toIso, e.isMapIsoWith⟩, fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩⟩⟩

/-- Map isomorphism is reflexive. -/
theorem RotationScheme.IsMapIso.refl {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.IsMapIso R R :=
  ⟨SimpleGraph.Iso.refl, RotationScheme.IsMapIsoWith.refl R⟩

/-- Map isomorphism is symmetric. -/
theorem RotationScheme.IsMapIso.symm {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (h : RotationScheme.IsMapIso R R') :
    RotationScheme.IsMapIso R' R :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, hφ.symm⟩

/-- Every rotation system is map-isomorphic to its global reversal via the identity graph
automorphism. -/
theorem RotationScheme.IsMapIso.rev_self {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.IsMapIso R R.rev :=
  ⟨SimpleGraph.Iso.refl,
    Or.inr <| RotationScheme.isOrientRevIso_iff_mapRotationScheme_rev.mpr
      (congrArg SimpleGraph.RotationScheme.rev (Iso.mapRotationScheme_refl R))⟩

/-- Map-isomorphic rotation systems have equal `faceCount`. -/
theorem RotationScheme.IsMapIso.faceCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (h : RotationScheme.IsMapIso R R') :
    R.faceCount = R'.faceCount := by
  obtain ⟨φ, hφ⟩ := h
  rw [RotationScheme.isMapIsoWith_iff_mapRotationScheme] at hφ
  rcases hφ with rfl | rfl
  · exact (φ.faceCount_mapRotationScheme R).symm
  · rw [SimpleGraph.RotationScheme.faceCount_rev, φ.faceCount_mapRotationScheme]

/-- Map-isomorphic rotation systems have equal Euler characteristic. -/
theorem RotationScheme.IsMapIso.eulerChar_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (h : RotationScheme.IsMapIso R R') :
    R.eulerChar = R'.eulerChar := by
  obtain ⟨φ, hφ⟩ := h
  rw [RotationScheme.isMapIsoWith_iff_mapRotationScheme] at hφ
  rcases hφ with rfl | rfl
  · exact (φ.eulerChar_mapRotationScheme R).symm
  · rw [RotationScheme.eulerChar_rev, φ.eulerChar_mapRotationScheme]

/-- Map-isomorphic rotation systems have equal orientable genus. -/
theorem RotationScheme.IsMapIso.genus_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (h : RotationScheme.IsMapIso R R') :
    RotationScheme.genus R = RotationScheme.genus R' := by
  obtain ⟨φ, hφ⟩ := h
  rw [RotationScheme.isMapIsoWith_iff_mapRotationScheme] at hφ
  rcases hφ with rfl | rfl
  · exact (Iso.genus_mapRotationScheme φ R).symm
  · rw [RotationScheme.genus_rev, Iso.genus_mapRotationScheme]

/-- Map isomorphism preserves `IsPlanarMap`. -/
theorem RotationScheme.IsMapIso.isPlanarMap_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (h : RotationScheme.IsMapIso R R') :
    IsPlanarMap R ↔ IsPlanarMap R' := by
  obtain ⟨φ, hφ⟩ := h
  rw [RotationScheme.isMapIsoWith_iff_mapRotationScheme] at hφ
  rcases hφ with rfl | rfl
  · exact φ.isPlanarMap_mapRotationScheme.symm
  · rw [SimpleGraph.RotationScheme.isPlanarMap_rev, φ.isPlanarMap_mapRotationScheme]

/-- Map-isomorphic rotation systems have isomorphic underlying graphs. -/
theorem RotationScheme.IsMapIso.nonempty_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {R : G.RotationScheme} {R' : H.RotationScheme} (h : RotationScheme.IsMapIso R R') :
    Nonempty (G ≃g H) :=
  let ⟨φ, _⟩ := h; ⟨φ⟩

/-- Mirror-equivalence setoid on `G.RotationScheme`, identifying each rotation system `R` with its
global reversal `R.rev`. -/
def mirrorSetoid (G : SimpleGraph V) : Setoid G.RotationScheme where
  r R₁ R₂ := R₁ = R₂ ∨ R₁ = R₂.rev
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro R₁ R₂ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr R₂.rev_rev.symm
      trans := by
        rintro R₁ R₂ R₃ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl R₃.rev_rev }

lemma mirrorSetoid_def (G : SimpleGraph V) :
    (mirrorSetoid G).r = fun R₁ R₂ ↦ R₁ = R₂ ∨ R₁ = R₂.rev := rfl

@[simp, grind =] lemma mirrorSetoid_rel_iff {G : SimpleGraph V} {R₁ R₂ : G.RotationScheme} :
    (mirrorSetoid G).r R₁ R₂ ↔ R₁ = R₂ ∨ R₁ = R₂.rev := Iff.rfl

/-- Mirror-unoriented rotation systems on a graph `G`, i.e., rotation systems up to global reversal
`R ↦ R.rev` without quotienting by nontrivial graph automorphisms. -/
abbrev UnorientedRotationScheme (G : SimpleGraph V) : Type _ := Quotient (mirrorSetoid G)

lemma UnorientedRotationScheme_def (G : SimpleGraph V) :
    UnorientedRotationScheme G = Quotient (mirrorSetoid G) := rfl

/-- Orientable genus descended to `UnorientedRotationScheme G`. -/
noncomputable def UnorientedRotationScheme.genus {G : SimpleGraph V}
    (u : UnorientedRotationScheme G) : ℕ :=
  Quotient.liftOn u RotationScheme.genus fun _ R₂ h ↦
    h.elim (fun h₁ ↦ h₁ ▸ rfl) (fun h₂ ↦ h₂ ▸ RotationScheme.genus_rev R₂)

lemma UnorientedRotationScheme.genus_def {G : SimpleGraph V} (u : UnorientedRotationScheme G) :
    UnorientedRotationScheme.genus u =
      Quotient.liftOn u RotationScheme.genus (fun _ R₂ h ↦
        h.elim (fun h₁ ↦ h₁ ▸ rfl) (fun h₂ ↦ h₂ ▸ RotationScheme.genus_rev R₂)) := rfl

@[simp, grind =] lemma UnorientedRotationScheme.genus_mk {G : SimpleGraph V}
    (R : G.RotationScheme) :
    UnorientedRotationScheme.genus (Quotient.mk (mirrorSetoid G) R) = RotationScheme.genus R := rfl

/-- Face count descended to `UnorientedRotationScheme G`. -/
noncomputable def UnorientedRotationScheme.faceCount {G : SimpleGraph V}
    (u : UnorientedRotationScheme G) : ℕ :=
  Quotient.liftOn u SimpleGraph.RotationScheme.faceCount fun _ R₂ h ↦
    h.elim (fun h₁ ↦ h₁ ▸ rfl) (fun h₂ ↦ h₂ ▸ R₂.faceCount_rev)

lemma UnorientedRotationScheme.faceCount_def {G : SimpleGraph V}
    (u : UnorientedRotationScheme G) :
    UnorientedRotationScheme.faceCount u =
      Quotient.liftOn u SimpleGraph.RotationScheme.faceCount (fun _ R₂ h ↦
        h.elim (fun h₁ ↦ h₁ ▸ rfl) (fun h₂ ↦ h₂ ▸ R₂.faceCount_rev)) := rfl

@[simp, grind =] lemma UnorientedRotationScheme.faceCount_mk {G : SimpleGraph V}
    (R : G.RotationScheme) :
    UnorientedRotationScheme.faceCount (Quotient.mk (mirrorSetoid G) R) = R.faceCount := rfl

/-- Map-isomorphism setoid on `G.RotationScheme` modulo both graph automorphisms of `G` and global
orientation reversal. -/
def mapIsoSetoid (G : SimpleGraph V) : Setoid G.RotationScheme where
  r R₁ R₂ := RotationScheme.IsMapIso R₁ R₂
  iseqv := ⟨RotationScheme.IsMapIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma mapIsoSetoid_def (G : SimpleGraph V) : (mapIsoSetoid G).r = RotationScheme.IsMapIso := rfl

@[simp, grind =] lemma mapIsoSetoid_rel_iff {G : SimpleGraph V} {R₁ R₂ : G.RotationScheme} :
    (mapIsoSetoid G).r R₁ R₂ ↔ RotationScheme.IsMapIso R₁ R₂ := Iff.rfl

/-- Isomorphism classes of combinatorial maps supported on a fixed graph `G`. -/
abbrev MapIsoClass (G : SimpleGraph V) : Type _ := Quotient (mapIsoSetoid G)

lemma MapIsoClass_def (G : SimpleGraph V) : MapIsoClass G = Quotient (mapIsoSetoid G) := rfl

/-- Orientable genus descended to `MapIsoClass G`. -/
noncomputable def MapIsoClass.genus {G : SimpleGraph V} (c : MapIsoClass G) : ℕ :=
  Quotient.liftOn c RotationScheme.genus fun _ _ h ↦ h.genus_eq

lemma MapIsoClass.genus_def {G : SimpleGraph V} (c : MapIsoClass G) :
    MapIsoClass.genus c = Quotient.liftOn c RotationScheme.genus (fun _ _ h ↦ h.genus_eq) := rfl

@[simp, grind =] lemma MapIsoClass.genus_mk {G : SimpleGraph V} (R : G.RotationScheme) :
    MapIsoClass.genus (Quotient.mk (mapIsoSetoid G) R) = RotationScheme.genus R := rfl

/-- Face count descended to `MapIsoClass G`. -/
noncomputable def MapIsoClass.faceCount {G : SimpleGraph V} (c : MapIsoClass G) : ℕ :=
  Quotient.liftOn c SimpleGraph.RotationScheme.faceCount fun _ _ h ↦ h.faceCount_eq

lemma MapIsoClass.faceCount_def {G : SimpleGraph V} (c : MapIsoClass G) :
    MapIsoClass.faceCount c =
      Quotient.liftOn c SimpleGraph.RotationScheme.faceCount (fun _ _ h ↦ h.faceCount_eq) := rfl

@[simp, grind =] lemma MapIsoClass.faceCount_mk {G : SimpleGraph V} (R : G.RotationScheme) :
    MapIsoClass.faceCount (Quotient.mk (mapIsoSetoid G) R) = R.faceCount := rfl

/-- Subgroup of orientation-preserving map automorphisms of `(G, R)` inside `G ≃g G`. -/
def RotationScheme.orientPresAutSubgroup {G : SimpleGraph V} (R : G.RotationScheme) :
    Subgroup (G ≃g G) where
  carrier := {φ | RotationScheme.IsOrientPresIso R R φ}
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, RotationScheme.isOrientPresIso_iff_mapRotationScheme] at hg hh ⊢
    rw [Iso.mul_mapRotationScheme, hh, hg]
  one_mem' := by
    rw [Set.mem_ofPred_eq, RotationScheme.isOrientPresIso_iff_mapRotationScheme]
    exact Iso.one_mapRotationScheme R
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, RotationScheme.isOrientPresIso_iff_mapRotationScheme] at hg ⊢
    have hmul := Iso.mul_mapRotationScheme g⁻¹ g R
    rw [inv_mul_cancel, Iso.one_mapRotationScheme, hg] at hmul
    exact hmul.symm

lemma RotationScheme.orientPresAutSubgroup_def {G : SimpleGraph V} (R : G.RotationScheme) :
    (RotationScheme.orientPresAutSubgroup R : Set (G ≃g G)) =
      {φ | RotationScheme.IsOrientPresIso R R φ} := rfl

@[simp, grind =] lemma RotationScheme.mem_orientPresAutSubgroup_iff {G : SimpleGraph V}
    {R : G.RotationScheme} {φ : G ≃g G} :
    φ ∈ RotationScheme.orientPresAutSubgroup R ↔ RotationScheme.IsOrientPresIso R R φ := Iff.rfl

/-- Subgroup of all map automorphisms (orientation-preserving or orientation-reversing) of `(G, R)`
inside `G ≃g G`. -/
def RotationScheme.mapAutSubgroup {G : SimpleGraph V} (R : G.RotationScheme) :
    Subgroup (G ≃g G) where
  carrier := {φ | RotationScheme.IsMapIsoWith R R φ}
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, RotationScheme.isMapIsoWith_iff_mapRotationScheme] at hg hh ⊢
    rcases hh with hh | hh <;> rcases hg with hg | hg
    · exact Or.inl (by rw [Iso.mul_mapRotationScheme, hh, hg])
    · exact Or.inr (by rw [Iso.mul_mapRotationScheme, hh, hg])
    · refine Or.inr ?_
      have hh' : h.mapRotationScheme R = R.rev := by
        simpa using congrArg SimpleGraph.RotationScheme.rev hh
      rw [Iso.mul_mapRotationScheme, hh', ← Iso.rev_mapRotationScheme, hg,
        SimpleGraph.RotationScheme.rev_rev]
    · refine Or.inl ?_
      have hh' : h.mapRotationScheme R = R.rev := by
        simpa using congrArg SimpleGraph.RotationScheme.rev hh
      rw [Iso.mul_mapRotationScheme, hh', ← Iso.rev_mapRotationScheme, hg]
  one_mem' := Or.inl (RotationScheme.isOrientPresIso_iff_mapRotationScheme.mpr
    (Iso.one_mapRotationScheme R))
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, RotationScheme.isMapIsoWith_iff_mapRotationScheme] at hg ⊢
    rcases hg with hg | hg
    · refine Or.inl ?_
      have hmul := Iso.mul_mapRotationScheme g⁻¹ g R
      rw [inv_mul_cancel, Iso.one_mapRotationScheme, hg] at hmul
      exact hmul.symm
    · refine Or.inr ?_
      have hg' : g.mapRotationScheme R = R.rev := by
        simpa using congrArg SimpleGraph.RotationScheme.rev hg
      have hmul := Iso.mul_mapRotationScheme g⁻¹ g R
      rw [inv_mul_cancel, Iso.one_mapRotationScheme, hg', ← Iso.rev_mapRotationScheme] at hmul
      exact hmul.symm

lemma RotationScheme.mapAutSubgroup_def {G : SimpleGraph V} (R : G.RotationScheme) :
    (RotationScheme.mapAutSubgroup R : Set (G ≃g G)) = {φ | RotationScheme.IsMapIsoWith R R φ} :=
  rfl

@[simp, grind =] lemma RotationScheme.mem_mapAutSubgroup_iff {G : SimpleGraph V}
    {R : G.RotationScheme} {φ : G ≃g G} :
    φ ∈ RotationScheme.mapAutSubgroup R ↔ RotationScheme.IsMapIsoWith R R φ := Iff.rfl

/-- Every orientation-preserving map automorphism is a map automorphism. -/
theorem RotationScheme.orientPresAutSubgroup_le_mapAutSubgroup {G : SimpleGraph V}
    (R : G.RotationScheme) :
    RotationScheme.orientPresAutSubgroup R ≤ RotationScheme.mapAutSubgroup R :=
  fun _ h ↦ Or.inl h

end MapIsomorphisms

/-! ### 5. The Homomorphism Principle -/

section HomomorphismPrinciple

/-- Two rotation systems on the same graph `G` are map-isomorphic if and only if one lies in the
orbit of the other under `G ≃g G` and global reversal. -/
theorem RotationScheme.isMapIso_iff_aut_orbit {V : Type*} {G : SimpleGraph V}
    (R₁ R₂ : G.RotationScheme) :
    RotationScheme.IsMapIso R₁ R₂ ↔
      ∃ φ : G ≃g G, R₂ = φ.mapRotationScheme R₁ ∨ R₂ = (φ.mapRotationScheme R₁).rev := by
  simp only [RotationScheme.isMapIso_def, RotationScheme.isMapIsoWith_iff_mapRotationScheme,
    eq_comm]

section IndexedFamily

variable {ι : Type*} {V : ι → Type*}

/-- Global map-isomorphism setoid on the dependent sum `Σ i, (ℱ i).RotationScheme` of rotation
systems across an indexed family `ℱ` of underlying graphs. -/
def FamilyMapSetoid (ℱ : ∀ i : ι, SimpleGraph (V i)) :
    Setoid (Σ i : ι, (ℱ i).RotationScheme) where
  r p q := RotationScheme.IsMapIso p.2 q.2
  iseqv := ⟨fun p ↦ RotationScheme.IsMapIso.refl p.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma FamilyMapSetoid_def (ℱ : ∀ i : ι, SimpleGraph (V i)) :
    (FamilyMapSetoid ℱ).r = fun p q ↦ RotationScheme.IsMapIso p.2 q.2 := rfl

@[simp, grind =] lemma familyMapSetoid_rel_iff {ℱ : ∀ i : ι, SimpleGraph (V i)}
    {p q : Σ i : ι, (ℱ i).RotationScheme} :
    (FamilyMapSetoid ℱ).r p q ↔ RotationScheme.IsMapIso p.2 q.2 := Iff.rfl

/-- Orientable genus descended to global map-isomorphism classes `Quotient (FamilyMapSetoid ℱ)`. -/
noncomputable def familyMapGenus {ℱ : ∀ i : ι, SimpleGraph (V i)}
    (q : Quotient (FamilyMapSetoid ℱ)) : ℕ :=
  Quotient.liftOn q (fun p ↦ RotationScheme.genus p.2) fun _ _ h ↦ h.genus_eq

lemma familyMapGenus_def {ℱ : ∀ i : ι, SimpleGraph (V i)}
    (q : Quotient (FamilyMapSetoid ℱ)) :
    familyMapGenus q =
      Quotient.liftOn q (fun p ↦ RotationScheme.genus p.2) (fun _ _ h ↦ h.genus_eq) := rfl

@[simp, grind =] lemma familyMapGenus_mk {ℱ : ∀ i : ι, SimpleGraph (V i)}
    (i : ι) (R : (ℱ i).RotationScheme) :
    familyMapGenus (Quotient.mk (FamilyMapSetoid ℱ) ⟨i, R⟩) = RotationScheme.genus R := rfl

/-- If `ℱ` is a family of pairwise non-isomorphic graphs, any map isomorphism between rotation
systems on `ℱ i` and `ℱ j` forces `i = j`. -/
theorem RotationScheme.IsMapIso.index_eq_of_pairwise_noniso {ℱ : ∀ i : ι, SimpleGraph (V i)}
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)
    {i j : ι} {R : (ℱ i).RotationScheme} {R' : (ℱ j).RotationScheme}
    (h : RotationScheme.IsMapIso R R') :
    i = j :=
  hNonIso h.nonempty_iso

/-- **Homomorphism principle for combinatorial maps**: for any family `ℱ` of pairwise
non-isomorphic graphs, global map-isomorphism classes across `Σ i, (ℱ i).RotationScheme` are in
canonical bijection with the disjoint union `Σ i, MapIsoClass (ℱ i)` of per-graph map-isomorphism
classes modulo each individual graph's automorphism group and mirror reversal. -/
noncomputable def homomorphismPrincipleEquiv (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j) :
    Quotient (FamilyMapSetoid ℱ) ≃ Σ i : ι, MapIsoClass (ℱ i) where
  toFun := Quotient.lift
    (fun p ↦ ⟨p.1, Quotient.mk (mapIsoSetoid (ℱ p.1)) p.2⟩)
    (fun ⟨i, R₁⟩ ⟨j, R₂⟩ h ↦ by
      have hij : i = j := RotationScheme.IsMapIso.index_eq_of_pairwise_noniso hNonIso h
      subst hij; congr 1; exact Quotient.sound h)
  invFun s := Quotient.liftOn s.2
    (fun R ↦ Quotient.mk (FamilyMapSetoid ℱ) ⟨s.1, R⟩) (fun _ _ h ↦ Quotient.sound h)
  left_inv q := Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, c⟩ ↦ Quotient.inductionOn c fun _ ↦ rfl

lemma homomorphismPrincipleEquiv_def (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)
    (q : Quotient (FamilyMapSetoid ℱ)) :
    homomorphismPrincipleEquiv ℱ hNonIso q =
      Quotient.lift (fun p ↦ ⟨p.1, Quotient.mk (mapIsoSetoid (ℱ p.1)) p.2⟩)
        (fun ⟨i, R₁⟩ ⟨j, R₂⟩ h ↦ by
          have hij : i = j := RotationScheme.IsMapIso.index_eq_of_pairwise_noniso hNonIso h
          subst hij; congr 1; exact Quotient.sound h) q := rfl

@[simp, grind =] lemma homomorphismPrincipleEquiv_mk (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)
    (i : ι) (R : (ℱ i).RotationScheme) :
    homomorphismPrincipleEquiv ℱ hNonIso (Quotient.mk (FamilyMapSetoid ℱ) ⟨i, R⟩) =
      ⟨i, Quotient.mk (mapIsoSetoid (ℱ i)) R⟩ := rfl

@[simp, grind =] lemma homomorphismPrincipleEquiv_symm_mk (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)
    (i : ι) (R : (ℱ i).RotationScheme) :
    (homomorphismPrincipleEquiv ℱ hNonIso).symm ⟨i, Quotient.mk (mapIsoSetoid (ℱ i)) R⟩ =
      Quotient.mk (FamilyMapSetoid ℱ) ⟨i, R⟩ := rfl

@[simp, grind =] lemma genus_homomorphismPrincipleEquiv_snd (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)
    (q : Quotient (FamilyMapSetoid ℱ)) :
    MapIsoClass.genus (homomorphismPrincipleEquiv ℱ hNonIso q).2 = familyMapGenus q :=
  Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] lemma familyMapGenus_homomorphismPrincipleEquiv_symm
    (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j)
    (s : Σ i : ι, MapIsoClass (ℱ i)) :
    familyMapGenus ((homomorphismPrincipleEquiv ℱ hNonIso).symm s) = MapIsoClass.genus s.2 := by
  rcases s with ⟨i, c⟩; exact Quotient.inductionOn c fun _ ↦ rfl

/-- **Prescribed-genus homomorphism principle**: for any family `ℱ` of pairwise non-isomorphic
graphs and any target genus `g : ℕ`, global map-isomorphism classes of genus `g` across `ℱ` are in
canonical bijection with `Σ i, {c : MapIsoClass (ℱ i) // c.genus = g}`. -/
noncomputable def homomorphismPrincipleGenusEquiv (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j) (g : ℕ) :
    {q : Quotient (FamilyMapSetoid ℱ) // familyMapGenus q = g} ≃
      Σ i : ι, {c : MapIsoClass (ℱ i) // c.genus = g} where
  toFun q :=
    ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).1,
      ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).2, by
        rw [genus_homomorphismPrincipleEquiv_snd, q.2]⟩⟩
  invFun s :=
    ⟨(homomorphismPrincipleEquiv ℱ hNonIso).symm ⟨s.1, s.2.1⟩, by
      rw [familyMapGenus_homomorphismPrincipleEquiv_symm, s.2.2]⟩
  left_inv := fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun ⟨_, _⟩ _ ↦ rfl) hq
  right_inv := fun ⟨_, c, hc⟩ ↦ Quotient.inductionOn c (fun _ _ ↦ rfl) hc

lemma homomorphismPrincipleGenusEquiv_def (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j) (g : ℕ)
    (q : {q : Quotient (FamilyMapSetoid ℱ) // familyMapGenus q = g}) :
    homomorphismPrincipleGenusEquiv ℱ hNonIso g q =
      ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).1,
        ⟨(homomorphismPrincipleEquiv ℱ hNonIso q.1).2, by
          rw [genus_homomorphismPrincipleEquiv_snd, q.2]⟩⟩ := rfl

@[simp, grind =] lemma homomorphismPrincipleGenusEquiv_fst (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j) (g : ℕ)
    (q : {q : Quotient (FamilyMapSetoid ℱ) // familyMapGenus q = g}) :
    (homomorphismPrincipleGenusEquiv ℱ hNonIso g q).1 =
      (homomorphismPrincipleEquiv ℱ hNonIso q.1).1 := rfl

@[simp, grind =] lemma homomorphismPrincipleGenusEquiv_symm_val (ℱ : ∀ i : ι, SimpleGraph (V i))
    (hNonIso : ∀ ⦃i j : ι⦄, Nonempty (ℱ i ≃g ℱ j) → i = j) (g : ℕ)
    (s : Σ i : ι, {c : MapIsoClass (ℱ i) // c.genus = g}) :
    ((homomorphismPrincipleGenusEquiv ℱ hNonIso g).symm s).1 =
      (homomorphismPrincipleEquiv ℱ hNonIso).symm ⟨s.1, s.2.1⟩ := rfl

end IndexedFamily

section TrivialSymmetry

variable {V : Type*}

/-- On a graph with trivial automorphism group (`Subsingleton (G ≃g G)`), two rotation systems are
map-isomorphic if and only if they are equal or global reversals of one another. -/
theorem RotationScheme.isMapIso_iff_eq_or_rev_of_subsingleton_aut {G : SimpleGraph V}
    [Subsingleton (G ≃g G)] (R₁ R₂ : G.RotationScheme) :
    RotationScheme.IsMapIso R₁ R₂ ↔ R₁ = R₂ ∨ R₁ = R₂.rev := by
  rw [RotationScheme.isMapIso_iff_aut_orbit]
  constructor
  · rintro ⟨φ, hφ⟩
    have hrefl : φ = SimpleGraph.Iso.refl := Subsingleton.elim φ SimpleGraph.Iso.refl
    rw [hrefl, Iso.mapRotationScheme_refl] at hφ
    rcases hφ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr R₁.rev_rev.symm
  · rintro (rfl | rfl)
    · exact ⟨SimpleGraph.Iso.refl, Or.inl (Iso.mapRotationScheme_refl R₁).symm⟩
    · refine ⟨SimpleGraph.Iso.refl, Or.inr ?_⟩
      rw [Iso.mapRotationScheme_refl, R₂.rev_rev]

/-- On a graph `G` with trivial automorphism group, unoriented rotation systems (mirror pairs) are
in canonical bijection with map-isomorphism classes on `G`, so no automorphism-based isomorphism
rejection is needed. -/
def unorientedEquivMapIsoClassOfSubsingletonAut (G : SimpleGraph V) [Subsingleton (G ≃g G)] :
    UnorientedRotationScheme G ≃ MapIsoClass G where
  toFun := Quotient.lift (Quotient.mk (mapIsoSetoid G)) fun R₁ R₂ h ↦
    Quotient.sound ((RotationScheme.isMapIso_iff_eq_or_rev_of_subsingleton_aut R₁ R₂).mpr h)
  invFun := Quotient.lift (Quotient.mk (mirrorSetoid G)) fun R₁ R₂ h ↦
    Quotient.sound ((RotationScheme.isMapIso_iff_eq_or_rev_of_subsingleton_aut R₁ R₂).mp h)
  left_inv u := Quotient.inductionOn u fun _ ↦ rfl
  right_inv c := Quotient.inductionOn c fun _ ↦ rfl

lemma unorientedEquivMapIsoClassOfSubsingletonAut_def (G : SimpleGraph V)
    [Subsingleton (G ≃g G)] (u : UnorientedRotationScheme G) :
    unorientedEquivMapIsoClassOfSubsingletonAut G u =
      Quotient.lift (Quotient.mk (mapIsoSetoid G))
        (fun R₁ R₂ h ↦ Quotient.sound
          ((RotationScheme.isMapIso_iff_eq_or_rev_of_subsingleton_aut R₁ R₂).mpr h)) u := rfl

@[simp, grind =] lemma unorientedEquivMapIsoClassOfSubsingletonAut_mk (G : SimpleGraph V)
    [Subsingleton (G ≃g G)] (R : G.RotationScheme) :
    unorientedEquivMapIsoClassOfSubsingletonAut G (Quotient.mk (mirrorSetoid G) R) =
      Quotient.mk (mapIsoSetoid G) R := rfl

@[simp, grind =] lemma unorientedEquivMapIsoClassOfSubsingletonAut_symm_mk (G : SimpleGraph V)
    [Subsingleton (G ≃g G)] (R : G.RotationScheme) :
    (unorientedEquivMapIsoClassOfSubsingletonAut G).symm (Quotient.mk (mapIsoSetoid G) R) =
      Quotient.mk (mirrorSetoid G) R := rfl

end TrivialSymmetry

end HomomorphismPrinciple

end Papers.arxiv_2408_16512
