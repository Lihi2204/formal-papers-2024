module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boštjan Brešar, Jaka Hedžet, Michael A.
   Henning, "Spreading in claw-free cubic graphs", arXiv:2411.14889,
   https://arxiv.org/abs/2411.14889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.SimpleGraph.PanDiamondFree
public import Mathlib.Order.Setoid.Partition

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Triangle-Diamond Partitions and Unit Structure of Claw-Free Cubic Graphs

Existence, uniqueness, isomorphism invariance, and local neighborhood structure of the
triangle-diamond (`Δ`-D) partition of connected claw-free cubic graphs different from `K₄`
(`arXiv:2411.14889`, Section 2 and Section 4). Every declaration is proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2411_14889.IsTriangleIn`, `Papers.arxiv_2411_14889.IsTriangleUnit`,
  `Papers.arxiv_2411_14889.IsDiamondUnit`, `Papers.arxiv_2411_14889.IsDeltaDPartition`
- `Papers.arxiv_2411_14889.SharesTriangle`, `Papers.arxiv_2411_14889.SameUnit`,
  `Papers.arxiv_2411_14889.unitSetoid`, `Papers.arxiv_2411_14889.units`,
  `Papers.arxiv_2411_14889.unitOf`, `Papers.arxiv_2411_14889.triangleUnits`,
  `Papers.arxiv_2411_14889.diamondUnits`, `Papers.arxiv_2411_14889.unitCount`
- `Papers.arxiv_2411_14889.isDeltaDPartition_units`,
  `Papers.arxiv_2411_14889.eq_units_of_isDeltaDPartition`,
  `Papers.arxiv_2411_14889.lem_known`
- `Papers.arxiv_2411_14889.unitCount_eq_add`,
  `Papers.arxiv_2411_14889.card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits`,
  `Papers.arxiv_2411_14889.even_ncard_triangleUnits`,
  `Papers.arxiv_2411_14889.three_mul_unitCount_le_card`
- `Papers.arxiv_2411_14889.IsDominatingInUnit`,
  `Papers.arxiv_2411_14889.diamondUnit_structure`,
  `Papers.arxiv_2411_14889.UnitsAdj`, `Papers.arxiv_2411_14889.IsDoubleBonded`

## Source correspondence

- `revised.tex`, Section 2 (`\label{sec:CFcubic}`, lines 238–252) and Section 4
  (`\label{sec:2-percolation}`, lines 1011,
  1124).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 1. Triangles, Diamonds, and `Δ`-D-Partitions -/

section Shapes

variable {V W : Type*}

/-- A subset `T ⊆ V` is a triangle in `G` if `T` has cardinality `3` and forms a clique in `G`. -/
def IsTriangleIn (G : SimpleGraph V) (T : Set V) : Prop :=
  T.ncard = 3 ∧ G.IsClique T

theorem isTriangleIn_def (G : SimpleGraph V) (T : Set V) :
    IsTriangleIn G T = (T.ncard = 3 ∧ G.IsClique T) := by rfl

@[simp, grind =]
theorem isTriangleIn_iff {G : SimpleGraph V} {T : Set V} :
    IsTriangleIn G T ↔ T.ncard = 3 ∧ G.IsClique T := by rfl

/-- Explicit three-vertex characterization of a triangle subset in `G`. -/
theorem isTriangleIn_iff_exists_three {G : SimpleGraph V} {T : Set V} :
    IsTriangleIn G T ↔ ∃ a b c : V,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  rw [isTriangleIn_iff]
  constructor
  · rintro ⟨hcard, hcl⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hcard
    exact ⟨a, b, c, hab, hac, hbc, rfl,
      hcl (by simp) (by simp) hab, hcl (by simp) (by simp) hac, hcl (by simp) (by simp) hbc⟩
  · rintro ⟨a, b, c, hab, hac, hbc, rfl, gad, gac, gbc⟩
    refine ⟨Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
    · exact (hxy rfl).elim
    · exact gad
    · exact gac
    · exact gad.symm
    · exact (hxy rfl).elim
    · exact gbc
    · exact gac.symm
    · exact gbc.symm
    · exact (hxy rfl).elim

/-- A subset `T` is a triangle in `G` iff `G.induce T` is isomorphic to `K₃`. -/
theorem isTriangleIn_iff_induce_iso {G : SimpleGraph V} {T : Set V} :
    IsTriangleIn G T ↔ Nonempty (G.induce T ≃g completeGraph (Fin 3)) := by
  rw [isTriangleIn_iff_exists_three]
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, rfl, gab, gac, gbc⟩
    classical
    let f : Fin 3 → ({a, b, c} : Set V) :=
      fun | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp [f, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hij ⊢
      · rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    refine ⟨SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [f, gab, gab.symm, gac, gac.symm, gbc, gbc.symm] }⟩
  · rintro ⟨e⟩
    let a : V := (e.symm 0).1
    let b : V := (e.symm 1).1
    let c : V := (e.symm 2).1
    have hne : ∀ {i j : Fin 3}, i ≠ j → (e.symm i).1 ≠ (e.symm j).1 :=
      fun hij hval ↦ hij (e.symm.injective (Subtype.ext hval))
    have hadj : ∀ {i j : Fin 3}, i ≠ j → G.Adj (e.symm i).1 (e.symm j).1 :=
      fun hij ↦ (e.symm.map_adj_iff).mpr hij
    refine ⟨a, b, c, hne (by decide), hne (by decide), hne (by decide), ?_,
      hadj (by decide), hadj (by decide), hadj (by decide)⟩
    ext x
    constructor
    · intro hx
      have hfin : ∀ idx : Fin 3, idx = 0 ∨ idx = 1 ∨ idx = 2 := by
        intro idx; fin_cases idx <;> simp
      rcases hfin (e ⟨x, hx⟩) with h0 | h1 | h2
      · exact Or.inl (congrArg Subtype.val (e.symm_apply_eq.mpr h0.symm).symm)
      · exact Or.inr (Or.inl (congrArg Subtype.val (e.symm_apply_eq.mpr h1.symm).symm))
      · exact Or.inr (Or.inr (congrArg Subtype.val (e.symm_apply_eq.mpr h2.symm).symm))
    · rintro (rfl | rfl | rfl)
      · exact (e.symm 0).2
      · exact (e.symm 1).2
      · exact (e.symm 2).2

/-- A subset `U ⊆ V` induces a triangle in `G` (`G[U] ≅ K₃`). -/
def IsTriangleUnit (G : SimpleGraph V) (U : Set V) : Prop :=
  Nonempty (G.induce U ≃g completeGraph (Fin 3))

theorem isTriangleUnit_def (G : SimpleGraph V) (U : Set V) :
    IsTriangleUnit G U = Nonempty (G.induce U ≃g completeGraph (Fin 3)) := by rfl

/-- `IsTriangleUnit G U` is equivalent to `IsTriangleIn G U`. -/
theorem isTriangleUnit_iff_isTriangleIn {G : SimpleGraph V} {U : Set V} :
    IsTriangleUnit G U ↔ IsTriangleIn G U := by
  rw [isTriangleUnit_def, isTriangleIn_iff_induce_iso]

/-- A subset `U ⊆ V` induces a diamond in `G` (`G[U] ≅ K₄ - e`). -/
def IsDiamondUnit (G : SimpleGraph V) (U : Set V) : Prop :=
  Nonempty (G.induce U ≃g SimpleGraph.diamondGraph)

theorem isDiamondUnit_def (G : SimpleGraph V) (U : Set V) :
    IsDiamondUnit G U = Nonempty (G.induce U ≃g SimpleGraph.diamondGraph) := by rfl

/-- Explicit four-vertex characterization of an induced diamond `U = {a, b, c, d}` with missing
edge `ab` and dominating vertices `c, d`. -/
theorem isDiamondUnit_iff_exists {G : SimpleGraph V} {U : Set V} :
    IsDiamondUnit G U ↔ ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      U = {a, b, c, d} ∧
      ¬ G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d := by
  rw [isDiamondUnit_def]
  constructor
  · rintro ⟨e⟩
    let a : V := (e.symm 0).1
    let b : V := (e.symm 3).1
    let c : V := (e.symm 1).1
    let d : V := (e.symm 2).1
    have hne : ∀ {i j : Fin 4}, i ≠ j → (e.symm i).1 ≠ (e.symm j).1 :=
      fun hij hval ↦ hij (e.symm.injective (Subtype.ext hval))
    have hadj : ∀ (i j : Fin 4),
        G.Adj (e.symm i).1 (e.symm j).1 ↔ SimpleGraph.diamondGraph.Adj i j :=
      fun i j ↦ e.symm.map_adj_iff
    refine ⟨a, b, c, d, hne (by decide), hne (by decide), hne (by decide),
      hne (by decide), hne (by decide), hne (by decide), ?_,
      by rw [hadj]; simp [SimpleGraph.diamondGraph_adj],
      by rw [hadj]; simp [SimpleGraph.diamondGraph_adj],
      by rw [hadj]; simp [SimpleGraph.diamondGraph_adj],
      by rw [hadj]; simp [SimpleGraph.diamondGraph_adj],
      by rw [hadj]; simp [SimpleGraph.diamondGraph_adj],
      by rw [hadj]; simp [SimpleGraph.diamondGraph_adj]⟩
    ext x
    constructor
    · intro hx
      have hfin : ∀ idx : Fin 4, idx = 0 ∨ idx = 3 ∨ idx = 1 ∨ idx = 2 := by
        intro idx; fin_cases idx <;> simp
      rcases hfin (e ⟨x, hx⟩) with h0 | h3 | h1 | h2
      · exact Or.inl (congrArg Subtype.val (e.symm_apply_eq.mpr h0.symm).symm)
      · exact Or.inr (Or.inl (congrArg Subtype.val (e.symm_apply_eq.mpr h3.symm).symm))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val (e.symm_apply_eq.mpr h1.symm).symm)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val (e.symm_apply_eq.mpr h2.symm).symm)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact (e.symm 0).2
      · exact (e.symm 3).2
      · exact (e.symm 1).2
      · exact (e.symm 2).2
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, nab, gac, gad, gbc, gbd, gcd⟩
    let f : Fin 4 → ({a, b, c, d} : Set V) :=
      fun | 0 => ⟨a, by simp⟩ | 1 => ⟨c, by simp⟩ | 2 => ⟨d, by simp⟩ | 3 => ⟨b, by simp⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm, hac, hac.symm, had, had.symm,
          hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at hij ⊢
      · rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have nba : ¬ G.Adj b a := fun h ↦ nab h.symm
    refine ⟨SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [f, SimpleGraph.diamondGraph_adj, nab, nba,
              gac, gac.symm, gad, gad.symm, gbc, gbc.symm, gbd, gbd.symm, gcd, gcd.symm] }⟩

private lemma ncard_of_isTriangleUnit {G : SimpleGraph V} {U : Set V} (h : IsTriangleUnit G U) :
    U.ncard = 3 :=
  ((isTriangleIn_iff).mp (isTriangleUnit_iff_isTriangleIn.mp h)).1

private lemma ncard_of_isDiamondUnit {G : SimpleGraph V} {U : Set V} (h : IsDiamondUnit G U) :
    U.ncard = 4 := by
  rw [isDiamondUnit_def] at h
  obtain ⟨e⟩ := h
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]

/-- A set family `P` is a triangle-diamond partition (`Δ`-D-partition) of `G` if `P` partitions
`V` and every part in `P` induces either a triangle or a diamond in `G`. -/
def IsDeltaDPartition (G : SimpleGraph V) (P : Set (Set V)) : Prop :=
  Setoid.IsPartition P ∧ ∀ U ∈ P, IsTriangleUnit G U ∨ IsDiamondUnit G U

theorem isDeltaDPartition_def (G : SimpleGraph V) (P : Set (Set V)) :
    IsDeltaDPartition G P =
      (Setoid.IsPartition P ∧ ∀ U ∈ P, IsTriangleUnit G U ∨ IsDiamondUnit G U) := by rfl

@[simp, grind =]
theorem isDeltaDPartition_iff {G : SimpleGraph V} {P : Set (Set V)} :
    IsDeltaDPartition G P ↔
      Setoid.IsPartition P ∧ ∀ U ∈ P, IsTriangleUnit G U ∨ IsDiamondUnit G U := by rfl

end Shapes

/-! ### 2. Canonical Unit Equivalence Relation, Partition, and Isomorphism Invariance -/

section CanonicalUnits

variable {V W : Type*}

private lemma nonempty_of_mem_partition {P : Set (Set V)} (hP : Setoid.IsPartition P) {U : Set V}
    (hU : U ∈ P) : U.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hP.1 (h0 ▸ hU)

/-- Two vertices share a triangle in `G` if some triangle `T` of `G` contains both. -/
def SharesTriangle (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ T : Set V, IsTriangleIn G T ∧ u ∈ T ∧ v ∈ T

theorem sharesTriangle_def (G : SimpleGraph V) (u v : V) :
    SharesTriangle G u v = (∃ T : Set V, IsTriangleIn G T ∧ u ∈ T ∧ v ∈ T) := by rfl

@[simp, grind =]
theorem sharesTriangle_iff {G : SimpleGraph V} {u v : V} :
    SharesTriangle G u v ↔ ∃ T : Set V, IsTriangleIn G T ∧ u ∈ T ∧ v ∈ T := by rfl

private lemma SharesTriangle.symm {G : SimpleGraph V} {u v : V} (h : SharesTriangle G u v) :
    SharesTriangle G v u := by
  rw [sharesTriangle_iff] at h ⊢
  obtain ⟨T, hT, hu, hv⟩ := h
  exact ⟨T, hT, hv, hu⟩

/-- Equivalence closure of `SharesTriangle G`, identifying vertices in the same canonical unit. -/
def SameUnit (G : SimpleGraph V) : V → V → Prop :=
  Relation.EqvGen (SharesTriangle G)

theorem sameUnit_def (G : SimpleGraph V) :
    SameUnit G = Relation.EqvGen (SharesTriangle G) := by rfl

theorem sameUnit_iff {G : SimpleGraph V} {u v : V} :
    SameUnit G u v ↔ Relation.EqvGen (SharesTriangle G) u v := by rfl

/-- Setoid on `V` whose equivalence classes are the canonical units of `G`. -/
def unitSetoid (G : SimpleGraph V) : Setoid V :=
  ⟨SameUnit G, sameUnit_def G ▸ Relation.EqvGen.is_equivalence _⟩

@[simp]
theorem unitSetoid_rel_iff {G : SimpleGraph V} {u v : V} :
    unitSetoid G u v ↔ SameUnit G u v := by rfl

/-- The canonical family of units of `G`, defined as the equivalence classes of `unitSetoid G`. -/
def units (G : SimpleGraph V) : Set (Set V) :=
  (unitSetoid G).classes

theorem units_def (G : SimpleGraph V) :
    units G = (unitSetoid G).classes := by rfl

/-- The canonical unit of `G` containing `v`. -/
def unitOf (G : SimpleGraph V) (v : V) : Set V :=
  {w : V | SameUnit G v w}

theorem unitOf_def (G : SimpleGraph V) (v : V) :
    unitOf G v = {w : V | SameUnit G v w} := by rfl

@[simp, grind =]
theorem mem_unitOf_iff {G : SimpleGraph V} {v w : V} :
    w ∈ unitOf G v ↔ SameUnit G v w := by rfl

/-- The set of canonical triangle-units of `G`. -/
def triangleUnits (G : SimpleGraph V) : Set (Set V) :=
  {U ∈ units G | IsTriangleUnit G U}

theorem triangleUnits_def (G : SimpleGraph V) :
    triangleUnits G = {U ∈ units G | IsTriangleUnit G U} := by rfl

@[simp, grind =]
theorem mem_triangleUnits_iff {G : SimpleGraph V} {U : Set V} :
    U ∈ triangleUnits G ↔ U ∈ units G ∧ IsTriangleUnit G U := by rfl

/-- The set of canonical diamond-units of `G`. -/
def diamondUnits (G : SimpleGraph V) : Set (Set V) :=
  {U ∈ units G | IsDiamondUnit G U}

theorem diamondUnits_def (G : SimpleGraph V) :
    diamondUnits G = {U ∈ units G | IsDiamondUnit G U} := by rfl

@[simp, grind =]
theorem mem_diamondUnits_iff {G : SimpleGraph V} {U : Set V} :
    U ∈ diamondUnits G ↔ U ∈ units G ∧ IsDiamondUnit G U := by rfl

/-- Number of canonical units `u(G)` of `G`. -/
noncomputable def unitCount (G : SimpleGraph V) : ℕ :=
  (units G).ncard

theorem unitCount_def (G : SimpleGraph V) :
    unitCount G = (units G).ncard := by rfl

/-- `units G` always forms a partition of `V`. -/
theorem isPartition_units (G : SimpleGraph V) : Setoid.IsPartition (units G) := by
  rw [units_def]
  exact Setoid.isPartition_classes (unitSetoid G)

@[simp]
theorem sameUnit_self (G : SimpleGraph V) (v : V) : SameUnit G v v := by
  rw [sameUnit_iff]
  exact Relation.EqvGen.refl v

theorem mem_unitOf_self (G : SimpleGraph V) (v : V) : v ∈ unitOf G v := by
  rw [mem_unitOf_iff]
  exact sameUnit_self G v

/-- Every `unitOf G v` belongs to `units G`. -/
theorem unitOf_mem_units (G : SimpleGraph V) (v : V) : unitOf G v ∈ units G := by
  rw [units_def]
  refine ⟨v, ?_⟩
  ext w
  simp only [mem_unitOf_iff, Set.mem_ofPred_eq, unitSetoid_rel_iff, sameUnit_iff]
  exact ⟨fun h ↦ Relation.EqvGen.symm _ _ h, fun h ↦ Relation.EqvGen.symm _ _ h⟩

/-- If `v` belongs to a unit `U ∈ units G`, then `unitOf G v = U`. -/
theorem unitOf_eq_of_mem {G : SimpleGraph V} {U : Set V} (hU : U ∈ units G)
    {v : V} (hv : v ∈ U) : unitOf G v = U := by
  have hmem := unitOf_mem_units G v
  rw [units_def] at hU hmem
  exact Setoid.eq_of_mem_classes hmem (mem_unitOf_self G v) hU hv

/-- Distinct units in `units G` are disjoint. -/
theorem eq_or_disjoint_of_mem_units {G : SimpleGraph V} {U W : Set V}
    (hU : U ∈ units G) (hW : W ∈ units G) : U = W ∨ Disjoint U W :=
  (isPartition_units G).pairwiseDisjoint.eq_or_disjoint hU hW

/-- Every triangle containing `u` is contained in `unitOf G u`. -/
theorem triangle_subset_unitOf {G : SimpleGraph V} {T : Set V} {u : V}
    (hT : IsTriangleIn G T) (hu : u ∈ T) : T ⊆ unitOf G u := fun v hv ↦ by
  rw [mem_unitOf_iff, sameUnit_iff]
  exact Relation.EqvGen.rel u v ((sharesTriangle_iff).mpr ⟨T, hT, hu, hv⟩)

/-- Any triangle meeting a unit `U ∈ units G` is contained in `U`. -/
theorem triangle_subset_unit_of_mem_units {G : SimpleGraph V} {U T : Set V}
    (hU : U ∈ units G) (hT : IsTriangleIn G T) (hne : (T ∩ U).Nonempty) : T ⊆ U := by
  obtain ⟨u, huT, huU⟩ := hne
  rw [← unitOf_eq_of_mem hU huU]
  exact triangle_subset_unitOf hT huT

private lemma unitOf_eq_of_closed {G : SimpleGraph V} {U : Set V} {v : V}
    (hv : v ∈ U) (hsub : U ⊆ unitOf G v)
    (hclosed : ∀ T : Set V, IsTriangleIn G T → ∀ u ∈ U, u ∈ T → T ⊆ U) :
    unitOf G v = U := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) hsub
  rw [mem_unitOf_iff, sameUnit_iff] at hw
  suffices hiff : ∀ x y : V, Relation.EqvGen (SharesTriangle G) x y → (x ∈ U ↔ y ∈ U) from
    (hiff v w hw).mp hv
  intro x y hxy
  induction hxy with
  | rel a b hab =>
    obtain ⟨T, hT, haT, hbT⟩ := (sharesTriangle_iff).mp hab
    exact ⟨fun haU ↦ hclosed T hT a haU haT hbT, fun hbU ↦ hclosed T hT b hbU hbT haT⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- On a nonempty finite graph, `1 ≤ unitCount G`. -/
theorem one_le_unitCount [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ unitCount G := by
  rw [unitCount_def]
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Set.Nonempty.ncard_pos (Set.toFinite _) ⟨unitOf G v, unitOf_mem_units G v⟩

/-- On `K₄`, all four vertices belong to a single canonical equivalence class (`unitCount = 1`). -/
theorem unitCount_completeGraph_fin_four : unitCount (completeGraph (Fin 4)) = 1 := by
  have htri012 : IsTriangleIn (completeGraph (Fin 4)) ({0, 1, 2} : Set (Fin 4)) :=
    isTriangleIn_iff_exists_three.mpr
      ⟨0, 1, 2, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
  have htri013 : IsTriangleIn (completeGraph (Fin 4)) ({0, 1, 3} : Set (Fin 4)) :=
    isTriangleIn_iff_exists_three.mpr
      ⟨0, 1, 3, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
  have huniv : unitOf (completeGraph (Fin 4)) 0 = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    fin_cases x
    · exact mem_unitOf_self _ 0
    · exact triangle_subset_unitOf htri012 (by simp) (by simp)
    · exact triangle_subset_unitOf htri012 (by simp) (by simp)
    · exact triangle_subset_unitOf htri013 (by simp) (by simp)
  have heq : units (completeGraph (Fin 4)) = {Set.univ} := by
    ext U
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hU
      obtain ⟨v, hv⟩ := nonempty_of_mem_partition (isPartition_units _) hU
      rw [← unitOf_eq_of_mem hU hv, ← huniv]
      exact unitOf_eq_of_mem (unitOf_mem_units _ 0) (huniv ▸ Set.mem_univ v)
    · rintro rfl
      exact huniv ▸ unitOf_mem_units _ 0
  rw [unitCount_def, heq, Set.ncard_singleton]

private def induceImageIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (U : Set V) :
    G.induce U ≃g H.induce (e '' U) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨u, hu, hy⟩ := y.2
        simpa [← hy] using hu⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve `IsTriangleUnit` under set images. -/
theorem Iso.isTriangleUnit_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {U : Set V} : IsTriangleUnit H (e '' U) ↔ IsTriangleUnit G U := by
  rw [isTriangleUnit_def, isTriangleUnit_def]
  exact ⟨fun ⟨f⟩ ↦ ⟨(induceImageIso e U).trans f⟩, fun ⟨f⟩ ↦ ⟨(induceImageIso e U).symm.trans f⟩⟩

/-- Graph isomorphisms preserve `IsDiamondUnit` under set images. -/
theorem Iso.isDiamondUnit_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {U : Set V} : IsDiamondUnit H (e '' U) ↔ IsDiamondUnit G U := by
  rw [isDiamondUnit_def, isDiamondUnit_def]
  exact ⟨fun ⟨f⟩ ↦ ⟨(induceImageIso e U).trans f⟩, fun ⟨f⟩ ↦ ⟨(induceImageIso e U).symm.trans f⟩⟩

private lemma Iso.sameUnit_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {a b : V} (hab : SameUnit G a b) : SameUnit H (e a) (e b) := by
  rw [sameUnit_iff] at hab ⊢
  induction hab with
  | rel x y hxy =>
    obtain ⟨T, hT, hx, hy⟩ := (sharesTriangle_iff).mp hxy
    have hT' : IsTriangleIn H (e '' T) :=
      isTriangleUnit_iff_isTriangleIn.mp
        ((Iso.isTriangleUnit_image_iff e).mpr (isTriangleUnit_iff_isTriangleIn.mpr hT))
    exact Relation.EqvGen.rel _ _ ((sharesTriangle_iff).mpr
      ⟨e '' T, hT', ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩)
  | refl x => exact Relation.EqvGen.refl (e x)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma Iso.sameUnit_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V} :
    SameUnit H (e u) (e v) ↔ SameUnit G u v :=
  ⟨fun h ↦ by simpa using Iso.sameUnit_map e.symm h, Iso.sameUnit_map e⟩

private lemma Iso.image_unitOf {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    e '' unitOf G v = unitOf H (e v) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_unitOf_iff] at hu ⊢
    exact (Iso.sameUnit_iff e).mpr hu
  · intro hw
    rw [mem_unitOf_iff] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_unitOf_iff]
    exact (Iso.sameUnit_iff e).mp (by simpa [e.apply_symm_apply] using hw)

/-- Graph isomorphisms map `units G` bijectively onto `units H`. -/
theorem Iso.image_units {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Set.image e '' units G = units H := by
  ext U'
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨v, hv⟩ := nonempty_of_mem_partition (isPartition_units G) hU
    rw [← unitOf_eq_of_mem hU hv, Iso.image_unitOf]
    exact unitOf_mem_units H (e v)
  · intro hU'
    obtain ⟨w, hw⟩ := nonempty_of_mem_partition (isPartition_units H) hU'
    refine ⟨unitOf G (e.symm w), unitOf_mem_units G (e.symm w), ?_⟩
    rw [Iso.image_unitOf, e.apply_symm_apply, unitOf_eq_of_mem hU' hw]

/-- `unitCount` is invariant under graph isomorphism. -/
theorem Iso.unitCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    unitCount G = unitCount H := by
  rw [unitCount_def, unitCount_def, ← Iso.image_units e,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]

/-- Graph isomorphisms map `triangleUnits G` onto `triangleUnits H`. -/
theorem Iso.image_triangleUnits {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Set.image e '' triangleUnits G = triangleUnits H := by
  ext U'
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨hUu, htri⟩ := (mem_triangleUnits_iff).mp hU
    exact (mem_triangleUnits_iff).mpr
      ⟨Iso.image_units e ▸ ⟨U, hUu, rfl⟩, (Iso.isTriangleUnit_image_iff e).mpr htri⟩
  · intro hU'
    obtain ⟨hU'u, htri'⟩ := (mem_triangleUnits_iff).mp hU'
    obtain ⟨U, hU, rfl⟩ := (Iso.image_units e).symm ▸ hU'u
    exact ⟨U, (mem_triangleUnits_iff).mpr ⟨hU, (Iso.isTriangleUnit_image_iff e).mp htri'⟩, rfl⟩

/-- Graph isomorphisms map `diamondUnits G` onto `diamondUnits H`. -/
theorem Iso.image_diamondUnits {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Set.image e '' diamondUnits G = diamondUnits H := by
  ext U'
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨hUu, hdia⟩ := (mem_diamondUnits_iff).mp hU
    exact (mem_diamondUnits_iff).mpr
      ⟨Iso.image_units e ▸ ⟨U, hUu, rfl⟩, (Iso.isDiamondUnit_image_iff e).mpr hdia⟩
  · intro hU'
    obtain ⟨hU'u, hdia'⟩ := (mem_diamondUnits_iff).mp hU'
    obtain ⟨U, hU, rfl⟩ := (Iso.image_units e).symm ▸ hU'u
    exact ⟨U, (mem_diamondUnits_iff).mpr ⟨hU, (Iso.isDiamondUnit_image_iff e).mp hdia'⟩, rfl⟩

end CanonicalUnits

/-! ### 3. Uniqueness of `Δ`-D-Partitions and Structural API for Claw-Free Cubic Graphs -/

section ClawFreeCubic

variable {V : Type*}

private lemma neighborSet_eq_of_three_adj {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {u a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) :
    G.neighborSet u = {a, b, c} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · rw [G.ncard_neighborSet u, hreg u,
      Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]

/-- In a claw-free cubic graph, every vertex belongs to at least one triangle. -/
theorem exists_isTriangleIn_of_clawFree_cubic {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    ∃ T : Set V, IsTriangleIn G T ∧ v ∈ T := by
  classical
  have hcard : (G.neighborSet v).ncard = 3 := by rw [G.ncard_neighborSet v, hreg v]
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := Set.ncard_eq_three.mp hcard
  let t : Finset V := {x, y, z}
  have htcard : t.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have htsub : (t : Set V) ⊆ G.neighborSet v := by
    simp [t, hN]
  have hnotindep : ¬ G.IsIndepSet (t : Set V) := fun hind ↦
    SimpleGraph.isClawFree_iff G |>.mp hcf v t htsub ⟨hind, htcard⟩
  rw [SimpleGraph.IsIndepSet, Set.Pairwise] at hnotindep
  push Not at hnotindep
  obtain ⟨a, ha, b, hb, hab, hadj⟩ := hnotindep
  have hva : v ≠ a := (htsub ha).ne
  have hvb : v ≠ b := (htsub hb).ne
  exact ⟨{v, a, b}, isTriangleIn_iff_exists_three.mpr
    ⟨v, a, b, hva, hvb, hab, rfl, htsub ha, htsub hb, hadj⟩, by simp⟩

/-- Every finite cubic (`3`-regular) graph has an even number of vertices. -/
theorem even_card_of_cubic [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr (g := fun _ ↦ 3) rfl (fun v _ ↦ by convert hreg v),
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- Any connected `3`-regular graph not isomorphic to `K₄` is `K₄`-free. -/
theorem cliqueFree_four_of_ne_K4 {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) : G.CliqueFree 4 := by
  intro t ht
  let S : Set V := (t : Set V)
  have hScard : S.ncard = 4 := by rw [Set.ncard_coe_finset, ht.card_eq]
  have hclosed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S := by
    intro u hu w huw
    have hsub : S \ {u} ⊆ G.neighborSet u :=
      fun z hz ↦ ht.isClique hu hz.1 (Ne.symm hz.2)
    have hdiff : (S \ {u}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem hu, hScard]
    have heq : S \ {u} = G.neighborSet u :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [G.ncard_neighborSet u, hreg u, hdiff]) (Set.toFinite _)
    exact ((heq.symm ▸ huw : w ∈ S \ {u})).1
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hwalk : ∀ {u w : V}, G.Walk u w → u ∈ S → w ∈ S := by
    intro u w p hu
    induction p with
    | nil => exact hu
    | @cons a b _ hab _ ih => exact ih (hclosed a hu b hab)
  have huniv : ∀ y : V, y ∈ S := fun y ↦ by
    obtain ⟨p⟩ := hconn.preconnected x₀ y
    exact hwalk p hx₀
  let eFin : t ≃ Fin 4 := Finset.equivFinOfCardEq ht.card_eq
  let eV : V ≃ Fin 4 :=
    { toFun := fun v ↦ eFin ⟨v, huniv v⟩
      invFun := fun i ↦ (eFin.symm i).1
      left_inv := fun v ↦ congrArg Subtype.val (eFin.symm_apply_apply ⟨v, huniv v⟩)
      right_inv := fun i ↦ eFin.apply_symm_apply i }
  refine hne.false
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        exact ⟨fun huv ↦ ht.isClique (huniv u) (huniv v) huv, fun hadj ↦ hadj.ne⟩ }

private lemma two_le_ncard_neighborSet_inter_of_unitShape {G : SimpleGraph V} {U : Set V}
    (hU : IsTriangleUnit G U ∨ IsDiamondUnit G U) {u : V} (hu : u ∈ U) :
    2 ≤ (G.neighborSet u ∩ U).ncard := by
  rcases hU with htri | hdia
  · obtain ⟨a, b, c, hab, hac, hbc, rfl, gab, gac, gbc⟩ :=
      isTriangleIn_iff_exists_three.mp (isTriangleUnit_iff_isTriangleIn.mp htri)
    have hUfin : ({a, b, c} : Set V).Finite := by simp
    rcases hu with hu' | hu' | hu' <;> rw [hu']
    · refine le_trans (by rw [Set.ncard_pair hbc])
        (Set.ncard_le_ncard (s := {b, c}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gab, gac]
    · refine le_trans (by rw [Set.ncard_pair hac])
        (Set.ncard_le_ncard (s := {a, c}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gab.symm, gbc]
    · refine le_trans (by rw [Set.ncard_pair hab])
        (Set.ncard_le_ncard (s := {a, b}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gac.symm, gbc.symm]
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, _, gac, gad, gbc, gbd, gcd⟩ :=
      isDiamondUnit_iff_exists.mp hdia
    have hUfin : ({a, b, c, d} : Set V).Finite := by simp
    rcases hu with hu' | hu' | hu' | hu' <;> rw [hu']
    · refine le_trans (by rw [Set.ncard_pair hcd])
        (Set.ncard_le_ncard (s := {c, d}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gac, gad]
    · refine le_trans (by rw [Set.ncard_pair hcd])
        (Set.ncard_le_ncard (s := {c, d}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gbc, gbd]
    · refine le_trans (by rw [Set.ncard_pair hab])
        (Set.ncard_le_ncard (s := {a, b}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gac.symm, gbc.symm]
    · refine le_trans (by rw [Set.ncard_pair hab])
        (Set.ncard_le_ncard (s := {a, b}) ?_ (hUfin.subset Set.inter_subset_right))
      rintro x (rfl | rfl) <;> simp [gad.symm, gbd.symm]

private lemma ncard_neighborSet_sdiff_le_one_of_unitShape {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {U : Set V}
    (hU : IsTriangleUnit G U ∨ IsDiamondUnit G U) {u : V} (hu : u ∈ U) :
    (G.neighborSet u \ U).ncard ≤ 1 := by
  have hinter := two_le_ncard_neighborSet_inter_of_unitShape hU hu
  have hsum : (G.neighborSet u ∩ U).ncard + (G.neighborSet u \ U).ncard = 3 := by
    rw [← Set.ncard_union_eq (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      ((Set.toFinite _).subset Set.inter_subset_left)
      ((Set.toFinite _).subset Set.sdiff_subset),
      Set.inter_union_sdiff, G.ncard_neighborSet u, hreg u]
  omega

private lemma subset_unitOf_of_unitShape {G : SimpleGraph V} {U : Set V}
    (hU : IsTriangleUnit G U ∨ IsDiamondUnit G U) {v : V} (hv : v ∈ U) :
    U ⊆ unitOf G v := by
  rcases hU with htri | hdia
  · exact triangle_subset_unitOf (isTriangleUnit_iff_isTriangleIn.mp htri) hv
  · obtain ⟨a, b, c, d, _, hac, had, hbc, hbd, hcd, rfl, _, gac, gad, gbc, gbd, gcd⟩ :=
      isDiamondUnit_iff_exists.mp hdia
    have hTacd : IsTriangleIn G {a, c, d} :=
      isTriangleIn_iff_exists_three.mpr ⟨a, c, d, hac, had, hcd, rfl, gac, gad, gcd⟩
    have hTbcd : IsTriangleIn G {b, c, d} :=
      isTriangleIn_iff_exists_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl, gbc, gbd, gcd⟩
    have hc_sub : ({a, b, c, d} : Set V) ⊆ unitOf G c := by
      intro x hx
      rcases hx with hx' | hx' | hx' | hx' <;> rw [hx']
      · exact triangle_subset_unitOf hTacd (by simp) (by simp)
      · exact triangle_subset_unitOf hTbcd (by simp) (by simp)
      · exact mem_unitOf_self G c
      · exact triangle_subset_unitOf hTacd (by simp) (by simp)
    have hvc : SameUnit G v c := Relation.EqvGen.symm _ _ (hc_sub hv)
    exact fun x hx ↦ Relation.EqvGen.trans _ _ _ hvc (hc_sub hx)

private lemma unitOf_eq_of_isDiamondUnit {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {D : Set V} (hD : IsDiamondUnit G D) {v : V} (hv : v ∈ D) :
    unitOf G v = D := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, nab, gac, gad, gbc, gbd, gcd⟩ :=
    isDiamondUnit_iff_exists.mp hD
  have hNc : G.neighborSet c = {a, b, d} :=
    neighborSet_eq_of_three_adj hreg hab had hbd gac.symm gbc.symm gcd
  have hNd : G.neighborSet d = {a, b, c} :=
    neighborSet_eq_of_three_adj hreg hab hac hbc gad.symm gbd.symm gcd.symm
  have hsubD : ∀ {z : V}, z = c ∨ z = d → ∀ {T : Set V}, IsTriangleIn G T → z ∈ T →
      T ⊆ ({a, b, c, d} : Set V) := by
    intro z hz T hT hzT w hwT
    rcases hz with rfl | rfl
    · by_cases hw : w = z
      · simp [hw]
      · have hwN : w ∈ G.neighborSet z := hT.2 hzT hwT (Ne.symm hw)
        rw [hNc] at hwN
        rcases hwN with rfl | rfl | rfl <;> simp
    · by_cases hw : w = z
      · simp [hw]
      · have hwN : w ∈ G.neighborSet z := hT.2 hzT hwT (Ne.symm hw)
        rw [hNd] at hwN
        rcases hwN with rfl | rfl | rfl <;> simp
  refine unitOf_eq_of_closed hv (subset_unitOf_of_unitShape (Or.inr hD) hv) ?_
  intro T hT u huD huT
  rcases huD with hu_eq | hu_eq | hu_eq | hu_eq
  · rw [hu_eq] at huT
    have hex : c ∈ T ∨ d ∈ T := by
      by_contra! hnot
      have hcard2 : (T \ {a}).ncard = 2 := by
        rw [Set.ncard_sdiff_singleton_of_mem huT, hT.1]
      have hle1 : (G.neighborSet a \ {a, b, c, d}).ncard ≤ 1 :=
        ncard_neighborSet_sdiff_le_one_of_unitShape hreg (Or.inr hD) (by simp)
      have hsub2 : T \ {a} ⊆ G.neighborSet a \ {a, b, c, d} := by
        intro w hw
        have gaw : G.Adj a w := hT.2 huT hw.1 (Ne.symm (Set.notMem_singleton_iff.mp hw.2))
        refine ⟨gaw, fun hwD ↦ ?_⟩
        rcases hwD with hw' | hw' | hw' | hw'
        · exact hw.2 hw'
        · exact nab (hw' ▸ gaw)
        · exact hnot.1 (hw' ▸ hw.1)
        · exact hnot.2 (hw' ▸ hw.1)
      have h2le1 := Set.ncard_le_ncard hsub2 ((Set.toFinite _).subset Set.sdiff_subset)
      omega
    rcases hex with hcT | hdT
    · exact hsubD (Or.inl rfl) hT hcT
    · exact hsubD (Or.inr rfl) hT hdT
  · rw [hu_eq] at huT
    have hex : c ∈ T ∨ d ∈ T := by
      by_contra! hnot
      have hcard2 : (T \ {b}).ncard = 2 := by
        rw [Set.ncard_sdiff_singleton_of_mem huT, hT.1]
      have hle1 : (G.neighborSet b \ {a, b, c, d}).ncard ≤ 1 :=
        ncard_neighborSet_sdiff_le_one_of_unitShape hreg (Or.inr hD) (by simp)
      have hsub2 : T \ {b} ⊆ G.neighborSet b \ {a, b, c, d} := by
        intro w hw
        have gbw : G.Adj b w := hT.2 huT hw.1 (Ne.symm (Set.notMem_singleton_iff.mp hw.2))
        refine ⟨gbw, fun hwD ↦ ?_⟩
        rcases hwD with hw' | hw' | hw' | hw'
        · exact nab (hw' ▸ gbw).symm
        · exact hw.2 hw'
        · exact hnot.1 (hw' ▸ hw.1)
        · exact hnot.2 (hw' ▸ hw.1)
      have h2le1 := Set.ncard_le_ncard hsub2 ((Set.toFinite _).subset Set.sdiff_subset)
      omega
    rcases hex with hcT | hdT
    · exact hsubD (Or.inl rfl) hT hcT
    · exact hsubD (Or.inr rfl) hT hdT
  · exact hsubD (Or.inl hu_eq) hT huT
  · exact hsubD (Or.inr hu_eq) hT huT

/-- For a connected claw-free cubic graph `G` not isomorphic to `K₄`, `units G` is a
`Δ`-D-partition of `G`. -/
theorem isDeltaDPartition_units {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    IsDeltaDPartition G (units G) := by
  have hc4 : G.CliqueFree 4 := cliqueFree_four_of_ne_K4 hconn hreg hne
  refine ⟨isPartition_units G, fun U hU ↦ ?_⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_partition (isPartition_units G) hU
  rw [← unitOf_eq_of_mem hU hv]
  obtain ⟨T₀, hT₀, hvT₀⟩ := exists_isTriangleIn_of_clawFree_cubic hcf hreg v
  by_cases hcom : ∃ p ∈ T₀, ∃ q ∈ T₀, p ≠ q ∧ ∃ w ∉ T₀, G.Adj p w ∧ G.Adj q w
  · obtain ⟨p, hp, q, hq, hpq, w, hwT₀, gpw, gqw⟩ := hcom
    obtain ⟨a, b, c, hab, hac, hbc, hT₀eq, gab, gac, gbc⟩ := isTriangleIn_iff_exists_three.mp hT₀
    have hexr : ∃ r ∈ T₀, r ≠ p ∧ r ≠ q ∧ T₀ = {p, q, r} := by
      subst hT₀eq
      rcases hp with hp' | hp' | hp' <;> rcases hq with hq' | hq' | hq' <;>
        rw [hp', hq'] at hpq ⊢
      · exact (hpq rfl).elim
      · exact ⟨c, by simp, hac.symm, hbc.symm, rfl⟩
      · exact ⟨b, by simp, hab.symm, hbc, by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
      · exact ⟨c, by simp, hbc.symm, hac.symm, by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
      · exact (hpq rfl).elim
      · exact ⟨a, by simp, hab, hac, by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
      · exact ⟨b, by simp, hbc, hab.symm, by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
      · exact ⟨a, by simp, hac, hab, by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
      · exact (hpq rfl).elim
    obtain ⟨r, hrT₀, hrp, hrq, hT₀pqr⟩ := hexr
    have gpq : G.Adj p q := hT₀.2 hp hq hpq
    have grp : G.Adj r p := hT₀.2 hrT₀ hp hrp
    have grq : G.Adj r q := hT₀.2 hrT₀ hq hrq
    have hrw : r ≠ w := fun h ↦ hwT₀ (h ▸ hrT₀)
    have hwp : w ≠ p := fun h ↦ hwT₀ (h ▸ hp)
    have hwq : w ≠ q := fun h ↦ hwT₀ (h ▸ hq)
    have nrw : ¬ G.Adj r w := by
      intro grw
      classical
      let K : Finset V := {r, w, p, q}
      have hKcard : K.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hrw, hrp, hrq]),
          Finset.card_insert_of_notMem (by simp [hwp, hwq]),
          Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
      refine hc4 K ⟨?_, hKcard⟩
      rintro x hx y hy hxy
      simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | exact grw | exact grw.symm | exact grp | exact grp.symm |
          exact grq | exact grq.symm | exact gpw | exact gpw.symm | exact gqw | exact gqw.symm |
          exact gpq | exact gpq.symm
    have hD : IsDiamondUnit G {r, w, p, q} :=
      isDiamondUnit_iff_exists.mpr
        ⟨r, w, p, q, hrw, hrp, hrq, hwp, hwq, hpq, rfl, nrw, grp, grq, gpw.symm, gqw.symm, gpq⟩
    have hvD : v ∈ ({r, w, p, q} : Set V) := by
      rw [hT₀pqr] at hvT₀
      rcases hvT₀ with rfl | rfl | rfl <;> simp
    rw [unitOf_eq_of_isDiamondUnit hreg hD hvD]
    exact Or.inr hD
  · push Not at hcom
    have hclosed : ∀ T : Set V, IsTriangleIn G T → ∀ u ∈ T₀, u ∈ T → T ⊆ T₀ := by
      intro T hT u huT₀ huT w hwT
      by_contra hwT₀
      have huw : u ≠ w := fun h ↦ hwT₀ (h ▸ huT₀)
      obtain ⟨a, b, c, hab, hac, hbc, hTeq, _, _, _⟩ := isTriangleIn_iff_exists_three.mp hT
      have hexz : ∃ z ∈ T, z ≠ u ∧ z ≠ w := by
        subst hTeq
        rcases huT with hu' | hu' | hu' <;> rcases hwT with hw' | hw' | hw' <;>
          rw [hu', hw'] at huw ⊢
        · exact (huw rfl).elim
        · exact ⟨c, by simp, hac.symm, hbc.symm⟩
        · exact ⟨b, by simp, hab.symm, hbc⟩
        · exact ⟨c, by simp, hbc.symm, hac.symm⟩
        · exact (huw rfl).elim
        · exact ⟨a, by simp, hab, hac⟩
        · exact ⟨b, by simp, hbc, hab.symm⟩
        · exact ⟨a, by simp, hac, hab⟩
        · exact (huw rfl).elim
      obtain ⟨z, hzT, hzu, hzw⟩ := hexz
      have guw : G.Adj u w := hT.2 huT hwT huw
      have guz : G.Adj u z := hT.2 huT hzT hzu.symm
      have gzw : G.Adj z w := hT.2 hzT hwT hzw
      have hzT₀ : z ∈ T₀ := by
        by_contra hznot
        have hsub : (T₀ \ {u}) ∪ {w, z} ⊆ G.neighborSet u := by
          rintro y (hy | rfl | rfl)
          · exact hT₀.2 huT₀ hy.1 (Ne.symm hy.2)
          · exact guw
          · exact guz
        have hdisj : Disjoint (T₀ \ {u}) {w, z} :=
          Set.disjoint_left.mpr fun y hy hywz ↦ by
            rcases hywz with rfl | rfl
            · exact hwT₀ hy.1
            · exact hznot hy.1
        have hT₀fin : T₀.Finite := Set.finite_of_ncard_ne_zero (by rw [hT₀.1]; omega)
        have h4 : ((T₀ \ {u}) ∪ {w, z}).ncard = 4 := by
          rw [Set.ncard_union_eq hdisj (hT₀fin.sdiff) (by simp),
            Set.ncard_sdiff_singleton_of_mem huT₀, hT₀.1, Set.ncard_pair hzw.symm]
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [h4, G.ncard_neighborSet u, hreg u] at hle
        omega
      exact hcom u huT₀ z hzT₀ hzu.symm w hwT₀ guw gzw
    rw [unitOf_eq_of_closed hvT₀ (triangle_subset_unitOf hT₀ hvT₀) hclosed]
    exact Or.inl (isTriangleUnit_iff_isTriangleIn.mpr hT₀)

/-- Every `Δ`-D-partition of a `3`-regular graph `G` coincides with `units G`. -/
theorem eq_units_of_isDeltaDPartition {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {P : Set (Set V)} (hP : IsDeltaDPartition G P) :
    P = units G := by
  have htri_closed : ∀ U ∈ P, ∀ T : Set V, IsTriangleIn G T → ∀ p ∈ U, p ∈ T → T ⊆ U := by
    intro U hU T hT p hpU hpT w hwT
    by_contra hwU
    have hpw : p ≠ w := fun h ↦ hwU (h ▸ hpU)
    obtain ⟨a, b, c, hab, hac, hbc, hTeq, _, _, _⟩ := isTriangleIn_iff_exists_three.mp hT
    have hexq : ∃ q ∈ T, q ≠ p ∧ q ≠ w := by
      subst hTeq
      rcases hpT with hp' | hp' | hp' <;> rcases hwT with hw' | hw' | hw' <;>
        rw [hp', hw'] at hpw ⊢
      · exact (hpw rfl).elim
      · exact ⟨c, by simp, hac.symm, hbc.symm⟩
      · exact ⟨b, by simp, hab.symm, hbc⟩
      · exact ⟨c, by simp, hbc.symm, hac.symm⟩
      · exact (hpw rfl).elim
      · exact ⟨a, by simp, hab, hac⟩
      · exact ⟨b, by simp, hbc, hab.symm⟩
      · exact ⟨a, by simp, hac, hab⟩
      · exact (hpw rfl).elim
    obtain ⟨q, hqT, hqp, hqw⟩ := hexq
    have hqU : q ∈ U := by
      by_contra hqnot
      have hsub : ({q, w} : Set V) ⊆ G.neighborSet p \ U := by
        rintro y (rfl | rfl)
        · exact ⟨hT.2 hpT hqT hqp.symm, hqnot⟩
        · exact ⟨hT.2 hpT hwT hpw, hwU⟩
      have h2le1 := le_trans (by rw [Set.ncard_pair hqw])
        (le_trans (Set.ncard_le_ncard hsub ((Set.toFinite _).subset Set.sdiff_subset))
          (ncard_neighborSet_sdiff_le_one_of_unitShape hreg (hP.2 U hU) hpU))
      omega
    obtain ⟨W, ⟨hWP, hwW⟩, _⟩ := hP.1.2 w
    have hUW : U ≠ W := fun h ↦ hwU (h ▸ hwW)
    have hdisj : Disjoint U W := hP.1.pairwiseDisjoint hU hWP hUW
    have hpnotW : p ∉ W := Set.disjoint_left.mp hdisj hpU
    have hqnotW : q ∉ W := Set.disjoint_left.mp hdisj hqU
    have hsubW : ({p, q} : Set V) ⊆ G.neighborSet w \ W := by
      rintro y (rfl | rfl)
      · exact ⟨hT.2 hwT hpT hpw.symm, hpnotW⟩
      · exact ⟨hT.2 hwT hqT hqw.symm, hqnotW⟩
    have h2le1 := le_trans (by rw [Set.ncard_pair hqp.symm])
      (le_trans (Set.ncard_le_ncard hsubW ((Set.toFinite _).subset Set.sdiff_subset))
        (ncard_neighborSet_sdiff_le_one_of_unitShape hreg (hP.2 W hWP) hwW))
    omega
  have hUeq : ∀ U ∈ P, ∀ v ∈ U, unitOf G v = U := fun U hU v hv ↦
    unitOf_eq_of_closed hv (subset_unitOf_of_unitShape (hP.2 U hU) hv) (htri_closed U hU)
  ext U
  constructor
  · intro hU
    obtain ⟨v, hv⟩ := nonempty_of_mem_partition hP.1 hU
    rw [← hUeq U hU v hv]
    exact unitOf_mem_units G v
  · intro hU
    obtain ⟨v, hv⟩ := nonempty_of_mem_partition (isPartition_units G) hU
    obtain ⟨W, ⟨hWP, hvW⟩, _⟩ := hP.1.2 v
    rw [← unitOf_eq_of_mem hU hv, hUeq W hWP v hvW]
    exact hWP

/-- Every connected claw-free cubic graph `G` not isomorphic to `K₄` admits a unique
triangle-diamond (`Δ`-D) partition. -/
theorem lem_known {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ∃! P : Set (Set V), IsDeltaDPartition G P :=
  ⟨units G, isDeltaDPartition_units hconn hcf hreg hne,
    fun _ hP ↦ eq_units_of_isDeltaDPartition hreg hP⟩

/-- Every unit of a connected claw-free cubic graph `G ≇ K₄` is either a triangle-unit or a
diamond-unit. -/
theorem mem_units_iff_mem_triangleUnits_or_diamondUnits {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {U : Set V} :
    U ∈ units G ↔ U ∈ triangleUnits G ∨ U ∈ diamondUnits G := by
  refine ⟨fun hU ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  rcases (isDeltaDPartition_units hconn hcf hreg hne).2 U hU with htri | hdia
  · exact Or.inl ⟨hU, htri⟩
  · exact Or.inr ⟨hU, hdia⟩

/-- `triangleUnits G` and `diamondUnits G` are always disjoint. -/
theorem disjoint_triangleUnits_diamondUnits (G : SimpleGraph V) :
    Disjoint (triangleUnits G) (diamondUnits G) := by
  refine Set.disjoint_left.mpr fun U htri hdia ↦ ?_
  have h3 := ncard_of_isTriangleUnit htri.2
  have h4 := ncard_of_isDiamondUnit hdia.2
  omega

/-- The total unit count equals the sum of triangle-units and diamond-units. -/
theorem unitCount_eq_add [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    unitCount G = (triangleUnits G).ncard + (diamondUnits G).ncard := by
  have hunion : units G = triangleUnits G ∪ diamondUnits G :=
    Set.ext fun _ ↦ mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne
  rw [unitCount_def, hunion,
    Set.ncard_union_eq (disjoint_triangleUnits_diamondUnits G) (Set.toFinite _) (Set.toFinite _)]

/-- Vertex-counting identity `|V(G)| = 3 |triangleUnits G| + 4 |diamondUnits G|`. -/
theorem card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    Fintype.card V = 3 * (triangleUnits G).ncard + 4 * (diamondUnits G).ncard := by
  classical
  let TU : Finset (Set V) := (triangleUnits G).toFinset
  let DU : Finset (Set V) := (diamondUnits G).toFinset
  have hdisjTD : Disjoint TU DU :=
    Set.disjoint_toFinset.mpr (disjoint_triangleUnits_diamondUnits G)
  have hUeq : (units G).toFinset = TU ∪ DU := by
    ext U
    simp only [TU, DU, Finset.mem_union, Set.mem_toFinset]
    exact mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne
  have hbiU : (Finset.univ : Finset V) = (units G).toFinset.biUnion (fun U ↦ U.toFinset) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_iff]
    exact ⟨unitOf G v, unitOf_mem_units G v, mem_unitOf_self G v⟩
  have hpwd : ((units G).toFinset : Set (Set V)).PairwiseDisjoint (fun U ↦ U.toFinset) := by
    intro U hU W hW hUW
    exact Set.disjoint_toFinset.mpr
      ((isPartition_units G).pairwiseDisjoint (Set.mem_toFinset.mp hU) (Set.mem_toFinset.mp hW) hUW)
  have hcard : Fintype.card V = ∑ U ∈ (units G).toFinset, U.toFinset.card := by
    rw [← Finset.card_univ, hbiU, Finset.card_biUnion hpwd]
  have hTUsum : ∑ U ∈ TU, U.toFinset.card = 3 * (triangleUnits G).ncard := by
    have h3 : ∀ U ∈ TU, U.toFinset.card = 3 := fun U hU ↦ by
      rw [← Set.ncard_eq_toFinset_card', ncard_of_isTriangleUnit (Set.mem_toFinset.mp hU).2]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card' (triangleUnits G)]
  have hDUsum : ∑ U ∈ DU, U.toFinset.card = 4 * (diamondUnits G).ncard := by
    have h4 : ∀ U ∈ DU, U.toFinset.card = 4 := fun U hU ↦ by
      rw [← Set.ncard_eq_toFinset_card', ncard_of_isDiamondUnit (Set.mem_toFinset.mp hU).2]
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card' (diamondUnits G)]
  rw [hcard, hUeq, Finset.sum_union hdisjTD, hTUsum, hDUsum]

/-- In any finite connected claw-free cubic graph `G ≇ K₄`, the number of triangle-units is even. -/
theorem even_ncard_triangleUnits [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    Even (triangleUnits G).ncard := by
  cases nonempty_fintype V
  obtain ⟨k, hk⟩ := even_card_of_cubic hreg
  have hcard := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits hconn hcf hreg hne
  exact ⟨k - 2 * (diamondUnits G).ncard - (triangleUnits G).ncard, by omega⟩

/-- Every unit has size at least `3`, so `3 * unitCount G ≤ Fintype.card V`. -/
theorem three_mul_unitCount_le_card [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    3 * unitCount G ≤ Fintype.card V := by
  have h1 := unitCount_eq_add hconn hcf hreg hne
  have h2 := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits hconn hcf hreg hne
  omega

/-- A vertex `c` is a dominating vertex of a unit `U` if `c ∈ U` and `c` is adjacent to every
other vertex in `U`. -/
def IsDominatingInUnit (G : SimpleGraph V) (U : Set V) (c : V) : Prop :=
  c ∈ U ∧ ∀ x ∈ U, x ≠ c → G.Adj c x

theorem isDominatingInUnit_def (G : SimpleGraph V) (U : Set V) (c : V) :
    IsDominatingInUnit G U c = (c ∈ U ∧ ∀ x ∈ U, x ≠ c → G.Adj c x) := by rfl

@[simp, grind =]
theorem isDominatingInUnit_iff {G : SimpleGraph V} {U : Set V} {c : V} :
    IsDominatingInUnit G U c ↔ c ∈ U ∧ ∀ x ∈ U, x ≠ c → G.Adj c x := by rfl

/-- Every vertex in a unit `U ∈ units G` has at least `2` neighbors inside `U`. -/
theorem two_le_ncard_neighborSet_inter_unit {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4)))
    {U : Set V} (hU : U ∈ units G) {u : V} (hu : u ∈ U) :
    2 ≤ (G.neighborSet u ∩ U).ncard :=
  two_le_ncard_neighborSet_inter_of_unitShape
    ((isDeltaDPartition_units hconn hcf hreg hne).2 U hU) hu

/-- Every vertex in a unit `U ∈ units G` has at most `1` neighbor outside `U`. -/
theorem ncard_neighborSet_sdiff_unit_le_one {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4)))
    {U : Set V} (hU : U ∈ units G) {u : V} (hu : u ∈ U) :
    (G.neighborSet u \ U).ncard ≤ 1 :=
  ncard_neighborSet_sdiff_le_one_of_unitShape hreg
    ((isDeltaDPartition_units hconn hcf hreg hne).2 U hU) hu

/-- Every vertex of a triangle-unit `T ∈ triangleUnits G` has a unique external neighbor. -/
theorem ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {T : Set V} (hT : T ∈ triangleUnits G) {u : V} (hu : u ∈ T) :
    ∃! w : V, w ∉ T ∧ G.Adj u w := by
  have htri : IsTriangleIn G T := isTriangleUnit_iff_isTriangleIn.mp hT.2
  have hinter : G.neighborSet u ∩ T = T \ {u} := by
    ext x
    exact ⟨fun ⟨hux, hxT⟩ ↦ ⟨hxT, hux.ne.symm⟩,
      fun ⟨hxT, hxu⟩ ↦ ⟨htri.2 hu hxT (Ne.symm (Set.notMem_singleton_iff.mp hxu)), hxT⟩⟩
  have hinter_card : (G.neighborSet u ∩ T).ncard = 2 := by
    rw [hinter, Set.ncard_sdiff_singleton_of_mem hu, htri.1]
  have hsum : (G.neighborSet u ∩ T).ncard + (G.neighborSet u \ T).ncard = 3 := by
    rw [← Set.ncard_union_eq (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      ((Set.toFinite _).subset Set.inter_subset_left)
      ((Set.toFinite _).subset Set.sdiff_subset),
      Set.inter_union_sdiff, G.ncard_neighborSet u, hreg u]
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (by omega : (G.neighborSet u \ T).ncard = 1)
  refine ⟨w, ?_, fun y hy ↦ ?_⟩
  · have hmem : w ∈ G.neighborSet u \ T := hw ▸ Set.mem_singleton w
    exact ⟨hmem.2, hmem.1⟩
  · have hmem : y ∈ G.neighborSet u \ T := ⟨hy.2, hy.1⟩
    exact Set.mem_singleton_iff.mp (hw ▸ hmem)

/-- Complete neighborhood decomposition of a diamond-unit `D ∈ diamondUnits G` in a claw-free
cubic graph: `D = {a, b, c, d}` has dominating vertices `c, d` with `N_G(c), N_G(d) ⊆ D`,
non-dominating vertices `a, b` each having a unique external neighbor, and those two external
neighbors are distinct (`∀ w ∉ D, ¬ (G.Adj a w ∧ G.Adj b w)`). -/
theorem diamondUnit_structure {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {D : Set V} (hD : D ∈ diamondUnits G) :
    ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      D = {a, b, c, d} ∧
      ¬ G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d ∧
      IsDominatingInUnit G D c ∧ IsDominatingInUnit G D d ∧
      G.neighborSet c ⊆ D ∧ G.neighborSet d ⊆ D ∧
      (∃! w : V, w ∉ D ∧ G.Adj a w) ∧ (∃! w : V, w ∉ D ∧ G.Adj b w) ∧
      ∀ w, w ∉ D → ¬ (G.Adj a w ∧ G.Adj b w) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, nab, gac, gad, gbc, gbd, gcd⟩ :=
    isDiamondUnit_iff_exists.mp hD.2
  have hNc : G.neighborSet c = {a, b, d} :=
    neighborSet_eq_of_three_adj hreg hab had hbd gac.symm gbc.symm gcd
  have hNd : G.neighborSet d = {a, b, c} :=
    neighborSet_eq_of_three_adj hreg hab hac hbc gad.symm gbd.symm gcd.symm
  have hdomc : IsDominatingInUnit G {a, b, c, d} c := by
    refine ⟨by simp, ?_⟩
    rintro x (rfl | rfl | rfl | rfl) hxc
    · exact gac.symm
    · exact gbc.symm
    · exact (hxc rfl).elim
    · exact gcd
  have hdomd : IsDominatingInUnit G {a, b, c, d} d := by
    refine ⟨by simp, ?_⟩
    rintro x (rfl | rfl | rfl | rfl) hxd
    · exact gad.symm
    · exact gbd.symm
    · exact gcd.symm
    · exact (hxd rfl).elim
  have hNa_inter : G.neighborSet a ∩ {a, b, c, d} = {c, d} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨gax, rfl | rfl | rfl | rfl⟩
      · exact (gax.ne rfl).elim
      · exact (nab gax).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨gac, by simp⟩
      · exact ⟨gad, by simp⟩
  have hNb_inter : G.neighborSet b ∩ {a, b, c, d} = {c, d} := by
    ext x
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨gbx, rfl | rfl | rfl | rfl⟩
      · exact (nab gbx.symm).elim
      · exact (gbx.ne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨gbc, by simp⟩
      · exact ⟨gbd, by simp⟩
  have hex_ext : ∀ {u : V}, G.neighborSet u ∩ {a, b, c, d} = {c, d} →
      ∃! w : V, w ∉ ({a, b, c, d} : Set V) ∧ G.Adj u w := by
    intro u hu_inter
    have hsum :
        (G.neighborSet u ∩ {a, b, c, d}).ncard + (G.neighborSet u \ {a, b, c, d}).ncard = 3 := by
      rw [← Set.ncard_union_eq (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        ((Set.toFinite _).subset Set.inter_subset_left)
        ((Set.toFinite _).subset Set.sdiff_subset),
        Set.inter_union_sdiff, G.ncard_neighborSet u, hreg u]
    rw [hu_inter, Set.ncard_pair hcd] at hsum
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (by omega : (G.neighborSet u \ {a, b, c, d}).ncard = 1)
    refine ⟨w, ?_, fun y hy ↦ ?_⟩
    · have hm : w ∈ G.neighborSet u \ {a, b, c, d} := hw ▸ Set.mem_singleton w
      exact ⟨hm.2, hm.1⟩
    · have hm : y ∈ G.neighborSet u \ {a, b, c, d} := ⟨hy.2, hy.1⟩
      exact Set.mem_singleton_iff.mp (hw ▸ hm)
  have hno_common : ∀ w, w ∉ ({a, b, c, d} : Set V) → ¬ (G.Adj a w ∧ G.Adj b w) := by
    rintro w hwD ⟨gaw, gbw⟩
    classical
    have hwc : w ≠ c := fun h ↦ hwD (by simp [h])
    have hwd : w ≠ d := fun h ↦ hwD (by simp [h])
    have hNa : G.neighborSet a = {c, d, w} :=
      neighborSet_eq_of_three_adj hreg hcd hwc.symm hwd.symm gac gad gaw
    have hNb : G.neighborSet b = {c, d, w} :=
      neighborSet_eq_of_three_adj hreg hcd hwc.symm hwd.symm gbc gbd gbw
    have hNw_card : (G.neighborSet w).ncard = 3 := by rw [G.ncard_neighborSet w, hreg w]
    have hNw_diff : (G.neighborSet w \ {a, b}).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      have hsub : ({a, b} : Set V) ⊆ G.neighborSet w := by
        rintro x (rfl | rfl)
        · exact gaw.symm
        · exact gbw.symm
      have hdiff := Set.ncard_sdiff hsub (Set.toFinite _)
      rw [hNw_card, Set.ncard_pair hab] at hdiff
      omega
    obtain ⟨z, gwz, hzab⟩ := hNw_diff
    have hza : z ≠ a := fun h ↦ hzab (by simp [h])
    have hzb : z ≠ b := fun h ↦ hzab (by simp [h])
    have hzc : z ≠ c := fun h ↦ hwD (by
      have hwc' : w ∈ G.neighborSet c := h ▸ gwz.symm
      rw [hNc] at hwc'
      rcases hwc' with rfl | rfl | rfl <;> simp)
    have hzd : z ≠ d := fun h ↦ hwD (by
      have hwd' : w ∈ G.neighborSet d := h ▸ gwz.symm
      rw [hNd] at hwd'
      rcases hwd' with rfl | rfl | rfl <;> simp)
    have hzw : z ≠ w := gwz.ne.symm
    have naz : ¬ G.Adj a z := fun h ↦ by
      have hzNa : z ∈ G.neighborSet a := h
      rw [hNa] at hzNa
      rcases hzNa with rfl | rfl | rfl
      · exact hzc rfl
      · exact hzd rfl
      · exact hzw rfl
    have nbz : ¬ G.Adj b z := fun h ↦ by
      have hzNb : z ∈ G.neighborSet b := h
      rw [hNb] at hzNb
      rcases hzNb with rfl | rfl | rfl
      · exact hzc rfl
      · exact hzd rfl
      · exact hzw rfl
    let t : Finset V := {a, b, z}
    have htcard : t.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hza.symm]),
        Finset.card_insert_of_notMem (by simp [hzb.symm]), Finset.card_singleton]
    have htsub : (t : Set V) ⊆ G.neighborSet w := by
      rintro x hx
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact gaw.symm
      · exact gbw.symm
      · exact gwz
    refine SimpleGraph.isClawFree_iff G |>.mp hcf w t htsub ⟨?_, htcard⟩
    rintro x hx y hy hxy
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact nab
    · exact naz
    · exact fun h ↦ nab h.symm
    · exact (hxy rfl).elim
    · exact nbz
    · exact fun h ↦ naz h.symm
    · exact fun h ↦ nbz h.symm
    · exact (hxy rfl).elim
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, nab, gac, gad, gbc, gbd, gcd,
    hdomc, hdomd,
    by rw [hNc]; rintro x (rfl | rfl | rfl) <;> simp,
    by rw [hNd]; rintro x (rfl | rfl | rfl) <;> simp,
    hex_ext hNa_inter, hex_ext hNb_inter, hno_common⟩

/-- Two distinct canonical units of `G` are adjacent if some edge joins them. -/
def UnitsAdj (G : SimpleGraph V) (U W : Set V) : Prop :=
  U ∈ units G ∧ W ∈ units G ∧ U ≠ W ∧ ∃ u ∈ U, ∃ w ∈ W, G.Adj u w

theorem unitsAdj_def (G : SimpleGraph V) (U W : Set V) :
    UnitsAdj G U W = (U ∈ units G ∧ W ∈ units G ∧ U ≠ W ∧ ∃ u ∈ U, ∃ w ∈ W, G.Adj u w) := by rfl

@[simp, grind =]
theorem unitsAdj_iff {G : SimpleGraph V} {U W : Set V} :
    UnitsAdj G U W ↔ U ∈ units G ∧ W ∈ units G ∧ U ≠ W ∧ ∃ u ∈ U, ∃ w ∈ W, G.Adj u w := by rfl

/-- `UnitsAdj` is symmetric. -/
theorem UnitsAdj.symm {G : SimpleGraph V} {U W : Set V} (h : UnitsAdj G U W) :
    UnitsAdj G W U := by
  obtain ⟨hU, hW, hne, u, hu, w, hw, hadj⟩ := h
  exact ⟨hW, hU, hne.symm, w, hw, u, hu, hadj.symm⟩

/-- Two distinct canonical units of `G` are double-bonded if at least two edges join them. -/
def IsDoubleBonded (G : SimpleGraph V) (U W : Set V) : Prop :=
  U ∈ units G ∧ W ∈ units G ∧ U ≠ W ∧
    2 ≤ {p : V × V | p.1 ∈ U ∧ p.2 ∈ W ∧ G.Adj p.1 p.2}.ncard

theorem isDoubleBonded_def (G : SimpleGraph V) (U W : Set V) :
    IsDoubleBonded G U W =
      (U ∈ units G ∧ W ∈ units G ∧ U ≠ W ∧
        2 ≤ {p : V × V | p.1 ∈ U ∧ p.2 ∈ W ∧ G.Adj p.1 p.2}.ncard) := by rfl

@[simp, grind =]
theorem isDoubleBonded_iff {G : SimpleGraph V} {U W : Set V} :
    IsDoubleBonded G U W ↔
      U ∈ units G ∧ W ∈ units G ∧ U ≠ W ∧
        2 ≤ {p : V × V | p.1 ∈ U ∧ p.2 ∈ W ∧ G.Adj p.1 p.2}.ncard := by rfl

/-- `IsDoubleBonded` implies `UnitsAdj`. -/
theorem IsDoubleBonded.unitsAdj {G : SimpleGraph V} {U W : Set V} (h : IsDoubleBonded G U W) :
    UnitsAdj G U W := by
  obtain ⟨hU, hW, hne, hcard⟩ := h
  have hne0 : {p : V × V | p.1 ∈ U ∧ p.2 ∈ W ∧ G.Adj p.1 p.2}.ncard ≠ 0 := by omega
  obtain ⟨⟨u, w⟩, hu, hw, hadj⟩ := Set.nonempty_of_ncard_ne_zero hne0
  exact ⟨hU, hW, hne, u, hu, w, hw, hadj⟩

/-- `IsDoubleBonded` is symmetric. -/
theorem IsDoubleBonded.symm {G : SimpleGraph V} {U W : Set V} (h : IsDoubleBonded G U W) :
    IsDoubleBonded G W U := by
  obtain ⟨hU, hW, hne, hcard⟩ := h
  refine ⟨hW, hU, hne.symm, ?_⟩
  have himg : Prod.swap '' {p : V × V | p.1 ∈ U ∧ p.2 ∈ W ∧ G.Adj p.1 p.2} =
      {p : V × V | p.1 ∈ W ∧ p.2 ∈ U ∧ G.Adj p.1 p.2} := by
    ext ⟨w, u⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl, rfl⟩
      exact ⟨hb, ha, hab.symm⟩
    · rintro ⟨hw, hu, hwu⟩
      exact ⟨u, w, ⟨hu, hw, hwu.symm⟩, rfl, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Prod.swap_injective]
  exact hcard

end ClawFreeCubic

end Papers.arxiv_2411_14889

end
