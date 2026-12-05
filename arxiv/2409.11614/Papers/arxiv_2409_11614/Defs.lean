module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Topology.Dimension.GeneralPosition

import Mathlib.Combinatorics.SimpleGraph.Finite
import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Core Definitions for Minimum Plane Bichromatic Spanning Trees

Shared definitions and foundational lemmas for the formalization of Akitaya, Biniaz, Demaine,
Kleist, Stock, and Tóth, *Minimum Plane Bichromatic Spanning Trees* (`arXiv:2409.11614`).

## Main definitions

* `IsProperlyColored`, `HasTwoColors`, `HasBothColors`: proper vertex colorings of graphs and
  non-monochromatic colorings.
* `IsProperSpanningTree`, `IsBichromaticSpanningTree`: properly colored and bichromatic spanning
  trees.
* `edgeLength`, `graphWeight`: Euclidean edge lengths and total graph weight on
  `EuclideanSpace ℝ (Fin 2)`.
* `edgeOpenSegment`, `edgeSegment`, `EdgesCross`, `IsPlane`: straight-line segment crossings and
  plane geometric graphs (`main.tex:128`).
* `IsPlaneProperSpanningTree`, `IsPlaneBichromaticSpanningTree`, `IsMinProperST`, `IsMinBST`,
  `IsMinPlaneProperST`, `IsMinPBST`: plane properly colored spanning trees and minimum-weight
  optimal solutions (`main.tex:124-140`).
* `crossingGraph`, `crossingCount`, `edgeCrossingCount`, `IsKQuasiPlane`, `IsQuasiPlane`:
  crossing graphs, crossing counts, and $k$-quasi-plane drawings (`main.tex:189`, `523`).
* `SeesEdge`: full triangle-interior visibility of an edge from a point (`main.tex:229-231`).
-/

public section

open SimpleGraph Set
open scoped Convex

namespace Papers.arxiv_2409_11614

/-! ### General Position in the Plane -/

section GeneralPosition

variable {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}

/-- Any point configuration in general position in $\mathbb{R}^2$ is injective. -/
theorem inGeneralPosition_injective (hp : EuclideanSpace.InGeneralPosition pos) :
    Function.Injective pos :=
  hp.injective (by decide)

/-- No three pairwise distinct points of a planar configuration in general position are collinear.
-/
theorem inGeneralPosition_not_collinear (hp : EuclideanSpace.InGeneralPosition pos)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({pos a, pos b, pos c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let s : Finset V := {a, b, c}
  have hcard : s.card ≤ 2 + 1 := Finset.card_le_three
  have hind := hp.affineIndependent hcard
  let f : Fin 3 ↪ s :=
    ⟨![⟨a, by simp [s]⟩, ⟨b, by simp [s]⟩, ⟨c, by simp [s]⟩], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]⟩
  have hind3 : AffineIndependent ℝ ![pos a, pos b, pos c] := by
    have hcomp := hind.comp_embedding f
    have heq : ((fun i : s ↦ pos i.1) ∘ f) = ![pos a, pos b, pos c] := by
      ext i
      fin_cases i <;> rfl
    rwa [heq] at hcomp
  intro hcol
  have hfin : Set.range ![pos a, pos b, pos c] = ({pos a, pos b, pos c} : Set _) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hfin] at hcol
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ![pos a, pos b, pos c])) ≤ 1 :=
    collinear_iff_finrank_le_one.mp hcol
  have heq_rank := hind3.finrank_vectorSpan (Fintype.card_fin 3)
  omega

/-- Planar general position in `EuclideanSpace ℝ (Fin 2)` is equivalent to injectivity together
with having no three collinear points. -/
theorem inGeneralPosition_fin2_iff :
    EuclideanSpace.InGeneralPosition pos ↔
      Function.Injective pos ∧
        ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
          ¬ Collinear ℝ ({pos a, pos b, pos c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  constructor
  · intro hp
    exact ⟨inGeneralPosition_injective hp, fun _ _ _ hab hac hbc ↦
      inGeneralPosition_not_collinear hp hab hac hbc⟩
  · rintro ⟨hinj, hncol⟩ s hs
    have hs3 : s.card ≤ 3 := hs
    rcases Nat.lt_or_eq_of_le hs3 with hlt | h3
    · have h2 : s.card ≤ 2 := Nat.lt_succ_iff.mp hlt
      rcases Nat.lt_or_eq_of_le h2 with hlt2 | h2'
      · have h1 : s.card ≤ 1 := Nat.lt_succ_iff.mp hlt2
        have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using h1)
        exact affineIndependent_of_subsingleton ℝ _
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2'
        let e : Fin 2 ≃ ({a, b} : Finset V) :=
          { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩]
            invFun := fun x ↦ if x.1 = a then 0 else 1
            left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
            right_inv := fun x ↦ by
              rcases Finset.mem_insert.mp x.2 with hx | hx
              · ext; simp [hx]
              · have hx' : x.1 = b := Finset.mem_singleton.mp hx
                ext; simp [hx', hab.symm] }
        have hcomp : ((fun i : ({a, b} : Finset V) ↦ pos i.1) ∘ e) = ![pos a, pos b] := by
          ext i; fin_cases i <;> rfl
        rw [← affineIndependent_equiv e, hcomp,
          affineIndependent_iff_linearIndependent_vsub ℝ ![pos a, pos b] (0 : Fin 2)]
        rw [Fintype.linearIndependent_iff]
        intro g hsum i
        have h1 : i = ⟨1, by decide⟩ := by
          rcases i with ⟨x, hx⟩
          fin_cases x
          · exact (hx rfl).elim
          · rfl
        subst h1
        have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {⟨1, by decide⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          fin_cases x
          · exact (hx rfl).elim
          · rfl
        rw [huniv, Finset.sum_singleton] at hsum
        have hne : (pos b -ᵥ pos a : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
          vsub_ne_zero.mpr (hinj.ne hab.symm)
        exact (smul_eq_zero.mp (by simpa using hsum)).resolve_right hne
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
      let e : Fin 3 ≃ ({a, b, c} : Finset V) :=
        { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
          invFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
          left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
          right_inv := fun x ↦ by
            rcases Finset.mem_insert.mp x.2 with hx | hx
            · ext; simp [hx]
            · rcases Finset.mem_insert.mp hx with hx' | hx'
              · ext; simp [hx', hab.symm]
              · have hx'' : x.1 = c := Finset.mem_singleton.mp hx'
                ext; simp [hx'', hac.symm, hbc.symm] }
      have hcomp : ((fun i : ({a, b, c} : Finset V) ↦ pos i.1) ∘ e) = ![pos a, pos b, pos c] := by
        ext i; fin_cases i <;> rfl
      rw [← affineIndependent_equiv e, hcomp]
      have hcr : EuclideanGeometry.planarCross (pos b - pos a) (pos c - pos a) ≠ 0 :=
        (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear (pos a) (pos b) (pos c)).mpr
          (hncol a b c hab hac hbc)
      exact (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent
        (pos a) (pos b) (pos c)).mp hcr

/-- Extending a general-position family by a point `q` not collinear with any pair and distinct from
all points preserves general position. -/
theorem inGeneralPosition_option_iff {q : EuclideanSpace ℝ (Fin 2)} :
    EuclideanSpace.InGeneralPosition (Option.elim' q pos) ↔
      EuclideanSpace.InGeneralPosition pos ∧
        (∀ v : V, pos v ≠ q) ∧
        (∀ u v : V, u ≠ v →
          ¬ Collinear ℝ ({q, pos u, pos v} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [inGeneralPosition_fin2_iff, inGeneralPosition_fin2_iff]
  constructor
  · rintro ⟨hinj, hncol⟩
    refine ⟨⟨fun u v h ↦ Option.some_injective V (hinj h),
        fun a b c hab hac hbc ↦ hncol (some a) (some b) (some c)
          (by simpa) (by simpa) (by simpa)⟩,
      fun v hv ↦ by simpa using hinj (a₁ := some v) (a₂ := none) hv,
      fun u v huv ↦ hncol none (some u) (some v) (by simp) (by simp) (by simpa)⟩
  · rintro ⟨⟨hinj, hncol⟩, hne, hqcol⟩
    refine ⟨?_, ?_⟩
    · rintro (_ | u) (_ | v) h
      · rfl
      · exact (hne v h.symm).elim
      · exact (hne u h).elim
      · exact congrArg some (hinj h)
    · rintro (_ | a) (_ | b) (_ | c) hab hac hbc
      · exact (hab rfl).elim
      · exact (hab rfl).elim
      · exact (hac rfl).elim
      · exact hqcol b c (fun h ↦ hbc (congrArg some h))
      · exact (hbc rfl).elim
      · simp only [Option.elim']
        have hset : ({pos a, q, pos c} : Set _) = {q, pos a, pos c} := by
          ext x; simp [or_left_comm]
        rw [hset]
        exact hqcol a c (fun h ↦ hac (congrArg some h))
      · simp only [Option.elim']
        have hset : ({pos a, pos b, q} : Set _) = {q, pos a, pos b} := by
          ext x; simp [or_comm, or_left_comm]
        rw [hset]
        exact hqcol a b (fun h ↦ hab (congrArg some h))
      · exact hncol a b c (fun h ↦ hab (congrArg some h))
          (fun h ↦ hac (congrArg some h)) (fun h ↦ hbc (congrArg some h))

end GeneralPosition

/-! ### Colorings and Properly Colored Spanning Trees -/

section Coloring

variable {V κ : Type*}

/-- A graph `G` is properly colored by `c : V → κ` if every edge connects vertices of distinct
colors. -/
def IsProperlyColored (c : V → κ) (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Characterization of `IsProperlyColored`. -/
theorem isProperlyColored_iff {c : V → κ} {G : SimpleGraph V} :
    IsProperlyColored c G ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v :=
  Iff.rfl

/-- Endpoints of an edge in a properly colored graph have distinct colors. -/
theorem IsProperlyColored.ne_color {c : V → κ} {G : SimpleGraph V}
    (h : IsProperlyColored c G) {u v : V} (hadj : G.Adj u v) : c u ≠ c v :=
  h hadj

/-- Every subgraph of a properly colored graph is properly colored. -/
theorem IsProperlyColored.mono {c : V → κ} {G H : SimpleGraph V}
    (h : IsProperlyColored c G) (hle : H ≤ G) : IsProperlyColored c H :=
  fun _ _ hadj ↦ h (hle hadj)

/-- The empty graph is properly colored by any coloring. -/
@[simp]
theorem isProperlyColored_bot (c : V → κ) : IsProperlyColored c (⊥ : SimpleGraph V) :=
  fun _ _ hadj ↦ hadj.elim

/-- The supremum of two graphs is properly colored iff both graphs are. -/
theorem isProperlyColored_sup_iff {c : V → κ} {G H : SimpleGraph V} :
    IsProperlyColored c (G ⊔ H) ↔ IsProperlyColored c G ∧ IsProperlyColored c H := by
  constructor
  · intro h
    exact ⟨h.mono le_sup_left, h.mono le_sup_right⟩
  · rintro ⟨hG, hH⟩ u v (hadj | hadj)
    · exact hG hadj
    · exact hH hadj

/-- A coloring uses at least two colors if there exist two vertices of different colors. -/
def HasTwoColors (c : V → κ) : Prop :=
  ∃ u v : V, c u ≠ c v

/-- Characterization of `HasTwoColors`. -/
theorem hasTwoColors_iff {c : V → κ} : HasTwoColors c ↔ ∃ u v : V, c u ≠ c v :=
  Iff.rfl

/-- A two-coloring (`Bool`) is bichromatic if it has at least one red (`true`) and one blue
(`false`) vertex. -/
def HasBothColors (c : V → Bool) : Prop :=
  (∃ r : V, c r = true) ∧ (∃ b : V, c b = false)

/-- Characterization of `HasBothColors`. -/
theorem hasBothColors_iff {c : V → Bool} :
    HasBothColors c ↔ (∃ r : V, c r = true) ∧ (∃ b : V, c b = false) :=
  Iff.rfl

/-- For `Bool`-valued colorings, `HasBothColors` is equivalent to `HasTwoColors`. -/
theorem hasBothColors_iff_hasTwoColors {c : V → Bool} :
    HasBothColors c ↔ HasTwoColors c := by
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨b, hb⟩⟩
    exact ⟨r, b, by rw [hr, hb]; decide⟩
  · rintro ⟨u, v, huv⟩
    cases hu : c u <;> cases hv : c v
    · exact (huv (hu.trans hv.symm)).elim
    · exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
    · exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    · exact (huv (hu.trans hv.symm)).elim

/-- A vertex set with two colors has cardinality at least `2`. -/
theorem HasTwoColors.two_le_card [Fintype V] {c : V → κ} (h : HasTwoColors c) :
    2 ≤ Fintype.card V := by
  obtain ⟨u, v, huv⟩ := h
  have hne : u ≠ v := fun heq ↦ huv (congrArg c heq)
  exact Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩

/-- A vertex set with two colors is nonempty. -/
theorem HasTwoColors.nonempty {c : V → κ} (h : HasTwoColors c) : Nonempty V := by
  obtain ⟨u, _, _⟩ := h
  exact ⟨u⟩

/-- A properly colored spanning tree on `V` with respect to coloring `c : V → κ`. -/
def IsProperSpanningTree (c : V → κ) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ IsProperlyColored c T

/-- Characterization of `IsProperSpanningTree`. -/
theorem isProperSpanningTree_iff {c : V → κ} {T : SimpleGraph V} :
    IsProperSpanningTree c T ↔ T.IsTree ∧ IsProperlyColored c T :=
  Iff.rfl

/-- Projection to `SimpleGraph.IsTree`. -/
theorem IsProperSpanningTree.isTree {c : V → κ} {T : SimpleGraph V}
    (h : IsProperSpanningTree c T) : T.IsTree :=
  h.1

/-- Projection to `IsProperlyColored`. -/
theorem IsProperSpanningTree.isProperlyColored {c : V → κ} {T : SimpleGraph V}
    (h : IsProperSpanningTree c T) : IsProperlyColored c T :=
  h.2

/-- A bichromatic spanning tree on a `Bool`-colored vertex set (`main.tex:124`). -/
def IsBichromaticSpanningTree (c : V → Bool) (T : SimpleGraph V) : Prop :=
  IsProperSpanningTree c T

/-- Characterization of `IsBichromaticSpanningTree`. -/
theorem isBichromaticSpanningTree_iff {c : V → Bool} {T : SimpleGraph V} :
    IsBichromaticSpanningTree c T ↔ T.IsTree ∧ IsProperlyColored c T :=
  Iff.rfl

/-- Projection from `IsBichromaticSpanningTree` to `IsProperSpanningTree`. -/
theorem IsBichromaticSpanningTree.isProperSpanningTree {c : V → Bool} {T : SimpleGraph V}
    (h : IsBichromaticSpanningTree c T) : IsProperSpanningTree c T :=
  h

/-- Projection from `IsBichromaticSpanningTree` to `SimpleGraph.IsTree`. -/
theorem IsBichromaticSpanningTree.isTree {c : V → Bool} {T : SimpleGraph V}
    (h : IsBichromaticSpanningTree c T) : T.IsTree :=
  h.1

/-- Projection from `IsBichromaticSpanningTree` to `IsProperlyColored`. -/
theorem IsBichromaticSpanningTree.isProperlyColored {c : V → Bool} {T : SimpleGraph V}
    (h : IsBichromaticSpanningTree c T) : IsProperlyColored c T :=
  h.2

/-- Any properly colored spanning tree on at least `2` vertices forces two distinct colors. -/
theorem IsProperSpanningTree.hasTwoColors [Fintype V] {c : V → κ} {T : SimpleGraph V}
    (hT : IsProperSpanningTree c T) (hn : 2 ≤ Fintype.card V) : HasTwoColors c := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
  obtain ⟨p⟩ := hT.1.connected u v
  cases p with
  | nil => exact (huv rfl).elim
  | cons hadj _ => exact ⟨_, _, hT.2 hadj⟩

end Coloring

/-! ### Euclidean Edge Lengths, Graph Weight, Crossings, and Planarity -/

section Geometry

variable {V : Type*}

/-- Euclidean length of an undirected edge `e : Sym2 V` under `pos : V → EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def edgeLength (pos : V → EuclideanSpace ℝ (Fin 2)) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun u v ↦ dist_comm (pos u) (pos v)⟩ e

/-- Evaluation of `edgeLength` on an edge `s(u, v)`. -/
@[simp]
theorem edgeLength_mk (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    edgeLength pos s(u, v) = dist (pos u) (pos v) := by
  rfl

/-- Every edge length is nonnegative. -/
theorem edgeLength_nonneg (pos : V → EuclideanSpace ℝ (Fin 2)) (e : Sym2 V) :
    0 ≤ edgeLength pos e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeLength_mk]
    exact dist_nonneg

/-- Edge lengths scale by `|a|` under affine transformation `v ↦ v₀ + a • pos v`. -/
theorem edgeLength_add_smul (pos : V → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (e : Sym2 V) :
    edgeLength (fun v ↦ v₀ + a • pos v) e = |a| * edgeLength pos e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeLength_mk, edgeLength_mk, dist_eq_norm, dist_eq_norm]
    have hsub : (v₀ + a • pos u) - (v₀ + a • pos v) = a • (pos u - pos v) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs]

/-- Total Euclidean weight (sum of edge lengths) of a finite geometric graph `G`. -/
noncomputable def graphWeight [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, edgeLength pos e

/-- Evaluation of `graphWeight` using any `DecidableRel G.Adj` instance. -/
theorem graphWeight_eq_sum [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphWeight pos G = ∑ e ∈ G.edgeFinset, edgeLength pos e := by
  classical
  unfold graphWeight
  congr 1
  ext e
  simp

/-- Every geometric graph has nonnegative total weight. -/
theorem graphWeight_nonneg [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) : 0 ≤ graphWeight pos G := by
  classical
  rw [graphWeight_eq_sum]
  exact Finset.sum_nonneg fun e _ ↦ edgeLength_nonneg pos e

/-- The empty graph has zero total weight. -/
@[simp]
theorem graphWeight_bot [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2)) :
    graphWeight pos (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [graphWeight_eq_sum]
  exact Finset.sum_eq_zero fun e he ↦ by simp at he

/-- Total graph weight scales by `|a|` under `v ↦ v₀ + a • pos v`. -/
theorem graphWeight_add_smul [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (G : SimpleGraph V) :
    graphWeight (fun v ↦ v₀ + a • pos v) G = |a| * graphWeight pos G := by
  classical
  rw [graphWeight_eq_sum, graphWeight_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact edgeLength_add_smul pos v₀ a e

/-- Subgraphs have weight at most that of supergraphs. -/
theorem graphWeight_mono [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    {H G : SimpleGraph V} (hle : H ≤ G) :
    graphWeight pos H ≤ graphWeight pos G := by
  classical
  rw [graphWeight_eq_sum, graphWeight_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hle)
    fun e _ _ ↦ edgeLength_nonneg pos e

/-- Weight of a graph formed by adding a single new edge `s(u, v)` to `G`. -/
theorem graphWeight_sup_edge [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    graphWeight pos (G ⊔ SimpleGraph.edge u v) =
      graphWeight pos G + dist (pos u) (pos v) := by
  classical
  rw [graphWeight_eq_sum, graphWeight_eq_sum]
  have hmem : s(u, v) ∉ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hnot
  rw [add_comm, ← edgeLength_mk pos u v, ← Finset.sum_insert hmem]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union,
    SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert]
  constructor
  · rintro (he | ⟨rfl, _⟩)
    · exact Or.inr he
    · exact Or.inl rfl
  · rintro (rfl | he)
    · exact Or.inr ⟨rfl, by simpa [Sym2.mk_isDiag_iff] using huv⟩
    · exact Or.inl he

/-- Weight of deleting a single edge `s(u, v)` from `G`. -/
theorem graphWeight_deleteEdges_singleton [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    graphWeight pos (G.deleteEdges {s(u, v)}) + dist (pos u) (pos v) =
      graphWeight pos G := by
  classical
  rw [graphWeight_eq_sum, graphWeight_eq_sum]
  have hmem : s(u, v) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hadj
  have hset : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
  calc
    (∑ e ∈ (G.deleteEdges {s(u, v)}).edgeFinset, edgeLength pos e) + dist (pos u) (pos v)
        = (∑ e ∈ G.edgeFinset.erase s(u, v), edgeLength pos e) + edgeLength pos s(u, v) := by
          rw [edgeLength_mk]
          congr 1
          exact Finset.sum_congr hset fun _ _ ↦ rfl
    _ = ∑ e ∈ G.edgeFinset, edgeLength pos e := Finset.sum_erase_add _ _ hmem

/-- In a connected geometric graph, the Euclidean distance between any two vertices is at most the
total weight of the graph. -/
theorem dist_le_graphWeight_of_connected [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    dist (pos u) (pos v) ≤ graphWeight pos G := by
  classical
  obtain ⟨p⟩ := hconn u v
  let q := p.toPath
  have hwalk : ∀ {a b : V} (w : G.Walk a b),
      dist (pos a) (pos b) ≤ (w.edges.map (edgeLength pos)).sum := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy w ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, edgeLength_mk]
      linarith [dist_triangle (pos x) (pos y) (pos z)]
  have h1 := hwalk q.1
  have hnodup : q.1.edges.Nodup := q.2.edges_nodup
  have hsub : q.1.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact SimpleGraph.mem_edgeFinset.mpr (q.1.edges_subset_edgeSet he)
  have hsum_eq : (q.1.edges.map (edgeLength pos)).sum =
      ∑ e ∈ q.1.edges.toFinset, edgeLength pos e :=
    (List.sum_toFinset _ hnodup).symm
  rw [hsum_eq] at h1
  rw [graphWeight_eq_sum]
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ edgeLength_nonneg pos e)

/-- The open line segment spanned by an undirected edge `e : Sym2 V`. -/
def edgeOpenSegment (pos : V → EuclideanSpace ℝ (Fin 2)) (e : Sym2 V) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun u v ↦ openSegment ℝ (pos u) (pos v),
    fun u v ↦ openSegment_symm ℝ (pos u) (pos v)⟩ e

/-- Evaluation of `edgeOpenSegment` on `s(u, v)`. -/
@[simp]
theorem edgeOpenSegment_mk (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    edgeOpenSegment pos s(u, v) = openSegment ℝ (pos u) (pos v) := by
  rfl

/-- The closed line segment spanned by an undirected edge `e : Sym2 V`. -/
def edgeSegment (pos : V → EuclideanSpace ℝ (Fin 2)) (e : Sym2 V) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Sym2.lift ⟨fun u v ↦ segment ℝ (pos u) (pos v),
    fun u v ↦ segment_symm ℝ (pos u) (pos v)⟩ e

/-- Evaluation of `edgeSegment` on `s(u, v)`. -/
@[simp]
theorem edgeSegment_mk (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    edgeSegment pos s(u, v) = segment ℝ (pos u) (pos v) := by
  rfl

/-- Two edges cross if they are distinct and their open segments share an interior point
(`main.tex:128`). -/
def EdgesCross (pos : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ≠ e₂ ∧ (edgeOpenSegment pos e₁ ∩ edgeOpenSegment pos e₂).Nonempty

/-- Characterization of `EdgesCross`. -/
theorem edgesCross_iff {pos : V → EuclideanSpace ℝ (Fin 2)} {e₁ e₂ : Sym2 V} :
    EdgesCross pos e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (edgeOpenSegment pos e₁ ∩ edgeOpenSegment pos e₂).Nonempty :=
  Iff.rfl

/-- Edge crossing is symmetric. -/
theorem EdgesCross.symm {pos : V → EuclideanSpace ℝ (Fin 2)} {e₁ e₂ : Sym2 V}
    (h : EdgesCross pos e₁ e₂) : EdgesCross pos e₂ e₁ :=
  ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩

/-- Edge crossing is irreflexive. -/
theorem edgesCross_irrefl (pos : V → EuclideanSpace ℝ (Fin 2)) (e : Sym2 V) :
    ¬ EdgesCross pos e e :=
  fun h ↦ h.1 rfl

private lemma collinear_of_mem_segment_local {x y z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ x y) :
    Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (Set.mem_insert x _)]
  rcases hz with ⟨a, b, _, _, hab, rfl⟩
  refine ⟨y - x, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨b, ?_⟩
    have ha : a = 1 - b := by linarith
    rw [ha, vadd_eq_add]
    module

private lemma dist_add_lt_of_planarCross_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : EuclideanGeometry.planarCross u v ≠ 0) : ‖u + v‖ < ‖u‖ + ‖v‖ := by
  have hlag := EuclideanGeometry.planarCross_sq_add_inner_sq u v
  have hpos : 0 < EuclideanGeometry.planarCross u v ^ 2 := sq_pos_of_ne_zero h
  have hinner_sq : inner ℝ u v ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by nlinarith
  have hinner : inner ℝ u v < ‖u‖ * ‖v‖ := by
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have hnorm_sq : ‖u + v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
    rw [norm_add_sq_real]
    linarith
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

private lemma segment_inter_shared_eq_singleton {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({u, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} := by
  have hcross : EuclideanGeometry.planarCross (v₁ - u) (v₂ - u) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear u v₁ v₂).mpr h
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a₁, b₁, _, _, hab₁, rfl⟩, ⟨a₂, b₂, _, _, hab₂, hp₂⟩⟩
    have hv : b₁ • (v₁ - u) = b₂ • (v₂ - u) := by
      rw [show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith] at hp₂
      have hdiff : ((1 - b₁) • u + b₁ • v₁) - u = ((1 - b₂) • u + b₂ • v₂) - u :=
        congrArg (· - u) hp₂.symm
      calc
        b₁ • (v₁ - u) = ((1 - b₁) • u + b₁ • v₁) - u := by module
        _ = ((1 - b₂) • u + b₂ • v₂) - u := hdiff
        _ = b₂ • (v₂ - u) := by module
    have hc := congrArg (fun z ↦ EuclideanGeometry.planarCross z (v₂ - u)) hv
    rw [EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_self, mul_zero] at hc
    have hb₁ : b₁ = 0 := (mul_eq_zero.mp hc).resolve_right hcross
    rw [show a₁ = 1 by linarith, hb₁, one_smul, zero_smul, add_zero]
  · intro hp
    rw [hp]
    exact ⟨left_mem_segment ℝ u v₁, left_mem_segment ℝ u v₂⟩

private lemma swap_dist_lt_of_openSegment_inter
    {a b c d p : EuclideanSpace ℝ (Fin 2)}
    (hacd : ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_ab : p ∈ openSegment ℝ a b) (hp_cd : p ∈ openSegment ℝ c d) :
    dist a d + dist b c < dist a b + dist c d := by
  rw [openSegment_eq_image] at hp_ab hp_cd
  obtain ⟨α, ⟨hα0, hα1⟩, hpα⟩ := hp_ab
  obtain ⟨β, ⟨hβ0, hβ1⟩, hpβ⟩ := hp_cd
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hp_eq : α • (b - a) = (1 - β) • (c - a) + β • (d - a) := by
    have heq : (1 - α) • a + α • b = (1 - β) • c + β • d := hpα.trans hpβ.symm
    calc
      α • (b - a) = ((1 - α) • a + α • b) - a := by module
      _ = ((1 - β) • c + β • d) - a := by rw [heq]
      _ = (1 - β) • (c - a) + β • (d - a) := by module
  have hacd_cross : EuclideanGeometry.planarCross (c - a) (d - a) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear a c d).mpr hacd
  have hcross_eq : EuclideanGeometry.planarCross (c - a) (d - c) =
      EuclideanGeometry.planarCross (c - a) (d - a) := by
    simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]
    ring
  have hbd_ac_cross : EuclideanGeometry.planarCross (b - a) (d - c) ≠ 0 := by
    intro hzero
    have hrel : α • (b - a) = (c - a) + β • (d - c) := by rw [hp_eq]; module
    have hc := congrArg (fun z ↦ EuclideanGeometry.planarCross z (d - c)) hrel
    rw [EuclideanGeometry.planarCross_smul_left, hzero, mul_zero,
      EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_self, mul_zero, add_zero, hcross_eq] at hc
    exact hacd_cross hc.symm
  have hap : a - p = (-α) • (b - a) := by rw [← hpα]; module
  have hpb : b - p = (1 - α) • (b - a) := by rw [← hpα]; module
  have hpc : p - c = β • (d - c) := by rw [← hpβ]; module
  have hpd : p - d = (-(1 - β)) • (d - c) := by rw [← hpβ]; module
  have had_lt : dist a d < dist a p + dist p d := by
    have hcr : EuclideanGeometry.planarCross (a - p) (p - d) ≠ 0 := by
      rw [hap, hpd, EuclideanGeometry.planarCross_smul_left,
        EuclideanGeometry.planarCross_smul_right]
      exact mul_ne_zero (neg_ne_zero.mpr hα0.ne')
        (mul_ne_zero (neg_ne_zero.mpr h1β.ne') hbd_ac_cross)
    rw [show dist a d = ‖(a - p) + (p - d)‖ by rw [dist_eq_norm]; congr 1; abel,
      dist_eq_norm, dist_eq_norm]
    exact dist_add_lt_of_planarCross_ne_zero hcr
  have hbc_lt : dist b c < dist b p + dist p c := by
    have hcr : EuclideanGeometry.planarCross (b - p) (p - c) ≠ 0 := by
      rw [hpb, hpc, EuclideanGeometry.planarCross_smul_left,
        EuclideanGeometry.planarCross_smul_right]
      exact mul_ne_zero h1α.ne' (mul_ne_zero hβ0.ne' hbd_ac_cross)
    rw [show dist b c = ‖(b - p) + (p - c)‖ by rw [dist_eq_norm]; congr 1; abel,
      dist_eq_norm, dist_eq_norm]
    exact dist_add_lt_of_planarCross_ne_zero hcr
  have hab_sum : dist a p + dist b p = dist a b := by
    rw [dist_eq_norm, dist_eq_norm, dist_comm a b, dist_eq_norm, hap, hpb,
      norm_smul, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hα0.le),
      Real.norm_of_nonneg h1α.le]
    ring
  have hcd_sum : dist p c + dist p d = dist c d := by
    rw [dist_eq_norm, dist_eq_norm, dist_comm c d, dist_eq_norm, hpc, hpd,
      norm_smul, norm_smul, Real.norm_of_nonneg hβ0.le,
      Real.norm_of_nonpos (neg_nonpos.mpr h1β.le)]
    ring
  linarith

/-- Crossing of two non-degenerate edges in general position implies they share no endpoints. -/
theorem EdgesCross.disjoint_endpoints_of_inGeneralPosition
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition pos)
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hcross : EdgesCross pos s(u₁, v₁) s(u₂, v₂)) :
    u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  obtain ⟨hne, p, hp₁, hp₂⟩ := hcross
  have hshared : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c →
      ¬ (openSegment ℝ (pos a) (pos b) ∩ openSegment ℝ (pos a) (pos c)).Nonempty := by
    intro a b c hab hac hbc ⟨x, hx₁, hx₂⟩
    have hnc := inGeneralPosition_not_collinear hp hab hac hbc
    have hseg := segment_inter_shared_eq_singleton hnc
    have hx_mem : x ∈ segment ℝ (pos a) (pos b) ∩ segment ℝ (pos a) (pos c) :=
      ⟨openSegment_subset_segment ℝ _ _ hx₁, openSegment_subset_segment ℝ _ _ hx₂⟩
    rw [hseg, Set.mem_singleton_iff] at hx_mem
    subst hx_mem
    rcases hx₁ with ⟨t₁, t₂, _, ht₂, hsum, hxeq⟩
    have hzero : t₂ • (pos b - pos a) = 0 := by
      have h1 : t₁ = 1 - t₂ := by linarith
      calc
        t₂ • (pos b - pos a) = (t₁ • pos a + t₂ • pos b) - pos a := by rw [h1]; module
        _ = pos a - pos a := by rw [hxeq]
        _ = 0 := sub_self _
    have hne_ab : pos b - pos a ≠ 0 :=
      sub_ne_zero.mpr ((inGeneralPosition_injective hp).ne hab.symm)
    exact ht₂.ne' ((smul_eq_zero.mp hzero).resolve_right hne_ab)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hvv : v₁ ≠ v₂ := fun h ↦ hne (by subst h; rfl)
    exact hshared h₁ h₂ hvv ⟨p, hp₁, hp₂⟩
  · rintro rfl
    have hvu : v₁ ≠ u₂ := fun h ↦ hne (by subst h; exact Sym2.eq_swap)
    rw [edgeOpenSegment_mk, openSegment_symm] at hp₂
    exact hshared h₁ h₂.symm hvu ⟨p, hp₁, hp₂⟩
  · rintro rfl
    have huv : u₁ ≠ v₂ := fun h ↦ hne (by subst h; exact Sym2.eq_swap)
    rw [edgeOpenSegment_mk, openSegment_symm] at hp₁
    exact hshared h₁.symm h₂ huv ⟨p, hp₁, hp₂⟩
  · rintro rfl
    have huu : u₁ ≠ u₂ := fun h ↦ hne (by subst h; rfl)
    rw [edgeOpenSegment_mk, openSegment_symm] at hp₁ hp₂
    exact hshared h₁.symm h₂.symm huu ⟨p, hp₁, hp₂⟩

/-- For two vertex-disjoint edges in general position, crossing is equivalent to closed segment
intersection. -/
theorem edgesCross_iff_segment_inter_of_inGeneralPosition
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition pos)
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hu₁u₂ : u₁ ≠ u₂) (hu₁v₂ : u₁ ≠ v₂) (hv₁u₂ : v₁ ≠ u₂) (hv₁v₂ : v₁ ≠ v₂) :
    EdgesCross pos s(u₁, v₁) s(u₂, v₂) ↔
      (segment ℝ (pos u₁) (pos v₁) ∩ segment ℝ (pos u₂) (pos v₂)).Nonempty := by
  constructor
  · rintro ⟨_, p, hp₁, hp₂⟩
    exact ⟨p, openSegment_subset_segment ℝ _ _ hp₁, openSegment_subset_segment ℝ _ _ hp₂⟩
  · rintro ⟨p, hp_ab, hp_cd⟩
    have hne : s(u₁, v₁) ≠ s(u₂, v₂) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hu₁u₂ rfl
      · exact hu₁v₂ rfl
    have hpa : pos u₁ ≠ p := by
      rintro rfl
      have hc := collinear_of_mem_segment_local hp_cd
      have hset : ({pos u₂, pos v₂, pos u₁} : Set _) = {pos u₁, pos u₂, pos v₂} := by
        ext x; simp [or_comm, or_left_comm]
      rw [hset] at hc
      exact inGeneralPosition_not_collinear hp hu₁u₂ hu₁v₂ h₂ hc
    have hpb : pos v₁ ≠ p := by
      rintro rfl
      have hc := collinear_of_mem_segment_local hp_cd
      have hset : ({pos u₂, pos v₂, pos v₁} : Set _) = {pos v₁, pos u₂, pos v₂} := by
        ext x; simp [or_comm, or_left_comm]
      rw [hset] at hc
      exact inGeneralPosition_not_collinear hp hv₁u₂ hv₁v₂ h₂ hc
    have hpc : pos u₂ ≠ p := by
      rintro rfl
      exact inGeneralPosition_not_collinear hp h₁ hu₁u₂ hv₁u₂
        (collinear_of_mem_segment_local hp_ab)
    have hpd : pos v₂ ≠ p := by
      rintro rfl
      exact inGeneralPosition_not_collinear hp h₁ hu₁v₂ hv₁v₂
        (collinear_of_mem_segment_local hp_ab)
    exact ⟨hne, p, mem_openSegment_of_ne_left_right hpa hpb hp_ab,
      mem_openSegment_of_ne_left_right hpc hpd hp_cd⟩

/-- Strict 2-opt uncrossing length decrease: if two edges cross in general position, then both
uncrossed endpoint pairings have strictly smaller total Euclidean length. -/
theorem edgesCross_swap_dist_lt
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition pos)
    {u₁ v₁ u₂ v₂ : V} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hcross : EdgesCross pos s(u₁, v₁) s(u₂, v₂)) :
    dist (pos u₁) (pos v₂) + dist (pos v₁) (pos u₂) <
        dist (pos u₁) (pos v₁) + dist (pos u₂) (pos v₂) ∧
      dist (pos u₁) (pos u₂) + dist (pos v₁) (pos v₂) <
        dist (pos u₁) (pos v₁) + dist (pos u₂) (pos v₂) := by
  obtain ⟨hu₁u₂, hu₁v₂, hv₁u₂, hv₁v₂⟩ :=
    hcross.disjoint_endpoints_of_inGeneralPosition hp h₁ h₂
  obtain ⟨_, p, hp₁, hp₂⟩ := hcross
  refine ⟨swap_dist_lt_of_openSegment_inter
      (inGeneralPosition_not_collinear hp hu₁u₂ hu₁v₂ h₂) hp₁ hp₂, ?_⟩
  have hswap := swap_dist_lt_of_openSegment_inter
    (inGeneralPosition_not_collinear hp hu₁v₂ hu₁u₂ h₂.symm)
    hp₁ ((openSegment_symm ℝ _ _).subset hp₂)
  rwa [dist_comm (pos v₂) (pos u₂)] at hswap

private lemma openSegment_add_smul {x y : EuclideanSpace ℝ (Fin 2)}
    (v₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    openSegment ℝ (v₀ + a • x) (v₀ + a • y) =
      (fun z ↦ v₀ + a • z) '' openSegment ℝ x y := by
  ext p
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    refine ⟨t₁ • x + t₂ • y, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, ?_⟩
    calc
      v₀ + a • (t₁ • x + t₂ • y) = (t₁ + t₂) • v₀ + (t₁ • (a • x) + t₂ • (a • y)) := by
        rw [hsum, one_smul]; module
      _ = t₁ • (v₀ + a • x) + t₂ • (v₀ + a • y) := by module
  · rintro ⟨z, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, rfl⟩
    refine ⟨t₁, t₂, ht₁, ht₂, hsum, ?_⟩
    calc
      t₁ • (v₀ + a • x) + t₂ • (v₀ + a • y) = (t₁ + t₂) • v₀ + (t₁ • (a • x) + t₂ • (a • y)) := by
        module
      _ = v₀ + a • (t₁ • x + t₂ • y) := by rw [hsum, one_smul]; module

/-- Edge crossing is invariant under nondegenerate affine scaling and translation. -/
theorem edgesCross_add_smul_iff (pos : V → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0) (e₁ e₂ : Sym2 V) :
    EdgesCross (fun v ↦ v₀ + a • pos v) e₁ e₂ ↔ EdgesCross pos e₁ e₂ := by
  have hinj : Function.Injective (fun z : EuclideanSpace ℝ (Fin 2) ↦ v₀ + a • z) := by
    intro x y h
    exact smul_right_injective _ ha (add_left_cancel h)
  have hseg : ∀ e : Sym2 V,
      edgeOpenSegment (fun v ↦ v₀ + a • pos v) e =
        (fun z ↦ v₀ + a • z) '' edgeOpenSegment pos e := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeOpenSegment_mk, edgeOpenSegment_mk, openSegment_add_smul]
  constructor
  · rintro ⟨hne, p, hp₁, hp₂⟩
    rw [hseg e₁] at hp₁
    rw [hseg e₂] at hp₂
    obtain ⟨x₁, hx₁, rfl⟩ := hp₁
    obtain ⟨x₂, hx₂, heq⟩ := hp₂
    exact ⟨hne, x₁, hx₁, hinj heq ▸ hx₂⟩
  · rintro ⟨hne, x, hx₁, hx₂⟩
    refine ⟨hne, v₀ + a • x, ?_, ?_⟩
    · rw [hseg e₁]; exact ⟨x, hx₁, rfl⟩
    · rw [hseg e₂]; exact ⟨x, hx₂, rfl⟩

/-- A geometric graph is *plane* (noncrossing) if no two of its edges cross (`main.tex:128`). -/
def IsPlane (pos : V → EuclideanSpace ℝ (Fin 2)) (G : SimpleGraph V) : Prop :=
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → ¬ EdgesCross pos e₁ e₂

/-- Characterization of `IsPlane`. -/
theorem isPlane_iff {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V} :
    IsPlane pos G ↔
      ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → ¬ EdgesCross pos e₁ e₂ :=
  Iff.rfl

/-- Subgraphs of a plane graph are plane. -/
theorem IsPlane.mono {pos : V → EuclideanSpace ℝ (Fin 2)} {H G : SimpleGraph V}
    (hG : IsPlane pos G) (hle : H ≤ G) : IsPlane pos H :=
  fun _ _ h₁ h₂ ↦ hG (SimpleGraph.edgeSet_mono hle h₁) (SimpleGraph.edgeSet_mono hle h₂)

/-- The empty graph is plane. -/
@[simp]
theorem isPlane_bot (pos : V → EuclideanSpace ℝ (Fin 2)) :
    IsPlane pos (⊥ : SimpleGraph V) :=
  fun _ _ h₁ ↦ by simp at h₁

/-- Planarity is invariant under nondegenerate scaling and translation. -/
theorem isPlane_add_smul_iff (pos : V → EuclideanSpace ℝ (Fin 2))
    (v₀ : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0) (G : SimpleGraph V) :
    IsPlane (fun v ↦ v₀ + a • pos v) G ↔ IsPlane pos G := by
  simp only [isPlane_iff, edgesCross_add_smul_iff pos v₀ ha]

/-- A plane properly colored spanning tree. -/
def IsPlaneProperSpanningTree {κ : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → κ) (T : SimpleGraph V) : Prop :=
  IsProperSpanningTree c T ∧ IsPlane pos T

/-- Characterization of `IsPlaneProperSpanningTree`. -/
theorem isPlaneProperSpanningTree_iff {κ : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {c : V → κ} {T : SimpleGraph V} :
    IsPlaneProperSpanningTree pos c T ↔ IsProperSpanningTree c T ∧ IsPlane pos T :=
  Iff.rfl

/-- A plane bichromatic spanning tree (`main.tex:140`). -/
def IsPlaneBichromaticSpanningTree (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → Bool) (T : SimpleGraph V) : Prop :=
  IsPlaneProperSpanningTree pos c T

/-- Characterization of `IsPlaneBichromaticSpanningTree`. -/
theorem isPlaneBichromaticSpanningTree_iff {pos : V → EuclideanSpace ℝ (Fin 2)}
    {c : V → Bool} {T : SimpleGraph V} :
    IsPlaneBichromaticSpanningTree pos c T ↔ IsPlaneProperSpanningTree pos c T :=
  Iff.rfl

/-- A minimum-weight properly colored spanning tree (multi-color generalization of MinBST). -/
def IsMinProperST [Fintype V] {κ : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → κ) (T : SimpleGraph V) : Prop :=
  IsProperSpanningTree c T ∧
    ∀ T', IsProperSpanningTree c T' → graphWeight pos T ≤ graphWeight pos T'

/-- Characterization of `IsMinProperST`. -/
theorem isMinProperST_iff [Fintype V] {κ : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {c : V → κ} {T : SimpleGraph V} :
    IsMinProperST pos c T ↔
      IsProperSpanningTree c T ∧
        ∀ T', IsProperSpanningTree c T' → graphWeight pos T ≤ graphWeight pos T' :=
  Iff.rfl

/-- A Euclidean minimum bichromatic spanning tree (MinBST, `main.tex:125`). -/
def IsMinBST [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → Bool) (T : SimpleGraph V) : Prop :=
  IsMinProperST pos c T

/-- Characterization of `IsMinBST`. -/
theorem isMinBST_iff [Fintype V] {pos : V → EuclideanSpace ℝ (Fin 2)}
    {c : V → Bool} {T : SimpleGraph V} :
    IsMinBST pos c T ↔ IsMinProperST pos c T :=
  Iff.rfl

/-- A minimum-weight plane properly colored spanning tree. -/
def IsMinPlaneProperST [Fintype V] {κ : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → κ) (T : SimpleGraph V) : Prop :=
  IsPlaneProperSpanningTree pos c T ∧
    ∀ T', IsPlaneProperSpanningTree pos c T' → graphWeight pos T ≤ graphWeight pos T'

/-- Characterization of `IsMinPlaneProperST`. -/
theorem isMinPlaneProperST_iff [Fintype V] {κ : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {c : V → κ} {T : SimpleGraph V} :
    IsMinPlaneProperST pos c T ↔
      IsPlaneProperSpanningTree pos c T ∧
        ∀ T', IsPlaneProperSpanningTree pos c T' → graphWeight pos T ≤ graphWeight pos T' :=
  Iff.rfl

/-- A minimum plane bichromatic spanning tree (MinPBST, `main.tex:140`). -/
def IsMinPBST [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → Bool) (T : SimpleGraph V) : Prop :=
  IsMinPlaneProperST pos c T

/-- Characterization of `IsMinPBST`. -/
theorem isMinPBST_iff [Fintype V] {pos : V → EuclideanSpace ℝ (Fin 2)}
    {c : V → Bool} {T : SimpleGraph V} :
    IsMinPBST pos c T ↔ IsMinPlaneProperST pos c T :=
  Iff.rfl

/-- If any properly colored spanning tree exists on a finite point set, a minimum-weight one
exists. -/
theorem exists_isMinProperST [Fintype V] {κ : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → κ) (hex : ∃ T, IsProperSpanningTree c T) :
    ∃ T, IsMinProperST pos c T := by
  classical
  let s : Finset (SimpleGraph V) := Finset.univ.filter (IsProperSpanningTree c)
  have hs : s.Nonempty := by
    obtain ⟨T, hT⟩ := hex
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  obtain ⟨T, hTm, hTmin⟩ := s.exists_min_image (graphWeight pos) hs
  exact ⟨T, (Finset.mem_filter.mp hTm).2, fun T' hT' ↦
    hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'⟩)⟩

/-- If any plane properly colored spanning tree exists on a finite point set, a minimum-weight one
exists. -/
theorem exists_isMinPlaneProperST [Fintype V] {κ : Type*} (pos : V → EuclideanSpace ℝ (Fin 2))
    (c : V → κ) (hex : ∃ T, IsPlaneProperSpanningTree pos c T) :
    ∃ T, IsMinPlaneProperST pos c T := by
  classical
  let s : Finset (SimpleGraph V) := Finset.univ.filter (IsPlaneProperSpanningTree pos c)
  have hs : s.Nonempty := by
    obtain ⟨T, hT⟩ := hex
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  obtain ⟨T, hTm, hTmin⟩ := s.exists_min_image (graphWeight pos) hs
  exact ⟨T, (Finset.mem_filter.mp hTm).2, fun T' hT' ↦
    hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'⟩)⟩

/-- Every MinBST has weight at most every MinPBST. -/
theorem graphWeight_isMinProperST_le_isMinPlaneProperST [Fintype V] {κ : Type*}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ} {T₁ T₂ : SimpleGraph V}
    (h₁ : IsMinProperST pos c T₁) (h₂ : IsMinPlaneProperST pos c T₂) :
    graphWeight pos T₁ ≤ graphWeight pos T₂ :=
  h₁.2 T₂ h₂.1.1

/-- `IsMinProperST` is invariant under positive scaling and translation. -/
theorem isMinProperST_add_smul_iff [Fintype V] {κ : Type*}
    (pos : V → EuclideanSpace ℝ (Fin 2)) (c : V → κ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : a ≠ 0) (T : SimpleGraph V) :
    IsMinProperST (fun v ↦ v₀ + a • pos v) c T ↔ IsMinProperST pos c T := by
  have habs : 0 < |a| := abs_pos.mpr ha
  simp only [IsMinProperST, graphWeight_add_smul]
  constructor
  · rintro ⟨hT, hmin⟩
    exact ⟨hT, fun T' hT' ↦ le_of_mul_le_mul_left (hmin T' hT') habs⟩
  · rintro ⟨hT, hmin⟩
    exact ⟨hT, fun T' hT' ↦ mul_le_mul_of_nonneg_left (hmin T' hT') habs.le⟩

/-! ### Crossing Graphs, Quasi-Planarity, and Visibility -/

/-- The crossing graph $G_{\mathrm{cr}}$ of a geometric graph `G`: vertices are edges of `G`, and
two edges are adjacent iff they cross (`main.tex:523`). -/
def crossingGraph (pos : V → EuclideanSpace ℝ (Fin 2)) (G : SimpleGraph V) :
    SimpleGraph G.edgeSet where
  Adj e₁ e₂ := EdgesCross pos e₁.1 e₂.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun e h ↦ edgesCross_irrefl pos e.1 h⟩

/-- Adjacency in `crossingGraph`. -/
@[simp]
theorem crossingGraph_adj {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} :
    (crossingGraph pos G).Adj e₁ e₂ ↔ EdgesCross pos e₁.1 e₂.1 :=
  Iff.rfl

/-- Total number of unordered crossing edge pairs in a finite geometric graph `G`. -/
noncomputable def crossingCount [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) : ℕ := by
  classical
  exact (crossingGraph pos G).edgeFinset.card

/-- Evaluation of `crossingCount` with an explicit decidable adjacency instance. -/
theorem crossingCount_eq [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel (crossingGraph pos G).Adj] :
    crossingCount pos G = (crossingGraph pos G).edgeFinset.card := by
  classical
  unfold crossingCount
  congr 1
  ext e
  simp

/-- Number of other edges of `G` crossed by a given edge `e ∈ G.edgeSet`. -/
noncomputable def edgeCrossingCount [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) (e : G.edgeSet) : ℕ := by
  classical
  exact (crossingGraph pos G).degree e

/-- Evaluation of `edgeCrossingCount` with an explicit decidable adjacency instance. -/
theorem edgeCrossingCount_eq [Fintype V] (pos : V → EuclideanSpace ℝ (Fin 2))
    (G : SimpleGraph V) (e : G.edgeSet) [Fintype G.edgeSet]
    [DecidableRel (crossingGraph pos G).Adj] :
    edgeCrossingCount pos G e = (crossingGraph pos G).degree e := by
  classical
  unfold edgeCrossingCount
  simp only [SimpleGraph.degree]
  congr 1
  ext x
  simp

/-- A geometric graph drawing is $k$-quasi-plane if no $k$ edges pairwise cross
(`main.tex:189`). -/
def IsKQuasiPlane (pos : V → EuclideanSpace ℝ (Fin 2)) (G : SimpleGraph V) (k : ℕ) : Prop :=
  (crossingGraph pos G).CliqueFree k

/-- Characterization of `IsKQuasiPlane`. -/
theorem isKQuasiPlane_iff {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V} {k : ℕ} :
    IsKQuasiPlane pos G k ↔ (crossingGraph pos G).CliqueFree k :=
  Iff.rfl

/-- A geometric graph drawing is *quasi-plane* if it is $3$-quasi-plane, i.e. no three edges
pairwise cross (`main.tex:189`). -/
def IsQuasiPlane (pos : V → EuclideanSpace ℝ (Fin 2)) (G : SimpleGraph V) : Prop :=
  IsKQuasiPlane pos G 3

/-- Characterization of `IsQuasiPlane`. -/
theorem isQuasiPlane_iff {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V} :
    IsQuasiPlane pos G ↔ (crossingGraph pos G).CliqueFree 3 :=
  Iff.rfl

/-- A geometric graph is plane iff it is $2$-quasi-plane. -/
theorem isPlane_iff_isKQuasiPlane_two {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V} :
    IsPlane pos G ↔ IsKQuasiPlane pos G 2 := by
  classical
  constructor
  · intro hpl s hs
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hadj : (crossingGraph pos G).Adj e₁ e₂ :=
      hs.1 (by simp) (by simp) hne
    exact hpl e₁.2 e₂.2 hadj
  · intro hcf e₁ e₂ he₁ he₂ hcr
    have hne : (⟨e₁, he₁⟩ : G.edgeSet) ≠ ⟨e₂, he₂⟩ := fun h ↦ hcr.1 (congrArg Subtype.val h)
    refine hcf ({⟨e₁, he₁⟩, ⟨e₂, he₂⟩} : Finset G.edgeSet) ⟨?_, Finset.card_pair hne⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hcr
    · exact hcr.symm
    · exact (hab rfl).elim

/-- A point `q` *sees* an edge `(a, b)` of a geometric graph `G` if `(a, b)` is an edge of `G` and
the interior of the triangle $\triangle qab$ is disjoint from all vertices and edges of `G`
(`main.tex:229-231`). -/
def SeesEdge (pos : V → EuclideanSpace ℝ (Fin 2)) (G : SimpleGraph V)
    (q : EuclideanSpace ℝ (Fin 2)) (a b : V) : Prop :=
  G.Adj a b ∧
    (∀ v : V,
      pos v ∉ interior (convexHull ℝ ({q, pos a, pos b} : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (∀ u v : V, G.Adj u v →
      Disjoint (interior (convexHull ℝ ({q, pos a, pos b} : Set (EuclideanSpace ℝ (Fin 2)))))
        (segment ℝ (pos u) (pos v)))

/-- Characterization of `SeesEdge`. -/
theorem seesEdge_iff {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V}
    {q : EuclideanSpace ℝ (Fin 2)} {a b : V} :
    SeesEdge pos G q a b ↔
      G.Adj a b ∧
        (∀ v : V,
          pos v ∉ interior (convexHull ℝ ({q, pos a, pos b} : Set (EuclideanSpace ℝ (Fin 2))))) ∧
        (∀ u v : V, G.Adj u v →
          Disjoint (interior (convexHull ℝ ({q, pos a, pos b} : Set (EuclideanSpace ℝ (Fin 2)))))
            (segment ℝ (pos u) (pos v))) :=
  Iff.rfl

end Geometry

/-! ### Finite Tree Counting and Edge-Replacement Helpers -/

section TreeHelpers

variable {V : Type*}

/-- Every finite tree on `V` has `Fintype.card V - 1` edges (written additively). -/
theorem isTree_card_edgeFinset_add_one [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : T.edgeFinset.card + 1 = Fintype.card V :=
  hT.card_edgeFinset

/-- In a tree, replacing any edge `s(a, b)` lying on the unique path between `u` and `v` by the
edge `s(u, v)` yields another tree. -/
theorem isTree_edgeReplace {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (huv : u ≠ v) (hab : T.Adj a b)
    (hon : ∀ p : T.Walk u v, p.IsPath → s(a, b) ∈ p.edges) :
    ((T.deleteEdges {s(a, b)}) ⊔ SimpleGraph.edge u v).IsTree := by
  classical
  let T₁ := T.deleteEdges {s(a, b)}
  let T' := T₁ ⊔ SimpleGraph.edge u v
  have hreach_uv : ¬ T₁.Reachable u v := by
    intro hru
    obtain ⟨w⟩ := hru
    let q := w.toPath
    have hsub : T₁ ≤ T := SimpleGraph.deleteEdges_le _
    let qT : T.Walk u v := q.1.mapLe hsub
    have hqT_path : qT.IsPath := q.2.mapLe hsub
    have hmem : s(a, b) ∈ qT.edges := hon qT hqT_path
    have hmem' : s(a, b) ∈ q.1.edges := by simpa [qT] using hmem
    have hadj1 : T₁.Adj a b := q.1.edges_subset_edgeSet hmem'
    simp [T₁] at hadj1
  have hreach_either : ∀ z : V, T₁.Reachable z a ∨ T₁.Reachable z b := by
    intro z
    obtain ⟨p⟩ := hT.connected z a
    let q := p.toPath
    by_cases he : s(a, b) ∈ q.1.edges
    · have hb_supp : b ∈ q.1.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap])
      let q1 := q.1.takeUntil b hb_supp
      have hnot_e : s(a, b) ∉ q1.edges := by
        intro hmem1
        have ha_in_q1 : a ∈ q1.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem1
        have hq_eq : q1.append (q.1.dropUntil b hb_supp) = q.1 :=
          SimpleGraph.Walk.take_spec q.1 hb_supp
        have hnodup : q.1.support.Nodup := q.2.support_nodup
        have hsupp_eq := congrArg SimpleGraph.Walk.support hq_eq
        rw [SimpleGraph.Walk.support_append] at hsupp_eq
        have ha_tail : a ∈ (q.1.dropUntil b hb_supp).support.tail := by
          cases hd : q.1.dropUntil b hb_supp with
          | nil => exact (hab.ne rfl).elim
          | cons _ rest => exact SimpleGraph.Walk.end_mem_support rest
        rw [← hsupp_eq] at hnodup
        exact (List.nodup_append.mp hnodup).2.2 a ha_in_q1 a ha_tail rfl
      right
      exact ⟨q1.transfer T₁ fun e' he' ↦ by
        have heT : e' ∈ T.edgeSet := q1.edges_subset_edgeSet he'
        have hne' : e' ≠ s(a, b) := fun h ↦ hnot_e (h ▸ he')
        simpa [T₁, SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne'⟩
    · left
      exact ⟨q.1.transfer T₁ fun e' he' ↦ by
        have heT : e' ∈ T.edgeSet := q.1.edges_subset_edgeSet he'
        have hne' : e' ≠ s(a, b) := fun h ↦ he (h ▸ he')
        simpa [T₁, SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne'⟩
  have hT1_le : T₁ ≤ T' := le_sup_left
  have huv_T' : T'.Adj u v := Or.inr ⟨rfl, huv⟩
  have hab_T' : T'.Reachable a b := by
    rcases hreach_either u with hua | hub <;> rcases hreach_either v with hva | hvb
    · exact (hreach_uv (hua.trans hva.symm)).elim
    · exact (hua.map (SimpleGraph.Hom.ofLE hT1_le)).symm.trans
        ((SimpleGraph.Adj.reachable huv_T').trans (hvb.map (SimpleGraph.Hom.ofLE hT1_le)))
    · exact (hva.map (SimpleGraph.Hom.ofLE hT1_le)).symm.trans
        ((SimpleGraph.Adj.reachable huv_T'.symm).trans (hub.map (SimpleGraph.Hom.ofLE hT1_le)))
    · exact (hreach_uv (hub.trans hvb.symm)).elim
  have hconn_T' : T'.Connected := by
    have : Nonempty V := hT.connected.nonempty
    refine ⟨fun x y ↦ ?_⟩
    rcases hreach_either x with hxa | hxb <;> rcases hreach_either y with hya | hyb
    · exact (hxa.trans hya.symm).map (SimpleGraph.Hom.ofLE hT1_le)
    · exact (hxa.map (SimpleGraph.Hom.ofLE hT1_le)).trans
        (hab_T'.trans (hyb.map (SimpleGraph.Hom.ofLE hT1_le)).symm)
    · exact (hxb.map (SimpleGraph.Hom.ofLE hT1_le)).trans
        (hab_T'.symm.trans (hya.map (SimpleGraph.Hom.ofLE hT1_le)).symm)
    · exact (hxb.trans hyb.symm).map (SimpleGraph.Hom.ofLE hT1_le)
  have hT1_acyc : T₁.IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  exact ⟨hconn_T', hT1_acyc.sup_edge_of_not_reachable hreach_uv⟩

end TreeHelpers

end Papers.arxiv_2409_11614
