module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sivakumaran, K. Sankar, S. Prabhu,
   "Distance Antimagic Labeling of Zero-Divisor Graphs", arXiv:2407.08211,
   https://arxiv.org/abs/2407.08211v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Distance Antimagic Labelings and Zero-Divisor Graph Building Blocks

This module formalizes in Lean 4 under standard Lean axioms the foundational definitions,
isomorphism invariance principles, open-neighborhood twin obstructions, disjoint-union / join /
box-product helpers, and concrete zero-divisor graph characterizations and isomorphisms for
V. Sivakumaran, K. Sankar, and S. Prabhu, *"Distance Antimagic Labeling of Zero-Divisor Graphs"*
(`arXiv:2407.08211v1`).

## Main declarations

* **Distance antimagic & `(a, d)`-distance antimagic labelings**:
  `Papers.arxiv_2407_08211.distanceWeight`,
  `Papers.arxiv_2407_08211.distanceWeight_eq_sum_neighborFinset`,
  `Papers.arxiv_2407_08211.distanceWeight_congr_on`,
  `Papers.arxiv_2407_08211.IsDistanceAntimagicLabeling`,
  `Papers.arxiv_2407_08211.AdmitsDAML`,
  `Papers.arxiv_2407_08211.IsADDistanceAntimagicLabeling`,
  `Papers.arxiv_2407_08211.IsADDistanceAntimagic`,
  `Papers.arxiv_2407_08211.IsADDistanceAntimagic.admitsDAML`.
* **`Fin n` labeling builders & base cases**:
  `Papers.arxiv_2407_08211.isDistanceAntimagicLabeling_of_equiv_fin`,
  `Papers.arxiv_2407_08211.admitsDAML_of_equiv_fin`,
  `Papers.arxiv_2407_08211.admitsDAML_fin_of_injective`,
  `Papers.arxiv_2407_08211.isADDistanceAntimagic_of_equiv_fin`,
  `Papers.arxiv_2407_08211.admitsDAML_of_isEmpty`,
  `Papers.arxiv_2407_08211.admitsDAML_of_subsingleton`.
* **Graph isomorphism invariance & congruence isomorphisms**:
  `Papers.arxiv_2407_08211.distanceWeight_comp_iso`,
  `Papers.arxiv_2407_08211.isDistanceAntimagicLabeling_comp_iso_iff`,
  `Papers.arxiv_2407_08211.isADDistanceAntimagicLabeling_comp_iso_iff`,
  `Papers.arxiv_2407_08211.admitsDAML_congr`,
  `Papers.arxiv_2407_08211.isADDistanceAntimagic_congr`,
  `Papers.arxiv_2407_08211.isoComplCongr`,
  `Papers.arxiv_2407_08211.isoBoxProdCongr`,
  `Papers.arxiv_2407_08211.isoDisjointUnionCongr`.
* **Open-neighborhood twin obstructions & disjoint-union / join helpers**:
  `Papers.arxiv_2407_08211.IsDistanceAntimagicLabeling.neighborSet_ne_of_ne`,
  `Papers.arxiv_2407_08211.AdmitsDAML.neighborSet_ne_of_ne`,
  `Papers.arxiv_2407_08211.not_admitsDAML_of_exists_ne_neighborSet_eq`,
  `Papers.arxiv_2407_08211.neighborSet_join_inl`,
  `Papers.arxiv_2407_08211.neighborSet_join_inr`,
  `Papers.arxiv_2407_08211.not_admitsDAML_join_left_of_exists_ne_neighborSet_eq`,
  `Papers.arxiv_2407_08211.not_admitsDAML_join_right_of_exists_ne_neighborSet_eq`,
  `Papers.arxiv_2407_08211.exists_ne_neighborSet_eq_congr`,
  `Papers.arxiv_2407_08211.disjointUnionUniqueIso`,
  `Papers.arxiv_2407_08211.disjointUnionFinIsoBoxProd`,
  `Papers.arxiv_2407_08211.neighborSet_disjointUnion_mk`,
  `Papers.arxiv_2407_08211.neighborSet_completeBipartiteGraph_inl`,
  `Papers.arxiv_2407_08211.neighborSet_completeBipartiteGraph_inr`.
* **Zero-divisor graph building blocks & concrete examples**:
  `Papers.arxiv_2407_08211.nonZeroZeroDivisors_zmod_four`,
  `Papers.arxiv_2407_08211.nonZeroZeroDivisors_zmod_six`,
  `Papers.arxiv_2407_08211.nonZeroZeroDivisors_zmod_nine`,
  `Papers.arxiv_2407_08211.nonZeroZeroDivisors_zmod_ten`,
  `Papers.arxiv_2407_08211.zeroDivisorGraph_zmod_ten_adj_iff`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModTenIso`,
  `Papers.arxiv_2407_08211.nonZeroZeroDivisors_zmod_fifteen`,
  `Papers.arxiv_2407_08211.zeroDivisorGraph_zmod_fifteen_adj_iff`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModFifteenIso`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModFourIso`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModSixIso`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModPrimeSqIso`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModNineIso`,
  `Papers.arxiv_2407_08211.zeroDivisorGraphZModNineIsoPath`.

## Source correspondence

* Section 1 (`dalzdg3.tex`, lines 43–48, Figures 1–2): zero-divisor graph definition (reusing
  `SimpleGraph.zeroDivisorGraph`), vertex and edge characterizations of `Γ(ℤ₁₀)`
  (`nonZeroZeroDivisors_zmod_ten`, `zeroDivisorGraph_zmod_ten_adj_iff`,
  `zeroDivisorGraphZModTenIso`) and `Γ(ℤ₁₅)` (`nonZeroZeroDivisors_zmod_fifteen`,
  `zeroDivisorGraph_zmod_fifteen_adj_iff`, `zeroDivisorGraphZModFifteenIso`).
* Section 1 (`dalzdg3.tex`, Definitions 1.1–1.2, lines 64–78): graph join (`SimpleGraph.join`),
  Cartesian product (`SimpleGraph.boxProd`), distance antimagic labeling (`distanceWeight`,
  `IsDistanceAntimagicLabeling`, `AdmitsDAML`), `(a, d)`-distance antimagic labeling
  (`IsADDistanceAntimagicLabeling`, `IsADDistanceAntimagic`), and the distinct open-neighborhood
  necessary condition (`IsDistanceAntimagicLabeling.neighborSet_ne_of_ne`,
  `AdmitsDAML.neighborSet_ne_of_ne`, `not_admitsDAML_of_exists_ne_neighborSet_eq`).
* Section 2 building blocks (`dalzdg3.tex`, lines 84–490): explicit structural isomorphisms for
  `Γ(ℤ₄) ≃g K₁` (`zeroDivisorGraphZModFourIso`), `Γ(ℤ₆) ≃g P₃` (`zeroDivisorGraphZModSixIso`),
  `Γ(ℤ₉) ≃g K₂ ≃g P₂` (`zeroDivisorGraphZModNineIso`, `zeroDivisorGraphZModNineIsoPath`), and
  `Γ(ℤ_{m²}) ≃g K_{m-1}` for prime `m` (`zeroDivisorGraphZModPrimeSqIso`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08211

/-! ### 1. Distance Antimagic & `(a, d)`-Distance Antimagic Definitions and API -/

/-- The open-neighborhood weight `w(v) = ∑_{u ∈ N_G(v)} f(u)` of a vertex `v` in a simple graph
`G : SimpleGraph V` under a vertex labeling `f : V → ℕ`. -/
noncomputable def distanceWeight {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (v : V) : ℕ :=
  ∑ᶠ u ∈ G.neighborSet v, f u

/-- Definitional unfolding of `distanceWeight`. -/
theorem distanceWeight_def {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (v : V) :
    distanceWeight G f v = ∑ᶠ u ∈ G.neighborSet v, f u := by rfl

/-- On a finite vertex type with decidable adjacency, `distanceWeight G f v` equals the finite sum
over `G.neighborFinset v`. -/
theorem distanceWeight_eq_sum_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (v : V) :
    distanceWeight G f v = ∑ u ∈ G.neighborFinset v, f u := by
  have hset : G.neighborSet v = (G.neighborFinset v : Set V) := (G.coe_neighborFinset v).symm
  rw [distanceWeight_def]
  simp_rw [hset, finsum_mem_coe_finset]

/-- `distanceWeight G f v` depends only on the values of `f` on `G.neighborSet v`. -/
theorem distanceWeight_congr_on {V : Type*} {G : SimpleGraph V} {f g : V → ℕ} {v : V}
    (h : ∀ u ∈ G.neighborSet v, f u = g u) :
    distanceWeight G f v = distanceWeight G g v :=
  finsum_mem_congr rfl h

/-- Every vertex in an edgeless graph has zero open-neighborhood weight. -/
@[simp] theorem distanceWeight_bot {V : Type*} (f : V → ℕ) (v : V) :
    distanceWeight (⊥ : SimpleGraph V) f v = 0 := by
  simp [distanceWeight_def]

/-- A vertex labeling `f : V → ℕ` of a finite simple graph `G : SimpleGraph V` is a *distance
antimagic labeling* if `f` maps `V` bijectively onto `{1, …, |V|}` and the induced open-neighborhood
weight function `distanceWeight G f` is injective. -/
def IsDistanceAntimagicLabeling {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Finite V ∧ Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) ∧
    Function.Injective (distanceWeight G f)

/-- Definitional unfolding of `IsDistanceAntimagicLabeling`. -/
theorem isDistanceAntimagicLabeling_def {V : Type*} (G : SimpleGraph V) (f : V → ℕ) :
    IsDistanceAntimagicLabeling G f =
      (Finite V ∧ Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) ∧
        Function.Injective (distanceWeight G f)) := by rfl

@[simp, grind =] theorem isDistanceAntimagicLabeling_iff {V : Type*} {G : SimpleGraph V}
    {f : V → ℕ} :
    IsDistanceAntimagicLabeling G f ↔
      Finite V ∧ Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) ∧
        Function.Injective (distanceWeight G f) := by rfl

/-- A simple graph `G` admits a distance antimagic labeling (`DAML`) if there exists a vertex
labeling `f : V → ℕ` satisfying `IsDistanceAntimagicLabeling G f`. -/
def AdmitsDAML {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℕ, IsDistanceAntimagicLabeling G f

/-- Definitional unfolding of `AdmitsDAML`. -/
theorem admitsDAML_def {V : Type*} (G : SimpleGraph V) :
    AdmitsDAML G = (∃ f : V → ℕ, IsDistanceAntimagicLabeling G f) := by rfl

@[simp, grind =] theorem admitsDAML_iff {V : Type*} {G : SimpleGraph V} :
    AdmitsDAML G ↔ ∃ f : V → ℕ, IsDistanceAntimagicLabeling G f := by rfl

/-- A vertex labeling `f : V → ℕ` is an `(a, d)`-distance antimagic labeling of `G` if it is a
distance antimagic labeling whose vertex weights form the arithmetic progression
`{a + i * d | 0 ≤ i < |V|}`. -/
def IsADDistanceAntimagicLabeling {V : Type*} (G : SimpleGraph V) (a d : ℕ) (f : V → ℕ) : Prop :=
  IsDistanceAntimagicLabeling G f ∧
    Set.range (distanceWeight G f) = (fun i : ℕ ↦ a + i * d) '' Set.Iio (Nat.card V)

/-- Definitional unfolding of `IsADDistanceAntimagicLabeling`. -/
theorem isADDistanceAntimagicLabeling_def {V : Type*} (G : SimpleGraph V) (a d : ℕ) (f : V → ℕ) :
    IsADDistanceAntimagicLabeling G a d f =
      (IsDistanceAntimagicLabeling G f ∧
        Set.range (distanceWeight G f) = (fun i : ℕ ↦ a + i * d) '' Set.Iio (Nat.card V)) := by
  rfl

@[simp, grind =] theorem isADDistanceAntimagicLabeling_iff {V : Type*} {G : SimpleGraph V}
    {a d : ℕ} {f : V → ℕ} :
    IsADDistanceAntimagicLabeling G a d f ↔
      IsDistanceAntimagicLabeling G f ∧
        Set.range (distanceWeight G f) = (fun i : ℕ ↦ a + i * d) '' Set.Iio (Nat.card V) := by
  rfl

/-- A simple graph `G` is `(a, d)`-distance antimagic if it admits an `(a, d)`-distance antimagic
labeling. -/
def IsADDistanceAntimagic {V : Type*} (G : SimpleGraph V) (a d : ℕ) : Prop :=
  ∃ f : V → ℕ, IsADDistanceAntimagicLabeling G a d f

/-- Definitional unfolding of `IsADDistanceAntimagic`. -/
theorem isADDistanceAntimagic_def {V : Type*} (G : SimpleGraph V) (a d : ℕ) :
    IsADDistanceAntimagic G a d = (∃ f : V → ℕ, IsADDistanceAntimagicLabeling G a d f) := by rfl

@[simp, grind =] theorem isADDistanceAntimagic_iff {V : Type*} {G : SimpleGraph V} {a d : ℕ} :
    IsADDistanceAntimagic G a d ↔ ∃ f : V → ℕ, IsADDistanceAntimagicLabeling G a d f := by rfl

/-- Every `(a, d)`-distance antimagic graph admits a distance antimagic labeling. -/
theorem IsADDistanceAntimagic.admitsDAML {V : Type*} {G : SimpleGraph V} {a d : ℕ}
    (h : IsADDistanceAntimagic G a d) : AdmitsDAML G :=
  let ⟨f, hf⟩ := isADDistanceAntimagic_iff.mp h
  admitsDAML_iff.mpr ⟨f, (isADDistanceAntimagicLabeling_iff.mp hf).1⟩

/-! ### 2. `Fin n` Labeling Builders & Base Cases -/

/-- Any equivalence `e : V ≃ Fin n` defines a bijection `v ↦ (e v).val + 1` onto `{1, …, n}`,
yielding a distance antimagic labeling whenever its open-neighborhood weight function is injective.
-/
theorem isDistanceAntimagicLabeling_of_equiv_fin {V : Type*} {n : ℕ} (G : SimpleGraph V)
    (e : V ≃ Fin n) (hw : Function.Injective (distanceWeight G (fun v ↦ (e v).val + 1))) :
    IsDistanceAntimagicLabeling G (fun v ↦ (e v).val + 1) := by
  rw [isDistanceAntimagicLabeling_iff]
  refine ⟨Finite.of_equiv (Fin n) e.symm, ?_, hw⟩
  rw [Nat.card_congr e, Nat.card_fin]
  refine ⟨fun v _ ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt (e v).isLt⟩,
    fun u _ v _ huv ↦ e.injective (Fin.ext (Nat.succ.inj huv)), fun k hk ↦ ?_⟩
  rcases hk with ⟨hk1, hkn⟩
  refine ⟨e.symm ⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
  simp only [Equiv.apply_symm_apply]
  omega

/-- To prove `AdmitsDAML G`, it suffices to exhibit an equivalence `e : V ≃ Fin n` for which the
canonical `1`-indexed labeling `v ↦ (e v).val + 1` has injective vertex weights. -/
theorem admitsDAML_of_equiv_fin {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n)
    (hw : Function.Injective (distanceWeight G (fun v ↦ (e v).val + 1))) : AdmitsDAML G :=
  admitsDAML_iff.mpr ⟨_, isDistanceAntimagicLabeling_of_equiv_fin G e hw⟩

/-- A simple graph on `Fin n` admits a distance antimagic labeling whenever the standard labeling
`i ↦ i.val + 1` induces injective vertex weights. -/
theorem admitsDAML_fin_of_injective {n : ℕ} (G : SimpleGraph (Fin n))
    (hw : Function.Injective (distanceWeight G (fun i : Fin n ↦ i.val + 1))) : AdmitsDAML G :=
  admitsDAML_of_equiv_fin G (Equiv.refl (Fin n)) hw

/-- Criterion for `IsADDistanceAntimagic G a d` from an equivalence `e : V ≃ Fin n` whose
`1`-indexed labeling has injective weights with range `{a + i * d | 0 ≤ i < n}`. -/
theorem isADDistanceAntimagic_of_equiv_fin {V : Type*} {n a d : ℕ} (G : SimpleGraph V)
    (e : V ≃ Fin n) (hw : Function.Injective (distanceWeight G (fun v ↦ (e v).val + 1)))
    (hrange : Set.range (distanceWeight G (fun v ↦ (e v).val + 1)) =
      (fun i : ℕ ↦ a + i * d) '' Set.Iio n) :
    IsADDistanceAntimagic G a d := by
  rw [isADDistanceAntimagic_iff]
  refine ⟨_, isADDistanceAntimagicLabeling_iff.mpr
    ⟨isDistanceAntimagicLabeling_of_equiv_fin G e hw, ?_⟩⟩
  rwa [Nat.card_congr e, Nat.card_fin]

/-- Every simple graph on an empty vertex type admits a distance antimagic labeling. -/
theorem admitsDAML_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) : AdmitsDAML G :=
  admitsDAML_of_equiv_fin G (Equiv.equivOfIsEmpty V (Fin 0)) fun x ↦ isEmptyElim x

/-- Every simple graph on a subsingleton vertex type admits a distance antimagic labeling. -/
theorem admitsDAML_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    AdmitsDAML G := by
  by_cases h : Nonempty V
  · obtain ⟨v₀⟩ := h
    let e : V ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ v₀
        left_inv := fun v ↦ Subsingleton.elim v₀ v
        right_inv := fun i ↦ (Fin.eq_zero i).symm }
    exact admitsDAML_of_equiv_fin G e fun u v _ ↦ Subsingleton.elim u v
  · have : IsEmpty V := not_nonempty_iff.mp h
    exact admitsDAML_of_isEmpty G

/-! ### 3. Graph Isomorphism Invariance & Product/Complement Congruence -/

private lemma bijOn_neighborSet_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : Set.BijOn φ (G.neighborSet v) (H.neighborSet (φ v)) := by
  refine ⟨fun u hu ↦ φ.map_adj_iff.mpr hu, φ.injective.injOn, fun w hw ↦ ⟨φ.symm w, ?_, by simp⟩⟩
  exact φ.map_adj_iff.mp (by simpa using hw)

/-- Pulling a vertex labeling back along a graph isomorphism `φ : G ≃g H` transports
open-neighborhood weights via `distanceWeight G (f ∘ φ) v = distanceWeight H f (φ v)`. -/
theorem distanceWeight_comp_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (f : W → ℕ) (v : V) :
    distanceWeight G (f ∘ φ) v = distanceWeight H f (φ v) :=
  finsum_mem_eq_of_bijOn φ (bijOn_neighborSet_of_iso φ v) fun _ _ ↦ rfl

/-- Pulling back a vertex labeling along a graph isomorphism preserves and reflects
`IsDistanceAntimagicLabeling`. -/
theorem isDistanceAntimagicLabeling_comp_iso_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (f : W → ℕ) :
    IsDistanceAntimagicLabeling G (f ∘ φ) ↔ IsDistanceAntimagicLabeling H f := by
  rw [isDistanceAntimagicLabeling_def, isDistanceAntimagicLabeling_def,
    Nat.card_congr φ.toEquiv]
  have hw_eq : distanceWeight G (f ∘ φ) = distanceWeight H f ∘ φ :=
    funext (distanceWeight_comp_iso φ f)
  have hinj : Function.Injective (distanceWeight H f ∘ φ) ↔
      Function.Injective (distanceWeight H f) :=
    ⟨fun h x y hxy ↦ by
      obtain ⟨a, rfl⟩ := φ.surjective x
      obtain ⟨b, rfl⟩ := φ.surjective y
      exact congrArg φ (h hxy), fun h ↦ h.comp φ.injective⟩
  rw [hw_eq, hinj, φ.toEquiv.finite_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hbij ↦ ?_, fun hbij ↦ ?_⟩
  · have hf_eq : f = (f ∘ φ) ∘ φ.symm := by ext w; simp
    rw [hf_eq]
    exact hbij.comp φ.symm.bijective.bijOn_univ
  · exact hbij.comp φ.bijective.bijOn_univ

/-- Pulling back a vertex labeling along a graph isomorphism preserves and reflects
`IsADDistanceAntimagicLabeling`. -/
theorem isADDistanceAntimagicLabeling_comp_iso_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (a d : ℕ) (f : W → ℕ) :
    IsADDistanceAntimagicLabeling G a d (f ∘ φ) ↔ IsADDistanceAntimagicLabeling H a d f := by
  rw [isADDistanceAntimagicLabeling_def, isADDistanceAntimagicLabeling_def,
    isDistanceAntimagicLabeling_comp_iso_iff φ f, Nat.card_congr φ.toEquiv]
  have hw_eq : distanceWeight G (f ∘ φ) = distanceWeight H f ∘ φ :=
    funext (distanceWeight_comp_iso φ f)
  rw [hw_eq, φ.surjective.range_comp]

/-- Isomorphic simple graphs admit distance antimagic labelings simultaneously. -/
theorem admitsDAML_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    AdmitsDAML G ↔ AdmitsDAML H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := admitsDAML_iff.mp h
    have hcomp : (g ∘ φ.symm) ∘ φ = g := funext fun v ↦ congrArg g (φ.symm_apply_apply v)
    refine admitsDAML_iff.mpr ⟨g ∘ φ.symm, (isDistanceAntimagicLabeling_comp_iso_iff φ _).mp ?_⟩
    rwa [hcomp]
  · obtain ⟨f, hf⟩ := admitsDAML_iff.mp h
    exact admitsDAML_iff.mpr ⟨f ∘ φ, (isDistanceAntimagicLabeling_comp_iso_iff φ f).mpr hf⟩

/-- Isomorphic simple graphs are `(a, d)`-distance antimagic simultaneously. -/
theorem isADDistanceAntimagic_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (a d : ℕ) :
    IsADDistanceAntimagic G a d ↔ IsADDistanceAntimagic H a d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := isADDistanceAntimagic_iff.mp h
    have hcomp : (g ∘ φ.symm) ∘ φ = g := funext fun v ↦ congrArg g (φ.symm_apply_apply v)
    refine isADDistanceAntimagic_iff.mpr
      ⟨g ∘ φ.symm, (isADDistanceAntimagicLabeling_comp_iso_iff φ a d _).mp ?_⟩
    rwa [hcomp]
  · obtain ⟨f, hf⟩ := isADDistanceAntimagic_iff.mp h
    exact isADDistanceAntimagic_iff.mpr
      ⟨f ∘ φ, (isADDistanceAntimagicLabeling_comp_iso_iff φ a d f).mpr hf⟩

/-- Graph isomorphism on graph complements induced by `φ : G ≃g H`. -/
def isoComplCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' {x y} := by
    change Hᶜ.Adj (φ x) (φ y) ↔ Gᶜ.Adj x y
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, φ.injective.ne_iff, φ.map_adj_iff]

@[simp] theorem isoComplCongr_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : isoComplCongr φ v = φ v := by rfl

@[simp] theorem isoComplCongr_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (w : W) : (isoComplCongr φ).symm w = φ.symm w := by rfl

/-- Graph isomorphism on box (Cartesian) products induced by factorwise graph isomorphisms. -/
def isoBoxProdCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ ≃g G₂) (g : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' {x y} := by
    change (G₂ □ H₂).Adj (f x.1, g x.2) (f y.1, g y.2) ↔ (G₁ □ H₁).Adj x y
    simp only [SimpleGraph.boxProd_adj, f.map_adj_iff, g.map_adj_iff,
      f.injective.eq_iff, g.injective.eq_iff]

@[simp] theorem isoBoxProdCongr_apply {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : G₁ ≃g G₂) (g : H₁ ≃g H₂) (p : V₁ × W₁) :
    isoBoxProdCongr f g p = (f p.1, g p.2) := by rfl

@[simp] theorem isoBoxProdCongr_symm_apply {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : G₁ ≃g G₂) (g : H₁ ≃g H₂) (q : V₂ × W₂) :
    (isoBoxProdCongr f g).symm q = (f.symm q.1, g.symm q.2) := by rfl

/-- Graph isomorphism on indexed disjoint unions induced by fiberwise graph isomorphisms. -/
def isoDisjointUnionCongr {ι : Type*} {V W : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {H : ∀ i, SimpleGraph (W i)} (φ : ∀ i, G i ≃g H i) :
    SimpleGraph.disjointUnion G ≃g SimpleGraph.disjointUnion H where
  toFun x := ⟨x.1, φ x.1 x.2⟩
  invFun y := ⟨y.1, (φ y.1).symm y.2⟩
  left_inv x := by rcases x with ⟨i, u⟩; simp
  right_inv y := by rcases y with ⟨i, w⟩; simp
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    change (SimpleGraph.disjointUnion H).Adj ⟨i, φ i u⟩ ⟨j, φ j v⟩ ↔
      (SimpleGraph.disjointUnion G).Adj ⟨i, u⟩ ⟨j, v⟩
    simp only [SimpleGraph.disjointUnion_adj]
    refine ⟨fun ⟨hij, hadj⟩ ↦ ?_, fun ⟨hij, hadj⟩ ↦ ?_⟩
    · subst hij; exact ⟨rfl, (φ i).map_adj_iff.mp hadj⟩
    · subst hij; exact ⟨rfl, (φ i).map_adj_iff.mpr hadj⟩

@[simp] theorem isoDisjointUnionCongr_apply {ι : Type*} {V W : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)}
    (φ : ∀ i, G i ≃g H i) (x : Σ i, V i) :
    isoDisjointUnionCongr φ x = ⟨x.1, φ x.1 x.2⟩ := by rfl

@[simp] theorem isoDisjointUnionCongr_symm_apply {ι : Type*} {V W : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ i, SimpleGraph (W i)}
    (φ : ∀ i, G i ≃g H i) (y : Σ i, W i) :
    (isoDisjointUnionCongr φ).symm y = ⟨y.1, (φ y.1).symm y.2⟩ := by rfl

/-! ### 4. Open-Neighborhood Twin Obstructions & Disjoint-Union / Join Helpers -/

/-- Necessary condition for distance antimagic labelings: distinct vertices must have distinct open
neighborhoods. -/
theorem IsDistanceAntimagicLabeling.neighborSet_ne_of_ne {V : Type*} {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsDistanceAntimagicLabeling G f) {u v : V} (huv : u ≠ v) :
    G.neighborSet u ≠ G.neighborSet v :=
  fun hN ↦ huv (hf.2.2 (by simp only [distanceWeight_def, hN]))

/-- Necessary condition for `AdmitsDAML G`: distinct vertices must have distinct open neighborhoods.
-/
theorem AdmitsDAML.neighborSet_ne_of_ne {V : Type*} {G : SimpleGraph V} (hG : AdmitsDAML G)
    {u v : V} (huv : u ≠ v) : G.neighborSet u ≠ G.neighborSet v :=
  let ⟨_, hf⟩ := hG
  hf.neighborSet_ne_of_ne huv

/-- Open-neighborhood twin obstruction: if `G` has distinct vertices `u ≠ v` with equal open
neighborhoods `G.neighborSet u = G.neighborSet v`, then `G` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_of_exists_ne_neighborSet_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v) : ¬ AdmitsDAML G :=
  fun hG ↦ hG.neighborSet_ne_of_ne huv hN

/-- Open neighborhood of a left summand vertex `Sum.inl u` in `G.join H`. -/
theorem neighborSet_join_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G.join H).neighborSet (Sum.inl u) = Sum.inl '' G.neighborSet u ∪ Set.range Sum.inr := by
  ext (x | w) <;> simp

/-- Open neighborhood of a right summand vertex `Sum.inr w` in `G.join H`. -/
theorem neighborSet_join_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G.join H).neighborSet (Sum.inr w) = Set.range Sum.inl ∪ Sum.inr '' H.neighborSet w := by
  ext (u | y) <;> simp

/-- If `G` contains distinct vertices with identical open neighborhoods, then `G.join H` does not
admit a distance antimagic labeling for any simple graph `H`. -/
theorem not_admitsDAML_join_left_of_exists_ne_neighborSet_eq {V W : Type*} {G : SimpleGraph V}
    (H : SimpleGraph W) {u v : V} (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v) :
    ¬ AdmitsDAML (G.join H) := by
  refine not_admitsDAML_of_exists_ne_neighborSet_eq (u := Sum.inl u) (v := Sum.inl v)
    (fun h ↦ huv (Sum.inl.inj h)) ?_
  rw [neighborSet_join_inl, neighborSet_join_inl, hN]

/-- If `H` contains distinct vertices with identical open neighborhoods, then `G.join H` does not
admit a distance antimagic labeling for any simple graph `G`. -/
theorem not_admitsDAML_join_right_of_exists_ne_neighborSet_eq {V W : Type*} (G : SimpleGraph V)
    {H : SimpleGraph W} {u v : W} (huv : u ≠ v) (hN : H.neighborSet u = H.neighborSet v) :
    ¬ AdmitsDAML (G.join H) := by
  refine not_admitsDAML_of_exists_ne_neighborSet_eq (u := Sum.inr u) (v := Sum.inr v)
    (fun h ↦ huv (Sum.inr.inj h)) ?_
  rw [neighborSet_join_inr, neighborSet_join_inr, hN]

private lemma exists_ne_neighborSet_eq_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (ψ : G ≃g H) :
    (∃ u v : V, u ≠ v ∧ G.neighborSet u = G.neighborSet v) →
      (∃ u v : W, u ≠ v ∧ H.neighborSet u = H.neighborSet v) := by
  rintro ⟨u, v, huv, hN⟩
  refine ⟨ψ u, ψ v, ψ.injective.ne huv, ?_⟩
  rw [← (bijOn_neighborSet_of_iso ψ u).image_eq, ← (bijOn_neighborSet_of_iso ψ v).image_eq, hN]

/-- Graph isomorphisms preserve and reflect the existence of distinct open-neighborhood twins. -/
theorem exists_ne_neighborSet_eq_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    (∃ u v : V, u ≠ v ∧ G.neighborSet u = G.neighborSet v) ↔
      (∃ u v : W, u ≠ v ∧ H.neighborSet u = H.neighborSet v) :=
  ⟨exists_ne_neighborSet_eq_of_iso φ, exists_ne_neighborSet_eq_of_iso φ.symm⟩

/-- Over a `Unique` index type `ι`, the indexed disjoint union of `G` is canonically isomorphic to
`G`. -/
def disjointUnionUniqueIso {ι V : Type*} [Unique ι] (G : SimpleGraph V) :
    (SimpleGraph.disjointUnion fun _ : ι ↦ G) ≃g G where
  toFun x := x.2
  invFun v := ⟨default, v⟩
  left_inv x := by rcases x with ⟨i, v⟩; cases Unique.eq_default i; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    cases Unique.eq_default i; cases Unique.eq_default j
    change G.Adj u v ↔ (SimpleGraph.disjointUnion fun _ : ι ↦ G).Adj ⟨default, u⟩ ⟨default, v⟩
    exact (SimpleGraph.disjointUnion_adj_mk_mk (fun _ : ι ↦ G) default u v).symm

@[simp] theorem disjointUnionUniqueIso_apply {ι V : Type*} [Unique ι] (G : SimpleGraph V)
    (x : Σ _ : ι, V) : disjointUnionUniqueIso G x = x.2 := by rfl

@[simp] theorem disjointUnionUniqueIso_symm_apply {ι V : Type*} [Unique ι] (G : SimpleGraph V)
    (v : V) : (disjointUnionUniqueIso G).symm v = ⟨(default : ι), v⟩ := by rfl

/-- The disjoint union of `m` copies of `G` indexed by `Fin m` is canonically isomorphic to the box
product `(⊥ : SimpleGraph (Fin m)) □ G`. -/
def disjointUnionFinIsoBoxProd {m : ℕ} {V : Type*} (G : SimpleGraph V) :
    (SimpleGraph.disjointUnion fun _ : Fin m ↦ G) ≃g (⊥ : SimpleGraph (Fin m)) □ G where
  toFun x := (x.1, x.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    change ((⊥ : SimpleGraph (Fin m)) □ G).Adj (i, u) (j, v) ↔
      (SimpleGraph.disjointUnion fun _ : Fin m ↦ G).Adj ⟨i, u⟩ ⟨j, v⟩
    simp only [SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and, false_or,
      SimpleGraph.disjointUnion_adj]
    exact ⟨fun ⟨hadj, hij⟩ ↦ by subst hij; exact ⟨rfl, hadj⟩,
      fun ⟨hij, hadj⟩ ↦ by subst hij; exact ⟨hadj, rfl⟩⟩

@[simp] theorem disjointUnionFinIsoBoxProd_apply {m : ℕ} {V : Type*} (G : SimpleGraph V)
    (x : Σ _ : Fin m, V) : disjointUnionFinIsoBoxProd G x = (x.1, x.2) := by rfl

@[simp] theorem disjointUnionFinIsoBoxProd_symm_apply {m : ℕ} {V : Type*} (G : SimpleGraph V)
    (p : Fin m × V) : (disjointUnionFinIsoBoxProd G).symm p = ⟨p.1, p.2⟩ := by rfl

/-- The open neighborhood of `⟨i, u⟩` in an indexed disjoint union `SimpleGraph.disjointUnion G`
is the image of `(G i).neighborSet u` in the `i`-th fiber. -/
theorem neighborSet_disjointUnion_mk {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (i : ι) (u : W i) :
    (SimpleGraph.disjointUnion G).neighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).neighborSet u := by
  ext ⟨j, v⟩
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.disjointUnion_adj, Set.mem_image]
  constructor
  · rintro ⟨h, hadj⟩
    subst h
    exact ⟨v, hadj, rfl⟩
  · rintro ⟨w, hw, heq⟩
    cases heq
    exact ⟨rfl, hw⟩

/-- Every left-part vertex of `completeBipartiteGraph A B` has open neighborhood
`Set.range Sum.inr`. -/
theorem neighborSet_completeBipartiteGraph_inl {A B : Type*} (a : A) :
    (completeBipartiteGraph A B).neighborSet (Sum.inl a) = Set.range Sum.inr := by
  ext (x | y) <;> simp

/-- Every right-part vertex of `completeBipartiteGraph A B` has open neighborhood
`Set.range Sum.inl`. -/
theorem neighborSet_completeBipartiteGraph_inr {A B : Type*} (b : B) :
    (completeBipartiteGraph A B).neighborSet (Sum.inr b) = Set.range Sum.inl := by
  ext (x | y) <;> simp

/-! ### 5. Zero-Divisor Graph Building Blocks & Concrete Examples -/

/-- The nonzero zero divisors of `ZMod 4` form the singleton `{2}`. -/
theorem nonZeroZeroDivisors_zmod_four :
    Ring.nonZeroZeroDivisors (ZMod 4) = ({2} : Set (ZMod 4)) := by
  ext x
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, Set.mem_singleton_iff]
  revert x; decide

/-- The nonzero zero divisors of `ZMod 6` are `{2, 3, 4}`. -/
theorem nonZeroZeroDivisors_zmod_six :
    Ring.nonZeroZeroDivisors (ZMod 6) = ({2, 3, 4} : Set (ZMod 6)) := by
  ext x
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- The nonzero zero divisors of `ZMod 9` are `{3, 6}`. -/
theorem nonZeroZeroDivisors_zmod_nine :
    Ring.nonZeroZeroDivisors (ZMod 9) = ({3, 6} : Set (ZMod 9)) := by
  ext x
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- The vertex set of `Γ(ℤ₁₀)` consists of `{2, 4, 6, 8, 5}`. -/
theorem nonZeroZeroDivisors_zmod_ten :
    Ring.nonZeroZeroDivisors (ZMod 10) = ({2, 4, 6, 8, 5} : Set (ZMod 10)) := by
  ext x
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Two vertices of `Γ(ℤ₁₀)` are adjacent if and only if one belongs to `{2, 4, 6, 8}` and the
other equals `5`. -/
theorem zeroDivisorGraph_zmod_ten_adj_iff (u v : Ring.nonZeroZeroDivisors (ZMod 10)) :
    (SimpleGraph.zeroDivisorGraph (ZMod 10)).Adj u v ↔
      (u.1 ∈ ({2, 4, 6, 8} : Set (ZMod 10)) ∧ v.1 = 5) ∨
        (u.1 = 5 ∧ v.1 ∈ ({2, 4, 6, 8} : Set (ZMod 10))) := by
  rcases u with ⟨x, hx⟩
  rcases v with ⟨y, hy⟩
  rw [nonZeroZeroDivisors_zmod_ten] at hx hy
  rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit graph isomorphism `Γ(ℤ₁₀) ≃g K_{4, 1}`. -/
def zeroDivisorGraphZModTenIso :
    SimpleGraph.zeroDivisorGraph (ZMod 10) ≃g completeBipartiteGraph (Fin 4) (Fin 1) :=
  SimpleGraph.zeroDivisorGraphSemiprimeIso (p := 2) (q := 5) Nat.prime_two
    (by decide) (by decide)

@[simp] theorem zeroDivisorGraphZModTenIso_symm_inl (i : Fin 4) :
    (zeroDivisorGraphZModTenIso.symm (Sum.inl i) : ZMod 10) = (2 * (i.val + 1) : ℕ) := by
  unfold zeroDivisorGraphZModTenIso
  exact SimpleGraph.zeroDivisorGraphSemiprimeIso_symm_inl
    (p := 2) (q := 5) Nat.prime_two (by decide) (by decide) i

@[simp] theorem zeroDivisorGraphZModTenIso_symm_inr (j : Fin 1) :
    (zeroDivisorGraphZModTenIso.symm (Sum.inr j) : ZMod 10) = (5 * (j.val + 1) : ℕ) := by
  unfold zeroDivisorGraphZModTenIso
  exact SimpleGraph.zeroDivisorGraphSemiprimeIso_symm_inr
    (p := 2) (q := 5) Nat.prime_two (by decide) (by decide) j

/-- The vertex set of `Γ(ℤ₁₅)` consists of `{3, 6, 9, 12, 5, 10}`. -/
theorem nonZeroZeroDivisors_zmod_fifteen :
    Ring.nonZeroZeroDivisors (ZMod 15) = ({3, 6, 9, 12, 5, 10} : Set (ZMod 15)) := by
  ext x
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Two vertices of `Γ(ℤ₁₅)` are adjacent if and only if one belongs to `{3, 6, 9, 12}` and the
other belongs to `{5, 10}`. -/
theorem zeroDivisorGraph_zmod_fifteen_adj_iff (u v : Ring.nonZeroZeroDivisors (ZMod 15)) :
    (SimpleGraph.zeroDivisorGraph (ZMod 15)).Adj u v ↔
      (u.1 ∈ ({3, 6, 9, 12} : Set (ZMod 15)) ∧ v.1 ∈ ({5, 10} : Set (ZMod 15))) ∨
        (u.1 ∈ ({5, 10} : Set (ZMod 15)) ∧ v.1 ∈ ({3, 6, 9, 12} : Set (ZMod 15))) := by
  rcases u with ⟨x, hx⟩
  rcases v with ⟨y, hy⟩
  rw [nonZeroZeroDivisors_zmod_fifteen] at hx hy
  rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit graph isomorphism `Γ(ℤ₁₅) ≃g K_{4, 2}`. -/
def zeroDivisorGraphZModFifteenIso :
    SimpleGraph.zeroDivisorGraph (ZMod 15) ≃g completeBipartiteGraph (Fin 4) (Fin 2) :=
  SimpleGraph.zeroDivisorGraphSemiprimeIso (p := 3) (q := 5) Nat.prime_three
    (by decide) (by decide)

@[simp] theorem zeroDivisorGraphZModFifteenIso_symm_inl (i : Fin 4) :
    (zeroDivisorGraphZModFifteenIso.symm (Sum.inl i) : ZMod 15) = (3 * (i.val + 1) : ℕ) := by
  unfold zeroDivisorGraphZModFifteenIso
  exact SimpleGraph.zeroDivisorGraphSemiprimeIso_symm_inl
    (p := 3) (q := 5) Nat.prime_three (by decide) (by decide) i

@[simp] theorem zeroDivisorGraphZModFifteenIso_symm_inr (j : Fin 2) :
    (zeroDivisorGraphZModFifteenIso.symm (Sum.inr j) : ZMod 15) = (5 * (j.val + 1) : ℕ) := by
  unfold zeroDivisorGraphZModFifteenIso
  exact SimpleGraph.zeroDivisorGraphSemiprimeIso_symm_inr
    (p := 3) (q := 5) Nat.prime_three (by decide) (by decide) j

/-- Explicit graph isomorphism `Γ(ℤ₄) ≃g (⊥ : SimpleGraph (Fin 1))` identifying the unique nonzero
zero divisor `2 : ZMod 4` with `0 : Fin 1`. -/
def zeroDivisorGraphZModFourIso :
    SimpleGraph.zeroDivisorGraph (ZMod 4) ≃g (⊥ : SimpleGraph (Fin 1)) where
  toFun _ := 0
  invFun _ := ⟨2, by rw [nonZeroZeroDivisors_zmod_four]; simp⟩
  left_inv x := by
    have hx : (x : ZMod 4) = 2 := by simpa [nonZeroZeroDivisors_zmod_four] using x.2
    exact Subtype.ext hx.symm
  right_inv i := (Fin.eq_zero i).symm
  map_rel_iff' {x y} := by
    have hx : (x : ZMod 4) = 2 := by simpa [nonZeroZeroDivisors_zmod_four] using x.2
    have hy : (y : ZMod 4) = 2 := by simpa [nonZeroZeroDivisors_zmod_four] using y.2
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy
    simp

@[simp] theorem zeroDivisorGraphZModFourIso_apply (x : Ring.nonZeroZeroDivisors (ZMod 4)) :
    zeroDivisorGraphZModFourIso x = 0 := by rfl

@[simp] theorem zeroDivisorGraphZModFourIso_symm_apply (i : Fin 1) :
    (zeroDivisorGraphZModFourIso.symm i : ZMod 4) = 2 := by rfl

/-- Explicit graph isomorphism `Γ(ℤ₆) ≃g SimpleGraph.pathGraph 3` sending `2 ↦ 0`, `3 ↦ 1`,
`4 ↦ 2` along the path `2 - 3 - 4`. -/
def zeroDivisorGraphZModSixIso :
    SimpleGraph.zeroDivisorGraph (ZMod 6) ≃g SimpleGraph.pathGraph 3 where
  toFun x := ⟨x.1.val - 2, by
    have hx : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := by
      simpa [nonZeroZeroDivisors_zmod_six] using x.2
    rcases hx with h | h | h <;> rw [h] <;> decide⟩
  invFun i := ⟨((i.val + 2 : ℕ) : ZMod 6), by
    rw [nonZeroZeroDivisors_zmod_six]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> simp⟩
  left_inv x := by
    rcases x with ⟨v, hv⟩
    have hv' : v = 2 ∨ v = 3 ∨ v = 4 := by simpa [nonZeroZeroDivisors_zmod_six] using hv
    ext1
    change (((v.val - 2 + 2 : ℕ) : ZMod 6)) = v
    rcases hv' with rfl | rfl | rfl <;> decide
  right_inv i := by
    ext1
    change (((i.val + 2 : ℕ) : ZMod 6)).val - 2 = i.val
    fin_cases i <;> decide
  map_rel_iff' {x y} := by
    have hx : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := by
      simpa [nonZeroZeroDivisors_zmod_six] using x.2
    have hy : y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4 := by
      simpa [nonZeroZeroDivisors_zmod_six] using y.2
    change (SimpleGraph.pathGraph 3).Adj ⟨x.1.val - 2, _⟩ ⟨y.1.val - 2, _⟩ ↔
      (SimpleGraph.zeroDivisorGraph (ZMod 6)).Adj x y
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
    dsimp only
    rcases hx with hx' | hx' | hx' <;> rcases hy with hy' | hy' | hy' <;>
      rw [hx', hy'] <;> decide

@[simp] theorem zeroDivisorGraphZModSixIso_apply_val (x : Ring.nonZeroZeroDivisors (ZMod 6)) :
    (zeroDivisorGraphZModSixIso x).val = x.1.val - 2 := by rfl

@[simp] theorem zeroDivisorGraphZModSixIso_symm_zero :
    (zeroDivisorGraphZModSixIso.symm 0 : ZMod 6) = 2 := by
  unfold zeroDivisorGraphZModSixIso; decide

@[simp] theorem zeroDivisorGraphZModSixIso_symm_one :
    (zeroDivisorGraphZModSixIso.symm 1 : ZMod 6) = 3 := by
  unfold zeroDivisorGraphZModSixIso; decide

@[simp] theorem zeroDivisorGraphZModSixIso_symm_two :
    (zeroDivisorGraphZModSixIso.symm 2 : ZMod 6) = 4 := by
  unfold zeroDivisorGraphZModSixIso; decide

theorem zeroDivisorGraphZModSixIso_symm_apply (i : Fin 3) :
    (zeroDivisorGraphZModSixIso.symm i : ZMod 6) = (i.val + 2 : ℕ) := by rfl

private lemma prime_sq_mul_mem {m : ℕ} (hm : m.Prime) (i : Fin (m - 1)) :
    ((m * (i.val + 1) : ℕ) : ZMod (m ^ 2)) ∈ Ring.nonZeroZeroDivisors (ZMod (m ^ 2)) := by
  have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm.ne_zero⟩
  have hi_lt : i.val + 1 < m := by have := hm.two_le; omega
  have hlt : m * (i.val + 1) < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hi_lt hm.pos
  have hcop : (i.val + 1).Coprime m :=
    (hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi_lt)).symm
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt, sq, Nat.gcd_mul_left,
    hcop.gcd_eq_one, mul_one]
  exact ⟨hm.one_lt, by have := hm.two_le; nlinarith⟩

private lemma prime_dvd_of_mem_nonZeroZeroDivisors_sq {m : ℕ} (hm : m.Prime)
    (x : Ring.nonZeroZeroDivisors (ZMod (m ^ 2))) : m ∣ x.1.val := by
  have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm.ne_zero⟩
  obtain ⟨hd, hd1, hdlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  obtain ⟨k, hk_le, hgcd⟩ := (Nat.dvd_prime_pow hm).mp hd
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · rw [pow_zero] at hgcd; omega
  · rw [pow_one] at hgcd
    calc m = Nat.gcd x.1.val (m ^ 2) := hgcd.symm
      _ ∣ x.1.val := Nat.gcd_dvd_left _ _
  · omega

/-- For any prime `m`, the zero-divisor graph `Γ(ℤ_{m²})` is canonically isomorphic to the complete
graph `SimpleGraph.completeGraph (Fin (m - 1))` via `i ↦ m * (i + 1)`. -/
def zeroDivisorGraphZModPrimeSqIso {m : ℕ} (hm : m.Prime) :
    SimpleGraph.zeroDivisorGraph (ZMod (m ^ 2)) ≃g SimpleGraph.completeGraph (Fin (m - 1)) where
  toFun x := ⟨x.1.val / m - 1, by
    have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm.ne_zero⟩
    have hx0 : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
    have hmx := prime_dvd_of_mem_nonZeroZeroDivisors_sq hm x
    have hpos := Nat.div_pos (Nat.le_of_dvd hx0 hmx) hm.pos
    have hlt := Nat.div_lt_of_lt_mul (show x.1.val < m * m from sq m ▸ ZMod.val_lt x.1)
    omega⟩
  invFun i := ⟨((m * (i.val + 1) : ℕ) : ZMod (m ^ 2)), prime_sq_mul_mem hm i⟩
  left_inv x := by
    have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm.ne_zero⟩
    have hx0 : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
    have hmx := prime_dvd_of_mem_nonZeroZeroDivisors_sq hm x
    ext1
    change ((m * (x.1.val / m - 1 + 1) : ℕ) : ZMod (m ^ 2)) = x.1
    rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd hx0 hmx) hm.pos),
      Nat.mul_div_cancel' hmx, ZMod.natCast_zmod_val]
  right_inv i := by
    have hi_lt : i.val + 1 < m := by have := hm.two_le; omega
    have hlt : m * (i.val + 1) < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hi_lt hm.pos
    ext1
    change ((m * (i.val + 1) : ℕ) : ZMod (m ^ 2)).val / m - 1 = i.val
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hm.pos]
    omega
  map_rel_iff' {x y} := by
    have : NeZero (m ^ 2) := ⟨pow_ne_zero 2 hm.ne_zero⟩
    have hx0 : 0 < x.1.val := Nat.pos_of_ne_zero fun h ↦ x.2.1 ((ZMod.val_eq_zero x.1).mp h)
    have hy0 : 0 < y.1.val := Nat.pos_of_ne_zero fun h ↦ y.2.1 ((ZMod.val_eq_zero y.1).mp h)
    obtain ⟨a, ha⟩ := prime_dvd_of_mem_nonZeroZeroDivisors_sq hm x
    obtain ⟨b, hb⟩ := prime_dvd_of_mem_nonZeroZeroDivisors_sq hm y
    change (SimpleGraph.completeGraph (Fin (m - 1))).Adj ⟨x.1.val / m - 1, _⟩ ⟨y.1.val / m - 1, _⟩ ↔
      (SimpleGraph.zeroDivisorGraph (ZMod (m ^ 2))).Adj x y
    rw [SimpleGraph.top_adj, SimpleGraph.zeroDivisorGraph_adj]
    refine ⟨fun hne ↦ ⟨fun hxy ↦ hne (by subst hxy; rfl), ?_⟩, fun ⟨hxy, _⟩ hfeq ↦ hxy ?_⟩
    · have hcast : x.1 * y.1 = ((x.1.val * y.1.val : ℕ) : ZMod (m ^ 2)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.natCast_eq_zero_iff, ha, hb]
      exact ⟨a * b, by ring⟩
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ha; omega
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb; omega
      have hv := congrArg Fin.val hfeq
      dsimp only at hv
      rw [ha, hb, Nat.mul_div_right a hm.pos, Nat.mul_div_right b hm.pos] at hv
      have hab : a = b := by omega
      ext1
      rw [← ZMod.natCast_zmod_val x.1, ← ZMod.natCast_zmod_val y.1, ha, hb, hab]

@[simp] theorem zeroDivisorGraphZModPrimeSqIso_apply_val {m : ℕ} (hm : m.Prime)
    (x : Ring.nonZeroZeroDivisors (ZMod (m ^ 2))) :
    (zeroDivisorGraphZModPrimeSqIso hm x).val = x.1.val / m - 1 := by rfl

@[simp] theorem zeroDivisorGraphZModPrimeSqIso_symm_apply {m : ℕ} (hm : m.Prime)
    (i : Fin (m - 1)) :
    ((zeroDivisorGraphZModPrimeSqIso hm).symm i : ZMod (m ^ 2)) = (m * (i.val + 1) : ℕ) := by rfl

/-- Explicit graph isomorphism `Γ(ℤ₉) ≃g SimpleGraph.completeGraph (Fin 2)` sending `3 ↦ 0` and
`6 ↦ 1`. -/
def zeroDivisorGraphZModNineIso :
    SimpleGraph.zeroDivisorGraph (ZMod 9) ≃g SimpleGraph.completeGraph (Fin 2) :=
  zeroDivisorGraphZModPrimeSqIso Nat.prime_three

@[simp] theorem zeroDivisorGraphZModNineIso_apply_val (x : Ring.nonZeroZeroDivisors (ZMod 9)) :
    (zeroDivisorGraphZModNineIso x).val = x.1.val / 3 - 1 := by
  unfold zeroDivisorGraphZModNineIso; rfl

@[simp] theorem zeroDivisorGraphZModNineIso_symm_zero :
    (zeroDivisorGraphZModNineIso.symm 0 : ZMod 9) = 3 := by
  unfold zeroDivisorGraphZModNineIso
  rw [zeroDivisorGraphZModPrimeSqIso_symm_apply]
  decide

@[simp] theorem zeroDivisorGraphZModNineIso_symm_one :
    (zeroDivisorGraphZModNineIso.symm 1 : ZMod 9) = 6 := by
  unfold zeroDivisorGraphZModNineIso
  rw [zeroDivisorGraphZModPrimeSqIso_symm_apply]
  decide

theorem zeroDivisorGraphZModNineIso_symm_apply (i : Fin 2) :
    (zeroDivisorGraphZModNineIso.symm i : ZMod 9) = (3 * (i.val + 1) : ℕ) := by
  unfold zeroDivisorGraphZModNineIso
  exact zeroDivisorGraphZModPrimeSqIso_symm_apply Nat.prime_three i

/-- Explicit graph isomorphism `Γ(ℤ₉) ≃g SimpleGraph.pathGraph 2` sending `3 ↦ 0` and `6 ↦ 1`. -/
def zeroDivisorGraphZModNineIsoPath :
    SimpleGraph.zeroDivisorGraph (ZMod 9) ≃g SimpleGraph.pathGraph 2 where
  toEquiv := zeroDivisorGraphZModNineIso.toEquiv
  map_rel_iff' := by
    rw [SimpleGraph.pathGraph_two_eq_top]
    exact zeroDivisorGraphZModNineIso.map_rel_iff'

@[simp] theorem zeroDivisorGraphZModNineIsoPath_apply_val
    (x : Ring.nonZeroZeroDivisors (ZMod 9)) :
    (zeroDivisorGraphZModNineIsoPath x).val = x.1.val / 3 - 1 := by rfl

@[simp] theorem zeroDivisorGraphZModNineIsoPath_symm_zero :
    (zeroDivisorGraphZModNineIsoPath.symm 0 : ZMod 9) = 3 := by
  unfold zeroDivisorGraphZModNineIsoPath
  exact zeroDivisorGraphZModNineIso_symm_zero

@[simp] theorem zeroDivisorGraphZModNineIsoPath_symm_one :
    (zeroDivisorGraphZModNineIsoPath.symm 1 : ZMod 9) = 6 := by
  unfold zeroDivisorGraphZModNineIsoPath
  exact zeroDivisorGraphZModNineIso_symm_one

theorem zeroDivisorGraphZModNineIsoPath_symm_apply (i : Fin 2) :
    (zeroDivisorGraphZModNineIsoPath.symm i : ZMod 9) = (3 * (i.val + 1) : ℕ) := by
  unfold zeroDivisorGraphZModNineIsoPath
  exact zeroDivisorGraphZModNineIso_symm_apply i

end Papers.arxiv_2407_08211
