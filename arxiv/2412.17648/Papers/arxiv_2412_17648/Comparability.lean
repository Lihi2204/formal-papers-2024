module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary and K. V. Krishna,
"Characterization of Word-Representable Graphs using Modular Decomposition",
arXiv:2412.17648v1, https://arxiv.org/abs/2412.17648v1. Original paper copyright (c) 2024
Tithi Dwary and K. V. Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2412_17648/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Order.Extension.LinearExtension

/-!
# Comparability Graphs, Finite Poset Realizers, and Modular Characterization

This module develops transitive orientations, comparability graphs, finite poset realizers and
Dushnik--Miller order dimension, the structural characterization of comparability graphs under
Gallai graph substitution and modular partitions, and concrete comparability benchmarks on finite
cycles and their complements for the formalization of Dwary and Krishna (`arXiv:2412.17648v1`).

## Main declarations

* **Transitive orientations and comparability graphs**:
  `Papers.arxiv_2412_17648.IsTransitiveOrientation`,
  `Papers.arxiv_2412_17648.IsTransitiveOrientation.toPartialOrder`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_iff_exists_partialOrder`,
  `Papers.arxiv_2412_17648.Embedding.isComparabilityGraph`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph.induce`,
  `Papers.arxiv_2412_17648.Iso.isComparabilityGraph_iff`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_bot`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_top`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_of_subsingleton`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_sum_iff`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_join_iff`.
* **Hiraguchi incomparable-pair extensions, linear extension realizers, and order dimension**:
  `Papers.arxiv_2412_17648.Order.exists_partialOrder_le_and_ge_of_not_le`,
  `Papers.arxiv_2412_17648.Order.exists_isLinearExtension_lt_of_not_le`,
  `Papers.arxiv_2412_17648.Order.IsLinearExtensionList`,
  `Papers.arxiv_2412_17648.Order.IsLinearExtensionList.lt_iff`,
  `Papers.arxiv_2412_17648.Order.exists_isLinearExtensionList`,
  `Papers.arxiv_2412_17648.Order.orderDimension`,
  `Papers.arxiv_2412_17648.Order.exists_isLinearExtensionList_length_eq_orderDimension`,
  `Papers.arxiv_2412_17648.Order.one_le_orderDimension`,
  `Papers.arxiv_2412_17648.Order.orderDimension_of_linearOrder`,
  `Papers.arxiv_2412_17648.OrderIso.orderDimension_eq`.
* **Modular decomposition of comparability graphs**:
  `Papers.arxiv_2412_17648.isComparabilityGraph_subst_of_all`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_subst_iff`,
  `Papers.arxiv_2412_17648.IsModularPartition.isComparabilityGraph_iff`.
* **Cycle comparability benchmarks**:
  `Papers.arxiv_2412_17648.not_isComparabilityGraph_cycleGraph_five`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_cycleGraph_six`,
  `Papers.arxiv_2412_17648.not_isComparabilityGraph_compl_cycleGraph_six`.

## Source correspondence

* Section 1 preliminaries (`arXiv:2412.17648v1`, transitive orientations, comparability graphs,
  associated posets $P_G$, and order dimension $\dim(P_G)$):
  `Papers.arxiv_2412_17648.IsTransitiveOrientation`,
  `Papers.arxiv_2412_17648.IsComparabilityGraph`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_iff_exists_partialOrder`,
  `Papers.arxiv_2412_17648.Order.IsLinearExtensionList`,
  `Papers.arxiv_2412_17648.Order.exists_isLinearExtensionList`,
  `Papers.arxiv_2412_17648.Order.orderDimension`.
* Theorem 1 (`arXiv:2412.17648v1`, Golumbic--M\"ohring modular characterization of
  comparability graphs): `Papers.arxiv_2412_17648.isComparabilityGraph_subst_of_all`,
  `Papers.arxiv_2412_17648.IsModularPartition.isComparabilityGraph_iff`.
* Section 2 examples (`arXiv:2412.17648v1`, $C_5$ vs. $C_6$ comparability):
  `Papers.arxiv_2412_17648.not_isComparabilityGraph_cycleGraph_five`,
  `Papers.arxiv_2412_17648.isComparabilityGraph_cycleGraph_six`,
  `Papers.arxiv_2412_17648.not_isComparabilityGraph_compl_cycleGraph_six`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17648

open SimpleGraph

/-! ### 1. Transitive orientations and comparability graphs -/

section TransitiveOrientation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A binary relation `r : V → V → Prop` is a *transitive orientation* of `G : SimpleGraph V` if
every undirected edge of `G` is oriented in at least one direction, no pair is oriented in both
directions, and `r` is transitive. -/
def IsTransitiveOrientation (G : SimpleGraph V) (r : V → V → Prop) : Prop :=
  (∀ a b : V, G.Adj a b ↔ r a b ∨ r b a) ∧
    (∀ a b : V, r a b → ¬ r b a) ∧
    ∀ a b c : V, r a b → r b c → r a c

/-- Definitional unfolding of `IsTransitiveOrientation`. -/
theorem isTransitiveOrientation_def (G : SimpleGraph V) (r : V → V → Prop) :
    IsTransitiveOrientation G r =
      ((∀ a b : V, G.Adj a b ↔ r a b ∨ r b a) ∧
        (∀ a b : V, r a b → ¬ r b a) ∧
        ∀ a b c : V, r a b → r b c → r a c) := rfl

/-- Equivalence unfolding `IsTransitiveOrientation`. -/
@[grind =] theorem isTransitiveOrientation_iff {r : V → V → Prop} :
    IsTransitiveOrientation G r ↔
      (∀ a b : V, G.Adj a b ↔ r a b ∨ r b a) ∧
        (∀ a b : V, r a b → ¬ r b a) ∧
        ∀ a b c : V, r a b → r b c → r a c := Iff.rfl

/-- Under a transitive orientation `r` of `G`, vertices `a` and `b` are adjacent iff `r a b` or
`r b a`. -/
theorem IsTransitiveOrientation.adj_iff {r : V → V → Prop} (hr : IsTransitiveOrientation G r)
    {a b : V} : G.Adj a b ↔ r a b ∨ r b a := hr.1 a b

/-- A transitive orientation is asymmetric: `r a b` precludes `r b a`. -/
theorem IsTransitiveOrientation.asymm {r : V → V → Prop} (hr : IsTransitiveOrientation G r)
    {a b : V} (hab : r a b) : ¬ r b a := hr.2.1 a b hab

/-- A transitive orientation is irreflexive. -/
theorem IsTransitiveOrientation.irrefl {r : V → V → Prop} (hr : IsTransitiveOrientation G r)
    (a : V) : ¬ r a a :=
  fun haa ↦ hr.asymm haa haa

/-- Related vertices under a transitive orientation are distinct. -/
theorem IsTransitiveOrientation.ne_of_rel {r : V → V → Prop} (hr : IsTransitiveOrientation G r)
    {a b : V} (hab : r a b) : a ≠ b :=
  fun h ↦ hr.irrefl a (h ▸ hab)

/-- Forward directed edges of a transitive orientation are undirected edges of `G`. -/
theorem IsTransitiveOrientation.adj_of_rel {r : V → V → Prop} (hr : IsTransitiveOrientation G r)
    {a b : V} (hab : r a b) : G.Adj a b :=
  hr.adj_iff.mpr (Or.inl hab)

/-- Reverse directed edges of a transitive orientation are undirected edges of `G`. -/
theorem IsTransitiveOrientation.adj_of_rel_symm {r : V → V → Prop}
    (hr : IsTransitiveOrientation G r) {a b : V} (hba : r b a) : G.Adj a b :=
  hr.adj_iff.mpr (Or.inr hba)

/-- Transitivity of a transitive orientation `r` of `G`. -/
theorem IsTransitiveOrientation.trans {r : V → V → Prop} (hr : IsTransitiveOrientation G r)
    {a b c : V} (hab : r a b) (hbc : r b c) : r a c :=
  hr.2.2 a b c hab hbc

/-- Reversing all directed arcs of a transitive orientation yields another transitive orientation of
the same graph. -/
theorem IsTransitiveOrientation.flip {r : V → V → Prop} (hr : IsTransitiveOrientation G r) :
    IsTransitiveOrientation G (fun a b ↦ r b a) :=
  ⟨fun _ _ ↦ hr.adj_iff.trans or_comm, fun _ _ hab ↦ hr.asymm hab,
    fun _ _ _ hab hbc ↦ hr.trans hbc hab⟩

/-- Decidability of `IsTransitiveOrientation` on finite vertex types with decidable adjacency and
orientation relation. -/
instance instDecidableIsTransitiveOrientation [Fintype V] (G : SimpleGraph V) (r : V → V → Prop)
    [DecidableRel G.Adj] [DecidableRel r] : Decidable (IsTransitiveOrientation G r) :=
  decidable_of_iff' _ isTransitiveOrientation_iff

/-- Pulling back a transitive orientation along an induced graph embedding yields a transitive
orientation of the source graph. -/
theorem Embedding.isTransitiveOrientation_comap (f : H ↪g G) {r : V → V → Prop}
    (hr : IsTransitiveOrientation G r) :
    IsTransitiveOrientation H (fun a b ↦ r (f a) (f b)) :=
  ⟨fun _ _ ↦ f.map_adj_iff.symm.trans hr.adj_iff,
    fun _ _ hab ↦ hr.asymm hab,
    fun _ _ _ hab hbc ↦ hr.trans hab hbc⟩

/-- Canonical `PartialOrder V` induced by a transitive orientation `r` of `G`, with strict order
`lt := r` and weak order `le a b := a = b ∨ r a b`. -/
@[instance_reducible]
def IsTransitiveOrientation.toPartialOrder {r : V → V → Prop}
    (hr : IsTransitiveOrientation G r) : PartialOrder V where
  le a b := a = b ∨ r a b
  lt := r
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab <;> rcases hbc with rfl | hbc
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (hr.trans hab hbc)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab ↦ ⟨Or.inr hab, ?_⟩, fun ⟨hab, hnba⟩ ↦ ?_⟩
    · rintro (rfl | hba)
      · exact hr.irrefl _ hab
      · exact hr.asymm hab hba
    · rcases hab with rfl | hab
      · exact (hnba (Or.inl rfl)).elim
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact (hr.asymm hab hba).elim

@[simp] theorem IsTransitiveOrientation.toPartialOrder_le_iff {r : V → V → Prop}
    (hr : IsTransitiveOrientation G r) {a b : V} :
    @LE.le V hr.toPartialOrder.toLE a b ↔ a = b ∨ r a b := Iff.rfl

@[simp] theorem IsTransitiveOrientation.toPartialOrder_lt_iff {r : V → V → Prop}
    (hr : IsTransitiveOrientation G r) {a b : V} :
    @LT.lt V hr.toPartialOrder.toLT a b ↔ r a b := Iff.rfl

/-- Given a `PartialOrder V` whose strict comparability relation characterizes adjacency in `G`,
the strict inequality `(· < ·)` is a transitive orientation of `G`. -/
theorem isTransitiveOrientation_lt [PartialOrder V]
    (h : ∀ a b : V, G.Adj a b ↔ a < b ∨ b < a) :
    IsTransitiveOrientation G (· < ·) :=
  ⟨h, fun _ _ hab ↦ lt_asymm hab, fun _ _ _ ↦ lt_trans⟩

/-- A simple graph `G : SimpleGraph V` is a *comparability graph* if it admits at least one
transitive orientation. -/
def IsComparabilityGraph (G : SimpleGraph V) : Prop :=
  ∃ r : V → V → Prop, IsTransitiveOrientation G r

/-- Definitional unfolding of `IsComparabilityGraph`. -/
theorem isComparabilityGraph_def (G : SimpleGraph V) :
    IsComparabilityGraph G = ∃ r : V → V → Prop, IsTransitiveOrientation G r := rfl

/-- Equivalence unfolding `IsComparabilityGraph`. -/
@[grind =] theorem isComparabilityGraph_iff :
    IsComparabilityGraph G ↔ ∃ r : V → V → Prop, IsTransitiveOrientation G r := Iff.rfl

/-- A simple graph `G` on `V` is a comparability graph if and only if `V` carries a partial order
whose strict comparability relation `a < b ∨ b < a` coincides with `G.Adj a b`. -/
theorem isComparabilityGraph_iff_exists_partialOrder :
    IsComparabilityGraph G ↔ ∃ (_ : PartialOrder V), ∀ a b : V, G.Adj a b ↔ a < b ∨ b < a :=
  ⟨fun ⟨_, hr⟩ ↦ ⟨hr.toPartialOrder, fun _ _ ↦ hr.adj_iff⟩,
    fun ⟨inst, h⟩ ↦ ⟨@LT.lt V inst.toLT, @isTransitiveOrientation_lt V G inst h⟩⟩

/-- Induced subgraphs (via graph embeddings) of comparability graphs are comparability graphs. -/
theorem Embedding.isComparabilityGraph (f : H ↪g G) (hG : IsComparabilityGraph G) :
    IsComparabilityGraph H :=
  let ⟨r, hr⟩ := hG
  ⟨fun a b ↦ r (f a) (f b), Embedding.isTransitiveOrientation_comap f hr⟩

/-- Restricting a comparability graph `G` to any vertex subset `s : Set V` yields a comparability
graph `G.induce s`. -/
theorem IsComparabilityGraph.induce (hG : IsComparabilityGraph G) (s : Set V) :
    IsComparabilityGraph (G.induce s) :=
  Embedding.isComparabilityGraph (Embedding.induce s) hG

/-- Being a comparability graph is invariant under graph isomorphism. -/
theorem Iso.isComparabilityGraph_iff (e : G ≃g H) :
    IsComparabilityGraph G ↔ IsComparabilityGraph H :=
  ⟨Embedding.isComparabilityGraph e.symm.toEmbedding, Embedding.isComparabilityGraph e.toEmbedding⟩

/-- Every edgeless graph `⊥` is a comparability graph. -/
@[simp] theorem isComparabilityGraph_bot : IsComparabilityGraph (⊥ : SimpleGraph V) :=
  ⟨fun _ _ ↦ False, ⟨fun _ _ ↦ by simp, fun _ _ ↦ False.elim, fun _ _ _ h _ ↦ h⟩⟩

/-- Every complete graph `⊤` is a comparability graph, oriented by Zermelo's well-ordering on
`V`. -/
@[simp] theorem isComparabilityGraph_top : IsComparabilityGraph (⊤ : SimpleGraph V) := by
  obtain ⟨inst, _⟩ := exists_wellFoundedLT V
  exact isComparabilityGraph_iff_exists_partialOrder.mpr
    ⟨inst.toPartialOrder, fun a b ↦ (@top_adj V a b).trans (@ne_iff_lt_or_gt V inst a b)⟩

/-- Every simple graph on a subsingleton vertex type is a comparability graph. -/
theorem isComparabilityGraph_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsComparabilityGraph G :=
  ⟨fun _ _ ↦ False, ⟨fun a b ↦ by
      rw [Subsingleton.elim a b]
      simp,
    fun _ _ ↦ False.elim, fun _ _ _ h _ ↦ h⟩⟩

/-- A disjoint sum `G ⊕g H` is a comparability graph if and only if both `G` and `H` are
comparability graphs. -/
@[simp] theorem isComparabilityGraph_sum_iff :
    IsComparabilityGraph (G ⊕g H) ↔ IsComparabilityGraph G ∧ IsComparabilityGraph H := by
  refine ⟨fun h ↦ ⟨Embedding.isComparabilityGraph Embedding.sumInl h,
      Embedding.isComparabilityGraph Embedding.sumInr h⟩, fun ⟨⟨rG, hrG⟩, ⟨rH, hrH⟩⟩ ↦ ?_⟩
  refine ⟨fun x y ↦ match x, y with
    | .inl u, .inl v => rG u v
    | .inr u, .inr v => rH u v
    | .inl _, .inr _ | .inr _, .inl _ => False, ?_, ?_, ?_⟩
  · rintro (u | u) (v | v) <;> simp [hrG.adj_iff, hrH.adj_iff]
  · rintro (u | u) (v | v) h
    · exact hrG.asymm h
    · exact False.elim h
    · exact False.elim h
    · exact hrH.asymm h
  · rintro (u | u) (v | v) (w | w) h₁ h₂
    · exact hrG.trans h₁ h₂
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · exact hrH.trans h₁ h₂

/-- A complete join `G.join H` is a comparability graph if and only if both `G` and `H` are
comparability graphs. -/
@[simp] theorem isComparabilityGraph_join_iff :
    IsComparabilityGraph (G.join H) ↔ IsComparabilityGraph G ∧ IsComparabilityGraph H := by
  refine ⟨fun h ↦ ⟨Embedding.isComparabilityGraph Embedding.joinInl h,
      Embedding.isComparabilityGraph Embedding.joinInr h⟩, fun ⟨⟨rG, hrG⟩, ⟨rH, hrH⟩⟩ ↦ ?_⟩
  refine ⟨fun x y ↦ match x, y with
    | .inl u, .inl v => rG u v
    | .inr u, .inr v => rH u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False, ?_, ?_, ?_⟩
  · rintro (u | u) (v | v) <;> simp [hrG.adj_iff, hrH.adj_iff]
  · rintro (u | u) (v | v) h
    · exact hrG.asymm h
    · exact not_false
    · exact False.elim h
    · exact hrH.asymm h
  · rintro (u | u) (v | v) (w | w) h₁ h₂
    · exact hrG.trans h₁ h₂
    · trivial
    · exact False.elim h₂
    · trivial
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₂
    · exact hrH.trans h₁ h₂

end TransitiveOrientation

/-! ### 2. Dushnik--Miller finite poset realizers and order dimension -/

namespace Order

section OrderDimension

/-- Wrapper type carrying Hiraguchi's partial order extension for a pair `¬ x ≤ y`. -/
private structure IncompExt (P : Type*) (_ _ : P) where
  ofVal ::
  val : P

private def incompExtEquiv (P : Type*) (x y : P) : IncompExt P x y ≃ P where
  toFun z := z.val
  invFun z := ⟨z⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeIncompExt (P : Type*) [Fintype P] (x y : P) :
    Fintype (IncompExt P x y) :=
  Fintype.ofEquiv P (incompExtEquiv P x y).symm

/-- Hiraguchi's partial order on `IncompExt P x y` when `¬ x ≤ y`, adding `y ≤ x` and closing
transitively via `u.val ≤ v.val ∨ (u.val ≤ y ∧ x ≤ v.val)`. -/
@[instance_reducible]
private def incompExtPartialOrder {P : Type*} [PartialOrder P] {x y : P} (hxy : ¬ x ≤ y) :
    PartialOrder (IncompExt P x y) where
  le u v := u.val ≤ v.val ∨ (u.val ≤ y ∧ x ≤ v.val)
  le_refl u := Or.inl le_rfl
  le_trans u v w huv hvw := by
    rcases huv with huv | ⟨huy, hxv⟩ <;> rcases hvw with hvw | ⟨hvy, hxw⟩
    · exact Or.inl (huv.trans hvw)
    · exact Or.inr ⟨huv.trans hvy, hxw⟩
    · exact Or.inr ⟨huy, hxv.trans hvw⟩
    · exact Or.inr ⟨huy, hxw⟩
  le_antisymm u v huv hvu := by
    cases u; cases v; congr
    rcases huv with huv | ⟨huy, hxv⟩ <;> rcases hvu with hvu | ⟨hvy, hxu⟩
    · exact le_antisymm huv hvu
    · exact (hxy (hxu.trans (huv.trans hvy))).elim
    · exact (hxy (hxv.trans (hvu.trans huy))).elim
    · exact (hxy (hxv.trans hvy)).elim

/-- Hiraguchi's incomparable-pair extension lemma: if `¬ x ≤ y` in a partial order `P`, then
`R u v := u ≤ v ∨ (u ≤ y ∧ x ≤ v)` defines a `PartialOrder` on `P` extending `(· ≤ ·)` in which
`y` precedes `x`. -/
theorem exists_partialOrder_le_and_ge_of_not_le {P : Type*} [inst₀ : PartialOrder P] {x y : P}
    (hxy : ¬ x ≤ y) :
    ∃ (inst : PartialOrder P),
      (∀ u v : P, @LE.le P inst₀.toLE u v → @LE.le P inst.toLE u v) ∧
        @LE.le P inst.toLE y x :=
  let instExt := incompExtPartialOrder hxy
  ⟨@PartialOrder.lift P (IncompExt P x y) instExt IncompExt.ofVal
      (fun _ _ h ↦ congrArg IncompExt.val h),
    fun _ _ huv ↦ Or.inl huv, Or.inr ⟨le_rfl, le_rfl⟩⟩

/-- Szpilrajn--Hiraguchi separation for finite posets: whenever `¬ x ≤ y` in a finite poset `P`,
there exists a linear extension `e : Fin (Fintype.card P) ≃ P` placing `y` strictly before `x`
(`e.symm y < e.symm x`). -/
theorem exists_isLinearExtension_lt_of_not_le {P : Type*} [PartialOrder P] [Fintype P]
    {x y : P} (hxy : ¬ x ≤ y) :
    ∃ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension ∧ e.symm y < e.symm x := by
  let _ : PartialOrder (IncompExt P x y) := incompExtPartialOrder hxy
  obtain ⟨e₀, he₀⟩ := Equiv.exists_isLinearExtension (IncompExt P x y)
  have hcard : Fintype.card (IncompExt P x y) = Fintype.card P :=
    Fintype.card_congr (incompExtEquiv P x y)
  let e : Fin (Fintype.card P) ≃ P :=
    (finCongr hcard.symm).trans (e₀.trans (incompExtEquiv P x y))
  have he : e.IsLinearExtension := by
    intro i j hij
    have hij' : e₀ (finCongr hcard.symm i) ≤ e₀ (finCongr hcard.symm j) := Or.inl hij
    exact Fin.le_def.mpr (Fin.le_def.mp (he₀ hij'))
  have hyx_le : e.symm y ≤ e.symm x := by
    have h1 : (⟨y⟩ : IncompExt P x y) ≤ ⟨x⟩ := Or.inr ⟨le_rfl, le_rfl⟩
    have h2 : e₀.symm ⟨y⟩ ≤ e₀.symm ⟨x⟩ := he₀.symm_le_of_le h1
    exact Fin.le_def.mpr (Fin.le_def.mp h2)
  have hne : e.symm y ≠ e.symm x := fun h ↦ hxy (e.symm.injective h ▸ le_rfl)
  exact ⟨e, he, lt_of_le_of_ne hyx_le hne⟩

/-- A nonempty list `es` of bijections `Fin (Fintype.card P) ≃ P` is a *linear extension realizer*
of a finite poset `P` if every `e ∈ es` is a linear extension of `P` and the partial order on `P`
is the intersection of the linear orders induced by `es`. -/
def IsLinearExtensionList {P : Type*} [PartialOrder P] [Fintype P]
    (es : List (Fin (Fintype.card P) ≃ P)) : Prop :=
  es ≠ [] ∧ (∀ e ∈ es, e.IsLinearExtension) ∧
    ∀ x y : P, x ≤ y ↔ ∀ e ∈ es, e.symm x ≤ e.symm y

/-- Definitional unfolding of `Order.IsLinearExtensionList`. -/
theorem isLinearExtensionList_def {P : Type*} [PartialOrder P] [Fintype P]
    (es : List (Fin (Fintype.card P) ≃ P)) :
    IsLinearExtensionList es =
      (es ≠ [] ∧ (∀ e ∈ es, e.IsLinearExtension) ∧
        ∀ x y : P, x ≤ y ↔ ∀ e ∈ es, e.symm x ≤ e.symm y) := rfl

/-- Equivalence unfolding `Order.IsLinearExtensionList`. -/
@[grind =] theorem isLinearExtensionList_iff {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} :
    IsLinearExtensionList es ↔
      es ≠ [] ∧ (∀ e ∈ es, e.IsLinearExtension) ∧
        ∀ x y : P, x ≤ y ↔ ∀ e ∈ es, e.symm x ≤ e.symm y := Iff.rfl

/-- Every linear extension realizer list is nonempty. -/
theorem IsLinearExtensionList.ne_nil {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es) :
    es ≠ [] := hes.1

/-- Every linear extension realizer list has positive length. -/
theorem IsLinearExtensionList.length_pos {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es) :
    0 < es.length :=
  List.length_pos_iff.mpr hes.1

/-- Every bijection belonging to a linear extension realizer list is a linear extension. -/
theorem IsLinearExtensionList.isLinearExtension {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es)
    {e : Fin (Fintype.card P) ≃ P} (he : e ∈ es) :
    e.IsLinearExtension :=
  hes.2.1 e he

/-- Weak inequality in `P` is characterized by pointwise weak inequality across a realizer `es`. -/
theorem IsLinearExtensionList.le_iff {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es) {x y : P} :
    x ≤ y ↔ ∀ e ∈ es, e.symm x ≤ e.symm y :=
  hes.2.2 x y

/-- Strict inequality in `P` is characterized by pointwise strict inequality across a realizer
`es`. -/
theorem IsLinearExtensionList.lt_iff {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es) {x y : P} :
    x < y ↔ ∀ e ∈ es, e.symm x < e.symm y := by
  refine ⟨fun hxy e he ↦ (hes.isLinearExtension he).symm_lt_of_lt hxy, fun hall ↦ ?_⟩
  have hle : x ≤ y := hes.le_iff.mpr fun e he ↦ (hall e he).le
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil es hes.ne_nil
  exact lt_of_le_of_ne hle fun h ↦ (hall e₀ he₀).ne (congrArg e₀.symm h)

/-- Prepending any linear extension to a linear extension realizer preserves the realizer
property. -/
theorem IsLinearExtensionList.cons_of_isLinearExtension {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es)
    {e₀ : Fin (Fintype.card P) ≃ P} (he₀ : e₀.IsLinearExtension) :
    IsLinearExtensionList (e₀ :: es) := by
  refine ⟨List.cons_ne_nil e₀ es, ?_, fun x y ↦ ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact he₀
    · exact hes.isLinearExtension hmem
  · simp only [List.mem_cons, forall_eq_or_imp, ← hes.le_iff]
    exact ⟨fun hxy ↦ ⟨he₀.symm_le_of_le hxy, hxy⟩, fun ⟨_, hxy⟩ ↦ hxy⟩

/-- Appending `m` copies of an existing member of `es` yields a realizer of length
`es.length + m` (used when padding two permutation realizers to a common length). -/
theorem IsLinearExtensionList.append_replicate {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es)
    {e₀ : Fin (Fintype.card P) ≃ P} (he₀ : e₀ ∈ es) (m : ℕ) :
    IsLinearExtensionList (es ++ List.replicate m e₀) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hes.ne_nil _, ?_, fun x y ↦ ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hmem | hrep
    · exact hes.isLinearExtension hmem
    · exact (List.eq_of_mem_replicate hrep) ▸ hes.isLinearExtension he₀
  · refine ⟨fun hxy e he ↦ ?_,
      fun hall ↦ hes.le_iff.mpr fun e he ↦ hall e (List.mem_append_left _ he)⟩
    rcases List.mem_append.mp he with hmem | hrep
    · exact (hes.isLinearExtension hmem).symm_le_of_le hxy
    · exact (List.eq_of_mem_replicate hrep) ▸ (hes.isLinearExtension he₀).symm_le_of_le hxy

/-- Dushnik--Miller finite realizer existence theorem: every finite partially ordered set `P`
admits a finite nonempty list of linear extensions whose intersection equals `(· ≤ ·)`. -/
theorem exists_isLinearExtensionList {P : Type*} [PartialOrder P] [Fintype P] :
    ∃ es : List (Fin (Fintype.card P) ≃ P), IsLinearExtensionList es := by
  classical
  obtain ⟨e₀, he₀⟩ := Equiv.exists_isLinearExtension P
  let Bad := {p : P × P // ¬ p.1 ≤ p.2}
  have hex : ∀ p : Bad, ∃ e : Fin (Fintype.card P) ≃ P,
      e.IsLinearExtension ∧ e.symm p.1.2 < e.symm p.1.1 :=
    fun p ↦ exists_isLinearExtension_lt_of_not_le p.2
  choose chooseExt hchooseExt using hex
  let badList : List Bad := (Finset.univ : Finset Bad).toList
  let es : List (Fin (Fintype.card P) ≃ P) := e₀ :: badList.map chooseExt
  refine ⟨es, List.cons_ne_nil _ _, ?_, fun x y ↦ ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact he₀
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem
      exact (hchooseExt p).1
  · refine ⟨fun hxy e he ↦ ?_, fun hall ↦ ?_⟩
    · rcases List.mem_cons.mp he with rfl | hmem
      · exact he₀.symm_le_of_le hxy
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem
        exact (hchooseExt p).1.symm_le_of_le hxy
    · by_contra hxy
      let p : Bad := ⟨(x, y), hxy⟩
      have hp : chooseExt p ∈ es :=
        List.mem_cons_of_mem e₀ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ p)))
      exact not_lt_of_ge (hall (chooseExt p) hp) (hchooseExt p).2

/-- The *Dushnik--Miller order dimension* `Order.orderDimension P` of a finite poset `P`, defined
as the minimum length of a linear extension realizer `es` of `P`. -/
noncomputable def orderDimension (P : Type*) [PartialOrder P] [Fintype P] : ℕ :=
  sInf {k : ℕ | ∃ es : List (Fin (Fintype.card P) ≃ P), es.length = k ∧ IsLinearExtensionList es}

/-- Definitional unfolding of `Order.orderDimension`. -/
theorem orderDimension_def (P : Type*) [PartialOrder P] [Fintype P] :
    orderDimension P =
      sInf {k : ℕ | ∃ es : List (Fin (Fintype.card P) ≃ P),
        es.length = k ∧ IsLinearExtensionList es} := rfl

/-- Every finite poset `P` admits an optimal linear extension realizer of length equal to
`Order.orderDimension P`. -/
theorem exists_isLinearExtensionList_length_eq_orderDimension {P : Type*} [PartialOrder P]
    [Fintype P] :
    ∃ es : List (Fin (Fintype.card P) ≃ P),
      es.length = orderDimension P ∧ IsLinearExtensionList es := by
  obtain ⟨es₀, hes₀⟩ := exists_isLinearExtensionList (P := P)
  exact Nat.sInf_mem (s := {k : ℕ | ∃ es : List (Fin (Fintype.card P) ≃ P),
    es.length = k ∧ IsLinearExtensionList es}) ⟨es₀.length, es₀, rfl, hes₀⟩

/-- Any linear extension realizer of `P` has length at least `Order.orderDimension P`. -/
theorem IsLinearExtensionList.orderDimension_le {P : Type*} [PartialOrder P] [Fintype P]
    {es : List (Fin (Fintype.card P) ≃ P)} (hes : IsLinearExtensionList es) :
    orderDimension P ≤ es.length :=
  Nat.sInf_le ⟨es, rfl, hes⟩

/-- Upper-bound characterization of `Order.orderDimension P`: `orderDimension P ≤ k` iff `P` admits
a linear extension realizer of length at most `k`. -/
theorem orderDimension_le_iff {P : Type*} [PartialOrder P] [Fintype P] {k : ℕ} :
    orderDimension P ≤ k ↔
      ∃ es : List (Fin (Fintype.card P) ≃ P), es.length ≤ k ∧ IsLinearExtensionList es := by
  refine ⟨fun h ↦ ?_, fun ⟨es, hlen, hes⟩ ↦ hes.orderDimension_le.trans hlen⟩
  obtain ⟨es, hlen, hes⟩ := exists_isLinearExtensionList_length_eq_orderDimension (P := P)
  exact ⟨es, hlen ▸ h, hes⟩

/-- Lower-bound characterization of `Order.orderDimension P`: `k ≤ orderDimension P` iff every
linear extension realizer of `P` has length at least `k`. -/
theorem le_orderDimension_iff {P : Type*} [PartialOrder P] [Fintype P] {k : ℕ} :
    k ≤ orderDimension P ↔
      ∀ es : List (Fin (Fintype.card P) ≃ P), IsLinearExtensionList es → k ≤ es.length := by
  refine ⟨fun hk es hes ↦ hk.trans hes.orderDimension_le, fun hall ↦ ?_⟩
  obtain ⟨es, hlen, hes⟩ := exists_isLinearExtensionList_length_eq_orderDimension (P := P)
  exact hlen ▸ hall es hes

/-- Every finite poset `P` has `1 ≤ Order.orderDimension P`. -/
theorem one_le_orderDimension {P : Type*} [PartialOrder P] [Fintype P] :
    1 ≤ orderDimension P := by
  obtain ⟨es, hlen, hes⟩ := exists_isLinearExtensionList_length_eq_orderDimension (P := P)
  exact hlen ▸ hes.length_pos

/-- `Order.orderDimension P` is strictly positive for every finite poset `P`. -/
theorem orderDimension_pos (P : Type*) [PartialOrder P] [Fintype P] :
    0 < orderDimension P :=
  one_le_orderDimension

/-- Every finite linear order has order dimension `1`. -/
@[simp] theorem orderDimension_of_linearOrder (P : Type*) [LinearOrder P] [Fintype P] :
    orderDimension P = 1 := by
  let e : Fin (Fintype.card P) ≃ P := (Fintype.orderIsoFinOfCardEq P rfl).toEquiv
  have he : IsLinearExtensionList [e] := by
    refine ⟨List.cons_ne_nil e [], fun e' he' ↦ ?_, fun x y ↦ ?_⟩
    · rw [List.mem_singleton.mp he']
      exact (Fintype.orderIsoFinOfCardEq P rfl).isLinearExtension
    · simp only [List.mem_singleton, forall_eq]
      exact (Fintype.orderIsoFinOfCardEq P rfl).symm.le_iff_le.symm
  exact le_antisymm (by simpa using he.orderDimension_le) one_le_orderDimension

/-- Every finite poset on a subsingleton type has order dimension `1`. -/
theorem orderDimension_of_subsingleton (P : Type*) [PartialOrder P] [Fintype P] [Subsingleton P] :
    orderDimension P = 1 := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  have hes : IsLinearExtensionList [e] := by
    refine ⟨List.cons_ne_nil e [], fun e' he' ↦ List.mem_singleton.mp he' ▸ he, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y]
    simp
  exact le_antisymm (by simpa using hes.orderDimension_le) one_le_orderDimension

end OrderDimension

end Order

/-- Transporting a list of bijections along an order isomorphism `f : P ≃o Q` preserves
`Order.IsLinearExtensionList`. -/
theorem OrderIso.isLinearExtensionList_map_iff {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] [Fintype P] [Fintype Q] (f : P ≃o Q)
    {es : List (Fin (Fintype.card P) ≃ P)} :
    Order.IsLinearExtensionList
        (es.map fun e ↦ (finCongr (Fintype.card_congr f.toEquiv).symm).trans
          (e.trans f.toEquiv)) ↔
      Order.IsLinearExtensionList es := by
  let tr : (Fin (Fintype.card P) ≃ P) → (Fin (Fintype.card Q) ≃ Q) :=
    fun e ↦ (finCongr (Fintype.card_congr f.toEquiv).symm).trans (e.trans f.toEquiv)
  refine ⟨fun ⟨hne, hall, hle⟩ ↦ ?_, fun ⟨hne, hall, hle⟩ ↦ ?_⟩
  · refine ⟨fun h ↦ hne (by simp [h]), fun e he ↦ ?_, fun x y ↦ ?_⟩
    · have hmem := hall (tr e) (List.mem_map_of_mem he)
      intro i j hij
      have hij' : tr e (finCongr (Fintype.card_congr f.toEquiv) i) ≤
          tr e (finCongr (Fintype.card_congr f.toEquiv) j) := by
        simpa [tr] using f.le_iff_le.mpr hij
      exact Fin.le_def.mpr (Fin.le_def.mp (hmem hij'))
    · rw [← f.le_iff_le, hle (f x) (f y)]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨fun h e he ↦ Fin.le_def.mpr (Fin.le_def.mp (by simpa [tr] using h e he)),
        fun h e he ↦ Fin.le_def.mpr (Fin.le_def.mp (by simpa [tr] using h e he))⟩
  · refine ⟨by simpa using hne, ?_, fun x y ↦ ?_⟩
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      exact fun _ _ hij ↦ hall e he (f.le_iff_le.mp hij)
    · rw [← f.symm.le_iff_le, hle (f.symm x) (f.symm y)]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨fun h e he ↦ Fin.le_def.mpr (Fin.le_def.mp (by simpa [tr] using h e he)),
        fun h e he ↦ Fin.le_def.mpr (Fin.le_def.mp (by simpa [tr] using h e he))⟩

private lemma orderDimension_le_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) :
    Order.orderDimension Q ≤ Order.orderDimension P := by
  obtain ⟨es, hlen, hes⟩ := Order.exists_isLinearExtensionList_length_eq_orderDimension (P := P)
  have hes' := (OrderIso.isLinearExtensionList_map_iff f (es := es)).mpr hes
  simpa [hlen] using hes'.orderDimension_le

/-- Order-isomorphic finite posets have identical Dushnik--Miller order dimension. -/
theorem OrderIso.orderDimension_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) :
    Order.orderDimension P = Order.orderDimension Q :=
  le_antisymm (orderDimension_le_of_orderIso f.symm) (orderDimension_le_of_orderIso f)

/-! ### 3. Modular characterization of comparability graphs (Golumbic--M\"ohring) -/

section ModularCharacterization

variable {I V : Type*} {W : I → Type*}

/-- Graph substitution `Q.subst H` preserves comparability graphs: if the base graph `Q` and all
fiber graphs `H i` are comparability graphs, then `Q.subst H` is a comparability graph. -/
theorem isComparabilityGraph_subst_of_all {Q : SimpleGraph I} {H : ∀ i, SimpleGraph (W i)}
    (hQ : IsComparabilityGraph Q) (hH : ∀ i, IsComparabilityGraph (H i)) :
    IsComparabilityGraph (Q.subst H) := by
  obtain ⟨rQ, hrQ⟩ := hQ
  choose rH hrH using hH
  let r : (Σ i, W i) → (Σ i, W i) → Prop :=
    fun x y ↦ (∃ h : x.1 = y.1, rH x.1 x.2 (h ▸ y.2)) ∨ (x.1 ≠ y.1 ∧ rQ x.1 y.1)
  have hr_same : ∀ {i : I} {u v : W i}, r ⟨i, u⟩ ⟨i, v⟩ ↔ rH i u v := fun {i u v} ↦ by simp [r]
  have hr_ne : ∀ {i j : I} (hij : i ≠ j) {u : W i} {v : W j}, r ⟨i, u⟩ ⟨j, v⟩ ↔ rQ i j :=
    fun hij ↦ by simp [r, hij]
  refine ⟨r, ?_, ?_, ?_⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · simp only [subst_adj_mk_same, hr_same, (hrH i).adj_iff]
    · simp only [subst_adj_mk_of_ne hij, hr_ne hij, hr_ne hij.symm, hrQ.adj_iff]
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    rcases eq_or_ne i j with rfl | hij
    · rw [hr_same] at h ⊢
      exact (hrH i).asymm h
    · rw [hr_ne hij] at h
      rw [hr_ne hij.symm]
      exact hrQ.asymm h
  · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨k, w⟩ h₁ h₂
    rcases eq_or_ne i j with rfl | hij
    · rw [hr_same] at h₁
      rcases eq_or_ne i k with rfl | hik
      · rw [hr_same] at h₂ ⊢
        exact (hrH i).trans h₁ h₂
      · rw [hr_ne hik] at h₂ ⊢
        exact h₂
    · rw [hr_ne hij] at h₁
      rcases eq_or_ne j k with rfl | hjk
      · rw [hr_ne hij]
        exact h₁
      · rw [hr_ne hjk] at h₂
        have hik : i ≠ k := hrQ.ne_of_rel (hrQ.trans h₁ h₂)
        exact (hr_ne hik).mpr (hrQ.trans h₁ h₂)

/-- When every fiber `W i` is nonempty, `Q.subst H` is a comparability graph if and only if `Q`
and all fiber graphs `H i` are comparability graphs. -/
theorem isComparabilityGraph_subst_iff {Q : SimpleGraph I} {H : ∀ i, SimpleGraph (W i)}
    (hW : ∀ i, Nonempty (W i)) :
    IsComparabilityGraph (Q.subst H) ↔
      IsComparabilityGraph Q ∧ ∀ i, IsComparabilityGraph (H i) := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ Embedding.isComparabilityGraph (Embedding.substFiber Q H i) h⟩,
    fun ⟨hQ, hH⟩ ↦ isComparabilityGraph_subst_of_all hQ hH⟩
  let f : Q ↪g Q.subst H :=
    { toFun := fun i ↦ ⟨i, (hW i).some⟩
      inj' := fun _ _ heq ↦ congrArg Sigma.fst heq
      map_rel_iff' := fun {i j} ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact subst_adj_mk_of_ne hij }
  exact Embedding.isComparabilityGraph f h

/-- Golumbic--M\"ohring modular characterization of comparability graphs (Theorem 1 in
`arXiv:2412.17648v1`): for any modular partition `P : I → Set V` of `G`, the graph `G` is a
comparability graph if and only if the modular quotient `G.modularQuotient P` and every module
subgraph `G.induce (P i)` are comparability graphs. -/
theorem IsModularPartition.isComparabilityGraph_iff {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) :
    IsComparabilityGraph G ↔
      IsComparabilityGraph (G.modularQuotient P) ∧
        ∀ i : I, IsComparabilityGraph (G.induce (P i)) := by
  refine ⟨fun hG ↦ ⟨?_, fun i ↦ hG.induce (P i)⟩, fun ⟨hQ, hH⟩ ↦ ?_⟩
  · obtain ⟨f⟩ := hP.nonempty_quotient_embedding
    exact Embedding.isComparabilityGraph f hG
  · exact (Iso.isComparabilityGraph_iff hP.substIso).mp (isComparabilityGraph_subst_of_all hQ hH)

end ModularCharacterization

/-! ### 4. Cycle comparability benchmarks (`cycleGraph 5`, `cycleGraph 6`, `(cycleGraph 6)ᶜ`) -/

section CycleBenchmarks

/-- The odd `5`-cycle `cycleGraph 5` is not a comparability graph. -/
theorem not_isComparabilityGraph_cycleGraph_five : ¬ IsComparabilityGraph (cycleGraph 5) := by
  rintro ⟨r, hr⟩
  suffices ∀ {s : Fin 5 → Fin 5 → Prop}, IsTransitiveOrientation (cycleGraph 5) s →
      ¬ s 0 1 by
    rcases hr.adj_iff.mp (show (cycleGraph 5).Adj 0 1 by decide) with h01 | h10
    · exact this hr h01
    · exact this hr.flip h10
  intro s hs h01
  have h21 : s 2 1 := by
    rcases hs.adj_iff.mp (show (cycleGraph 5).Adj 1 2 by decide) with h12 | h21
    · exact absurd (hs.adj_of_rel (hs.trans h01 h12)) (by decide)
    · exact h21
  have h23 : s 2 3 := by
    rcases hs.adj_iff.mp (show (cycleGraph 5).Adj 2 3 by decide) with h23 | h32
    · exact h23
    · exact absurd (hs.adj_of_rel (hs.trans h32 h21)) (by decide)
  have h43 : s 4 3 := by
    rcases hs.adj_iff.mp (show (cycleGraph 5).Adj 3 4 by decide) with h34 | h43
    · exact absurd (hs.adj_of_rel (hs.trans h23 h34)) (by decide)
    · exact h43
  rcases hs.adj_iff.mp (show (cycleGraph 5).Adj 4 0 by decide) with h40 | h04
  · exact absurd (hs.adj_of_rel (hs.trans h40 h01)) (by decide)
  · exact absurd (hs.adj_of_rel (hs.trans h04 h43)) (by decide)

/-- The even `6`-cycle `cycleGraph 6` is a comparability graph, transitively oriented from even
vertices `{0, 2, 4}` to odd vertices `{1, 3, 5}`. -/
theorem isComparabilityGraph_cycleGraph_six : IsComparabilityGraph (cycleGraph 6) := by
  refine ⟨fun a b ↦ (cycleGraph 6).Adj a b ∧ a.val % 2 = 0 ∧ b.val % 2 = 1, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> decide
  · rintro a b ⟨_, _, hb⟩ ⟨_, hb', _⟩
    omega
  · rintro a b c ⟨_, _, hb⟩ ⟨_, hb', _⟩
    omega

/-- In any transitive orientation of `(cycleGraph 6)ᶜ`, the triangle `{0, 2, 4}` contains a
directed `2`-path `x → y → z`. -/
private lemma exists_even_triangle_chain {r : Fin 6 → Fin 6 → Prop}
    (hr : IsTransitiveOrientation (cycleGraph 6)ᶜ r) :
    ∃ x y z : Fin 6, x ∈ ({0, 2, 4} : Set (Fin 6)) ∧ y ∈ ({0, 2, 4} : Set (Fin 6)) ∧
      z ∈ ({0, 2, 4} : Set (Fin 6)) ∧ x ≠ y ∧ y ≠ z ∧ r x y ∧ r y z := by
  have h02 := hr.adj_iff.mp (show (cycleGraph 6)ᶜ.Adj 0 2 by decide)
  have h24 := hr.adj_iff.mp (show (cycleGraph 6)ᶜ.Adj 2 4 by decide)
  have h04 := hr.adj_iff.mp (show (cycleGraph 6)ᶜ.Adj 0 4 by decide)
  rcases h02 with r02 | r20 <;> rcases h24 with r24 | r42 <;> rcases h04 with r04 | r40
  · exact ⟨0, 2, 4, by simp, by simp, by simp, by decide, by decide, r02, r24⟩
  · exact ⟨0, 2, 4, by simp, by simp, by simp, by decide, by decide, r02, r24⟩
  · exact ⟨0, 4, 2, by simp, by simp, by simp, by decide, by decide, r04, r42⟩
  · exact ⟨4, 0, 2, by simp, by simp, by simp, by decide, by decide, r40, r02⟩
  · exact ⟨2, 0, 4, by simp, by simp, by simp, by decide, by decide, r20, r04⟩
  · exact ⟨2, 4, 0, by simp, by simp, by simp, by decide, by decide, r24, r40⟩
  · exact ⟨4, 2, 0, by simp, by simp, by simp, by decide, by decide, r42, r20⟩
  · exact ⟨4, 2, 0, by simp, by simp, by simp, by decide, by decide, r42, r20⟩

/-- The complement `(cycleGraph 6)ᶜ` of the `6`-cycle is not a comparability graph (witnessing that
comparability graphs are not closed under graph complementation). -/
theorem not_isComparabilityGraph_compl_cycleGraph_six :
    ¬ IsComparabilityGraph (cycleGraph 6)ᶜ := by
  rintro ⟨r, hr⟩
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, rxy, ryz⟩ := exists_even_triangle_chain hr
  have hgeom : ∀ u y v : Fin 6,
      u ∈ ({0, 2, 4} : Set (Fin 6)) → y ∈ ({0, 2, 4} : Set (Fin 6)) →
      v ∈ ({0, 2, 4} : Set (Fin 6)) → u ≠ y → y ≠ v →
      (cycleGraph 6)ᶜ.Adj y (y + 3) ∧ ¬ (cycleGraph 6)ᶜ.Adj u (y + 3) ∧
        ¬ (cycleGraph 6)ᶜ.Adj (y + 3) v := by
    intro u y₀ v hu hy₀ hv huy₀ hy₀v
    revert hu hy₀ hv huy₀ hy₀v
    fin_cases u <;> fin_cases y₀ <;> fin_cases v <;> decide
  obtain ⟨hyw, hnxw, hnwz⟩ := hgeom x y z hx hy hz hxy hyz
  rcases hr.adj_iff.mp hyw with ryw | rwy
  · exact hnxw (hr.adj_of_rel (hr.trans rxy ryw))
  · exact hnwz (hr.adj_of_rel (hr.trans rwy ryz))

end CycleBenchmarks

end Papers.arxiv_2412_17648
