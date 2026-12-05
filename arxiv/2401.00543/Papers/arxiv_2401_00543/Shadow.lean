module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.Model

/-!
# Shadow of a Multi-Hypergraph and the Mixture Theorem

This module formalizes Section 2 of Christos Pelekis, *A binomial random multigraph*
(`arXiv:2401.00543v1`):

- The `2`-uniform hypergraphs `ofEdgePairList`, `singletonPair`, and `ofEdgePairFun`.
- The permutation-invariant shadow `HypergraphM.shadow ℋ : Multiset (HypergraphM n)`
  (Definition `\label{shadow}`), together with the indexed list shadow `HypergraphM.shadowList L`.
- Basic invariants: every `𝒟 ∈ ℋ.shadow` is `2`-uniform with `𝒟.card = ℋ.card`,
  `ℋ.shadow.card = ∏ H ∈ ℋ.edges, (H.card).choose 2`, and `ℋ.shadow = {ℋ}` whenever `ℋ`
  is `2`-uniform.
- **Theorem 2.1**: the binomial random multigraph `G(n, p; ℋ)` is the uniform
  mixture of `G(n, p; 𝒟)` over `𝒟 ∈ 𝒮(ℋ)`, both as an `ℝ≥0∞`-measure identity and as a real
  event-probability formula, in both `Multiset` (`HypergraphM.shadow`) and `List`
  (`HypergraphM.shadowList`) forms.

## Main declarations

- `HypergraphM.ofEdgePairList`, `HypergraphM.singletonPair`, `HypergraphM.ofEdgePairFun`,
  `HypergraphM.multiplicity_ofEdgePairFun`, `HypergraphM.shadowList`,
  `HypergraphM.shadow`, `HypergraphM.shadow_empty`, `HypergraphM.shadow_cons`,
  `HypergraphM.shadow_of_list`, `HypergraphM.isUniform_of_mem_shadow`,
  `HypergraphM.card_of_mem_shadow`, `HypergraphM.card_shadow`,
  `HypergraphM.shadow_eq_singleton_of_isUniform_two`,
  `HypergraphM.binomialMultigraph_eq_mixture`, `HypergraphM.binomialMultigraph_eq_shadow_mixture`,
  `HypergraphM.binomialMultigraph_real_apply_shadow_mixture`,
  `HypergraphM.binomialMultigraph_real_apply_mixture`,
  `HypergraphM.shadowMeasure`, `HypergraphM.binomialMultigraph_eq_bind_shadowMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - `\label{shadow}`: `HypergraphM.shadow`, `HypergraphM.shadow_eq_singleton_of_isUniform_two`.
  - `\label{mixture}`: `HypergraphM.binomialMultigraph_eq_shadow_mixture`,
    `HypergraphM.binomialMultigraph_real_apply_shadow_mixture`,
    `HypergraphM.binomialMultigraph_eq_mixture`,
    `HypergraphM.binomialMultigraph_real_apply_mixture`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

namespace HypergraphM

/-! ### 1. `2`-uniform realizations and indexed list shadows -/

/-- The `2`-uniform hypergraph on `Fin n` formed from a list of edge pairs
`D : List (EdgePair n)`. -/
def ofEdgePairList {n : ℕ} (D : List (EdgePair n)) : HypergraphM n where
  edges := (D.map EdgePair.toFinset : Multiset (Finset (Fin n)))
  card_ge_two := by
    intro H hH
    rw [Multiset.mem_coe, List.mem_map] at hH
    rcases hH with ⟨e, _, rfl⟩
    rw [e.card_toFinset]

/-- Definitional unfolding of `ofEdgePairList`. -/
lemma ofEdgePairList_edges {n : ℕ} (D : List (EdgePair n)) :
    (ofEdgePairList D).edges = (D.map EdgePair.toFinset : Multiset (Finset (Fin n))) := rfl

/-- `ofEdgePairList D` is `2`-uniform. -/
lemma isUniform_ofEdgePairList {n : ℕ} (D : List (EdgePair n)) :
    (ofEdgePairList D).IsUniform 2 := by
  intro H hH
  simp only [ofEdgePairList_edges, Multiset.mem_coe, List.mem_map] at hH
  rcases hH with ⟨e, _, rfl⟩
  exact e.card_toFinset

/-- Cardinality of `ofEdgePairList D`. -/
@[simp] lemma card_ofEdgePairList {n : ℕ} (D : List (EdgePair n)) :
    (ofEdgePairList D).card = D.length := by
  simp [card_def, ofEdgePairList_edges]

/-- The single-pair hypergraph `{e.toFinset}`. -/
def singletonPair {n : ℕ} (e : EdgePair n) : HypergraphM n :=
  ofEdgePairList [e]

/-- Definitional unfolding of `singletonPair`. -/
lemma singletonPair_def {n : ℕ} (e : EdgePair n) :
    singletonPair e = ofEdgePairList [e] := rfl

/-- `binomialMultigraph p (singletonPair e) = pairTrialLaw p e`. -/
@[simp] lemma binomialMultigraph_singletonPair {n : ℕ} (p : I) (e : EdgePair n) :
    binomialMultigraph p (singletonPair e) = pairTrialLaw p e := by
  have he : 2 ≤ e.toFinset.card := by rw [e.card_toFinset]
  have hsing : singletonPair e = (HypergraphM.empty n).cons e.toFinset he := by
    ext; simp [singletonPair, ofEdgePairList_edges]
  rw [hsing, binomialMultigraph_cons, binomialMultigraph_empty, multigraphConv_dirac_empty_right,
    hyperedgeTrialLaw_eq_avg_pairTrialLaw p he]
  have hdbl : doubletons e.toFinset = {e} := by
    ext e'
    simp only [mem_doubletons, Finset.mem_singleton]
    constructor
    · intro hsub
      have hcard : e'.toFinset.card = e.toFinset.card := by simp
      exact EdgePair.toFinset_injective (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    · rintro rfl; exact Finset.Subset.refl _
  rw [hdbl]
  simp

/-- `binomialMultigraph` on `ofEdgePairList (e :: L)`. -/
lemma binomialMultigraph_ofEdgePairList_cons {n : ℕ} (p : I) (e : EdgePair n)
    (L : List (EdgePair n)) :
    binomialMultigraph p (ofEdgePairList (e :: L)) =
      multigraphConv (pairTrialLaw p e) (binomialMultigraph p (ofEdgePairList L)) := by
  have hadd : ofEdgePairList (e :: L) = (singletonPair e).add (ofEdgePairList L) := by
    ext; simp [ofEdgePairList_edges, singletonPair]
  rw [hadd, binomialMultigraph_add, binomialMultigraph_singletonPair]

/-- The `2`-uniform hypergraph associated to a shadow tuple `D : Fin m → EdgePair n`. -/
def ofEdgePairFun {n m : ℕ} (D : Fin m → EdgePair n) : HypergraphM n :=
  ofEdgePairList (List.ofFn D)

/-- Definitional unfolding of `ofEdgePairFun`. -/
lemma ofEdgePairFun_def {n m : ℕ} (D : Fin m → EdgePair n) :
    ofEdgePairFun D = ofEdgePairList (List.ofFn D) := rfl

/-- `ofEdgePairFun D` is `2`-uniform. -/
lemma isUniform_ofEdgePairFun {n m : ℕ} (D : Fin m → EdgePair n) :
    (ofEdgePairFun D).IsUniform 2 :=
  isUniform_ofEdgePairList (List.ofFn D)

/-- `ofEdgePairFun D` has cardinality `m`. -/
@[simp] lemma card_ofEdgePairFun {n m : ℕ} (D : Fin m → EdgePair n) :
    (ofEdgePairFun D).card = m := by
  simp [ofEdgePairFun]

/-- Multiplicity of `e.toFinset` in `ofEdgePairFun D` equals the number of indices `i` with
`D i = e`. -/
lemma multiplicity_ofEdgePairFun {n m : ℕ} (D : Fin m → EdgePair n) (e : EdgePair n) :
    (ofEdgePairFun D).multiplicity e.toFinset = (Finset.univ.filter (fun i ↦ D i = e)).card := by
  classical
  induction m with
  | zero =>
    simp [multiplicity_def, ofEdgePairFun_def, ofEdgePairList_edges]
  | succ m ih =>
    have hcons : (ofEdgePairFun D).edges =
        (D 0).toFinset ::ₘ (ofEdgePairFun fun j : Fin m ↦ D j.succ).edges := by
      simp [ofEdgePairFun_def, ofEdgePairList_edges, List.ofFn_succ]
    rw [multiplicity_def, hcons, Multiset.count_cons, ← multiplicity_def,
      ih (fun j ↦ D j.succ)]
    have heq : (e.toFinset = (D 0).toFinset) ↔ D 0 = e := by
      rw [EdgePair.toFinset_injective.eq_iff, eq_comm]
    have hsplit : #{i : Fin (m + 1) | D i = e} =
        #{j : Fin m | D j.succ = e} + if D 0 = e then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
    rw [hsplit]
    by_cases h0 : D 0 = e
    · have h0' : e.toFinset = (D 0).toFinset := heq.mpr h0
      simp [h0, h0']
    · have h0' : e.toFinset ≠ (D 0).toFinset := fun hc ↦ h0 (heq.mp hc)
      simp [h0, h0']

/-- Auxiliary list-level shadow: all `|L|`-tuples `D : Fin L.length → EdgePair n` choosing
one doubleton from each `L.get i`. -/
def shadowList {n : ℕ} (L : List (Finset (Fin n))) : Finset (Fin L.length → EdgePair n) :=
  Fintype.piFinset (fun i : Fin L.length ↦ doubletons (L.get i))

/-- Definitional unfolding of `shadowList`. -/
lemma shadowList_def {n : ℕ} (L : List (Finset (Fin n))) :
    shadowList L = Fintype.piFinset (fun i : Fin L.length ↦ doubletons (L.get i)) := rfl

/-- Membership in `shadowList L`. -/
@[simp] lemma mem_shadowList {n : ℕ} (L : List (Finset (Fin n)))
    (D : Fin L.length → EdgePair n) :
    D ∈ shadowList L ↔ ∀ i : Fin L.length, D i ∈ doubletons (L.get i) := by
  simp [shadowList, Fintype.mem_piFinset]

/-- The cardinality of `shadowList L` is `∏ i, (L.get i).card.choose 2`. -/
@[simp] lemma card_shadowList {n : ℕ} (L : List (Finset (Fin n))) :
    (shadowList L).card = ∏ i : Fin L.length, (L.get i).card.choose 2 := by
  simp [shadowList, Fintype.card_piFinset]

private lemma shadowList_nil {n : ℕ} :
    shadowList (n := n) [] = {Fin.elim0} := by
  ext D
  simp only [List.length_nil, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ by
    subst h
    rw [mem_shadowList]
    intro i
    exact Fin.elim0 i⟩

/-! ### 2. Permutation-invariant multiset shadow `𝒮(ℋ)` (Definition `\label{shadow}`) -/

/-- Single-hyperedge shadow extension step on a multiset of `2`-uniform hypergraphs. -/
def shadowStep (n : ℕ) (H : Finset (Fin n)) (S : Multiset (HypergraphM n)) :
    Multiset (HypergraphM n) :=
  (doubletons H).val.bind fun e ↦ S.map fun 𝒟 ↦ 𝒟.cons e.toFinset (by rw [e.card_toFinset])

/-- `shadowStep` commutes for distinct hyperedges. -/
lemma shadowStep_comm {n : ℕ} (H₁ H₂ : Finset (Fin n))
    (S : Multiset (HypergraphM n)) :
    shadowStep n H₁ (shadowStep n H₂ S) = shadowStep n H₂ (shadowStep n H₁ S) := by
  simp only [shadowStep, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rw [Multiset.bind_bind]
  refine Multiset.bind_congr fun e₁ _ ↦ Multiset.bind_congr fun e₂ _ ↦ Multiset.map_congr rfl ?_
  intro 𝒟 _
  ext H
  simp [Multiset.cons_swap]

/-- `LeftCommutative` instance witness for `shadowStep n`. -/
lemma leftCommutative_shadowStep (n : ℕ) :
    LeftCommutative (shadowStep n) :=
  ⟨fun H₁ H₂ S ↦ shadowStep_comm H₁ H₂ S⟩

/-- **Shadow** `𝒮(ℋ)` of a multi-hypergraph `ℋ`, defined directly on `ℋ : HypergraphM n` as a
`Multiset (HypergraphM n)`: for `ℋ.edges = H₁ + ⋯ + Hₘ`, `ℋ.shadow` is the multiset of all
`2`-uniform hypergraphs formed by choosing one doubleton `Dᵢ ∈ binom(Hᵢ, 2)` for each hyperedge
`Hᵢ`. Because `Multiset` quotients out list ordering, folding `shadowStep` over `ℋ.edges` is
manifestly invariant under permutation of hyperedges. -/
def shadow {n : ℕ} (ℋ : HypergraphM n) : Multiset (HypergraphM n) :=
  have := leftCommutative_shadowStep n
  ℋ.edges.foldr (shadowStep n) {empty n}

/-- `shadow (empty n) = {empty n}`. -/
@[simp] lemma shadow_empty (n : ℕ) : (empty n).shadow = {empty n} := by
  have := leftCommutative_shadowStep n
  simp [shadow]

/-- Recursion of `shadow` under `cons`. -/
@[simp] lemma shadow_cons {n : ℕ} (H : Finset (Fin n)) (hH : 2 ≤ H.card) (ℋ : HypergraphM n) :
    (ℋ.cons H hH).shadow =
      (doubletons H).val.bind fun e ↦
        ℋ.shadow.map fun 𝒟 ↦ 𝒟.cons e.toFinset (by rw [e.card_toFinset]) := by
  have := leftCommutative_shadowStep n
  rw [shadow, cons_edges, Multiset.foldr_cons]
  rfl

/-- Identification of `(⟨↑L, _⟩).shadow` with the image of `shadowList L` under `ofEdgePairFun`. -/
lemma shadow_of_list {n : ℕ} (L : List (Finset (Fin n))) (hL : ∀ H ∈ L, 2 ≤ H.card) :
    (⟨↑L, fun H hH ↦ hL H (Multiset.mem_coe.mp hH)⟩ : HypergraphM n).shadow =
      (shadowList L).val.map ofEdgePairFun := by
  induction L with
  | nil =>
    have heq : (⟨↑([] : List (Finset (Fin n))), by simp⟩ : HypergraphM n) = empty n := rfl
    rw [heq, shadow_empty, shadowList_nil]
    have hemp : ofEdgePairFun (Fin.elim0 : Fin 0 → EdgePair n) = empty n := by
      ext; simp [ofEdgePairFun, ofEdgePairList_edges]
    simp [hemp]
  | cons H L ih =>
    have hH : 2 ≤ H.card := hL H (by simp)
    have hL' : ∀ H' ∈ L, 2 ≤ H'.card := fun H' hH' ↦ hL H' (by simp [hH'])
    have hcons : (⟨↑(H :: L), fun H' hH' ↦ hL H' (Multiset.mem_coe.mp hH')⟩ : HypergraphM n) =
        (⟨↑L, fun H' hH' ↦ hL' H' (Multiset.mem_coe.mp hH')⟩ : HypergraphM n).cons H hH := rfl
    rw [hcons, shadow_cons, ih hL']
    have hmap :
        ((doubletons H).val.bind fun e ↦
          ((shadowList L).val.map ofEdgePairFun).map
            fun 𝒟 ↦ 𝒟.cons e.toFinset (by rw [e.card_toFinset])) =
        (((doubletons H) ×ˢ (shadowList L)).val.map
          fun x : EdgePair n × (Fin L.length → EdgePair n) ↦
            ofEdgePairFun (Fin.cons x.1 x.2)) := by
      have hcomm :
          (fun x : EdgePair n × (Fin L.length → EdgePair n) ↦
            ofEdgePairFun (Fin.cons x.1 x.2)) =
          fun x ↦ (ofEdgePairFun x.2).cons x.1.toFinset (by rw [x.1.card_toFinset]) := by
        funext ⟨e, D⟩
        ext H'
        simp [ofEdgePairFun_def, ofEdgePairList_edges]
      rw [hcomm, Finset.product_val,
        show ((doubletons H).val ×ˢ (shadowList L).val) =
          (doubletons H).val.bind (fun a ↦ (shadowList L).val.map (Prod.mk a)) from rfl,
        Multiset.map_bind]
      refine Multiset.bind_congr fun e _ ↦ ?_
      simp [Multiset.map_map]
    rw [hmap]
    have hbij : (shadowList (H :: L)) =
        ((doubletons H) ×ˢ (shadowList L)).image
          (fun x : EdgePair n × (Fin L.length → EdgePair n) ↦
            (Fin.cons x.1 x.2 : Fin (H :: L).length → EdgePair n)) := by
      ext D'
      simp only [Finset.mem_image, Finset.mem_product, mem_shadowList, Prod.exists]
      constructor
      · intro hD'
        refine ⟨D' 0, fun j ↦ D' j.succ,
          ⟨by simpa using hD' 0, fun j ↦ by simpa using hD' j.succ⟩, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i <;> simp
      · rintro ⟨e, D, ⟨he, hD⟩, rfl⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa using he
        · intro j; simpa using hD j
    have hinj : Set.InjOn
        (fun x : EdgePair n × (Fin L.length → EdgePair n) ↦
          (Fin.cons x.1 x.2 : Fin (H :: L).length → EdgePair n))
        ↑((doubletons H) ×ˢ (shadowList L)) := by
      rintro ⟨e₁, D₁⟩ _ ⟨e₂, D₂⟩ _ h
      have he : e₁ = e₂ := by simpa using congr_fun h 0
      have hD : D₁ = D₂ := by funext j; simpa using congr_fun h j.succ
      exact Prod.ext he hD
    rw [hbij, Finset.image_val_of_injOn hinj, Multiset.map_map]
    rfl

/-- Every hypergraph `𝒟 ∈ ℋ.shadow` is `2`-uniform. -/
lemma isUniform_of_mem_shadow {n : ℕ} {ℋ 𝒟 : HypergraphM n} (h𝒟 : 𝒟 ∈ ℋ.shadow) :
    𝒟.IsUniform 2 := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction generalizing 𝒟 with
  | empty =>
    have heq : (⟨0, hE⟩ : HypergraphM n) = empty n := rfl
    rw [heq, shadow_empty, Multiset.mem_singleton] at h𝒟
    subst h𝒟
    intro H hH; simp at hH
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have h1 : (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH := rfl
    rw [h1, shadow_cons, Multiset.mem_bind] at h𝒟
    rcases h𝒟 with ⟨e, _, h𝒟'⟩
    rw [Multiset.mem_map] at h𝒟'
    rcases h𝒟' with ⟨𝒟₀, h𝒟₀, rfl⟩
    intro H' hH'
    rcases Multiset.mem_cons.mp hH' with rfl | hmem
    · exact e.card_toFinset
    · exact ih hE' h𝒟₀ H' hmem

/-- Every hypergraph `𝒟 ∈ ℋ.shadow` has the same number of hyperedges as `ℋ`. -/
lemma card_of_mem_shadow {n : ℕ} {ℋ 𝒟 : HypergraphM n} (h𝒟 : 𝒟 ∈ ℋ.shadow) :
    𝒟.card = ℋ.card := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction generalizing 𝒟 with
  | empty =>
    have heq : (⟨0, hE⟩ : HypergraphM n) = empty n := rfl
    rw [heq, shadow_empty, Multiset.mem_singleton] at h𝒟
    subst h𝒟; rfl
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have h1 : (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH := rfl
    rw [h1, shadow_cons, Multiset.mem_bind] at h𝒟
    rcases h𝒟 with ⟨e, _, h𝒟'⟩
    rw [Multiset.mem_map] at h𝒟'
    rcases h𝒟' with ⟨𝒟₀, h𝒟₀, rfl⟩
    rw [h1, card_cons, ih hE' h𝒟₀, card_cons]

/-- The cardinality of `ℋ.shadow` is `∏ H ∈ ℋ.edges, H.card.choose 2`. -/
@[simp] lemma card_shadow {n : ℕ} (ℋ : HypergraphM n) :
    ℋ.shadow.card = (ℋ.edges.map (fun H ↦ H.card.choose 2)).prod := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction with
  | empty =>
    have heq : (⟨0, hE⟩ : HypergraphM n) = empty n := rfl
    rw [heq, shadow_empty, Multiset.card_singleton, empty_edges, Multiset.map_zero,
      Multiset.prod_zero]
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have h1 : (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH := rfl
    rw [h1, shadow_cons, Multiset.card_bind]
    have hinner :
        Multiset.map (Multiset.card ∘ fun e : EdgePair n ↦
          Multiset.map (fun 𝒟 : HypergraphM n ↦ 𝒟.cons e.toFinset (by rw [e.card_toFinset]))
            (⟨E, hE'⟩ : HypergraphM n).shadow) (doubletons H).val =
          Multiset.replicate (doubletons H).card (⟨E, hE'⟩ : HypergraphM n).shadow.card := by
      simp only [Function.comp_def, Multiset.card_map]
      rw [Multiset.map_const', Finset.card_val]
    rw [hinner, Multiset.sum_replicate, smul_eq_mul, card_doubletons, ih hE', cons_edges,
      Multiset.map_cons, Multiset.prod_cons]

/-- `ℋ.shadow` is nonempty (its cardinality is positive). -/
lemma card_shadow_pos {n : ℕ} (ℋ : HypergraphM n) : 0 < ℋ.shadow.card := by
  rw [card_shadow]
  refine Multiset.prod_pos fun k hk ↦ ?_
  rw [Multiset.mem_map] at hk
  rcases hk with ⟨H, hH, rfl⟩
  exact Nat.choose_pos (ℋ.card_ge_two H hH)

/-- When `ℋ` is `2`-uniform, its shadow is the singleton multiset `{ℋ}`. -/
lemma shadow_eq_singleton_of_isUniform_two {n : ℕ} {ℋ : HypergraphM n}
    (hℋ : ℋ.IsUniform 2) : ℋ.shadow = {ℋ} := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction with
  | empty =>
    have heq : (⟨0, hE⟩ : HypergraphM n) = empty n := rfl
    rw [heq, shadow_empty]
  | cons H E ih =>
    have hH2 : H.card = 2 := hℋ H (Multiset.mem_cons_self _ _)
    have hH : 2 ≤ H.card := by omega
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have hE2 : (⟨E, hE'⟩ : HypergraphM n).IsUniform 2 :=
      fun H' hH' ↦ hℋ H' (Multiset.mem_cons_of_mem hH')
    have h1 : (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH := rfl
    rw [h1, shadow_cons, ih hE' hE2]
    have hdbl_card : (doubletons H).card = 1 := card_doubletons_eq_one hH2
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdbl_card
    have he_mem : e ∈ doubletons H := by rw [he]; simp
    have hsub : e.toFinset ⊆ H := (mem_doubletons H e).mp he_mem
    have heqH : e.toFinset = H := Finset.eq_of_subset_of_card_le hsub (by rw [e.card_toFinset, hH2])
    rw [he, Finset.singleton_val, Multiset.singleton_bind, Multiset.map_singleton]
    congr 1
    ext H'
    simp [cons_edges, heqH]

/-! ### 3. The Mixture Theorem (Section 2, Theorem 2.1 / `\label{mixture}`) -/

/-- Mixture theorem at the measure level on a hyperedge list `L`:
$$G(n, p; \mathcal{H}) = \left(\prod_{H \in \mathcal{H}} \frac{1}{\binom{|H|}{2}}\right)
  \sum_{\mathcal{D} \in \mathscr{S}(\mathcal{H})} G(n, p; \mathcal{D}).$$ -/
theorem binomialMultigraph_eq_mixture {n : ℕ} (p : I) (L : List (Finset (Fin n)))
    (hL : ∀ H ∈ L, 2 ≤ H.card) :
    binomialMultigraph p ⟨↑L, fun H hH ↦ hL H (Multiset.mem_coe.mp hH)⟩ =
      ((∏ i : Fin L.length, ((L.get i).card.choose 2 : ℝ≥0∞))⁻¹) •
        ∑ D ∈ shadowList L, binomialMultigraph p (ofEdgePairFun D) := by
  rw [binomialMultigraph_of_list p L hL]
  induction L with
  | nil =>
    simp only [binomialMultigraphList_nil, List.length_nil, Finset.univ_eq_empty,
      Finset.prod_empty, inv_one, one_smul]
    rw [shadowList_nil, Finset.sum_singleton]
    have hemp : ofEdgePairFun (Fin.elim0 : Fin 0 → EdgePair n) = HypergraphM.empty n := by
      ext; simp [ofEdgePairFun_def, ofEdgePairList_edges]
    rw [hemp, binomialMultigraph_empty]
  | cons H L ih =>
    have hH : 2 ≤ H.card := hL H (by simp)
    have hL' : ∀ H' ∈ L, 2 ≤ H'.card := fun H' hH' ↦ hL H' (by simp [hH'])
    rw [binomialMultigraphList_cons, ih hL', hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH]
    have hposH : 0 < (doubletons H).card := by rw [card_doubletons]; exact Nat.choose_pos hH
    have hconv_step : ∀ D ∈ shadowList L,
        multigraphConv (binomialMultigraph p (ofEdgePairFun D))
          (∑ e ∈ doubletons H, pairTrialLaw p e) =
        ∑ e ∈ doubletons H, binomialMultigraph p (ofEdgePairFun (Fin.cons e D)) := by
      intro D _
      rw [multigraphConv_comm, multigraphConv_sum_left]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hcons : ofEdgePairFun (Fin.cons e D) = ofEdgePairList (e :: List.ofFn D) := by
        rw [ofEdgePairFun_def, List.ofFn_succ]
        simp
      rw [hcons, binomialMultigraph_ofEdgePairList_cons]
      rfl
    rw [multigraphConv_smul_left,
      multigraphConv_comm,
      multigraphConv_smul_left,
      multigraphConv_sum_left]
    have hconv_all :
        ∑ D ∈ shadowList L, multigraphConv (binomialMultigraph p (ofEdgePairFun D))
          (∑ e ∈ doubletons H, pairTrialLaw p e) =
        ∑ D ∈ shadowList L, ∑ e ∈ doubletons H,
          binomialMultigraph p (ofEdgePairFun (Fin.cons e D)) :=
      Finset.sum_congr rfl fun D hD ↦ hconv_step D hD
    rw [hconv_all, smul_smul, Finset.smul_sum]
    have hprod :
        ((doubletons H).card : ℝ≥0∞)⁻¹ *
          (∏ i : Fin L.length, ((L.get i).card.choose 2 : ℝ≥0∞))⁻¹ =
        (∏ i : Fin (H :: L).length, (((H :: L).get i).card.choose 2 : ℝ≥0∞))⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by exact_mod_cast hposH.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), card_doubletons]
      congr 1
      change (H.card.choose 2 : ℝ≥0∞) * ∏ i : Fin L.length, ((L.get i).card.choose 2 : ℝ≥0∞) =
        ∏ i : Fin (L.length + 1), (((H :: L).get i).card.choose 2 : ℝ≥0∞)
      rw [Fin.prod_univ_succ]
      rfl
    rw [← Finset.smul_sum, hprod]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ ↦ Fin.cons x.2 x.1) ?_ ?_ ?_ ?_
    · rintro ⟨D, e⟩ hp
      rw [Finset.mem_product] at hp
      rw [mem_shadowList]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hp.2
      · intro j
        simpa using (mem_shadowList L D).mp hp.1 j
    · rintro ⟨D₁, e₁⟩ _ ⟨D₂, e₂⟩ _ h
      have he : e₁ = e₂ := by
        have := congr_fun h 0; simpa using this
      have hD : D₁ = D₂ := by
        funext j; have := congr_fun h j.succ; simpa using this
      exact Prod.ext hD he
    · intro D' hD'
      rw [mem_shadowList] at hD'
      refine ⟨(fun j ↦ D' j.succ, D' 0), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_shadowList]
        intro j
        simpa using hD' j.succ
      · simpa using hD' 0
      · funext i
        refine Fin.cases ?_ ?_ i <;> simp
    · rintro ⟨D, e⟩ _; rfl

/-- Mixture theorem directly on `ℋ : HypergraphM n` using the
permutation-invariant multiset shadow `ℋ.shadow`:
$$G(n, p; \mathcal{H}) = \left(\prod_{H \in \mathcal{H}} \frac{1}{\binom{|H|}{2}}\right)
  \sum_{\mathcal{D} \in \mathscr{S}(\mathcal{H})} G(n, p; \mathcal{D}).$$ -/
theorem binomialMultigraph_eq_shadow_mixture {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    binomialMultigraph p ℋ =
      (((ℋ.edges.map fun H ↦ (H.card.choose 2 : ℝ≥0∞)).prod)⁻¹) •
        (ℋ.shadow.map fun 𝒟 ↦ binomialMultigraph p 𝒟).sum := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Quotient.ind with
  | _ L =>
    have hL : ∀ H ∈ L, 2 ≤ H.card := fun H hH ↦ hE H (Multiset.mem_coe.mp hH)
    change binomialMultigraph p ⟨↑L, _⟩ =
      ((Multiset.map (fun H : Finset (Fin n) ↦ (H.card.choose 2 : ℝ≥0∞)) ↑L).prod)⁻¹ •
        ((⟨↑L, _⟩ : HypergraphM n).shadow.map fun 𝒟 ↦ binomialMultigraph p 𝒟).sum
    rw [shadow_of_list L hL, binomialMultigraph_eq_mixture p L hL]
    congr 1
    · congr 1
      rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    · rw [Multiset.map_map, Function.comp_def]
      rfl

private lemma eval_multiset_sum_measure {α : Type*} [MeasurableSpace α]
    (M : Multiset (Measure α)) (s : Set α) :
    M.sum s = (M.map fun μ ↦ μ s).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons μ M ih => simp [ih]

private lemma multiset_sum_ne_top {M : Multiset ℝ≥0∞} (hM : ∀ x ∈ M, x ≠ ⊤) :
    M.sum ≠ ⊤ := by
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    simp only [Multiset.sum_cons]
    exact ENNReal.add_ne_top.mpr ⟨hM x (Multiset.mem_cons_self _ _),
      ih (fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy))⟩

private lemma toReal_multiset_sum {M : Multiset ℝ≥0∞} (hM : ∀ x ∈ M, x ≠ ⊤) :
    M.sum.toReal = (M.map ENNReal.toReal).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    have hx : x ≠ ⊤ := hM x (Multiset.mem_cons_self _ _)
    have hM' : ∀ y ∈ M, y ≠ ⊤ := fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.sum_cons, ENNReal.toReal_add hx (multiset_sum_ne_top hM'), Multiset.map_cons,
      Multiset.sum_cons, ih hM']

private lemma toReal_multiset_prod {M : Multiset ℝ≥0∞} (hM : ∀ x ∈ M, x ≠ ⊤) :
    M.prod.toReal = (M.map ENNReal.toReal).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    have hx : x ≠ ⊤ := hM x (Multiset.mem_cons_self _ _)
    have hM' : ∀ y ∈ M, y ≠ ⊤ := fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.prod_cons, ENNReal.toReal_mul, Multiset.map_cons, Multiset.prod_cons, ih hM']

/-- Mixture theorem for any multigraph property `P : Set (Multigraph n)`:
$$\Pr(G(n, p; \mathcal{H}) \in P) =
  \left(\prod_{H \in \mathcal{H}} \frac{1}{\binom{|H|}{2}}\right)
  \sum_{\mathcal{D} \in \mathscr{S}(\mathcal{H})} \Pr(G(n, p; \mathcal{D}) \in P).$$ -/
theorem binomialMultigraph_real_apply_shadow_mixture {n : ℕ} (p : I) (ℋ : HypergraphM n)
    (P : Set (Multigraph n)) :
    (binomialMultigraph p ℋ).real P =
      ((ℋ.edges.map fun H ↦ (H.card.choose 2 : ℝ)).prod)⁻¹ *
        (ℋ.shadow.map fun 𝒟 ↦ (binomialMultigraph p 𝒟).real P).sum := by
  rw [binomialMultigraph_eq_shadow_mixture p ℋ]
  simp only [measureReal_def, smul_apply, smul_eq_mul, eval_multiset_sum_measure,
    Multiset.map_map, Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [toReal_multiset_sum (by
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨𝒟, _, rfl⟩
      exact measure_ne_top _ _),
    toReal_multiset_prod (by
      intro x hx
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨H, _, rfl⟩
      exact ENNReal.natCast_ne_top _),
    Multiset.map_map, Multiset.map_map]
  rfl

/-- List-indexed form of the mixture theorem for any multigraph property `P`. -/
theorem binomialMultigraph_real_apply_mixture {n : ℕ} (p : I) (L : List (Finset (Fin n)))
    (hL : ∀ H ∈ L, 2 ≤ H.card) (P : Set (Multigraph n)) :
    (binomialMultigraph p ⟨↑L, fun H hH ↦ hL H (Multiset.mem_coe.mp hH)⟩).real P =
      (∏ i : Fin L.length, ((L.get i).card.choose 2 : ℝ)⁻¹) *
        ∑ D ∈ shadowList L, (binomialMultigraph p (ofEdgePairFun D)).real P := by
  rw [binomialMultigraph_eq_mixture p L hL]
  simp only [measureReal_def, smul_apply, _root_.sum_apply, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun D _ ↦ measure_ne_top _ _)]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Uniform probability distribution on the shadow `ℋ.shadow` (with multiplicity): each
realization `𝒟 ∈ ℋ.shadow` receives weight `(ℋ.shadow.card)⁻¹`. -/
noncomputable def shadowMeasure {n : ℕ} (ℋ : HypergraphM n) : Measure (HypergraphM n) :=
  ((ℋ.shadow.card : ℝ≥0∞)⁻¹) • (ℋ.shadow.map Measure.dirac).sum

/-- Definitional unfolding of `shadowMeasure`. -/
lemma shadowMeasure_def {n : ℕ} (ℋ : HypergraphM n) :
    shadowMeasure ℋ = ((ℋ.shadow.card : ℝ≥0∞)⁻¹) • (ℋ.shadow.map Measure.dirac).sum := rfl

/-- Evaluation of `shadowMeasure ℋ` on a set `S : Set (HypergraphM n)`. -/
lemma shadowMeasure_apply {n : ℕ} (ℋ : HypergraphM n) (S : Set (HypergraphM n))
    [DecidablePred (· ∈ S)] :
    shadowMeasure ℋ S =
      ((ℋ.shadow.card : ℝ≥0∞)⁻¹) * ((ℋ.shadow.filter (· ∈ S)).card : ℝ≥0∞) := by
  rw [shadowMeasure_def, smul_apply, smul_eq_mul, eval_multiset_sum_measure, Multiset.map_map]
  congr 1
  simp only [Function.comp_def, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator,
    Pi.one_apply]
  suffices h : ∀ M : Multiset (HypergraphM n),
      (M.map fun 𝒟 ↦ if 𝒟 ∈ S then (1 : ℝ≥0∞) else 0).sum =
        ((M.filter (· ∈ S)).card : ℝ≥0∞) from h ℋ.shadow
  intro M
  induction M using Multiset.induction with
  | empty => simp
  | cons 𝒟 M ih =>
    by_cases h𝒟 : 𝒟 ∈ S
    · simp [h𝒟, ih, add_comm]
    · simp [h𝒟, ih]

/-- `shadowMeasure ℋ` is a probability measure for every `ℋ : HypergraphM n`. -/
instance isProbabilityMeasure_shadowMeasure {n : ℕ} (ℋ : HypergraphM n) :
    IsProbabilityMeasure (shadowMeasure ℋ) := by
  refine ⟨?_⟩
  rw [shadowMeasure_apply]
  simp only [Set.mem_univ, Multiset.filter_true]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_shadow_pos ℋ).ne')
    (ENNReal.natCast_ne_top _)

/-- Real event probability under `shadowMeasure ℋ`. -/
lemma shadowMeasure_real_apply {n : ℕ} (ℋ : HypergraphM n) (S : Set (HypergraphM n))
    [DecidablePred (· ∈ S)] :
    (shadowMeasure ℋ).real S = ((ℋ.shadow.filter (· ∈ S)).card : ℝ) / (ℋ.shadow.card : ℝ) := by
  rw [measureReal_def, shadowMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Disintegration form of the mixture theorem: `G(n, p; ℋ)` is the law obtained
by sampling `𝒟 ~ shadowMeasure ℋ` and then `G ~ G(n, p; 𝒟)`. -/
theorem binomialMultigraph_eq_bind_shadowMeasure {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    binomialMultigraph p ℋ = (shadowMeasure ℋ).bind (binomialMultigraph p) := by
  ext P _
  rw [Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    binomialMultigraph_eq_shadow_mixture, smul_apply, smul_eq_mul,
    eval_multiset_sum_measure, Multiset.map_map, Function.comp_def,
    shadowMeasure_def, lintegral_smul_measure]
  have hcard : (ℋ.shadow.card : ℝ≥0∞) =
      (ℋ.edges.map fun H ↦ (H.card.choose 2 : ℝ≥0∞)).prod := by
    rw [card_shadow]
    have hmap : ∀ E : Multiset ℕ,
        (E.prod : ℝ≥0∞) = (E.map Nat.cast).prod := by
      intro E
      induction E using Multiset.induction with
      | empty => simp
      | cons k E ih => simp [ih]
    rw [hmap, Multiset.map_map]
    rfl
  rw [hcard]
  congr 1
  suffices h : ∀ M : Multiset (HypergraphM n),
      (M.map fun 𝒟 ↦ binomialMultigraph p 𝒟 P).sum =
        ∫⁻ 𝒟, binomialMultigraph p 𝒟 P ∂(M.map Measure.dirac).sum from h ℋ.shadow
  intro M
  induction M using Multiset.induction with
  | empty => simp
  | cons 𝒟 M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, lintegral_add_measure, lintegral_dirac, ih]

end HypergraphM

end Papers.arxiv_2401_00543
