module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.MatchCompat

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Canonical Pairing Data for Good Embeddings (`app-classification.tex`)

Combinatorial bijection between paired `Good` embeddings contributing to the limiting Gaussian
moments of one-branch rooted trees and rescaled unlabeled scalar trees, and canonical
pairing data (`GoodPairData`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

/-- Embeddings of a concrete vector diagram `a p` sending root `0` to `i p`. -/
abbrev VecEmb {n q : ℕ} (a : Fin q → VectorDiagram) (i : Fin q → Fin n) (p : Fin q) : Type :=
  { φ : Fin ((a p).numNonRoot + 1) ↪ Fin n // φ 0 = i p }

/-- Combined tuple of vector and scalar embeddings in the joint moment expansion. -/
abbrev PhiType {n q r : ℕ} (a : Fin q → VectorDiagram) (b : Fin r → ScalarDiagram)
    (i : Fin q → Fin n) : Type :=
  (∀ p : Fin q, VecEmb a i p) × (∀ p : Fin r, Fin (b p).numVerts ↪ Fin n)

/-- Disjoint union of all non-root vector vertices and all scalar vertices. -/
abbrev VAll {q r : ℕ} (a : Fin q → VectorDiagram) (b : Fin r → ScalarDiagram) : Type :=
  (Σ p : Fin q, Fin (a p).numNonRoot) ⊕ (Σ p : Fin r, Fin (b p).numVerts)

theorem card_VAll {q r : ℕ} (a : Fin q → VectorDiagram) (b : Fin r → ScalarDiagram) :
    Fintype.card (VAll a b) =
      (∑ p : Fin q, (a p).numNonRoot) + ∑ p : Fin r, (b p).numVerts := by
  dsimp only [VAll]
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]

/-- Vertex realization map `gΦ` on `VAll a b`. -/
@[expose, reducible] def gPhi {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) : VAll a b → Fin n
  | Sum.inl ⟨p, u⟩ => (Φ.1 p).1 u.succ
  | Sum.inr ⟨p, v⟩ => (Φ.2 p) v

theorem gPhi_inl {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) (p : Fin q) (u : Fin (a p).numNonRoot) :
    gPhi Φ (Sum.inl ⟨p, u⟩) = (Φ.1 p).1 u.succ := rfl

theorem gPhi_inr {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) (p : Fin r) (v : Fin (b p).numVerts) :
    gPhi Φ (Sum.inr ⟨p, v⟩) = (Φ.2 p) v := rfl

/-- Combined multiset of embedded edges `E_all Φ`. -/
@[expose] def eAll {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) : Multiset (Sym2 (Fin n)) :=
  (∑ p : Fin q, (a p).edges1.map (Sym2.map (Φ.1 p).1)) +
    (∑ p : Fin r, (b p).edges1.map (Sym2.map (Φ.2 p)))

theorem eAll_eq {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) :
    eAll Φ = (∑ p : Fin q, (a p).edges1.map (Sym2.map (Φ.1 p).1)) +
      (∑ p : Fin r, (b p).edges1.map (Sym2.map (Φ.2 p))) := rfl

/-- Root image set `{i p : p ∈ Fin q}`. -/
@[expose] def rootSet {n q : ℕ} (i : Fin q → Fin n) : Finset (Fin n) :=
  Finset.univ.image i

/-- Non-root vertex image set outside `rootSet i`. -/
@[expose] def sOut {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) : Finset (Fin n) :=
  (Finset.univ.image (gPhi Φ)) \ rootSet i

/-- Combinatorial characterization of `Good` embeddings: all non-root images avoid `rootSet`,
every image vertex has fiber size `2`, and every embedded edge has multiplicity `2`. -/
@[expose] def IsPairedPhi {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {i : Fin q → Fin n} (Φ : PhiType a b i) : Prop :=
  (∀ x : VAll a b, gPhi Φ x ∉ rootSet i) ∧
  (∀ w ∈ sOut Φ, (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card = 2) ∧
  (∀ e ∈ eAll Φ, (eAll Φ).count e = 2)

/-- Ordered index pairs forming edges of a compatible matching on `Fin q`. -/
abbrev OrderedEdgeV {n q : ℕ} {σ : Fin q → OneBranchTree} {i : Fin q → Fin n}
    (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p))) :=
  { p : Fin q × Fin q // p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin q)) ∈ M_V.1.edges }

/-- Ordered index pairs forming edges of a compatible matching on `Fin r`. -/
abbrev OrderedEdgeS {r : ℕ} {τ : Fin r → UnlabeledTree}
    (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ) :=
  { p : Fin r × Fin r // p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin r)) ∈ M_S.1.edges }

/-- Canonical pairing data for a `Good` term in the joint moment expansion of `σ` and `τ`:
compatible matchings on `Fin q` and `Fin r`, diagram isomorphisms on each ordered pair
`{p₁ < p₂}`, and an injective placement of the glued quotient vertices outside `rootSet i`. -/
@[expose] def GoodPairData {n q r : ℕ} (a : Fin q → VectorDiagram) (b : Fin r → ScalarDiagram)
    (σ : Fin q → OneBranchTree) (i : Fin q → Fin n) (τ : Fin r → UnlabeledTree) : Type :=
  Σ (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)))
    (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ),
    (∀ e : OrderedEdgeV M_V, VectorDiagram.Iso (a e.1.1) (a e.1.2)) ×
    (∀ e : OrderedEdgeS M_S, ScalarDiagram.Iso (b e.1.1) (b e.1.2)) ×
    ((Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
      (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts) ↪ { y : Fin n // y ∉ rootSet i })

noncomputable instance instFintypeGoodPairData {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree} :
    Fintype (GoodPairData a b σ i τ) := by
  classical
  dsimp only [GoodPairData]
  exact @Sigma.instFintype _ _ (fun M_V ↦
    @Sigma.instFintype _ _ (fun M_S ↦ inferInstance) inferInstance) inferInstance

/-- Compatibility predicate linking a concrete embedding tuple `Φ` and pairing data `D`. -/
@[expose] def DataMatchesPhi {n q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    (Φ : PhiType a b i) (D : GoodPairData a b σ i τ) : Prop :=
  (∀ (e : OrderedEdgeV D.1) (x : Fin ((a e.1.1).numNonRoot + 1)),
    (Φ.1 e.1.2).1 ((D.2.2.1 e).toEquiv x) = (Φ.1 e.1.1).1 x) ∧
  (∀ (e : OrderedEdgeS D.2.1) (v : Fin (b e.1.1).numVerts),
    (Φ.2 e.1.2) ((D.2.2.2.1 e).toEquiv v) = (Φ.2 e.1.1) v) ∧
  (∀ (e : OrderedEdgeV D.1) (u : Fin (a e.1.1).numNonRoot),
    (D.2.2.2.2 (Sum.inl ⟨e, u⟩)).1 = (Φ.1 e.1.1).1 u.succ) ∧
  (∀ (e : OrderedEdgeS D.2.1) (v : Fin (b e.1.1).numVerts),
    (D.2.2.2.2 (Sum.inr ⟨e, v⟩)).1 = (Φ.2 e.1.1) v)

private abbrev blockOf {q r : ℕ} {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram} :
    VAll a b → Fin q ⊕ Fin r
  | Sum.inl ⟨p, _⟩ => Sum.inl p
  | Sum.inr ⟨p, _⟩ => Sum.inr p

/-- Unique ordered pair in `M_V` containing `p : Fin q`. -/
noncomputable def findPairV {n q : ℕ} {σ : Fin q → OneBranchTree} {i : Fin q → Fin n}
    (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p))) (p : Fin q) :
    { e : OrderedEdgeV M_V // p = e.1.1 ∨ p = e.1.2 } := by
  have hp_cov : p ∈ M_V.1.covered := by rw [M_V.1.covered_eq]; exact Finset.mem_univ p
  have hex_e : ∃ e ∈ M_V.1.edges, p ∈ e := Finset.mem_biUnion.mp hp_cov
  let e := hex_e.choose
  have he : e ∈ M_V.1.edges := hex_e.choose_spec.1
  have hpe : p ∈ e := hex_e.choose_spec.2
  have hex : ∃ p₁ p₂ : Fin q, p₁ < p₂ ∧ e = {p₁, p₂} :=
    finset_card_eq_two_ordered e (M_V.1.card_eq_two e he)
  let p₁ := hex.choose
  let p₂ := hex.choose_spec.choose
  have hp12 : p₁ < p₂ ∧ e = {p₁, p₂} := hex.choose_spec.choose_spec
  have hm : p ∈ ({p₁, p₂} : Finset (Fin q)) := hp12.2 ▸ hpe
  exact ⟨⟨(p₁, p₂), hp12.1, hp12.2 ▸ he⟩,
    by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm⟩

/-- Unique ordered pair in `M_S` containing `p : Fin r`. -/
noncomputable def findPairS {r : ℕ} {τ : Fin r → UnlabeledTree}
    (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ) (p : Fin r) :
    { e : OrderedEdgeS M_S // p = e.1.1 ∨ p = e.1.2 } := by
  have hp_cov : p ∈ M_S.1.covered := by rw [M_S.1.covered_eq]; exact Finset.mem_univ p
  have hex_e : ∃ e ∈ M_S.1.edges, p ∈ e := Finset.mem_biUnion.mp hp_cov
  let e := hex_e.choose
  have he : e ∈ M_S.1.edges := hex_e.choose_spec.1
  have hpe : p ∈ e := hex_e.choose_spec.2
  have hex : ∃ p₁ p₂ : Fin r, p₁ < p₂ ∧ e = {p₁, p₂} :=
    finset_card_eq_two_ordered e (M_S.1.card_eq_two e he)
  let p₁ := hex.choose
  let p₂ := hex.choose_spec.choose
  have hp12 : p₁ < p₂ ∧ e = {p₁, p₂} := hex.choose_spec.choose_spec
  have hm : p ∈ ({p₁, p₂} : Finset (Fin r)) := hp12.2 ▸ hpe
  exact ⟨⟨(p₁, p₂), hp12.1, hp12.2 ▸ he⟩,
    by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm⟩

theorem uniq_pairV {n q : ℕ} {σ : Fin q → OneBranchTree} {i : Fin q → Fin n}
    (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)))
    (p : Fin q) (e : OrderedEdgeV M_V) (hp : p ∈ ({e.1.1, e.1.2} : Finset (Fin q))) :
    (findPairV M_V p).1 = e := by
  let hfind := findPairV M_V p
  have hmem_find : p ∈ ({hfind.1.1.1, hfind.1.1.2} : Finset (Fin q)) := by
    rcases hfind.2 with h | h <;> simp [h]
  have hdisj := fun hne ↦ Finset.disjoint_left.mp
    (M_V.1.disjoint_edges _ hfind.1.2.2 _ e.2.2 hne) hmem_find hp
  have heq_set : ({hfind.1.1.1, hfind.1.1.2} : Finset (Fin q)) = {e.1.1, e.1.2} := by
    by_contra hne; exact hdisj hne
  have hm1 : hfind.1.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin q)) := heq_set ▸ (by simp)
  have hm2 : hfind.1.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin q)) := heq_set ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  have hl : hfind.1.1.1 < hfind.1.1.2 := hfind.1.2.1
  have hr : e.1.1 < e.1.2 := e.2.1
  change hfind.1 = e
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
  · have hlt : e.1.1 < e.1.1 := by rw [h1, h2] at hl; exact hl
    exact False.elim (lt_irrefl _ hlt)
  · exact Subtype.ext (Prod.ext h1 h2)
  · have hlt : e.1.2 < e.1.1 := by rw [h1, h2] at hl; exact hl
    exact False.elim (lt_asymm hr hlt)
  · have hlt : e.1.2 < e.1.2 := by rw [h1, h2] at hl; exact hl
    exact False.elim (lt_irrefl _ hlt)

theorem uniq_pairS {r : ℕ} {τ : Fin r → UnlabeledTree}
    (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ)
    (p : Fin r) (e : OrderedEdgeS M_S) (hp : p ∈ ({e.1.1, e.1.2} : Finset (Fin r))) :
    (findPairS M_S p).1 = e := by
  let hfind := findPairS M_S p
  have hmem_find : p ∈ ({hfind.1.1.1, hfind.1.1.2} : Finset (Fin r)) := by
    rcases hfind.2 with h | h <;> simp [h]
  have hdisj := fun hne ↦ Finset.disjoint_left.mp
    (M_S.1.disjoint_edges _ hfind.1.2.2 _ e.2.2 hne) hmem_find hp
  have heq_set : ({hfind.1.1.1, hfind.1.1.2} : Finset (Fin r)) = {e.1.1, e.1.2} := by
    by_contra hne; exact hdisj hne
  have hm1 : hfind.1.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin r)) := heq_set ▸ (by simp)
  have hm2 : hfind.1.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin r)) := heq_set ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  have hl : hfind.1.1.1 < hfind.1.1.2 := hfind.1.2.1
  have hr : e.1.1 < e.1.2 := e.2.1
  change hfind.1 = e
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
  · have hlt : e.1.1 < e.1.1 := by rw [h1, h2] at hl; exact hl
    exact False.elim (lt_irrefl _ hlt)
  · exact Subtype.ext (Prod.ext h1 h2)
  · have hlt : e.1.2 < e.1.1 := by rw [h1, h2] at hl; exact hl
    exact False.elim (lt_asymm hr hlt)
  · have hlt : e.1.2 < e.1.2 := by rw [h1, h2] at hl; exact hl
    exact False.elim (lt_irrefl _ hlt)

private noncomputable def mkVecIsoAux {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram} {i : Fin q → Fin n}
    (ha_prop : ∀ p : Fin q, (a p).IsProper)
    (Φ : { Φ : PhiType a b i // IsPairedPhi Φ })
    (mate : VAll a b → VAll a b)
    (hmate_spec : ∀ x, mate x ≠ x ∧ gPhi Φ.1 (mate x) = gPhi Φ.1 x)
    (hmate_uniq : ∀ x y, y ≠ x → gPhi Φ.1 y = gPhi Φ.1 x → y = mate x)
    (hmate_invol : ∀ x, mate (mate x) = x)
    (compMate : Fin q ⊕ Fin r → Fin q ⊕ Fin r)
    (hcomp_eq : ∀ x : VAll a b, blockOf (mate x) = compMate (blockOf x))
    (mateV : Fin q → Fin q)
    (hmateV_spec : ∀ p, compMate (Sum.inl p) = Sum.inl (mateV p) ∧ i p = i (mateV p))
    (hmateV_invol : ∀ p, mateV (mateV p) = p)
    (p₁ p₂ : Fin q) (hp : mateV p₁ = p₂) :
    { f : VectorDiagram.Iso (a p₁) (a p₂) //
      ∀ x : Fin ((a p₁).numNonRoot + 1), (Φ.1.1 p₂).1 (f.toEquiv x) = (Φ.1.1 p₁).1 x } := by
  classical
  obtain ⟨hno_root, _, he2⟩ := Φ.2
  have hmap_pair : ∀ u : Fin (a p₁).numNonRoot,
      ∃ u' : Fin (a p₂).numNonRoot, mate (Sum.inl ⟨p₁, u⟩) = Sum.inl ⟨p₂, u'⟩ := fun u ↦ by
    have hc := hcomp_eq (Sum.inl ⟨p₁, u⟩)
    rw [blockOf, (hmateV_spec p₁).1, hp] at hc
    rcases hmt : mate (Sum.inl ⟨p₁, u⟩) with ⟨p', u'⟩ | ⟨p', v'⟩
    · rw [hmt] at hc; simp only [blockOf, Sum.inl.injEq] at hc; subst hc; exact ⟨u', rfl⟩
    · rw [hmt] at hc; cases hc
  have hmap_pair_rev : ∀ u' : Fin (a p₂).numNonRoot,
      ∃ u : Fin (a p₁).numNonRoot, mate (Sum.inl ⟨p₂, u'⟩) = Sum.inl ⟨p₁, u⟩ := fun u' ↦ by
    have hc := hcomp_eq (Sum.inl ⟨p₂, u'⟩)
    have hp' : mateV p₂ = p₁ := hp ▸ hmateV_invol p₁
    rw [blockOf, (hmateV_spec p₂).1, hp'] at hc
    rcases hmt : mate (Sum.inl ⟨p₂, u'⟩) with ⟨p', u⟩ | ⟨p', v⟩
    · rw [hmt] at hc; simp only [blockOf, Sum.inl.injEq] at hc; subst hc; exact ⟨u, rfl⟩
    · rw [hmt] at hc; cases hc
  let f : Fin ((a p₁).numNonRoot + 1) → Fin ((a p₂).numNonRoot + 1) :=
    Fin.cases 0 (fun u ↦ (hmap_pair u).choose.succ)
  let g : Fin ((a p₂).numNonRoot + 1) → Fin ((a p₁).numNonRoot + 1) :=
    Fin.cases 0 (fun u' ↦ (hmap_pair_rev u').choose.succ)
  have hfg : ∀ x, g (f x) = x := fun x ↦ by
    refine Fin.cases rfl (fun u ↦ ?_) x
    dsimp only [f, g, Fin.cases_succ]
    have h1 := (hmap_pair u).choose_spec
    have h2 := (hmap_pair_rev (hmap_pair u).choose).choose_spec
    have hm : mate (Sum.inl ⟨p₂, (hmap_pair u).choose⟩) = Sum.inl ⟨p₁, u⟩ := by
      rw [← h1, hmate_invol]
    have hEq := h2.symm.trans hm
    simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hEq
    exact congrArg Fin.succ hEq
  have hgf : ∀ y, f (g y) = y := fun y ↦ by
    refine Fin.cases rfl (fun u' ↦ ?_) y
    dsimp only [f, g, Fin.cases_succ]
    have h1 := (hmap_pair_rev u').choose_spec
    have h2 := (hmap_pair (hmap_pair_rev u').choose).choose_spec
    have hm : mate (Sum.inl ⟨p₁, (hmap_pair_rev u').choose⟩) = Sum.inl ⟨p₂, u'⟩ := by
      rw [← h1, hmate_invol]
    have hEq := h2.symm.trans hm
    simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hEq
    exact congrArg Fin.succ hEq
  let eIso : Fin ((a p₁).numNonRoot + 1) ≃ Fin ((a p₂).numNonRoot + 1) := ⟨f, g, hfg, hgf⟩
  have hcomp_φ : ∀ x, (Φ.1.1 p₂).1 (eIso x) = (Φ.1.1 p₁).1 x := fun x ↦ by
    refine Fin.cases ?_ (fun u ↦ ?_) x
    · exact (Φ.1.1 p₂).2.trans ((hp ▸ (hmateV_spec p₁).2).symm.trans (Φ.1.1 p₁).2.symm)
    · change (Φ.1.1 p₂).1 (hmap_pair u).choose.succ = (Φ.1.1 p₁).1 u.succ
      have h1 := (hmap_pair u).choose_spec
      have hgx := (hmate_spec (Sum.inl ⟨p₁, u⟩)).2
      rw [h1] at hgx; exact hgx
  have hedg_eq : (a p₁).edges1.map (Sym2.map eIso) = (a p₂).edges1 := by
    have hinj : Function.Injective (Sym2.map (Φ.1.1 p₂).1) :=
      Sym2.map.injective (Φ.1.1 p₂).1.injective
    apply Multiset.map_injective hinj
    rw [Multiset.map_map]
    have hmap1 : (a p₁).edges1.map (Sym2.map (Φ.1.1 p₂).1 ∘ Sym2.map eIso) =
        (a p₁).edges1.map (Sym2.map (Φ.1.1 p₁).1) := by
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => simp [hcomp_φ]
    rw [hmap1]
    have hnod1 : ((a p₁).edges1.map (Sym2.map (Φ.1.1 p₁).1)).Nodup :=
      (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.1 p₁).1.injective) _).mpr (ha_prop p₁).2.1
    have hnod2 : ((a p₂).edges1.map (Sym2.map (Φ.1.1 p₂).1)).Nodup :=
      (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.1 p₂).1.injective) _).mpr (ha_prop p₂).2.1
    apply (Multiset.Nodup.ext hnod1 hnod2).mpr
    intro e'
    have hdir : ∀ (q₁ q₂ : Fin q), mateV q₁ = q₂ →
        e' ∈ (a q₁).edges1.map (Sym2.map (Φ.1.1 q₁).1) →
        e' ∈ (a q₂).edges1.map (Sym2.map (Φ.1.1 q₂).1) := fun q₁ q₂ hmq hm ↦ by
      obtain ⟨e₀, he₀, heq₀⟩ := Multiset.mem_map.mp hm
      have he'mem : e' ∈ eAll Φ.1 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr
        ⟨q₁, Finset.mem_univ _, heq₀ ▸ Multiset.mem_map_of_mem _ he₀⟩))
      have hc2 := he2 e' he'mem
      have hvec_only : ∀ q' : Fin q, q' ≠ q₁ →
          e' ∈ (a q').edges1.map (Sym2.map (Φ.1.1 q').1) → q' = q₂ := fun q' hq' hm' ↦ by
        have hex_x₀ : ∃ x₀ : Fin (a q₁).numNonRoot, (Φ.1.1 q₁).1 x₀.succ ∈ e' := by
          induction e₀ using Sym2.ind with | _ u v =>
          rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
            · exact False.elim ((ha_prop q₁).2.2 s(0, 0) he₀ (by simp))
            · exact ⟨v', by rw [← heq₀]; simp⟩
          · exact ⟨u', by rw [← heq₀]; simp⟩
        obtain ⟨x₀, hx₀m⟩ := hex_x₀
        obtain ⟨e₁, _, heq₁⟩ := Multiset.mem_map.mp hm'
        have hw : (Φ.1.1 q₁).1 x₀.succ ∈ e₁.map (Φ.1.1 q').1 := heq₁.symm ▸ hx₀m
        obtain ⟨z, _, hgz⟩ := Sym2.mem_map.mp hw
        rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨u', rfl⟩
        · exact False.elim (hno_root (Sum.inl ⟨q₁, x₀⟩) (Finset.mem_image.mpr
            ⟨q', Finset.mem_univ _, by dsimp only [gPhi]; exact (Φ.1.1 q').2.symm.trans hgz⟩))
        have hmt := hmate_uniq (Sum.inl ⟨q₁, x₀⟩) (Sum.inl ⟨q', u'⟩)
          (fun h ↦ hq' (by cases h; rfl)) hgz
        have hcmp := congrArg blockOf hmt
        rw [hcomp_eq, (hmateV_spec q₁).1, hmq] at hcmp
        exact Sum.inl.inj hcmp
      have hsc_no : ∀ s' : Fin r, e' ∉ (b s').edges1.map (Sym2.map (Φ.1.2 s')) := fun s' hm' ↦ by
        have hex_x₀ : ∃ x₀ : Fin (a q₁).numNonRoot, (Φ.1.1 q₁).1 x₀.succ ∈ e' := by
          induction e₀ using Sym2.ind with | _ u v =>
          rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
            · exact False.elim ((ha_prop q₁).2.2 s(0, 0) he₀ (by simp))
            · exact ⟨v', by rw [← heq₀]; simp⟩
          · exact ⟨u', by rw [← heq₀]; simp⟩
        obtain ⟨x₀, hx₀m⟩ := hex_x₀
        obtain ⟨e₁, _, heq₁⟩ := Multiset.mem_map.mp hm'
        have hw : (Φ.1.1 q₁).1 x₀.succ ∈ e₁.map (Φ.1.2 s') := heq₁.symm ▸ hx₀m
        obtain ⟨v', _, hgz⟩ := Sym2.mem_map.mp hw
        have hmt := hmate_uniq (Sum.inl ⟨q₁, x₀⟩) (Sum.inr ⟨s', v'⟩)
          (by intro h; cases h) hgz
        have hcmp := congrArg blockOf hmt
        rw [hcomp_eq, (hmateV_spec q₁).1] at hcmp
        cases hcmp
      by_contra hnot
      have hle1 : (eAll Φ.1).count e' ≤ 1 := by
        have hnodq₁ : ((a q₁).edges1.map (Sym2.map (Φ.1.1 q₁).1)).Nodup :=
          (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.1 q₁).1.injective) _).mpr
            (ha_prop q₁).2.1
        dsimp only [eAll]
        rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
          Finset.sum_eq_single q₁ (fun q' _ hq' ↦ Multiset.count_eq_zero.mpr fun hm' ↦
            hnot ((hvec_only q' hq' hm') ▸ hm'))
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_zero (fun s' _ ↦ Multiset.count_eq_zero.mpr (hsc_no s')), add_zero]
        exact Multiset.nodup_iff_count_le_one.mp hnodq₁ e'
      omega
    exact ⟨hdir p₁ p₂ hp, hdir p₂ p₁ (hp ▸ hmateV_invol p₁)⟩
  exact ⟨{ toEquiv := eIso
           map_root := rfl
           map_edges1 := hedg_eq
           map_edges2 := by simp [(ha_prop p₁).1, (ha_prop p₂).1] }, hcomp_φ⟩

private noncomputable def mkScIsoAux {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram} {i : Fin q → Fin n}
    (hb_prop : ∀ p : Fin r, (b p).IsProper)
    (Φ : { Φ : PhiType a b i // IsPairedPhi Φ })
    (mate : VAll a b → VAll a b)
    (hmate_spec : ∀ x, mate x ≠ x ∧ gPhi Φ.1 (mate x) = gPhi Φ.1 x)
    (hmate_uniq : ∀ x y, y ≠ x → gPhi Φ.1 y = gPhi Φ.1 x → y = mate x)
    (hmate_invol : ∀ x, mate (mate x) = x)
    (compMate : Fin q ⊕ Fin r → Fin q ⊕ Fin r)
    (hcomp_eq : ∀ x : VAll a b, blockOf (mate x) = compMate (blockOf x))
    (mateS : Fin r → Fin r)
    (hmateS_spec : ∀ p, compMate (Sum.inr p) = Sum.inr (mateS p))
    (hmateS_invol : ∀ p, mateS (mateS p) = p)
    (p₁ p₂ : Fin r) (hp : mateS p₁ = p₂) :
    { g : ScalarDiagram.Iso (b p₁) (b p₂) //
      ∀ v : Fin (b p₁).numVerts, (Φ.1.2 p₂) (g.toEquiv v) = (Φ.1.2 p₁) v } := by
  classical
  obtain ⟨hno_root, _, he2⟩ := Φ.2
  have hmap_pair : ∀ v : Fin (b p₁).numVerts,
      ∃ v' : Fin (b p₂).numVerts, mate (Sum.inr ⟨p₁, v⟩) = Sum.inr ⟨p₂, v'⟩ := fun v ↦ by
    have hc := hcomp_eq (Sum.inr ⟨p₁, v⟩)
    rw [blockOf, hmateS_spec p₁, hp] at hc
    rcases hmt : mate (Sum.inr ⟨p₁, v⟩) with ⟨p', u'⟩ | ⟨p', v'⟩
    · rw [hmt] at hc; cases hc
    · rw [hmt] at hc; simp only [blockOf, Sum.inr.injEq] at hc; subst hc; exact ⟨v', rfl⟩
  have hmap_pair_rev : ∀ v' : Fin (b p₂).numVerts,
      ∃ v : Fin (b p₁).numVerts, mate (Sum.inr ⟨p₂, v'⟩) = Sum.inr ⟨p₁, v⟩ := fun v' ↦ by
    have hc := hcomp_eq (Sum.inr ⟨p₂, v'⟩)
    have hp' : mateS p₂ = p₁ := hp ▸ hmateS_invol p₁
    rw [blockOf, hmateS_spec p₂, hp'] at hc
    rcases hmt : mate (Sum.inr ⟨p₂, v'⟩) with ⟨p', u⟩ | ⟨p', v⟩
    · rw [hmt] at hc; cases hc
    · rw [hmt] at hc; simp only [blockOf, Sum.inr.injEq] at hc; subst hc; exact ⟨v, rfl⟩
  let f : Fin (b p₁).numVerts → Fin (b p₂).numVerts := fun v ↦ (hmap_pair v).choose
  let g : Fin (b p₂).numVerts → Fin (b p₁).numVerts := fun v' ↦ (hmap_pair_rev v').choose
  have hfg : ∀ x, g (f x) = x := fun x ↦ by
    have h1 := (hmap_pair x).choose_spec
    have h2 := (hmap_pair_rev (hmap_pair x).choose).choose_spec
    have hm : mate (Sum.inr ⟨p₂, (hmap_pair x).choose⟩) = Sum.inr ⟨p₁, x⟩ := by
      rw [← h1, hmate_invol]
    have hEq := h2.symm.trans hm
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hEq
    exact hEq
  have hgf : ∀ y, f (g y) = y := fun y ↦ by
    have h1 := (hmap_pair_rev y).choose_spec
    have h2 := (hmap_pair (hmap_pair_rev y).choose).choose_spec
    have hm : mate (Sum.inr ⟨p₁, (hmap_pair_rev y).choose⟩) = Sum.inr ⟨p₂, y⟩ := by
      rw [← h1, hmate_invol]
    have hEq := h2.symm.trans hm
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hEq
    exact hEq
  let eIso : Fin (b p₁).numVerts ≃ Fin (b p₂).numVerts := ⟨f, g, hfg, hgf⟩
  have hcomp_φ : ∀ x, (Φ.1.2 p₂) (eIso x) = (Φ.1.2 p₁) x := fun x ↦ by
    change (Φ.1.2 p₂) (hmap_pair x).choose = (Φ.1.2 p₁) x
    have h1 := (hmap_pair x).choose_spec
    have hgx := (hmate_spec (Sum.inr ⟨p₁, x⟩)).2
    rw [h1] at hgx; exact hgx
  have hedg_eq : (b p₁).edges1.map (Sym2.map eIso) = (b p₂).edges1 := by
    apply Multiset.map_injective (Sym2.map.injective (Φ.1.2 p₂).injective)
    rw [Multiset.map_map]
    have hmap1 : (b p₁).edges1.map (Sym2.map (Φ.1.2 p₂) ∘ Sym2.map eIso) =
        (b p₁).edges1.map (Sym2.map (Φ.1.2 p₁)) := by
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => simp [hcomp_φ]
    rw [hmap1]
    have hnod1 : ((b p₁).edges1.map (Sym2.map (Φ.1.2 p₁))).Nodup :=
      (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.2 p₁).injective) _).mpr (hb_prop p₁).2.1
    have hnod2 : ((b p₂).edges1.map (Sym2.map (Φ.1.2 p₂))).Nodup :=
      (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.2 p₂).injective) _).mpr (hb_prop p₂).2.1
    apply (Multiset.Nodup.ext hnod1 hnod2).mpr
    intro e'
    have hdir : ∀ (q₁ q₂ : Fin r), mateS q₁ = q₂ →
        e' ∈ (b q₁).edges1.map (Sym2.map (Φ.1.2 q₁)) →
        e' ∈ (b q₂).edges1.map (Sym2.map (Φ.1.2 q₂)) := fun q₁ q₂ hmq hm ↦ by
      obtain ⟨e₀, he₀, heq₀⟩ := Multiset.mem_map.mp hm
      have he'mem : e' ∈ eAll Φ.1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr
        ⟨q₁, Finset.mem_univ _, heq₀ ▸ Multiset.mem_map_of_mem _ he₀⟩))
      have hc2 := he2 e' he'mem
      have hvec_no : ∀ s' : Fin q, e' ∉ (a s').edges1.map (Sym2.map (Φ.1.1 s').1) :=
        fun s' hm' ↦ by
        obtain ⟨x₀, hx₀m⟩ : ∃ x₀ : Fin (b q₁).numVerts, (Φ.1.2 q₁) x₀ ∈ e' := by
          induction e₀ using Sym2.ind with | _ u v => exact ⟨u, by rw [← heq₀]; simp⟩
        obtain ⟨e₁, _, heq₁⟩ := Multiset.mem_map.mp hm'
        have hw : (Φ.1.2 q₁) x₀ ∈ e₁.map (Φ.1.1 s').1 := heq₁.symm ▸ hx₀m
        obtain ⟨z, _, hgz⟩ := Sym2.mem_map.mp hw
        rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨u', rfl⟩
        · exact hno_root (Sum.inr ⟨q₁, x₀⟩) (Finset.mem_image.mpr
            ⟨s', Finset.mem_univ _, by dsimp only [gPhi]; exact (Φ.1.1 s').2.symm.trans hgz⟩)
        have hmt := hmate_uniq (Sum.inr ⟨q₁, x₀⟩) (Sum.inl ⟨s', u'⟩)
          (by intro h; cases h) hgz
        have hcmp := congrArg blockOf hmt
        rw [hcomp_eq, hmateS_spec q₁] at hcmp
        cases hcmp
      have hsc_only : ∀ q' : Fin r, q' ≠ q₁ →
          e' ∈ (b q').edges1.map (Sym2.map (Φ.1.2 q')) → q' = q₂ := fun q' hq' hm' ↦ by
        obtain ⟨x₀, hx₀m⟩ : ∃ x₀ : Fin (b q₁).numVerts, (Φ.1.2 q₁) x₀ ∈ e' := by
          induction e₀ using Sym2.ind with | _ u v => exact ⟨u, by rw [← heq₀]; simp⟩
        obtain ⟨e₁, _, heq₁⟩ := Multiset.mem_map.mp hm'
        have hw : (Φ.1.2 q₁) x₀ ∈ e₁.map (Φ.1.2 q') := heq₁.symm ▸ hx₀m
        obtain ⟨v', _, hgz⟩ := Sym2.mem_map.mp hw
        have hmt := hmate_uniq (Sum.inr ⟨q₁, x₀⟩) (Sum.inr ⟨q', v'⟩)
          (fun h ↦ hq' (by cases h; rfl)) hgz
        have hcmp := congrArg blockOf hmt
        rw [hcomp_eq, hmateS_spec q₁, hmq] at hcmp
        exact Sum.inr.inj hcmp
      by_contra hnot
      have hle1 : (eAll Φ.1).count e' ≤ 1 := by
        have hnodq₁ : ((b q₁).edges1.map (Sym2.map (Φ.1.2 q₁))).Nodup :=
          (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.2 q₁).injective) _).mpr
            (hb_prop q₁).2.1
        dsimp only [eAll]
        rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
          Finset.sum_eq_zero (fun s' _ ↦ Multiset.count_eq_zero.mpr (hvec_no s')),
          Finset.sum_eq_single q₁ (fun q' _ hq' ↦ Multiset.count_eq_zero.mpr fun hm' ↦
            hnot ((hsc_only q' hq' hm') ▸ hm'))
            (fun h ↦ False.elim (h (Finset.mem_univ _))), zero_add]
        exact Multiset.nodup_iff_count_le_one.mp hnodq₁ e'
      omega
    exact ⟨hdir p₁ p₂ hp, hdir p₂ p₁ (hp ▸ hmateS_invol p₁)⟩
  exact ⟨{ toEquiv := eIso
           map_edges1 := hedg_eq
           map_edges2 := by simp [(hb_prop p₁).1, (hb_prop p₂).1] }, hcomp_φ⟩

/-- Forward map from `IsPairedPhi Φ` to `GoodPairData` bundled with `DataMatchesPhi`. -/
noncomputable def pairedPhiToDataWithSpec {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    (ha_one : ∀ p : Fin q, (a p).IsOneBranchTree)
    (hb_tree : ∀ p : Fin r, (b p).IsTree)
    (hσ_iso : ∀ p₁ p₂ : Fin q, σ p₁ = σ p₂ ↔ Nonempty (VectorDiagram.Iso (a p₁) (a p₂)))
    (hτ_iso : ∀ p₁ p₂ : Fin r, τ p₁ = τ p₂ ↔ Nonempty (ScalarDiagram.Iso (b p₁) (b p₂)))
    (Φ : { Φ : PhiType a b i // IsPairedPhi Φ }) :
    { D : GoodPairData a b σ i τ // DataMatchesPhi Φ.1 D } := by
  classical
  have ha_prop : ∀ p, (a p).IsProper := fun p ↦ (ha_one p).1.1
  have hb_prop : ∀ p, (b p).IsProper := fun p ↦ (hb_tree p).1
  obtain ⟨hno_root, hfib2, he2⟩ := Φ.2
  have hmate_ex : ∀ x : VAll a b, ∃! y : VAll a b, y ≠ x ∧ gPhi Φ.1 y = gPhi Φ.1 x := fun x ↦ by
    have hmem : gPhi Φ.1 x ∈ sOut Φ.1 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hno_root x⟩
    have hc2 := hfib2 _ hmem
    have hxin : x ∈ Finset.univ.filter fun z : VAll a b ↦ gPhi Φ.1 z = gPhi Φ.1 x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hc1 : ((Finset.univ.filter fun z : VAll a b ↦ gPhi Φ.1 z = gPhi Φ.1 x).erase x).card =
        1 := by
      have := Finset.card_erase_add_one hxin; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
    have hym : y ∈ (Finset.univ.filter fun z : VAll a b ↦ gPhi Φ.1 z = gPhi Φ.1 x).erase x := by
      rw [hy]; simp
    obtain ⟨hne, hyf⟩ := Finset.mem_erase.mp hym
    refine ⟨y, ⟨hne, (Finset.mem_filter.mp hyf).2⟩, fun z hz ↦ ?_⟩
    have hzm : z ∈ (Finset.univ.filter fun z : VAll a b ↦ gPhi Φ.1 z = gPhi Φ.1 x).erase x :=
      Finset.mem_erase.mpr ⟨hz.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩⟩
    rw [hy, Finset.mem_singleton] at hzm; exact hzm
  let mate (x : VAll a b) : VAll a b := (hmate_ex x).choose
  have hmate_spec : ∀ x, mate x ≠ x ∧ gPhi Φ.1 (mate x) = gPhi Φ.1 x :=
    fun x ↦ (hmate_ex x).choose_spec.1
  have hmate_uniq : ∀ x y, y ≠ x → gPhi Φ.1 y = gPhi Φ.1 x → y = mate x :=
    fun x y hne hgx ↦ (hmate_ex x).choose_spec.2 y ⟨hne, hgx⟩
  have hmate_invol : ∀ x, mate (mate x) = x := fun x ↦
    (hmate_uniq (mate x) x (hmate_spec x).1.symm (hmate_spec x).2.symm).symm
  have hmate_comp_ne : ∀ x : VAll a b, blockOf (mate x) ≠ blockOf x := fun x hEq ↦ by
    have hx_ne := (hmate_spec x).1
    have hgx := (hmate_spec x).2
    rcases x with ⟨p, u⟩ | ⟨p, v⟩
    · rcases hmate : mate (Sum.inl ⟨p, u⟩) with ⟨p', u'⟩ | ⟨p', v'⟩
      · rw [hmate] at hEq hx_ne hgx
        simp only [blockOf, Sum.inl.injEq] at hEq
        subst p'
        have hu : u' = u := Fin.succ_inj.mp ((Φ.1.1 p).1.injective hgx)
        subst hu
        exact hx_ne rfl
      · rw [hmate] at hEq; simp [blockOf] at hEq
    · rcases hmate : mate (Sum.inr ⟨p, v⟩) with ⟨p', u'⟩ | ⟨p', v'⟩
      · rw [hmate] at hEq; simp [blockOf] at hEq
      · rw [hmate] at hEq hx_ne hgx
        simp only [blockOf, Sum.inr.injEq] at hEq
        subst p'
        have hv : v' = v := (Φ.1.2 p).injective hgx
        subst hv
        exact hx_ne rfl
  have hmate_adj_vec : ∀ (p : Fin q) (u₁ u₂ : Fin (a p).numNonRoot),
      (a p).underlyingGraph.Adj u₁.succ u₂.succ →
      blockOf (mate (Sum.inl ⟨p, u₁⟩)) = blockOf (mate (Sum.inl ⟨p, u₂⟩)) := by
    intro p u₁ u₂ hadj
    have he1 : s(u₁.succ, u₂.succ) ∈ (a p).edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h | h
      · exact h
      · rw [(ha_prop p).1] at h; exact False.elim (Multiset.notMem_zero _ h)
    let e' := s(u₁.succ, u₂.succ).map (Φ.1.1 p).1
    have he'_mem : e' ∈ eAll Φ.1 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr
      ⟨p, Finset.mem_univ _, Multiset.mem_map_of_mem _ he1⟩))
    have hcnt2 := he2 e' he'_mem
    have hother : (∃ p' : Fin q, p' ≠ p ∧ e' ∈ (a p').edges1.map (Sym2.map (Φ.1.1 p').1)) ∨
        (∃ p' : Fin r, e' ∈ (b p').edges1.map (Sym2.map (Φ.1.2 p'))) := by
      by_contra hno; push Not at hno
      have hle1 : (eAll Φ.1).count e' ≤ 1 := by
        have hnod : ((a p).edges1.map (Sym2.map (Φ.1.1 p).1)).Nodup :=
          (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.1 p).1.injective) _).mpr (ha_prop p).2.1
        dsimp only [eAll]
        rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
          Finset.sum_eq_single p (fun p' _ hne ↦ Multiset.count_eq_zero.mpr (hno.1 p' hne))
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_zero (fun p' _ ↦ Multiset.count_eq_zero.mpr (hno.2 p')), add_zero]
        exact Multiset.nodup_iff_count_le_one.mp hnod e'
      omega
    rcases hother with ⟨p', hpp', hp'⟩ | ⟨p', hp'⟩
    · obtain ⟨e₀, _, heq₀⟩ := Multiset.mem_map.mp hp'
      have hm1 : gPhi Φ.1 (Sum.inl ⟨p, u₁⟩) ∈ e₀.map (Φ.1.1 p').1 :=
        heq₀.symm ▸ (by simp [e', gPhi])
      have hm2 : gPhi Φ.1 (Sum.inl ⟨p, u₂⟩) ∈ e₀.map (Φ.1.1 p').1 :=
        heq₀.symm ▸ (by simp [e', gPhi])
      obtain ⟨z₁, _, hz₁⟩ := Sym2.mem_map.mp hm1
      obtain ⟨z₂, _, hz₂⟩ := Sym2.mem_map.mp hm2
      rcases Fin.eq_zero_or_eq_succ z₁ with rfl | ⟨v₁, rfl⟩
      · exact False.elim (hno_root (Sum.inl ⟨p, u₁⟩) (Finset.mem_image.mpr
          ⟨p', Finset.mem_univ _, by rw [← hz₁]; exact (Φ.1.1 p').2.symm⟩))
      rcases Fin.eq_zero_or_eq_succ z₂ with rfl | ⟨v₂, rfl⟩
      · exact False.elim (hno_root (Sum.inl ⟨p, u₂⟩) (Finset.mem_image.mpr
          ⟨p', Finset.mem_univ _, by rw [← hz₂]; exact (Φ.1.1 p').2.symm⟩))
      have h1 : mate (Sum.inl ⟨p, u₁⟩) = Sum.inl ⟨p', v₁⟩ :=
        (hmate_uniq (Sum.inl ⟨p, u₁⟩) (Sum.inl ⟨p', v₁⟩)
          (fun h ↦ hpp' (by cases h; rfl)) hz₁).symm
      have h2 : mate (Sum.inl ⟨p, u₂⟩) = Sum.inl ⟨p', v₂⟩ :=
        (hmate_uniq (Sum.inl ⟨p, u₂⟩) (Sum.inl ⟨p', v₂⟩)
          (fun h ↦ hpp' (by cases h; rfl)) hz₂).symm
      rw [h1, h2]
    · obtain ⟨e₀, _, heq₀⟩ := Multiset.mem_map.mp hp'
      have hm1 : gPhi Φ.1 (Sum.inl ⟨p, u₁⟩) ∈ e₀.map (Φ.1.2 p') :=
        heq₀.symm ▸ (by simp [e', gPhi])
      have hm2 : gPhi Φ.1 (Sum.inl ⟨p, u₂⟩) ∈ e₀.map (Φ.1.2 p') :=
        heq₀.symm ▸ (by simp [e', gPhi])
      obtain ⟨v₁, _, hz₁⟩ := Sym2.mem_map.mp hm1
      obtain ⟨v₂, _, hz₂⟩ := Sym2.mem_map.mp hm2
      have h1 : mate (Sum.inl ⟨p, u₁⟩) = Sum.inr ⟨p', v₁⟩ :=
        (hmate_uniq (Sum.inl ⟨p, u₁⟩) (Sum.inr ⟨p', v₁⟩) (by intro h; cases h) hz₁).symm
      have h2 : mate (Sum.inl ⟨p, u₂⟩) = Sum.inr ⟨p', v₂⟩ :=
        (hmate_uniq (Sum.inl ⟨p, u₂⟩) (Sum.inr ⟨p', v₂⟩) (by intro h; cases h) hz₂).symm
      rw [h1, h2]
  have hmate_adj_sc : ∀ (p : Fin r) (v₁ v₂ : Fin (b p).numVerts),
      (b p).underlyingGraph.Adj v₁ v₂ →
      blockOf (mate (Sum.inr ⟨p, v₁⟩)) = blockOf (mate (Sum.inr ⟨p, v₂⟩)) := by
    intro p v₁ v₂ hadj
    have he1 : s(v₁, v₂) ∈ (b p).edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h | h
      · exact h
      · rw [(hb_prop p).1] at h; exact False.elim (Multiset.notMem_zero _ h)
    let e' := s(v₁, v₂).map (Φ.1.2 p)
    have he'_mem : e' ∈ eAll Φ.1 := Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr
      ⟨p, Finset.mem_univ _, Multiset.mem_map_of_mem _ he1⟩))
    have hcnt2 := he2 e' he'_mem
    have hother : (∃ p' : Fin q, e' ∈ (a p').edges1.map (Sym2.map (Φ.1.1 p').1)) ∨
        (∃ p' : Fin r, p' ≠ p ∧ e' ∈ (b p').edges1.map (Sym2.map (Φ.1.2 p'))) := by
      by_contra hno; push Not at hno
      have hle1 : (eAll Φ.1).count e' ≤ 1 := by
        have hnod : ((b p).edges1.map (Sym2.map (Φ.1.2 p))).Nodup :=
          (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.2 p).injective) _).mpr (hb_prop p).2.1
        dsimp only [eAll]
        rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
          Finset.sum_eq_zero (fun p' _ ↦ Multiset.count_eq_zero.mpr (hno.1 p')),
          Finset.sum_eq_single p (fun p' _ hne ↦ Multiset.count_eq_zero.mpr (hno.2 p' hne))
            (fun h ↦ False.elim (h (Finset.mem_univ _))), zero_add]
        exact Multiset.nodup_iff_count_le_one.mp hnod e'
      omega
    rcases hother with ⟨p', hp'⟩ | ⟨p', hpp', hp'⟩
    · obtain ⟨e₀, _, heq₀⟩ := Multiset.mem_map.mp hp'
      have hm1 : gPhi Φ.1 (Sum.inr ⟨p, v₁⟩) ∈ e₀.map (Φ.1.1 p').1 :=
        heq₀.symm ▸ (by simp [e', gPhi])
      have hm2 : gPhi Φ.1 (Sum.inr ⟨p, v₂⟩) ∈ e₀.map (Φ.1.1 p').1 :=
        heq₀.symm ▸ (by simp [e', gPhi])
      obtain ⟨z₁, _, hz₁⟩ := Sym2.mem_map.mp hm1
      obtain ⟨z₂, _, hz₂⟩ := Sym2.mem_map.mp hm2
      rcases Fin.eq_zero_or_eq_succ z₁ with rfl | ⟨u₁, rfl⟩
      · exact False.elim (hno_root (Sum.inr ⟨p, v₁⟩) (Finset.mem_image.mpr
          ⟨p', Finset.mem_univ _, by rw [← hz₁]; exact (Φ.1.1 p').2.symm⟩))
      rcases Fin.eq_zero_or_eq_succ z₂ with rfl | ⟨u₂, rfl⟩
      · exact False.elim (hno_root (Sum.inr ⟨p, v₂⟩) (Finset.mem_image.mpr
          ⟨p', Finset.mem_univ _, by rw [← hz₂]; exact (Φ.1.1 p').2.symm⟩))
      have h1 : mate (Sum.inr ⟨p, v₁⟩) = Sum.inl ⟨p', u₁⟩ :=
        (hmate_uniq (Sum.inr ⟨p, v₁⟩) (Sum.inl ⟨p', u₁⟩) (by intro h; cases h) hz₁).symm
      have h2 : mate (Sum.inr ⟨p, v₂⟩) = Sum.inl ⟨p', u₂⟩ :=
        (hmate_uniq (Sum.inr ⟨p, v₂⟩) (Sum.inl ⟨p', u₂⟩) (by intro h; cases h) hz₂).symm
      rw [h1, h2]
    · obtain ⟨e₀, _, heq₀⟩ := Multiset.mem_map.mp hp'
      have hm1 : gPhi Φ.1 (Sum.inr ⟨p, v₁⟩) ∈ e₀.map (Φ.1.2 p') :=
        heq₀.symm ▸ (by simp [e', gPhi])
      have hm2 : gPhi Φ.1 (Sum.inr ⟨p, v₂⟩) ∈ e₀.map (Φ.1.2 p') :=
        heq₀.symm ▸ (by simp [e', gPhi])
      obtain ⟨w₁, _, hz₁⟩ := Sym2.mem_map.mp hm1
      obtain ⟨w₂, _, hz₂⟩ := Sym2.mem_map.mp hm2
      have h1 : mate (Sum.inr ⟨p, v₁⟩) = Sum.inr ⟨p', w₁⟩ :=
        (hmate_uniq (Sum.inr ⟨p, v₁⟩) (Sum.inr ⟨p', w₁⟩)
          (fun h ↦ hpp' (by cases h; rfl)) hz₁).symm
      have h2 : mate (Sum.inr ⟨p, v₂⟩) = Sum.inr ⟨p', w₂⟩ :=
        (hmate_uniq (Sum.inr ⟨p, v₂⟩) (Sum.inr ⟨p', w₂⟩)
          (fun h ↦ hpp' (by cases h; rfl)) hz₂).symm
      rw [h1, h2]
  have hconst_vec : ∀ (p : Fin q) (u₁ u₂ : Fin (a p).numNonRoot),
      blockOf (mate (Sum.inl ⟨p, u₁⟩)) = blockOf (mate (Sum.inl ⟨p, u₂⟩)) := fun p u₁ u₂ ↦ by
    induction (oneBranchTree_nonRoot_connected (ha_one p) u₁ u₂) with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hmate_adj_vec p _ _ hadj)
  have hconst_sc : ∀ (p : Fin r) (v₁ v₂ : Fin (b p).numVerts),
      blockOf (mate (Sum.inr ⟨p, v₁⟩)) = blockOf (mate (Sum.inr ⟨p, v₂⟩)) := fun p v₁ v₂ ↦ by
    obtain ⟨qwalk⟩ := (hb_tree p).2.connected v₁ v₂
    induction qwalk with
    | nil => rfl
    | cons hadj _ ih => exact (hmate_adj_sc p _ _ hadj).trans ih
  let compMate : Fin q ⊕ Fin r → Fin q ⊕ Fin r
    | Sum.inl p => blockOf (mate (Sum.inl ⟨p, ⟨0, oneBranchTree_one_le_numNonRoot (ha_one p)⟩⟩))
    | Sum.inr p =>
      blockOf (mate (Sum.inr ⟨p, ⟨0, by have := scalarTree_two_le_numVerts (hb_tree p); omega⟩⟩))
  have hcomp_eq : ∀ x : VAll a b, blockOf (mate x) = compMate (blockOf x) := fun x ↦ by
    rcases x with ⟨p, u⟩ | ⟨p, v⟩
    · exact hconst_vec p u _
    · exact hconst_sc p v _
  have hcomp_ne : ∀ c : Fin q ⊕ Fin r, compMate c ≠ c := fun c ↦ by
    rcases c with p | p
    · exact hmate_comp_ne (Sum.inl ⟨p, ⟨0, oneBranchTree_one_le_numNonRoot (ha_one p)⟩⟩)
    · exact hmate_comp_ne
        (Sum.inr ⟨p, ⟨0, by have := scalarTree_two_le_numVerts (hb_tree p); omega⟩⟩)
  have hcomp_invol : ∀ c : Fin q ⊕ Fin r, compMate (compMate c) = c := fun c ↦ by
    rcases c with p | p
    · let x₀ : VAll a b := Sum.inl ⟨p, ⟨0, oneBranchTree_one_le_numNonRoot (ha_one p)⟩⟩
      change compMate (blockOf (mate x₀)) = blockOf x₀
      rw [← hcomp_eq (mate x₀), hmate_invol]
    · let x₀ : VAll a b :=
        Sum.inr ⟨p, ⟨0, by have := scalarTree_two_le_numVerts (hb_tree p); omega⟩⟩
      change compMate (blockOf (mate x₀)) = blockOf x₀
      rw [← hcomp_eq (mate x₀), hmate_invol]
  have hcomp_vec_spec : ∀ p₁ : Fin q,
      ∃ p₂ : Fin q, compMate (Sum.inl p₁) = Sum.inl p₂ ∧ i p₁ = i p₂ := by
    intro p₁
    obtain ⟨u₀, hu₀, _⟩ := oneBranchTree_unique_rootNeighbor (ha_one p₁)
    have he1 : s(0, u₀.succ) ∈ (a p₁).edges1 := by
      have hmem : s(0, u₀.succ) ∈ (a p₁).allEdges := hu₀.2
      rcases Multiset.mem_add.mp hmem with h | h
      · exact h
      · rw [(ha_prop p₁).1] at h; exact False.elim (Multiset.notMem_zero _ h)
    let e' := s(0, u₀.succ).map (Φ.1.1 p₁).1
    have he'_mem : e' ∈ eAll Φ.1 := Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr
      ⟨p₁, Finset.mem_univ _, Multiset.mem_map_of_mem _ he1⟩))
    have hcnt2 := he2 e' he'_mem
    have hother : (∃ p₂ : Fin q, p₂ ≠ p₁ ∧ e' ∈ (a p₂).edges1.map (Sym2.map (Φ.1.1 p₂).1)) ∨
        (∃ p₂ : Fin r, e' ∈ (b p₂).edges1.map (Sym2.map (Φ.1.2 p₂))) := by
      by_contra hno; push Not at hno
      have hle1 : (eAll Φ.1).count e' ≤ 1 := by
        have hnod : ((a p₁).edges1.map (Sym2.map (Φ.1.1 p₁).1)).Nodup :=
          (multiset_nodup_map_iff (Sym2.map.injective (Φ.1.1 p₁).1.injective) _).mpr
            (ha_prop p₁).2.1
        dsimp only [eAll]
        rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum',
          Finset.sum_eq_single p₁ (fun p' _ hne ↦ Multiset.count_eq_zero.mpr (hno.1 p' hne))
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_zero (fun p' _ ↦ Multiset.count_eq_zero.mpr (hno.2 p')), add_zero]
        exact Multiset.nodup_iff_count_le_one.mp hnod e'
      omega
    rcases hother with ⟨p₂, hpp, hp₂⟩ | ⟨p₂, hp₂⟩
    · obtain ⟨e₀, _, heq₀⟩ := Multiset.mem_map.mp hp₂
      have hm_u : gPhi Φ.1 (Sum.inl ⟨p₁, u₀⟩) ∈ e₀.map (Φ.1.1 p₂).1 :=
        heq₀.symm ▸ (by simp [e', gPhi])
      have hm_i : i p₁ ∈ e₀.map (Φ.1.1 p₂).1 := by
        rw [heq₀, ← (Φ.1.1 p₁).2]; simp [e']
      obtain ⟨z_u, _, hzu⟩ := Sym2.mem_map.mp hm_u
      obtain ⟨z_i, _, hzi⟩ := Sym2.mem_map.mp hm_i
      rcases Fin.eq_zero_or_eq_succ z_u with rfl | ⟨v_u, rfl⟩
      · exact False.elim (hno_root (Sum.inl ⟨p₁, u₀⟩) (Finset.mem_image.mpr
          ⟨p₂, Finset.mem_univ _, by rw [← hzu]; exact (Φ.1.1 p₂).2.symm⟩))
      have hmate_u : mate (Sum.inl ⟨p₁, u₀⟩) = Sum.inl ⟨p₂, v_u⟩ :=
        (hmate_uniq (Sum.inl ⟨p₁, u₀⟩) (Sum.inl ⟨p₂, v_u⟩)
          (fun h ↦ hpp (by cases h; rfl)) hzu).symm
      have hzi0 : z_i = 0 := by
        by_contra hnz
        obtain ⟨v_i, rfl⟩ := Fin.exists_succ_eq.mpr hnz
        exact hno_root (Sum.inl ⟨p₂, v_i⟩) (Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, hzi.symm⟩)
      subst hzi0
      refine ⟨p₂, ?_, ?_⟩
      · rw [← hcomp_eq (Sum.inl ⟨p₁, u₀⟩), hmate_u]
      · exact hzi.symm.trans (Φ.1.1 p₂).2
    · obtain ⟨e₀, _, heq₀⟩ := Multiset.mem_map.mp hp₂
      have hm_i : i p₁ ∈ e₀.map (Φ.1.2 p₂) := by
        rw [heq₀, ← (Φ.1.1 p₁).2]; simp [e']
      obtain ⟨v_i, _, hzi⟩ := Sym2.mem_map.mp hm_i
      exact False.elim (hno_root (Sum.inr ⟨p₂, v_i⟩)
        (Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, hzi.symm⟩))
  let mateV (p : Fin q) : Fin q := (hcomp_vec_spec p).choose
  have hmateV_spec : ∀ p, compMate (Sum.inl p) = Sum.inl (mateV p) ∧ i p = i (mateV p) :=
    fun p ↦ (hcomp_vec_spec p).choose_spec
  have hmateV_ne : ∀ p, mateV p ≠ p := fun p hEq ↦
    hcomp_ne (Sum.inl p) (by rw [(hmateV_spec p).1, hEq])
  have hmateV_invol : ∀ p, mateV (mateV p) = p := fun p ↦ by
    have h1 := congrArg compMate (hmateV_spec p).1
    rw [hcomp_invol (Sum.inl p), (hmateV_spec (mateV p)).1] at h1
    exact (Sum.inl.inj h1).symm
  have hcomp_sc_spec : ∀ p₁ : Fin r, ∃ p₂ : Fin r, compMate (Sum.inr p₁) = Sum.inr p₂ :=
    fun p₁ ↦ by
    cases hcm : compMate (Sum.inr p₁) with
    | inl p' =>
      have h1 := congrArg compMate hcm
      rw [hcomp_invol (Sum.inr p₁), (hmateV_spec p').1] at h1
      cases h1
    | inr p₂ => exact ⟨p₂, rfl⟩
  let mateS (p : Fin r) : Fin r := (hcomp_sc_spec p).choose
  have hmateS_spec : ∀ p, compMate (Sum.inr p) = Sum.inr (mateS p) :=
    fun p ↦ (hcomp_sc_spec p).choose_spec
  have hmateS_ne : ∀ p, mateS p ≠ p := fun p hEq ↦
    hcomp_ne (Sum.inr p) (by rw [hmateS_spec p, hEq])
  have hmateS_invol : ∀ p, mateS (mateS p) = p := fun p ↦ by
    have h1 := congrArg compMate (hmateS_spec p)
    rw [hcomp_invol (Sum.inr p), hmateS_spec (mateS p)] at h1
    exact (Sum.inr.inj h1).symm
  let mkVecIso := mkVecIsoAux ha_prop Φ mate hmate_spec hmate_uniq hmate_invol
    compMate hcomp_eq mateV hmateV_spec hmateV_invol
  let mkScIso := mkScIsoAux hb_prop Φ mate hmate_spec hmate_uniq hmate_invol
    compMate hcomp_eq mateS hmateS_spec hmateS_invol
  let edgesV : Finset (Finset (Fin q)) := Finset.univ.image fun p : Fin q ↦ {p, mateV p}
  let edgesS : Finset (Finset (Fin r)) := Finset.univ.image fun p : Fin r ↦ {p, mateS p}
  let M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)) :=
    ⟨{ edges := edgesV
       subset_ground := fun _ _ _ _ ↦ Finset.mem_univ _
       card_eq_two := fun e he ↦ by
         obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
         exact Finset.card_pair (hmateV_ne p).symm
       disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦ by
         obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h₁
         obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp h₂
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
         rcases hx1 with rfl | hx1 <;> rcases hx2 with rfl | hx2
         · exact hne rfl
         · exact hne (by rw [hx2, hmateV_invol p₂, Finset.pair_comm])
         · exact hne (by rw [hx1, hmateV_invol p₁, Finset.pair_comm])
         · have hp : p₁ = p₂ := by rw [← hmateV_invol p₁, ← hx1, hx2, hmateV_invol p₂]
           subst hp; exact hne rfl
       covered_eq := by
         ext p
         refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
         exact Finset.mem_biUnion.mpr
           ⟨{p, mateV p}, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
             Finset.mem_insert_self _ _⟩ },
     fun e he x hx y hy ↦ by
       obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
       have hcompat_p : (σ p, i p) = (σ (mateV p), i (mateV p)) :=
         Prod.ext ((hσ_iso p (mateV p)).mpr ⟨(mkVecIso p (mateV p) rfl).1⟩) (hmateV_spec p).2
       simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
       rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
         [rfl; exact hcompat_p; exact hcompat_p.symm; rfl]⟩
  let M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ :=
    ⟨{ edges := edgesS
       subset_ground := fun _ _ _ _ ↦ Finset.mem_univ _
       card_eq_two := fun e he ↦ by
         obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
         exact Finset.card_pair (hmateS_ne p).symm
       disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦ by
         obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h₁
         obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp h₂
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
         rcases hx1 with rfl | hx1 <;> rcases hx2 with rfl | hx2
         · exact hne rfl
         · exact hne (by rw [hx2, hmateS_invol p₂, Finset.pair_comm])
         · exact hne (by rw [hx1, hmateS_invol p₁, Finset.pair_comm])
         · have hp : p₁ = p₂ := by rw [← hmateS_invol p₁, ← hx1, hx2, hmateS_invol p₂]
           subst hp; exact hne rfl
       covered_eq := by
         ext p
         refine ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ?_⟩
         exact Finset.mem_biUnion.mpr
           ⟨{p, mateS p}, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩,
             Finset.mem_insert_self _ _⟩ },
     fun e he x hx y hy ↦ by
       obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
       have hcompat_p : τ p = τ (mateS p) :=
         (hτ_iso p (mateS p)).mpr ⟨(mkScIso p (mateS p) rfl).1⟩
       simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
       rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
         [rfl; exact hcompat_p; exact hcompat_p.symm; rfl]⟩
  have hpair_V : ∀ e : OrderedEdgeV M_V, mateV e.1.1 = e.1.2 := fun e ↦ by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp e.2.2
    have h1 : e.1.1 ∈ ({p, mateV p} : Finset (Fin q)) := hp ▸ (by simp)
    have h2 : e.1.2 ∈ ({p, mateV p} : Finset (Fin q)) := hp ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hlt : p < p := by simpa [h1, h2] using e.2.1
      exact False.elim (lt_irrefl _ hlt)
    · rw [h1, h2]
    · rw [h1, h2, hmateV_invol]
    · have hlt : mateV p < mateV p := by simpa [h1, h2] using e.2.1
      exact False.elim (lt_irrefl _ hlt)
  have hpair_S : ∀ e : OrderedEdgeS M_S, mateS e.1.1 = e.1.2 := fun e ↦ by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp e.2.2
    have h1 : e.1.1 ∈ ({p, mateS p} : Finset (Fin r)) := hp ▸ (by simp)
    have h2 : e.1.2 ∈ ({p, mateS p} : Finset (Fin r)) := hp ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hlt : p < p := by simpa [h1, h2] using e.2.1
      exact False.elim (lt_irrefl _ hlt)
    · rw [h1, h2]
    · rw [h1, h2, hmateS_invol]
    · have hlt : mateS p < mateS p := by simpa [h1, h2] using e.2.1
      exact False.elim (lt_irrefl _ hlt)
  let Hfun : (Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
      (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts) → { y : Fin n // y ∉ rootSet i }
    | Sum.inl ⟨e, u⟩ => ⟨(Φ.1.1 e.1.1).1 u.succ, hno_root (Sum.inl ⟨e.1.1, u⟩)⟩
    | Sum.inr ⟨e, v⟩ => ⟨(Φ.1.2 e.1.1) v, hno_root (Sum.inr ⟨e.1.1, v⟩)⟩
  have hH_inj : Function.Injective Hfun := by
    have pair_lt_uniq_V : ∀ e₁ e₂ : OrderedEdgeV M_V,
        e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 → e₁ = e₂ := fun e₁ e₂ h ↦ by
      apply Subtype.ext; apply Prod.ext
      · rcases h with heq | heq
        · exact heq
        · have hm1 := hpair_V e₁; have hm2 := hpair_V e₂
          have : e₁.1.2 = e₂.1.1 := by rw [← hm1, heq, ← hm2, hmateV_invol]
          have hlt1 := e₁.2.1; have hlt2 := e₂.2.1; omega
      · have hm1 := hpair_V e₁; have hm2 := hpair_V e₂
        rcases h with heq | heq
        · rw [← hm1, ← hm2, heq]
        · have : e₁.1.2 = e₂.1.1 := by rw [← hm1, heq, ← hm2, hmateV_invol]
          have hlt1 := e₁.2.1; have hlt2 := e₂.2.1; omega
    have pair_lt_uniq_S : ∀ e₁ e₂ : OrderedEdgeS M_S,
        e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 → e₁ = e₂ := fun e₁ e₂ h ↦ by
      apply Subtype.ext; apply Prod.ext
      · rcases h with heq | heq
        · exact heq
        · have hm1 := hpair_S e₁; have hm2 := hpair_S e₂
          have : e₁.1.2 = e₂.1.1 := by rw [← hm1, heq, ← hm2, hmateS_invol]
          have hlt1 := e₁.2.1; have hlt2 := e₂.2.1; omega
      · have hm1 := hpair_S e₁; have hm2 := hpair_S e₂
        rcases h with heq | heq
        · rw [← hm1, ← hm2, heq]
        · have : e₁.1.2 = e₂.1.1 := by rw [← hm1, heq, ← hm2, hmateS_invol]
          have hlt1 := e₁.2.1; have hlt2 := e₂.2.1; omega
    intro z₁ z₂ hEq
    have hv : (Hfun z₁).1 = (Hfun z₂).1 := congrArg Subtype.val hEq
    rcases z₁ with ⟨e₁, u₁⟩ | ⟨e₁, v₁⟩ <;> rcases z₂ with ⟨e₂, u₂⟩ | ⟨e₂, v₂⟩
    · dsimp only [Hfun] at hv
      by_cases he : e₁.1.1 = e₂.1.1
      · have heq := pair_lt_uniq_V e₁ e₂ (Or.inl he)
        have hstep : ∀ e₂' : OrderedEdgeV M_V, e₁ = e₂' →
            ∀ u₂' : Fin (a e₂'.1.1).numNonRoot,
              (Φ.1.1 e₁.1.1).1 u₁.succ = (Φ.1.1 e₂'.1.1).1 u₂'.succ →
              (Sum.inl ⟨e₁, u₁⟩ : (Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
                (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts)) = Sum.inl ⟨e₂', u₂'⟩ := by
          rintro _ rfl u₂' hv'
          have hu : u₁ = u₂' := Fin.succ_inj.mp ((Φ.1.1 e₁.1.1).1.injective hv')
          subst hu; rfl
        exact hstep e₂ heq u₂ hv
      · have hm := (hmate_uniq (Sum.inl ⟨e₁.1.1, u₁⟩) (Sum.inl ⟨e₂.1.1, u₂⟩)
          (fun h ↦ he (Sum.inl.inj (congrArg blockOf h)).symm) hv.symm).symm
        have hcmp := congrArg blockOf hm
        rw [hcomp_eq, (hmateV_spec e₁.1.1).1, hpair_V e₁] at hcmp
        have h12 : e₁.1.2 = e₂.1.1 := Sum.inl.inj hcmp
        have hm2 : mateV e₂.1.1 = e₁.1.1 := by rw [← h12, ← hpair_V e₁, hmateV_invol]
        have he12 : e₁.1.1 = e₂.1.2 := hm2.symm.trans (hpair_V e₂)
        have heq := pair_lt_uniq_V e₁ e₂ (Or.inr he12)
        exact False.elim (he (congrArg (fun x ↦ x.1.1) heq))
    · dsimp only [Hfun] at hv
      have hm := (hmate_uniq (Sum.inl ⟨e₁.1.1, u₁⟩) (Sum.inr ⟨e₂.1.1, v₂⟩)
        (by intro h; cases h) hv.symm).symm
      have hcmp := congrArg blockOf hm
      rw [hcomp_eq, (hmateV_spec e₁.1.1).1] at hcmp; cases hcmp
    · dsimp only [Hfun] at hv
      have hm := (hmate_uniq (Sum.inr ⟨e₁.1.1, v₁⟩) (Sum.inl ⟨e₂.1.1, u₂⟩)
        (by intro h; cases h) hv.symm).symm
      have hcmp := congrArg blockOf hm
      rw [hcomp_eq, hmateS_spec e₁.1.1] at hcmp; cases hcmp
    · dsimp only [Hfun] at hv
      by_cases he : e₁.1.1 = e₂.1.1
      · have heq := pair_lt_uniq_S e₁ e₂ (Or.inl he)
        have hstep : ∀ e₂' : OrderedEdgeS M_S, e₁ = e₂' →
            ∀ v₂' : Fin (b e₂'.1.1).numVerts,
              (Φ.1.2 e₁.1.1) v₁ = (Φ.1.2 e₂'.1.1) v₂' →
              (Sum.inr ⟨e₁, v₁⟩ : (Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
                (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts)) = Sum.inr ⟨e₂', v₂'⟩ := by
          rintro _ rfl v₂' hv'
          have hv_eq : v₁ = v₂' := (Φ.1.2 e₁.1.1).injective hv'
          subst hv_eq; rfl
        exact hstep e₂ heq v₂ hv
      · have hm := (hmate_uniq (Sum.inr ⟨e₁.1.1, v₁⟩) (Sum.inr ⟨e₂.1.1, v₂⟩)
          (fun h ↦ he (Sum.inr.inj (congrArg blockOf h)).symm) hv.symm).symm
        have hcmp := congrArg blockOf hm
        rw [hcomp_eq, hmateS_spec e₁.1.1, hpair_S e₁] at hcmp
        have h12 : e₁.1.2 = e₂.1.1 := Sum.inr.inj hcmp
        have hm2 : mateS e₂.1.1 = e₁.1.1 := by rw [← h12, ← hpair_S e₁, hmateS_invol]
        have he12 : e₁.1.1 = e₂.1.2 := hm2.symm.trans (hpair_S e₂)
        have heq := pair_lt_uniq_S e₁ e₂ (Or.inr he12)
        exact False.elim (he (congrArg (fun x ↦ x.1.1) heq))
  let D : GoodPairData a b σ i τ :=
    ⟨M_V, M_S, fun e ↦ (mkVecIso e.1.1 e.1.2 (hpair_V e)).1,
      fun e ↦ (mkScIso e.1.1 e.1.2 (hpair_S e)).1, ⟨Hfun, hH_inj⟩⟩
  have hD : DataMatchesPhi Φ.1 D := by
    refine ⟨fun e x ↦ (mkVecIso e.1.1 e.1.2 (hpair_V e)).2 x,
      fun e v ↦ (mkScIso e.1.1 e.1.2 (hpair_S e)).2 v, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact ⟨D, hD⟩

private lemma fin_cast_zero {m k : ℕ} (h : Fin (m + 1) = Fin (k + 1)) :
    (cast h (0 : Fin (m + 1)) : Fin (k + 1)) = 0 := by
  have hcard : Nat.card (Fin (m + 1)) = Nat.card (Fin (k + 1)) := congrArg Nat.card h
  simp only [Nat.card_fin] at hcard
  have hk : m = k := Nat.succ.inj hcard
  subst hk; rfl

private lemma fin_cast_succ_ne_zero {m k : ℕ} (h : Fin (m + 1) = Fin (k + 1)) (u : Fin m) :
    (cast h u.succ : Fin (k + 1)) ≠ 0 := by
  have hcard : Nat.card (Fin (m + 1)) = Nat.card (Fin (k + 1)) := congrArg Nat.card h
  simp only [Nat.card_fin] at hcard
  have hk : m = k := Nat.succ.inj hcard
  subst hk; exact Fin.succ_ne_zero u

/-- Inverse map from `GoodPairData` to `IsPairedPhi Φ` bundled with `DataMatchesPhi`. -/
noncomputable def dataToPairedPhiWithSpec {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    (ha_one : ∀ p : Fin q, (a p).IsOneBranchTree)
    (hb_tree : ∀ p : Fin r, (b p).IsTree)
    (D : GoodPairData a b σ i τ) :
    { Φ : { Φ : PhiType a b i // IsPairedPhi Φ } // DataMatchesPhi Φ.1 D } := by
  classical
  have ha_prop : ∀ p, (a p).IsProper := fun p ↦ (ha_one p).1.1
  have hb_prop : ∀ p, (b p).IsProper := fun p ↦ (hb_tree p).1
  rcases D with ⟨M_V, M_S, F_V, F_S, H⟩
  let ψV (e : OrderedEdgeV M_V) : Fin ((a e.1.1).numNonRoot + 1) ↪ Fin n :=
    ⟨Fin.cases (i e.1.1) (fun u ↦ (H (Sum.inl ⟨e, u⟩)).1), by
      intro x y hxy
      induction x using Fin.cases with
      | zero =>
        induction y using Fin.cases with
        | zero => rfl
        | succ v =>
          dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
          have hmem : i e.1.1 ∈ rootSet i := Finset.mem_image_of_mem i (Finset.mem_univ e.1.1)
          rw [hxy] at hmem
          exact False.elim ((H (Sum.inl ⟨e, v⟩)).2 hmem)
      | succ u =>
        induction y using Fin.cases with
        | zero =>
          dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
          have hmem : i e.1.1 ∈ rootSet i := Finset.mem_image_of_mem i (Finset.mem_univ e.1.1)
          rw [← hxy] at hmem
          exact False.elim ((H (Sum.inl ⟨e, u⟩)).2 hmem)
        | succ v =>
          dsimp only [Fin.cases_succ] at hxy
          have hin := H.injective (Subtype.ext hxy)
          cases hin; rfl⟩
  let ηS (e : OrderedEdgeS M_S) : Fin (b e.1.1).numVerts ↪ Fin n :=
    ⟨fun v ↦ (H (Sum.inr ⟨e, v⟩)).1, fun v₁ v₂ h ↦ by
      have hin := H.injective (Subtype.ext h); cases hin; rfl⟩
  let φVecFun (p : Fin q) (fp : { e : OrderedEdgeV M_V // p = e.1.1 ∨ p = e.1.2 }) :
      VecEmb a i p :=
    let e := fp.1
    if hp : p = e.1.1 then
      ⟨((Equiv.cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp)).toEmbedding).trans
        (ψV e), by
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.cast_apply,
          fin_cast_zero]
        rw [hp]; rfl⟩
    else
      have hp2 : p = e.1.2 := fp.2.elim (fun h ↦ absurd h hp) id
      have hi_eq : i e.1.1 = i e.1.2 :=
        congrArg Prod.snd (M_V.2 {e.1.1, e.1.2} e.2.2 e.1.1 (by simp) e.1.2 (by simp))
      ⟨((Equiv.cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp2)).trans
        (F_V e).toEquiv.symm).toEmbedding.trans (ψV e), by
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply,
          Equiv.cast_apply, fin_cast_zero]
        rw [(F_V e).toEquiv.symm_apply_eq.mpr (F_V e).map_root.symm]
        rw [hp2, ← hi_eq]; rfl⟩
  let ψScFun (p : Fin r) (fp : { e : OrderedEdgeS M_S // p = e.1.1 ∨ p = e.1.2 }) :
      Fin (b p).numVerts ↪ Fin n :=
    let e := fp.1
    if hp : p = e.1.1 then
      ((Equiv.cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp)).toEmbedding).trans (ηS e)
    else
      have hp2 : p = e.1.2 := fp.2.elim (fun h ↦ absurd h hp) id
      ((Equiv.cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp2)).trans
        (F_S e).toEquiv.symm).toEmbedding.trans (ηS e)
  let φVec (p : Fin q) : VecEmb a i p := φVecFun p (findPairV M_V p)
  let ψSc (p : Fin r) : Fin (b p).numVerts ↪ Fin n := ψScFun p (findPairS M_S p)
  let Φ : PhiType a b i := (φVec, ψSc)
  have hφ_fst : ∀ (p : Fin q) (e : OrderedEdgeV M_V) (_ : (findPairV M_V p).1 = e)
      (hp : p = e.1.1) (x : Fin ((a p).numNonRoot + 1)),
      (φVec p).1 x = ψV e (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp) x) := by
    intro p e hfp hp x
    change (φVecFun p (findPairV M_V p)).1 x = _
    have haux : ∀ fp' : { e' : OrderedEdgeV M_V // p = e'.1.1 ∨ p = e'.1.2 }, fp'.1 = e →
        (φVecFun p fp').1 x =
          ψV e (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp) x) := by
      rintro ⟨e', hmem⟩ rfl
      dsimp only [φVecFun]
      rw [dite_eq_left hp]; rfl
    exact haux (findPairV M_V p) hfp
  have hφ_snd : ∀ (p : Fin q) (e : OrderedEdgeV M_V) (_ : (findPairV M_V p).1 = e)
      (hp : p = e.1.2) (x : Fin ((a p).numNonRoot + 1)),
      (φVec p).1 x = ψV e ((F_V e).toEquiv.symm
        (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp) x)) := by
    intro p e hfp hp x
    change (φVecFun p (findPairV M_V p)).1 x = _
    have haux : ∀ fp' : { e' : OrderedEdgeV M_V // p = e'.1.1 ∨ p = e'.1.2 }, fp'.1 = e →
        (φVecFun p fp').1 x = ψV e ((F_V e).toEquiv.symm
          (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp) x)) := by
      rintro ⟨e', hmem⟩ rfl
      dsimp only [φVecFun]
      rw [dite_eq_right (by rw [hp]; exact e'.2.1.ne')]; rfl
    exact haux (findPairV M_V p) hfp
  have hψ_fst : ∀ (p : Fin r) (e : OrderedEdgeS M_S) (_ : (findPairS M_S p).1 = e)
      (hp : p = e.1.1) (v : Fin (b p).numVerts),
      ψSc p v = ηS e (cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp) v) := by
    intro p e hfp hp v
    change ψScFun p (findPairS M_S p) v = _
    have haux : ∀ fp' : { e' : OrderedEdgeS M_S // p = e'.1.1 ∨ p = e'.1.2 }, fp'.1 = e →
        ψScFun p fp' v = ηS e (cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp) v) := by
      rintro ⟨e', hmem⟩ rfl
      dsimp only [ψScFun]
      rw [dite_eq_left hp]; rfl
    exact haux (findPairS M_S p) hfp
  have hψ_snd : ∀ (p : Fin r) (e : OrderedEdgeS M_S) (_ : (findPairS M_S p).1 = e)
      (hp : p = e.1.2) (v : Fin (b p).numVerts),
      ψSc p v = ηS e ((F_S e).toEquiv.symm
        (cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp) v)) := by
    intro p e hfp hp v
    change ψScFun p (findPairS M_S p) v = _
    have haux : ∀ fp' : { e' : OrderedEdgeS M_S // p = e'.1.1 ∨ p = e'.1.2 }, fp'.1 = e →
        ψScFun p fp' v = ηS e ((F_S e).toEquiv.symm
          (cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp) v)) := by
      rintro ⟨e', hmem⟩ rfl
      dsimp only [ψScFun]
      rw [dite_eq_right (by rw [hp]; exact e'.2.1.ne')]; rfl
    exact haux (findPairS M_S p) hfp
  have hφ_pre : ∀ (p : Fin q) (u : Fin (a p).numNonRoot),
      ∃ (e : OrderedEdgeV M_V) (u' : Fin (a e.1.1).numNonRoot),
        (φVec p).1 u.succ = (H (Sum.inl ⟨e, u'⟩)).1 := by
    intro p u
    let fp := findPairV M_V p
    rcases fp.2 with hp | hp
    · have hne : (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp) u.succ :
          Fin ((a fp.1.1.1).numNonRoot + 1)) ≠ 0 := fin_cast_succ_ne_zero _ u
      obtain ⟨u', hu'⟩ := Fin.exists_succ_eq.mpr hne
      refine ⟨fp.1, u', ?_⟩
      rw [hφ_fst p fp.1 rfl hp u.succ, ← hu']
      rfl
    · have hne : (F_V fp.1).toEquiv.symm
          (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) hp) u.succ) ≠ 0 := fun h0 ↦ by
        have h1 := ((F_V fp.1).toEquiv.symm_apply_eq).mp h0
        rw [(F_V fp.1).map_root] at h1
        exact fin_cast_succ_ne_zero _ u h1
      obtain ⟨u', hu'⟩ := Fin.exists_succ_eq.mpr hne
      refine ⟨fp.1, u', ?_⟩
      rw [hφ_snd p fp.1 rfl hp u.succ, ← hu']
      rfl
  have hψ_pre : ∀ (p : Fin r) (v : Fin (b p).numVerts),
      ∃ (e : OrderedEdgeS M_S) (v' : Fin (b e.1.1).numVerts),
        ψSc p v = (H (Sum.inr ⟨e, v'⟩)).1 := by
    intro p v
    let fp := findPairS M_S p
    rcases fp.2 with hp | hp
    · refine ⟨fp.1, cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp) v, ?_⟩
      rw [hψ_fst p fp.1 rfl hp v]
      rfl
    · refine ⟨fp.1, (F_S fp.1).toEquiv.symm
          (cast (congrArg (fun idx ↦ Fin (b idx).numVerts) hp) v), ?_⟩
      rw [hψ_snd p fp.1 rfl hp v]
      rfl
  have hno_root_Φ : ∀ x : VAll a b, gPhi Φ x ∉ rootSet i := fun x ↦ by
    rcases x with ⟨p, u⟩ | ⟨p, v⟩
    · obtain ⟨e, u', hu'⟩ := hφ_pre p u
      dsimp only [gPhi, Φ]; rw [hu']; exact (H (Sum.inl ⟨e, u'⟩)).2
    · obtain ⟨e, v', hv'⟩ := hψ_pre p v
      dsimp only [gPhi, Φ]; rw [hv']; exact (H (Sum.inr ⟨e, v'⟩)).2
  have hΦ_edge_pairV : ∀ (p : Fin q) (e : OrderedEdgeV M_V), p = e.1.1 ∨ p = e.1.2 →
      (a p).edges1.map (Sym2.map (φVec p).1) = (a e.1.1).edges1.map (Sym2.map (ψV e)) := by
    intro p e hp
    have hfp : (findPairV M_V p).1 = e := uniq_pairV M_V p e (by rcases hp with rfl | rfl <;> simp)
    rcases hp with rfl | rfl
    · refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff]; left; constructor
      · rw [hφ_fst e.1.1 e hfp rfl]; rfl
      · rw [hφ_fst e.1.1 e hfp rfl]; rfl
    · rw [← (F_V e).map_edges1, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, Sym2.eq_iff]; left; constructor
      · rw [hφ_snd e.1.2 e hfp rfl]; simp
      · rw [hφ_snd e.1.2 e hfp rfl]; simp
  have hΦ_edge_pairS : ∀ (p : Fin r) (e : OrderedEdgeS M_S), p = e.1.1 ∨ p = e.1.2 →
      (b p).edges1.map (Sym2.map (ψSc p)) = (b e.1.1).edges1.map (Sym2.map (ηS e)) := by
    intro p e hp
    have hfp : (findPairS M_S p).1 = e := uniq_pairS M_S p e (by rcases hp with rfl | rfl <;> simp)
    rcases hp with rfl | rfl
    · refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff]; left; constructor
      · rw [hψ_fst e.1.1 e hfp rfl]; rfl
      · rw [hψ_fst e.1.1 e hfp rfl]; rfl
    · rw [← (F_S e).map_edges1, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, Sym2.eq_iff]; left; constructor
      · rw [hψ_snd e.1.2 e hfp rfl]; simp
      · rw [hψ_snd e.1.2 e hfp rfl]; simp
  have hΦ_fib2 : ∀ w ∈ sOut Φ, (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card = 2 := by
    intro w hw
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw).1
    have hex_z : ∃ z, (H z).1 = gPhi Φ x₀ := by
      rcases x₀ with ⟨p, u⟩ | ⟨p, v⟩
      · obtain ⟨e, u', hu'⟩ := hφ_pre p u
        exact ⟨Sum.inl ⟨e, u'⟩, by simp [gPhi, Φ, hu']⟩
      · obtain ⟨e, v', hv'⟩ := hψ_pre p v
        exact ⟨Sum.inr ⟨e, v'⟩, by simp [gPhi, Φ, hv']⟩
    obtain ⟨z, hz⟩ := hex_z
    rw [← hz]
    rcases z with ⟨e, u'⟩ | ⟨e, v'⟩
    · have hu2 : ((F_V e).toEquiv u'.succ) ≠ 0 := fun h0 ↦
        Fin.succ_ne_zero u' ((F_V e).toEquiv.injective (h0.trans (F_V e).map_root.symm))
      obtain ⟨v₂, hv₂⟩ := Fin.exists_succ_eq.mpr hu2
      have hx1 : gPhi Φ (Sum.inl ⟨e.1.1, u'⟩) = (H (Sum.inl ⟨e, u'⟩)).1 := by
        have hfp := uniq_pairV M_V e.1.1 e (by simp)
        dsimp only [gPhi, Φ]
        rw [hφ_fst e.1.1 e hfp rfl]; rfl
      have hx2 : gPhi Φ (Sum.inl ⟨e.1.2, v₂⟩) = (H (Sum.inl ⟨e, u'⟩)).1 := by
        have hfp := uniq_pairV M_V e.1.2 e (by simp)
        dsimp only [gPhi, Φ]
        rw [hφ_snd e.1.2 e hfp rfl]
        have hsym : (F_V e).toEquiv.symm
            (cast (congrArg (fun idx ↦ Fin ((a idx).numNonRoot + 1)) (rfl : e.1.2 = e.1.2))
              v₂.succ) = u'.succ := by
          rw [cast_eq, (F_V e).toEquiv.symm_apply_eq]; exact hv₂
        rw [hsym]; rfl
      have hpair_set : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = (H (Sum.inl ⟨e, u'⟩)).1) =
          {Sum.inl ⟨e.1.1, u'⟩, Sum.inl ⟨e.1.2, v₂⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hgx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hx1; exact hx2]⟩
        rcases x with ⟨p, u⟩ | ⟨p, v⟩
        · dsimp only [gPhi, Φ] at hgx
          rcases (findPairV M_V p).2 with hp | hp
          · have hstep : ∀ (e' : OrderedEdgeV M_V) (_ : (findPairV M_V p).1 = e')
                (hp' : p = e'.1.1), (φVec p).1 u.succ = (H (Sum.inl ⟨e, u'⟩)).1 →
                Sum.inl (⟨p, u⟩ : Σ q', Fin (a q').numNonRoot) =
                  (Sum.inl ⟨e.1.1, u'⟩ : VAll a b) := by
              intro e' hfp' hp' hval
              rw [hφ_fst p e' hfp' hp'] at hval
              subst hp'
              change (H (Sum.inl ⟨e', u⟩)).1 = (H (Sum.inl ⟨e, u'⟩)).1 at hval
              cases H.injective (Subtype.ext hval); rfl
            exact Or.inl (hstep (findPairV M_V p).1 rfl hp hgx)
          · have hstep : ∀ (e' : OrderedEdgeV M_V) (_ : (findPairV M_V p).1 = e')
                (hp' : p = e'.1.2), (φVec p).1 u.succ = (H (Sum.inl ⟨e, u'⟩)).1 →
                Sum.inl (⟨p, u⟩ : Σ q', Fin (a q').numNonRoot) =
                  (Sum.inl ⟨e.1.2, v₂⟩ : VAll a b) := by
              intro e' hfp' hp' hval
              rw [hφ_snd p e' hfp' hp'] at hval
              subst hp'
              have hne : (F_V e').toEquiv.symm u.succ ≠ 0 := fun h0 ↦ by
                have h1 := ((F_V e').toEquiv.symm_apply_eq).mp h0
                rw [(F_V e').map_root] at h1
                exact Fin.succ_ne_zero u h1
              obtain ⟨u'', hu''⟩ := Fin.exists_succ_eq.mpr hne
              change ψV e' ((F_V e').toEquiv.symm u.succ) = (H (Sum.inl ⟨e, u'⟩)).1 at hval
              rw [← hu''] at hval
              change (H (Sum.inl ⟨e', u''⟩)).1 = (H (Sum.inl ⟨e, u'⟩)).1 at hval
              cases H.injective (Subtype.ext hval)
              have hu_eq : u = v₂ := Fin.succ_inj.mp (by
                have h1 : (F_V e).toEquiv.symm u.succ = (F_V e).toEquiv.symm v₂.succ := by
                  rw [← hu'', hv₂, Equiv.symm_apply_apply]
                exact (F_V e).toEquiv.symm.injective h1)
              subst hu_eq; rfl
            exact Or.inr (hstep (findPairV M_V p).1 rfl hp hgx)
        · obtain ⟨e₁, v₁, hv₁⟩ := hψ_pre p v
          dsimp only [gPhi, Φ] at hgx
          rw [hv₁] at hgx
          exact False.elim (by cases H.injective (Subtype.ext hgx))
      rw [hpair_set, Finset.card_pair (fun h : (Sum.inl ⟨e.1.1, u'⟩ : VAll a b) =
          Sum.inl ⟨e.1.2, v₂⟩ ↦ e.2.1.ne (Sum.inl.inj (congrArg blockOf h)))]
    · let v₂ := (F_S e).toEquiv v'
      have hx1 : gPhi Φ (Sum.inr ⟨e.1.1, v'⟩) = (H (Sum.inr ⟨e, v'⟩)).1 := by
        have hfp := uniq_pairS M_S e.1.1 e (by simp)
        dsimp only [gPhi, Φ]
        rw [hψ_fst e.1.1 e hfp rfl]; rfl
      have hx2 : gPhi Φ (Sum.inr ⟨e.1.2, v₂⟩) = (H (Sum.inr ⟨e, v'⟩)).1 := by
        have hfp := uniq_pairS M_S e.1.2 e (by simp)
        dsimp only [gPhi, Φ]
        rw [hψ_snd e.1.2 e hfp rfl]
        have hsym : (F_S e).toEquiv.symm
            (cast (congrArg (fun idx ↦ Fin (b idx).numVerts) (rfl : e.1.2 = e.1.2)) v₂) = v' := by
          simp [v₂]
        rw [hsym]; rfl
      have hpair_set : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = (H (Sum.inr ⟨e, v'⟩)).1) =
          {Sum.inr ⟨e.1.1, v'⟩, Sum.inr ⟨e.1.2, v₂⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hgx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hx1; exact hx2]⟩
        rcases x with ⟨p, u⟩ | ⟨p, v⟩
        · obtain ⟨e₁, u₁, hu₁⟩ := hφ_pre p u
          dsimp only [gPhi, Φ] at hgx
          rw [hu₁] at hgx
          exact False.elim (by cases H.injective (Subtype.ext hgx))
        · dsimp only [gPhi, Φ] at hgx
          rcases (findPairS M_S p).2 with hp | hp
          · have hstep : ∀ (e' : OrderedEdgeS M_S) (_ : (findPairS M_S p).1 = e')
                (hp' : p = e'.1.1), ψSc p v = (H (Sum.inr ⟨e, v'⟩)).1 →
                Sum.inr (⟨p, v⟩ : Σ s', Fin (b s').numVerts) =
                  (Sum.inr ⟨e.1.1, v'⟩ : VAll a b) := by
              intro e' hfp' hp' hval
              rw [hψ_fst p e' hfp' hp'] at hval
              subst hp'
              change (H (Sum.inr ⟨e', v⟩)).1 = (H (Sum.inr ⟨e, v'⟩)).1 at hval
              cases H.injective (Subtype.ext hval); rfl
            exact Or.inl (hstep (findPairS M_S p).1 rfl hp hgx)
          · have hstep : ∀ (e' : OrderedEdgeS M_S) (_ : (findPairS M_S p).1 = e')
                (hp' : p = e'.1.2), ψSc p v = (H (Sum.inr ⟨e, v'⟩)).1 →
                Sum.inr (⟨p, v⟩ : Σ s', Fin (b s').numVerts) =
                  (Sum.inr ⟨e.1.2, v₂⟩ : VAll a b) := by
              intro e' hfp' hp' hval
              rw [hψ_snd p e' hfp' hp'] at hval
              subst hp'
              change (H (Sum.inr ⟨e', (F_S e').toEquiv.symm v⟩)).1 =
                (H (Sum.inr ⟨e, v'⟩)).1 at hval
              cases H.injective (Subtype.ext hval)
              have hv_eq : v = v₂ := ((F_S e).toEquiv.symm_apply_eq).mp rfl
              rw [hv_eq]
            exact Or.inr (hstep (findPairS M_S p).1 rfl hp hgx)
      rw [hpair_set, Finset.card_pair (fun h : (Sum.inr ⟨e.1.1, v'⟩ : VAll a b) =
          Sum.inr ⟨e.1.2, v₂⟩ ↦ e.2.1.ne (Sum.inr.inj (congrArg blockOf h)))]
  have he2_Φ : ∀ e' ∈ eAll Φ, (eAll Φ).count e' = 2 := fun e' he' ↦ by
    have hex : ∃ x₀ : VAll a b, gPhi Φ x₀ ∈ e' := by
      rcases Multiset.mem_add.mp he' with h1 | h2
      · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h1
        obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hp
        induction e₀ using Sym2.ind with | _ u v =>
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
          · exact False.elim ((ha_prop p).2.2 s(0, 0) he₀ (by simp))
          · exact ⟨Sum.inl ⟨p, v'⟩, by simp [gPhi]⟩
        · exact ⟨Sum.inl ⟨p, u'⟩, by simp [gPhi]⟩
      · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h2
        obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp hp
        induction e₀ using Sym2.ind with | _ u v => exact ⟨Sum.inr ⟨p, u⟩, by simp [gPhi]⟩
    obtain ⟨x₀, hx₀e⟩ := hex
    have hfib : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = gPhi Φ x₀).card = 2 :=
      hΦ_fib2 _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hno_root_Φ x₀⟩)
    have hle2 : (eAll Φ).count e' ≤ 2 := by
      rw [← hfib]
      have hcnt_v : ∀ p : Fin q, ((a p).edges1.map (Sym2.map (φVec p).1)).count e' ≤
          (Finset.univ.filter fun u : Fin (a p).numNonRoot ↦ (φVec p).1 u.succ =
            gPhi Φ x₀).card := fun p ↦ by
        have hnod := (multiset_nodup_map_iff (Sym2.map.injective (φVec p).1.injective) _).mpr
          (ha_prop p).2.1
        by_cases hm : e' ∈ (a p).edges1.map (Sym2.map (φVec p).1)
        · obtain ⟨e₀, _, heq⟩ := Multiset.mem_map.mp hm
          obtain ⟨z, _, hgz⟩ := Sym2.mem_map.mp (heq.symm ▸ hx₀e)
          rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨u, rfl⟩
          · exact False.elim (hno_root_Φ x₀ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _,
              by dsimp only [gPhi]; exact (φVec p).2.symm.trans hgz⟩))
          · exact (Multiset.nodup_iff_count_le_one.mp hnod e').trans
              (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩⟩)
        · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _
      have hcnt_s : ∀ p : Fin r, ((b p).edges1.map (Sym2.map (ψSc p))).count e' ≤
          (Finset.univ.filter fun v : Fin (b p).numVerts ↦ (ψSc p) v =
            gPhi Φ x₀).card := fun p ↦ by
        have hnod := (multiset_nodup_map_iff (Sym2.map.injective (ψSc p).injective) _).mpr
          (hb_prop p).2.1
        by_cases hm : e' ∈ (b p).edges1.map (Sym2.map (ψSc p))
        · obtain ⟨e₀, _, heq⟩ := Multiset.mem_map.mp hm
          obtain ⟨v, _, hgv⟩ := Sym2.mem_map.mp (heq.symm ▸ hx₀e)
          exact (Multiset.nodup_iff_count_le_one.mp hnod e').trans
            (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩⟩)
        · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _
      have hsplit : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = gPhi Φ x₀).card =
          (∑ p : Fin q, (Finset.univ.filter fun u : Fin (a p).numNonRoot ↦
            (φVec p).1 u.succ = gPhi Φ x₀).card) +
          (∑ p : Fin r, (Finset.univ.filter fun v : Fin (b p).numVerts ↦
            (ψSc p) v = gPhi Φ x₀).card) := by
        rw [← Fintype.card_subtype]
        have heqv : { x : VAll a b // gPhi Φ x = gPhi Φ x₀ } ≃
            (Σ p : Fin q, { u : Fin (a p).numNonRoot // (φVec p).1 u.succ = gPhi Φ x₀ }) ⊕
            (Σ p : Fin r, { v : Fin (b p).numVerts // (ψSc p) v = gPhi Φ x₀ }) :=
          { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
              | Sum.inl ⟨p, u⟩, hx => Sum.inl ⟨p, ⟨u, hx⟩⟩
              | Sum.inr ⟨p, v⟩, hx => Sum.inr ⟨p, ⟨v, hx⟩⟩
            invFun := fun
              | Sum.inl ⟨p, ⟨u, hx⟩⟩ => ⟨Sum.inl ⟨p, u⟩, hx⟩
              | Sum.inr ⟨p, ⟨v, hx⟩⟩ => ⟨Sum.inr ⟨p, v⟩, hx⟩
            left_inv := fun ⟨x, _⟩ ↦ by rcases x with ⟨p, u⟩ | ⟨p, v⟩ <;> rfl
            right_inv := fun y ↦ by rcases y with ⟨p, ⟨u, hx⟩⟩ | ⟨p, ⟨v, hx⟩⟩ <;> rfl }
        rw [Fintype.card_congr heqv, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
        simp_rw [Fintype.card_subtype]
      dsimp only [eAll, Φ]
      rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum', hsplit]
      exact Nat.add_le_add (Finset.sum_le_sum fun p _ ↦ hcnt_v p)
        (Finset.sum_le_sum fun p _ ↦ hcnt_s p)
    have hge2 : 2 ≤ (eAll Φ).count e' := by
      rcases Multiset.mem_add.mp he' with h1 | h2
      · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h1
        let fp := findPairV M_V p
        let e := fp.1
        have hp12 : p = e.1.1 ∨ p = e.1.2 := fp.2
        have he1 : e' ∈ (a e.1.1).edges1.map (Sym2.map (φVec e.1.1).1) := by
          rw [hΦ_edge_pairV e.1.1 e (Or.inl rfl), ← hΦ_edge_pairV p e hp12]; exact hp
        have he2' : e' ∈ (a e.1.2).edges1.map (Sym2.map (φVec e.1.2).1) := by
          rw [hΦ_edge_pairV e.1.2 e (Or.inr rfl), ← hΦ_edge_pairV p e hp12]; exact hp
        have hsum2 : ((a e.1.1).edges1.map (Sym2.map (φVec e.1.1).1)).count e' +
            ((a e.1.2).edges1.map (Sym2.map (φVec e.1.2).1)).count e' ≤
            (∑ q' : Fin q, (a q').edges1.map (Sym2.map (φVec q').1)).count e' := by
          rw [Multiset.count_sum']
          have h2s : ((a e.1.1).edges1.map (Sym2.map (φVec e.1.1).1)).count e' +
              ((a e.1.2).edges1.map (Sym2.map (φVec e.1.2).1)).count e' =
              ∑ q' ∈ ({e.1.1, e.1.2} : Finset (Fin q)),
                ((a q').edges1.map (Sym2.map (φVec q').1)).count e' := by
            rw [Finset.sum_pair e.2.1.ne]
          rw [h2s]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have hc1 : 1 ≤ ((a e.1.1).edges1.map (Sym2.map (φVec e.1.1).1)).count e' :=
          Multiset.count_pos.mpr he1
        have hc2' : 1 ≤ ((a e.1.2).edges1.map (Sym2.map (φVec e.1.2).1)).count e' :=
          Multiset.count_pos.mpr he2'
        dsimp only [eAll, Φ]; rw [Multiset.count_add]; omega
      · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h2
        let fp := findPairS M_S p
        let e := fp.1
        have hp12 : p = e.1.1 ∨ p = e.1.2 := fp.2
        have he1 : e' ∈ (b e.1.1).edges1.map (Sym2.map (ψSc e.1.1)) := by
          rw [hΦ_edge_pairS e.1.1 e (Or.inl rfl), ← hΦ_edge_pairS p e hp12]; exact hp
        have he2' : e' ∈ (b e.1.2).edges1.map (Sym2.map (ψSc e.1.2)) := by
          rw [hΦ_edge_pairS e.1.2 e (Or.inr rfl), ← hΦ_edge_pairS p e hp12]; exact hp
        have hsum2 : ((b e.1.1).edges1.map (Sym2.map (ψSc e.1.1))).count e' +
            ((b e.1.2).edges1.map (Sym2.map (ψSc e.1.2))).count e' ≤
            (∑ s' : Fin r, (b s').edges1.map (Sym2.map (ψSc s'))).count e' := by
          rw [Multiset.count_sum']
          have h2s : ((b e.1.1).edges1.map (Sym2.map (ψSc e.1.1))).count e' +
              ((b e.1.2).edges1.map (Sym2.map (ψSc e.1.2))).count e' =
              ∑ s' ∈ ({e.1.1, e.1.2} : Finset (Fin r)),
                ((b s').edges1.map (Sym2.map (ψSc s'))).count e' := by
            rw [Finset.sum_pair e.2.1.ne]
          rw [h2s]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have hc1 : 1 ≤ ((b e.1.1).edges1.map (Sym2.map (ψSc e.1.1))).count e' :=
          Multiset.count_pos.mpr he1
        have hc2' : 1 ≤ ((b e.1.2).edges1.map (Sym2.map (ψSc e.1.2))).count e' :=
          Multiset.count_pos.mpr he2'
        dsimp only [eAll, Φ]; rw [Multiset.count_add]; omega
    exact le_antisymm hle2 hge2
  have hmatch1 : ∀ (e : OrderedEdgeV M_V) (x : Fin ((a e.1.1).numNonRoot + 1)),
      (φVec e.1.2).1 ((F_V e).toEquiv x) = (φVec e.1.1).1 x := fun e x ↦ by
    have hfp1 := uniq_pairV M_V e.1.1 e (by simp)
    have hfp2 := uniq_pairV M_V e.1.2 e (by simp)
    rw [hφ_snd e.1.2 e hfp2 rfl, hφ_fst e.1.1 e hfp1 rfl]
    simp
  have hmatch2 : ∀ (e : OrderedEdgeS M_S) (v : Fin (b e.1.1).numVerts),
      ψSc e.1.2 ((F_S e).toEquiv v) = ψSc e.1.1 v := fun e v ↦ by
    have hfp1 := uniq_pairS M_S e.1.1 e (by simp)
    have hfp2 := uniq_pairS M_S e.1.2 e (by simp)
    rw [hψ_snd e.1.2 e hfp2 rfl, hψ_fst e.1.1 e hfp1 rfl]
    simp
  have hmatch3 : ∀ (e : OrderedEdgeV M_V) (u : Fin (a e.1.1).numNonRoot),
      (H (Sum.inl ⟨e, u⟩)).1 = (φVec e.1.1).1 u.succ := fun e u ↦ by
    have hfp1 := uniq_pairV M_V e.1.1 e (by simp)
    rw [hφ_fst e.1.1 e hfp1 rfl]; rfl
  have hmatch4 : ∀ (e : OrderedEdgeS M_S) (v : Fin (b e.1.1).numVerts),
      (H (Sum.inr ⟨e, v⟩)).1 = ψSc e.1.1 v := fun e v ↦ by
    have hfp1 := uniq_pairS M_S e.1.1 e (by simp)
    rw [hψ_fst e.1.1 e hfp1 rfl]; rfl
  exact ⟨⟨Φ, hno_root_Φ, hΦ_fib2, he2_Φ⟩, hmatch1, hmatch2, hmatch3, hmatch4⟩

end Papers.arxiv_2404_07881
