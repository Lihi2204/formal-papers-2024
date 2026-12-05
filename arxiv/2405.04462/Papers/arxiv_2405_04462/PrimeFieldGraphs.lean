module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Sowa, Anand Srivastav, "A
   Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game", arXiv:2405.04462,
   https://arxiv.org/abs/2405.04462, DOI: https://doi.org/10.37236/13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04462.Defs
public import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2405_04462.Threats
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Prime-Field and Affine-Incidence $C_4$-Free Graphs

Graph embeddings and explicit $C_4$-free graph constructions over prime fields used to construct
asymptotic stopping-state counterexamples for literal bounds of Sowa and Srivastav, *A
Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game* (`arXiv:2405.04462`),
proved under standard Lean axioms.

## Main results

- `embedEdges` and `embedEdges_not_mem_c4`: transferring any $C_4$-free finite simple graph along
  a vertex equivalence `V ≃ Fin n` into `Finset (Sym2 (Fin n))`, preserving degrees and edge
  counts.
- `primeFieldGraph`, `primeFieldGraph_no_common2`, and `primeFieldGraph_degree`: the
  Erdős–Rényi/Sidon prime-field $C_4$-free graph on `Fin k × ZMod P`, which is `(k - 1)`-regular
  when `k ≤ P` and `P` is prime.
- `CE2Vert`, `ce2Graph`, `ce2Graph_no_common2`, `ce2Graph_degree_inl`, `ce2Graph_degree_a`, and
  `ce2Graph_degree_b`: disjoint union of `m` prime-field blocks on `Fin p × ZMod p` with a
  bipartite affine-incidence graph `(A', B')` over `ZMod p`, having degrees `p - 1` on `V_S ∪ B'`
  and `p - 2` on `A'`.

## Source correspondence

- `primeFieldGraph` and `ce2Graph`: asymptotic $C_4$-free stopping-state constructions refuting
  the literal forms of Lemma 2.7(i) (`C_4-Maker.tex:201,213-214`) and Lemma 2.7(v)
  (`C_4-Maker.tex:205,218-233`, `arXiv:2405.04462`).

## Formalization Notes

These constructions witness the non-integer ceiling discrepancy at `C_4-Maker.tex:213-214,218`:
vertices under the unrestricted $(\delta n^{1/3})$-degree strategy may reach degree
$\lceil \delta n^{1/3} \rceil$ rather than $\delta n^{1/3}$, allowing literal Lemma 2.7(i) and
(v) to fail for arbitrarily large $n$.
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. Graph Embeddings into `Finset (Sym2 (Fin n))` -/

/-- The image of a finite simple graph `G` in `Finset (Sym2 (Fin n))` along a vertex equivalence
`e : V ≃ Fin n`. -/
noncomputable def embedEdges {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.image (Sym2.map e)

/-- Definitional unfolding of `embedEdges`. -/
theorem embedEdges_def {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    embedEdges G e = G.edgeFinset.image (Sym2.map e) := by rfl

/-- Every embedded edge belongs to `completeEdgeFinset n`. -/
theorem embedEdges_subset {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    embedEdges G e ⊆ completeEdgeFinset n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
  induction y using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hy
    exact mk_mem_completeEdgeFinset.mpr (fun h ↦ G.ne_of_adj hy (e.injective h))

/-- Adjacency in the graph induced by `embedEdges G e` mirrors adjacency in `G`. -/
theorem embedEdges_adj_iff {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (u v : V) :
    (edgeSetToGraph (embedEdges G e)).Adj (e u) (e v) ↔ G.Adj u v := by
  rw [edgeSetToGraph_adj_iff_mem (embedEdges_subset G e)]
  simp only [embedEdges, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hEq⟩
    induction y using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hy
      simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
      rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [← e.injective ha, ← e.injective hb]; exact hy
      · rw [← e.injective hb, ← e.injective ha]; exact hy.symm
  · intro huv
    exact ⟨s(u, v), by simpa using huv, by simp⟩

/-- Vertex degrees are preserved under `embedEdges`. -/
theorem embedEdges_degree {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (u : V) :
    (edgeSetToGraph (embedEdges G e)).degree (e u) = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq :
      (edgeSetToGraph (embedEdges G e)).neighborFinset (e u) = (G.neighborFinset u).image e := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, embedEdges_adj_iff]
    exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨a, ha, hae⟩ ↦ (e.injective hae) ▸ ha⟩
  rw [hEq, Finset.card_image_of_injective _ e.injective]

/-- Twice the number of embedded edges equals the degree sum of `G`. -/
theorem embedEdges_twice_card {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    2 * (embedEdges G e).card = ∑ u : V, G.degree u := by
  rw [embedEdges, Finset.card_image_of_injective _ (Sym2.map.injective e.injective),
    SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- If `G` has no four distinct vertices forming a `4`-cycle, then `embedEdges G e` is
$C_4$-free. -/
theorem embedEdges_not_mem_c4 {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n)
    (hNo : ∀ a b c d : V, a ≠ b → c ≠ d → G.Adj a c → G.Adj b c → G.Adj a d → G.Adj b d → False) :
    embedEdges G e ∉ c4WinningFamily n := by
  rw [mem_c4WinningFamily]
  rintro ⟨f⟩
  let a := e.symm (f.toHom 0)
  let b := e.symm (f.toHom 2)
  let c := e.symm (f.toHom 1)
  let d := e.symm (f.toHom 3)
  have hab : a ≠ b := fun h ↦
    absurd (f.injective (e.symm.injective h)) (by decide)
  have hcd : c ≠ d := fun h ↦
    absurd (f.injective (e.symm.injective h)) (by decide)
  have hAdj : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      G.Adj (e.symm (f.toHom i)) (e.symm (f.toHom j)) := by
    intro i j hij
    have hM := f.toHom.map_rel' hij
    change (edgeSetToGraph (embedEdges G e)).Adj (f.toHom i) (f.toHom j) at hM
    rw [← e.apply_symm_apply (f.toHom i), ← e.apply_symm_apply (f.toHom j)] at hM
    exact (embedEdges_adj_iff G e _ _).mp hM
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have h21 : (SimpleGraph.cycleGraph 4).Adj 2 1 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have h03 : (SimpleGraph.cycleGraph 4).Adj 0 3 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  exact hNo a b c d hab hcd (hAdj 0 1 h01) (hAdj 2 1 h21) (hAdj 0 3 h03) (hAdj 2 3 h23)

/-! ### 2. Erdős–Rényi Prime-Field $C_4$-Free Graph -/

private def primeFieldAdj (k P : ℕ) (u v : Fin k × ZMod P) : Prop :=
  (u.1.1 : ZMod P) ≠ (v.1.1 : ZMod P) ∧ u.2 + v.2 = (u.1.1 : ZMod P) * (v.1.1 : ZMod P)

/-- The prime-field $C_4$-free graph on `Fin k × ZMod P`, joining `(x₁, y₁)` and `(x₂, y₂)` when
`x₁ ≠ x₂` in `ZMod P` and `y₁ + y₂ = x₁ * x₂`. -/
def primeFieldGraph (k P : ℕ) : SimpleGraph (Fin k × ZMod P) where
  Adj := primeFieldAdj k P
  symm := ⟨by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    exact ⟨hx.symm, by rw [add_comm, mul_comm]; exact hy⟩⟩
  loopless := ⟨by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    exact hx rfl⟩

/-- Adjacency characterization for `primeFieldGraph`. -/
@[simp]
theorem primeFieldGraph_adj {k P : ℕ} {u v : Fin k × ZMod P} :
    (primeFieldGraph k P).Adj u v ↔
      (u.1.1 : ZMod P) ≠ (v.1.1 : ZMod P) ∧ u.2 + v.2 = (u.1.1 : ZMod P) * (v.1.1 : ZMod P) := by
  rfl

/-- Computable decidability of adjacency in `primeFieldGraph`. -/
scoped instance instDecidableRelPrimeFieldGraphAdj (k P : ℕ) :
    DecidableRel (primeFieldGraph k P).Adj :=
  fun u v ↦ decidable_of_iff
    ((u.1.1 : ZMod P) ≠ (v.1.1 : ZMod P) ∧ u.2 + v.2 = (u.1.1 : ZMod P) * (v.1.1 : ZMod P))
    primeFieldGraph_adj.symm

private theorem zmod_cast_fin_inj {k P : ℕ} [Fact P.Prime] (hk : k ≤ P) {x₁ x₂ : Fin k}
    (h : (x₁.1 : ZMod P) = (x₂.1 : ZMod P)) : x₁ = x₂ := by
  let _ : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  have hVal : x₁.1 = x₂.1 := by
    calc x₁.1 = ((x₁.1 : ZMod P)).val := (ZMod.val_natCast_of_lt (lt_of_lt_of_le x₁.isLt hk)).symm
      _ = ((x₂.1 : ZMod P)).val := by rw [h]
      _ = x₂.1 := ZMod.val_natCast_of_lt (lt_of_lt_of_le x₂.isLt hk)
  exact Fin.ext hVal

/-- When `P` is prime and `k ≤ P`, `primeFieldGraph k P` contains no $C_4$. -/
theorem primeFieldGraph_no_common2 {k P : ℕ} [Fact P.Prime] (hk : k ≤ P) :
    ∀ a b c d : Fin k × ZMod P, a ≠ b → c ≠ d →
      (primeFieldGraph k P).Adj a c → (primeFieldGraph k P).Adj b c →
      (primeFieldGraph k P).Adj a d → (primeFieldGraph k P).Adj b d → False := by
  rintro ⟨xa, ya⟩ ⟨xb, yb⟩ ⟨xc, yc⟩ ⟨xd, yd⟩ hab hcd ⟨_, hyac⟩ ⟨_, hybc⟩ ⟨_, hyad⟩ ⟨_, hybd⟩
  have h1 : ya - yb = ((xa.1 : ZMod P) - (xb.1 : ZMod P)) * (xc.1 : ZMod P) := by
    linear_combination hyac - hybc
  have h2 : ya - yb = ((xa.1 : ZMod P) - (xb.1 : ZMod P)) * (xd.1 : ZMod P) := by
    linear_combination hyad - hybd
  by_cases hxab : (xa.1 : ZMod P) = (xb.1 : ZMod P)
  · have hxa : xa = xb := zmod_cast_fin_inj hk hxab
    have hyab : ya = yb := sub_eq_zero.mp (by rw [h1, hxab, sub_self, zero_mul])
    exact hab (Prod.ext hxa hyab)
  · have hsub : (xa.1 : ZMod P) - (xb.1 : ZMod P) ≠ 0 := sub_ne_zero.mpr hxab
    have hxc : (xc.1 : ZMod P) = (xd.1 : ZMod P) :=
      mul_left_cancel₀ hsub (h1.symm.trans h2)
    have hxcd : xc = xd := zmod_cast_fin_inj hk hxc
    have hycd : yc = yd := by linear_combination hyac - hyad + (xa.1 : ZMod P) * hxc
    exact hcd (Prod.ext hxcd hycd)

/-- When `P` is prime and `k ≤ P`, `primeFieldGraph k P` is `(k - 1)`-regular. -/
theorem primeFieldGraph_degree {k P : ℕ} [Fact P.Prime] (hk : k ≤ P)
    (u : Fin k × ZMod P) :
    (primeFieldGraph k P).degree u = k - 1 := by
  rcases u with ⟨x₁, y₁⟩
  let nb : Fin k → Fin k × ZMod P := fun x₂ ↦ (x₂, (x₁.1 : ZMod P) * (x₂.1 : ZMod P) - y₁)
  have hnbInj : Function.Injective nb := fun a b h ↦ congrArg Prod.fst h
  have hN : (primeFieldGraph k P).neighborFinset (x₁, y₁) =
      (Finset.univ.erase x₁).image nb := by
    ext ⟨x₂, y₂⟩
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, primeFieldGraph_adj]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨x₂, fun hEq ↦ hx (by rw [hEq]), Prod.ext rfl ?_⟩
      exact (eq_sub_of_add_eq' hy).symm
    · rintro ⟨x, hx, hEq⟩
      rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
      exact ⟨fun hCast ↦ hx (zmod_cast_fin_inj hk hCast).symm, by dsimp [nb]; ring⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_image_of_injective _ hnbInj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-! ### 3. Prime-Field Blocks with Bipartite Affine Incidence Graph -/

/-- Vertex type of the composite $C_4$-free graph consisting of `m` copies of `Fin p × ZMod p`
together with bipartite parts `A' = {x : ZMod p // x ≠ 0} × ZMod p` and
`B' = {a : ZMod p // a ≠ 0 ∧ a ≠ 1} × ZMod p`. -/
abbrev CE2Vert (m p : ℕ) :=
  (Fin m × (Fin p × ZMod p)) ⊕
    ({x : ZMod p // x ≠ 0} × ZMod p) ⊕
    ({a : ZMod p // a ≠ 0 ∧ a ≠ 1} × ZMod p)

private def ce2Adj (m p : ℕ) : CE2Vert m p → CE2Vert m p → Prop
  | .inl (k₁, u₁), .inl (k₂, u₂) => k₁ = k₂ ∧ (primeFieldGraph p p).Adj u₁ u₂
  | .inr (.inl (x, y)), .inr (.inr (a, b)) => y = a.1 * x.1 + b
  | .inr (.inr (a, b)), .inr (.inl (x, y)) => y = a.1 * x.1 + b
  | _, _ => False

/-- The composite $C_4$-free graph on `CE2Vert m p`, combining `m` disjoint copies of
`primeFieldGraph p p` with the bipartite incidence relation `y = a * x + b` between `A'` and
`B'`. -/
def ce2Graph (m p : ℕ) : SimpleGraph (CE2Vert m p) where
  Adj := ce2Adj m p
  symm := ⟨by
    rintro (⟨k₁, u₁⟩ | ⟨x, y⟩ | ⟨a, b⟩) (⟨k₂, u₂⟩ | ⟨x', y'⟩ | ⟨a', b'⟩) h <;>
      dsimp [ce2Adj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨k, u⟩ | ⟨x, y⟩ | ⟨a, b⟩) h <;> dsimp [ce2Adj] at h
    exact (primeFieldGraph p p).loopless.irrefl u h.2⟩

/-- Adjacency characterization from a vertex in `V_S = Fin m × (Fin p × ZMod p)` of
`ce2Graph m p`. -/
theorem ce2Graph_adj_inl_iff {m p : ℕ} {k : Fin m} {u : Fin p × ZMod p} {v : CE2Vert m p} :
    (ce2Graph m p).Adj (.inl (k, u)) v ↔
      ∃ u' : Fin p × ZMod p, v = .inl (k, u') ∧ (primeFieldGraph p p).Adj u u' := by
  rcases v with ⟨k', u'⟩ | _ | _
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨u', rfl, h⟩
    · rintro ⟨u₀, hEq, h⟩
      rcases Prod.ext_iff.mp (Sum.inl.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, h⟩
  · exact ⟨fun h ↦ False.elim h, fun ⟨_, hEq, _⟩ ↦ by cases hEq⟩
  · exact ⟨fun h ↦ False.elim h, fun ⟨_, hEq, _⟩ ↦ by cases hEq⟩

/-- Adjacency characterization from a vertex in `A' = {x : ZMod p // x ≠ 0} × ZMod p` of
`ce2Graph m p`. -/
theorem ce2Graph_adj_a_iff {m p : ℕ} {x : {x : ZMod p // x ≠ 0}} {y : ZMod p} {v : CE2Vert m p} :
    (ce2Graph m p).Adj (.inr (.inl (x, y))) v ↔
      ∃ a : {a : ZMod p // a ≠ 0 ∧ a ≠ 1}, v = .inr (.inr (a, y - a.1 * x.1)) := by
  rcases v with _ | _ | ⟨a, b⟩
  · exact ⟨fun h ↦ False.elim h, fun ⟨_, hEq⟩ ↦ by cases hEq⟩
  · exact ⟨fun h ↦ False.elim h, fun ⟨_, hEq⟩ ↦ by cases hEq⟩
  · constructor
    · intro h
      change y = a.1 * x.1 + b at h
      exact ⟨a, congrArg Sum.inr (congrArg Sum.inr (Prod.ext rfl (by linear_combination -h)))⟩
    · rintro ⟨a', hEq⟩
      rcases Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj hEq)) with ⟨rfl, hb⟩
      dsimp at hb
      change y = a.1 * x.1 + b
      linear_combination -hb

/-- Adjacency characterization from a vertex in `B' = {a : ZMod p // a ≠ 0 ∧ a ≠ 1} × ZMod p` of
`ce2Graph m p`. -/
theorem ce2Graph_adj_b_iff {m p : ℕ} {a : {a : ZMod p // a ≠ 0 ∧ a ≠ 1}} {b : ZMod p}
    {v : CE2Vert m p} :
    (ce2Graph m p).Adj (.inr (.inr (a, b))) v ↔
      ∃ x : {x : ZMod p // x ≠ 0}, v = .inr (.inl (x, a.1 * x.1 + b)) := by
  rcases v with _ | ⟨x, y⟩ | _
  · exact ⟨fun h ↦ False.elim h, fun ⟨_, hEq⟩ ↦ by cases hEq⟩
  · constructor
    · intro h
      change y = a.1 * x.1 + b at h
      exact ⟨x, congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl h))⟩
    · rintro ⟨x', hEq⟩
      rcases Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj hEq)) with ⟨rfl, hy⟩
      dsimp at hy
      change y = a.1 * x.1 + b
      exact hy
  · exact ⟨fun h ↦ False.elim h, fun ⟨_, hEq⟩ ↦ by cases hEq⟩

/-- Computable decidability of adjacency in `ce2Graph`. -/
scoped instance instDecidableRelCe2GraphAdj (m p : ℕ) :
    DecidableRel (ce2Graph m p).Adj := by
  intro u v
  rcases u with ⟨k₁, u₁⟩ | ⟨x₁, y₁⟩ | ⟨a₁, b₁⟩ <;>
    rcases v with ⟨k₂, u₂⟩ | ⟨x₂, y₂⟩ | ⟨a₂, b₂⟩
  · exact decidable_of_iff (k₁ = k₂ ∧ (primeFieldGraph p p).Adj u₁ u₂) (by
      rw [ce2Graph_adj_inl_iff]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨u₂, rfl, h⟩
      · rintro ⟨u', hEq, h⟩
        rcases Prod.ext_iff.mp (Sum.inl.inj hEq) with ⟨rfl, rfl⟩
        exact ⟨rfl, h⟩)
  · exact isFalse (by rw [ce2Graph_adj_inl_iff]; rintro ⟨_, hEq, _⟩; cases hEq)
  · exact isFalse (by rw [ce2Graph_adj_inl_iff]; rintro ⟨_, hEq, _⟩; cases hEq)
  · exact isFalse (by rw [ce2Graph_adj_a_iff]; rintro ⟨_, hEq⟩; cases hEq)
  · exact isFalse (by rw [ce2Graph_adj_a_iff]; rintro ⟨_, hEq⟩; cases hEq)
  · exact decidable_of_iff (y₁ = a₂.1 * x₁.1 + b₂) (by
      rw [ce2Graph_adj_a_iff]
      constructor
      · intro h
        exact ⟨a₂, congrArg Sum.inr (congrArg Sum.inr (Prod.ext rfl (by linear_combination -h)))⟩
      · rintro ⟨a', hEq⟩
        rcases Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj hEq)) with ⟨rfl, hb⟩
        dsimp at hb
        linear_combination -hb)
  · exact isFalse (by rw [ce2Graph_adj_b_iff]; rintro ⟨_, hEq⟩; cases hEq)
  · exact decidable_of_iff (y₂ = a₁.1 * x₂.1 + b₁) (by
      rw [ce2Graph_adj_b_iff]
      constructor
      · intro h
        exact ⟨x₂, congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl h))⟩
      · rintro ⟨x', hEq⟩
        rcases Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj hEq)) with ⟨rfl, hy⟩
        dsimp at hy
        exact hy)
  · exact isFalse (by rw [ce2Graph_adj_b_iff]; rintro ⟨_, hEq⟩; cases hEq)

/-- When `p` is prime, `ce2Graph m p` contains no $C_4$. -/
theorem ce2Graph_no_common2 {m p : ℕ} [Fact p.Prime] :
    ∀ u v w₁ w₂ : CE2Vert m p, u ≠ v → w₁ ≠ w₂ →
      (ce2Graph m p).Adj u w₁ → (ce2Graph m p).Adj v w₁ →
      (ce2Graph m p).Adj u w₂ → (ce2Graph m p).Adj v w₂ → False := by
  intro u v w₁ w₂ huv hw h1 h2 h3 h4
  rcases w₁ with ⟨k₁, z₁⟩ | ⟨x₁, y₁⟩ | ⟨a₁, b₁⟩
  · rcases u with ⟨ku, zu⟩ | _ | _ <;> try exact False.elim h1
    rcases v with ⟨kv, zv⟩ | _ | _ <;> try exact False.elim h2
    rcases w₂ with ⟨k₂, z₂⟩ | _ | _ <;> try exact False.elim h3
    dsimp [ce2Graph, ce2Adj] at h1 h2 h3 h4
    rcases h1 with ⟨rfl, h1⟩
    rcases h2 with ⟨rfl, h2⟩
    rcases h3 with ⟨rfl, h3⟩
    rcases h4 with ⟨_, h4⟩
    exact primeFieldGraph_no_common2 (le_refl p) zu zv z₁ z₂
      (fun h ↦ huv (congrArg Sum.inl (Prod.ext rfl h)))
      (fun h ↦ hw (congrArg Sum.inl (Prod.ext rfl h)))
      h1 h2 h3 h4
  · rcases u with _ | _ | ⟨⟨au, hau⟩, bu⟩ <;> try exact False.elim h1
    rcases v with _ | _ | ⟨⟨av, hav⟩, bv⟩ <;> try exact False.elim h2
    rcases w₂ with _ | ⟨x₂, y₂⟩ | _ <;> try exact False.elim h3
    dsimp [ce2Graph, ce2Adj] at h1 h2 h3 h4
    have hDiff : (au - av) * x₁.1 = (au - av) * x₂.1 := by
      linear_combination -h1 + h2 + h3 - h4
    by_cases ha : au = av
    · have hb : bu = bv := by linear_combination -h1 + h2 - x₁.1 * ha
      exact huv (congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Subtype.ext ha) hb)))
    · have hx : x₁.1 = x₂.1 := mul_left_cancel₀ (sub_ne_zero.mpr ha) hDiff
      have hy : y₁ = y₂ := by linear_combination h1 - h3 + au * hx
      exact hw (congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Subtype.ext hx) hy)))
  · rcases u with _ | ⟨⟨xu, hxu⟩, yu⟩ | _ <;> try exact False.elim h1
    rcases v with _ | ⟨⟨xv, hxv⟩, yv⟩ | _ <;> try exact False.elim h2
    rcases w₂ with _ | _ | ⟨a₂, b₂⟩ <;> try exact False.elim h3
    dsimp [ce2Graph, ce2Adj] at h1 h2 h3 h4
    have hDiff : a₁.1 * (xu - xv) = a₂.1 * (xu - xv) := by
      linear_combination -h1 + h2 + h3 - h4
    by_cases hx : xu = xv
    · have hy : yu = yv := by linear_combination h1 - h2 + a₁.1 * hx
      exact huv (congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Subtype.ext hx) hy)))
    · have ha : a₁.1 = a₂.1 := mul_right_cancel₀ (sub_ne_zero.mpr hx) hDiff
      have hb : b₁ = b₂ := by linear_combination -h1 + h3 - xu * ha
      exact hw (congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Subtype.ext ha) hb)))

/-- Cardinality of nonzero residues modulo a prime `p`. -/
theorem card_zmod_ne_zero (p : ℕ) [Fact p.Prime] :
    Fintype.card {x : ZMod p // x ≠ 0} = p - 1 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Fintype.card_subtype]
  have hEq : Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0) = Finset.univ.erase 0 := by
    ext x; simp
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Cardinality of residues modulo a prime `p` other than `0` and `1`. -/
theorem card_zmod_ne_zero_one (p : ℕ) [Fact p.Prime] :
    Fintype.card {a : ZMod p // a ≠ 0 ∧ a ≠ 1} = p - 2 := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h10 : (1 : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.one_eq_zero_iff] at h
    exact (Fact.out : p.Prime).ne_one h
  rw [Fintype.card_subtype]
  have hEq : Finset.univ.filter (fun a : ZMod p ↦ a ≠ 0 ∧ a ≠ 1) =
      (Finset.univ.erase (0 : ZMod p)).erase 1 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

/-- Every vertex in the prime-field blocks `V_S` of `ce2Graph m p` has degree `p - 1`. -/
theorem ce2Graph_degree_inl {m p : ℕ} [Fact p.Prime] (k : Fin m) (z : Fin p × ZMod p) :
    (ce2Graph m p).degree (.inl (k, z)) = p - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : (ce2Graph m p).neighborFinset (.inl (k, z)) =
      ((primeFieldGraph p p).neighborFinset z).image (fun z' ↦ .inl (k, z')) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, ce2Graph_adj_inl_iff]
    constructor
    · rintro ⟨z', rfl, h⟩; exact ⟨z', h, rfl⟩
    · rintro ⟨z', h, rfl⟩; exact ⟨z', rfl, h⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2),
    SimpleGraph.card_neighborFinset_eq_degree, primeFieldGraph_degree (le_refl p) z]

/-- Every vertex in `A'` of `ce2Graph m p` has degree `p - 2`. -/
theorem ce2Graph_degree_a {m p : ℕ} [Fact p.Prime] (x : {x : ZMod p // x ≠ 0})
    (y : ZMod p) :
    (ce2Graph m p).degree (.inr (.inl (x, y))) = p - 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nb : {a : ZMod p // a ≠ 0 ∧ a ≠ 1} → CE2Vert m p :=
    fun a ↦ .inr (.inr (a, y - a.1 * x.1))
  have hnbInj : Function.Injective nb :=
    fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1
  have hEq : (ce2Graph m p).neighborFinset (.inr (.inl (x, y))) = Finset.univ.image nb := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
      ce2Graph_adj_a_iff]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ hnbInj, Finset.card_univ, card_zmod_ne_zero_one p]

/-- Every vertex in `B'` of `ce2Graph m p` has degree `p - 1`. -/
theorem ce2Graph_degree_b {m p : ℕ} [Fact p.Prime] (a : {a : ZMod p // a ≠ 0 ∧ a ≠ 1})
    (b : ZMod p) :
    (ce2Graph m p).degree (.inr (.inr (a, b))) = p - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nb : {x : ZMod p // x ≠ 0} → CE2Vert m p :=
    fun x ↦ .inr (.inl (x, a.1 * x.1 + b))
  have hnbInj : Function.Injective nb :=
    fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).1
  have hEq : (ce2Graph m p).neighborFinset (.inr (.inr (a, b))) = Finset.univ.image nb := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
      ce2Graph_adj_b_iff]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ hnbInj, Finset.card_univ, card_zmod_ne_zero p]

end Papers.arxiv_2405_04462
