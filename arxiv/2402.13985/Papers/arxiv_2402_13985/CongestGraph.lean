module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.CliquePrelims
public import Papers.arxiv_2402_13985.Ring20Gadget

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed Lower-Bound Graph, Decomposition, and Bit Correspondence (Section 5)

This module formalizes Section 5 of *On Distributed Computation of the Minimum Triangle Edge
Transversal* (`arXiv:2402.13985`): the fixed lower-bound graph `G`, the input-dependent family
`G_{x,y}` encoding 2-party Set Disjointness on `K = (μ_{k+1} + 1)^2` bits, Claims 5 and 8,
Corollary 2, Lemma 1, and Theorem 4 (`Ω(n^2 / (B log n))` rounds in `CONGEST`, hence
`Ω(n^2 / log^2 n)` rounds for `B = O(log n)`-bit messages, for both deterministic and randomized
protocols deciding or computing an MTET).

## Main definitions

* `Papers.arxiv_2402_13985.LBVertex`: vertex type of the fixed lower-bound graph (`k ≥ 2`).
* `Papers.arxiv_2402_13985.fixedGraph`: the fixed graph `G` of Section 5.
* `Papers.arxiv_2402_13985.disjGraph`: the input-dependent lower-bound graph `G_{x,y}`.
* `Papers.arxiv_2402_13985.lbInA`: Alice–Bob vertex partition of `LBVertex k`.
* `Papers.arxiv_2402_13985.lbTarget`: target MTET size
  `M = 4 * τ(K_{k+1}) + 4 * (μ_{k+1} + 1) + 20 * ⌈log_2(μ_{k+1} + 1)⌉`.
* `Papers.arxiv_2402_13985.mtetLBGraphFamily`: `LowerBoundGraphFamily` instance for
  `disjointness` and `mtetNum G ≠ lbTarget k`.

## Main results

* `Papers.arxiv_2402_13985.fixedGraph_tet_piece_bounds` (Claim 5): every TET of `fixedGraph`
  contains at least `τ(K_{k+1})` edges per clique, `10` edges per `20`-ring, and `1` edge per
  connector triangle.
* `Papers.arxiv_2402_13985.fixedGraph_mtet_lower_bound` (Corollary 2):
  `lbTarget k ≤ S.card` for every TET `S` of `fixedGraph k hk`.
* `Papers.arxiv_2402_13985.fixedGraph_bit_correspondence` (Claim 8): any TET of `fixedGraph`
  of cardinality `lbTarget k` omits a matched quadruple of bit-node central edges
  `{a, a_1^i}`, `{a, a_2^j}`, `{b, b_1^i}`, `{b, b_2^j}`.
* `Papers.arxiv_2402_13985.disjGraph_exists_tet_iff_not_disj` (Lemma 1): `disjGraph k hk x y`
  admits a TET of size `lbTarget k` iff `disjointness x y = false`.
* `Papers.arxiv_2402_13985.congest_mtet_decide_lower_bound_det`,
  `Papers.arxiv_2402_13985.congest_mtet_decide_lower_bound_rand`,
  `Papers.arxiv_2402_13985.congest_mtet_compute_lower_bound_det`,
  `Papers.arxiv_2402_13985.congest_mtet_compute_lower_bound_rand` (Theorem 4): deterministic and
  randomized near-quadratic `CONGEST` round lower bounds for MTET decision and computation.

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Section 5 (Claims 5, 8; Corollary 2; Lemma 1; Theorem 4).
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### Helper: `mtetNum` and MTET transfer along injective graph embeddings -/

section EmbedHelper

variable {U V : Type*} [Fintype U] [DecidableEq V]

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

/-- If `f : U → V` is injective and maps edges of `H` to edges of `G`, then the edge-subgraph
of `G` on `E' = H.edgeFinset.image (Sym2.map f)` has the same `mtetNum` as `H`, and its MTETs
correspond bijectively to MTETs of `H` via `Finset.image (Sym2.map f)`. -/
private lemma embed_isTET_iff {H : SimpleGraph U} [DecidableRel H.Adj] {G : SimpleGraph V}
    {f : U → V} (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    (S₀ : Finset (Sym2 U)) :
    IsTriangleEdgeTransversal (edgeSubgraph G (H.edgeFinset.image (Sym2.map f)))
      (S₀.image (Sym2.map f)) ↔ IsTriangleEdgeTransversal H S₀ := by
  classical
  let E' := H.edgeFinset.image (Sym2.map f)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  rw [isTriangleEdgeTransversal_iff, isTriangleEdgeTransversal_iff]
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨?_, ?_⟩
    · intro e he
      have hmem := hsub (Sym2.map f e) (Finset.mem_image_of_mem _ he)
      induction e using Sym2.ind with
      | _ a b =>
        rcases hmem with ⟨_, hE'⟩
        rcases Finset.mem_image.mp hE' with ⟨e₀, he₀, heq⟩
        have hEq : e₀ = s(a, b) := hmap_inj heq
        exact SimpleGraph.mem_edgeFinset.mp (hEq ▸ he₀)
    · intro t ht
      have ht' : (edgeSubgraph G E').IsNClique 3 (t.image f) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
          have hab : a ≠ b := fun h => hxy (congrArg f h)
          have hHab : H.Adj a b := ht.1 ha hb hab
          exact ⟨hadj a b hHab, Finset.mem_image.mpr ⟨s(a, b),
            SimpleGraph.mem_edgeFinset.mpr hHab, rfl⟩⟩
        · rw [Finset.card_image_of_injective _ hf, ht.2]
      obtain ⟨e, he, hecov⟩ := hcov (t.image f) ht'
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      refine ⟨e₀, he₀, ?_⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        rw [sym2_map_mk, edgeCoversTriangle_mk_iff] at hecov
        rw [edgeCoversTriangle_mk_iff]
        rcases hecov with ⟨ha, hb⟩
        rcases Finset.mem_image.mp ha with ⟨a', ha', hfa⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', hfb⟩
        exact ⟨hf hfa ▸ ha', hf hfb ▸ hb'⟩
  · rintro ⟨hsub, hcov⟩
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      have hHe₀ : e₀ ∈ H.edgeSet := hsub e₀ he₀
      induction e₀ using Sym2.ind with
      | _ a b =>
        exact ⟨hadj a b hHe₀, Finset.mem_image.mpr ⟨s(a, b),
          SimpleGraph.mem_edgeFinset.mpr hHe₀, rfl⟩⟩
    · intro t ht
      have hsub_img : ∀ x ∈ t, ∃ a : U, f a = x := by
        intro x hx
        have hcard3 : t.card = 3 := ht.2
        have hne : (t.erase x).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem hx, hcard3]
          omega
        obtain ⟨y, hy⟩ := hne
        have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        have hy' : y ∈ t := (Finset.mem_erase.mp hy).2
        have hE' : s(x, y) ∈ E' := (ht.1 hx hy' hxy).2
        rcases Finset.mem_image.mp hE' with ⟨e₀, _, heq⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rw [sym2_map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact ⟨a, rfl⟩
          · exact ⟨b, rfl⟩
      let t₀ : Finset U := Finset.univ.filter fun a => f a ∈ t
      have ht₀_img : t₀.image f = t := by
        ext x
        simp only [Finset.mem_image, t₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, ha, hfx⟩ => hfx ▸ ha, fun hx => by
          obtain ⟨a, rfl⟩ := hsub_img x hx; exact ⟨a, hx, rfl⟩⟩
      have ht₀ : H.IsNClique 3 t₀ := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          have hfa : f a ∈ t := (Finset.mem_filter.mp ha).2
          have hfb : f b ∈ t := (Finset.mem_filter.mp hb).2
          have hE' : s(f a, f b) ∈ E' := (ht.1 hfa hfb (fun h => hab (hf h))).2
          rcases Finset.mem_image.mp hE' with ⟨e₀, he₀, heq⟩
          have hEq : e₀ = s(a, b) := hmap_inj heq
          exact SimpleGraph.mem_edgeFinset.mp (hEq ▸ he₀)
        · have hc := ht.2
          rw [← ht₀_img, Finset.card_image_of_injective _ hf] at hc
          exact hc
      obtain ⟨e₀, he₀, hecov⟩ := hcov t₀ ht₀
      refine ⟨Sym2.map f e₀, Finset.mem_image_of_mem _ he₀, ?_⟩
      induction e₀ using Sym2.ind with
      | _ a b =>
        rw [edgeCoversTriangle_mk_iff] at hecov
        rw [sym2_map_mk, edgeCoversTriangle_mk_iff]
        exact ⟨(Finset.mem_filter.mp hecov.1).2, (Finset.mem_filter.mp hecov.2).2⟩

private lemma mtetNum_edgeSubgraph_of_embed [Finite V] {H : SimpleGraph U} [DecidableRel H.Adj]
    {G : SimpleGraph V} {f : U → V} (hf : Function.Injective f)
    (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) :
    mtetNum (edgeSubgraph G (H.edgeFinset.image (Sym2.map f))) = mtetNum H := by
  classical
  let E' := H.edgeFinset.image (Sym2.map f)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  apply le_antisymm
  · obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isMinTriangleEdgeTransversal H
    have htet := (embed_isTET_iff hf hadj S₀).mpr hS₀.isTET
    calc mtetNum (edgeSubgraph G E') ≤ (S₀.image (Sym2.map f)).card := mtetNum_le_card htet
      _ = S₀.card := Finset.card_image_of_injective _ hmap_inj
      _ = mtetNum H := hcard₀
  · obtain ⟨S, hS, hcard⟩ := exists_isMinTriangleEdgeTransversal (edgeSubgraph G E')
    let S₀ : Finset (Sym2 U) := H.edgeFinset.filter fun e => Sym2.map f e ∈ S
    have hS_img : S₀.image (Sym2.map f) = S := by
      ext e
      simp only [Finset.mem_image, S₀, Finset.mem_filter]
      constructor
      · rintro ⟨e₀, ⟨_, hmem⟩, rfl⟩; exact hmem
      · intro he
        have hE' : e ∈ E' := by
          have := hS.isTET.subset_edgeSet e he
          induction e using Sym2.ind with
          | _ x y => exact this.2
        rcases Finset.mem_image.mp hE' with ⟨e₀, he₀, rfl⟩
        exact ⟨e₀, ⟨he₀, he⟩, rfl⟩
    have hS₀_tet : IsTriangleEdgeTransversal H S₀ :=
      (embed_isTET_iff hf hadj S₀).mp (hS_img.symm ▸ hS.isTET)
    calc mtetNum H ≤ S₀.card := mtetNum_le_card hS₀_tet
      _ = (S₀.image (Sym2.map f)).card := (Finset.card_image_of_injective _ hmap_inj).symm
      _ = S.card := by rw [hS_img]
      _ = mtetNum (edgeSubgraph G E') := hcard

private lemma pullback_mtet_of_embed {H : SimpleGraph U} [DecidableRel H.Adj]
    {G : SimpleGraph V} {f : U → V} (hf : Function.Injective f)
    (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    {S : Finset (Sym2 V)}
    (hS : IsTriangleEdgeTransversal G S)
    (hcard : (S ∩ H.edgeFinset.image (Sym2.map f)).card = mtetNum H) :
    ∃ S₀ : Finset (Sym2 U),
      IsMinTriangleEdgeTransversal H S₀ ∧
      S ∩ H.edgeFinset.image (Sym2.map f) = S₀.image (Sym2.map f) := by
  classical
  let E' := H.edgeFinset.image (Sym2.map f)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  let S₀ : Finset (Sym2 U) := H.edgeFinset.filter fun e => Sym2.map f e ∈ S
  have hS_img : S₀.image (Sym2.map f) = S ∩ E' := by
    ext e
    simp only [Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_inter, E']
    constructor
    · rintro ⟨e₀, ⟨he₀, hmem⟩, rfl⟩
      exact ⟨hmem, ⟨e₀, he₀, rfl⟩⟩
    · rintro ⟨heS, ⟨e₀, he₀, rfl⟩⟩
      exact ⟨e₀, ⟨he₀, heS⟩, rfl⟩
  have hsub_tet : IsTriangleEdgeTransversal (edgeSubgraph G E') (S ∩ E') := by
    rw [isTriangleEdgeTransversal_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨heS, heE'⟩
      induction e using Sym2.ind with
      | _ x y => exact ⟨hS.subset_edgeSet s(x, y) heS, heE'⟩
    · intro t ht
      have htG : G.IsNClique 3 t := ⟨fun a ha b hb hab => (ht.1 ha hb hab).1, ht.2⟩
      obtain ⟨e, heS, hecov⟩ := hS.covers htG
      refine ⟨e, Finset.mem_inter.mpr ⟨heS, ?_⟩, hecov⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := G.ne_of_adj (hS.subset_edgeSet s(x, y) heS)
        have ⟨hx, hy⟩ := edgeCoversTriangle_mk_iff.mp hecov
        exact (ht.1 hx hy hxy).2
  have hS₀_tet : IsTriangleEdgeTransversal H S₀ :=
    (embed_isTET_iff hf hadj S₀).mp (hS_img.symm ▸ hsub_tet)
  have hS₀_card : S₀.card = mtetNum H := by
    rw [← Finset.card_image_of_injective S₀ hmap_inj, hS_img, hcard]
  exact ⟨S₀, isMinTriangleEdgeTransversal_iff_card_eq.mpr ⟨hS₀_tet, hS₀_card⟩,
    hS_img.symm⟩

end EmbedHelper

/-! ### Parameter bounds for `k ≥ 2` -/

lemma cliqueMu_pos_of_ge_two {k : ℕ} (hk : 2 ≤ k) : 1 ≤ cliqueMu (k + 1) := by
  have h := cliqueMu_ge_div_six_nat (n := k + 1) (by omega)
  omega

lemma cliqueMu_lt_of_ge_two {k : ℕ} (hk : 2 ≤ k) : cliqueMu (k + 1) < k := by
  have h := (cliqueMu_bounds (n := k + 1) (by omega)).2
  omega

lemma clog_mu_pos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Nat.clog 2 (cliqueMu (k + 1) + 1) := by
  have hm := cliqueMu_pos_of_ge_two hk
  exact Nat.clog_pos (by decide) (by omega)

lemma clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  refine Nat.clog_le_of_le_pow ?_
  exact le_of_lt (Nat.lt_two_pow_self (n := n))

private lemma eq_of_testBit_lt_two_pow {L a b : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L)
    (hbit : ∀ j : Fin L, Nat.testBit a j.val = Nat.testBit b j.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · exact hbit ⟨i, hi⟩
  · have hpow : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hpow)]

/-! ### Lower-bound graph vertex set, fixed graph `G`, and input graph `G_{x,y}` -/

/-- Vertex type of the Section 5 lower-bound graph family parameterized by `k : ℕ`:
* `center s`: `s = false` is `a`, `s = true` is `b`;
* `bitNode s i ℓ`: bit nodes `A_1, A_2, B_1, B_2` (`0 ≤ ℓ ≤ μ_{k+1}`);
* `bitGadget s i val j`: bit-gadget nodes `F_S` (`val = false`) and `T_S` (`val = true`);
* `clique s i ℓ`: clique nodes `C_S` of size `k`;
* `connector s i ℓ`: connector nodes `H_S` (`0 ≤ ℓ ≤ μ_{k+1}`);
* `ringAux i j r`: ring-auxiliary nodes `M_i^j` (`0 ≤ r ≤ 13`). -/
inductive LBVertex (k : ℕ) : Type
  | center (s : Bool)
  | bitNode (s : Bool) (i : Fin 2) (ℓ : Fin (cliqueMu (k + 1) + 1))
  | bitGadget (s : Bool) (i : Fin 2) (val : Bool) (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)))
  | clique (s : Bool) (i : Fin 2) (ℓ : Fin k)
  | connector (s : Bool) (i : Fin 2) (ℓ : Fin (cliqueMu (k + 1) + 1))
  | ringAux (i : Fin 2) (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) (r : Fin 14)

noncomputable instance instDecidableEqLBVertex (k : ℕ) : DecidableEq (LBVertex k) :=
  Classical.decEq _

/-- Explicit equivalence of `LBVertex k` with a sum of finite product types. -/
noncomputable def lbVertexEquivSum (k : ℕ) :
    LBVertex k ≃
      Bool ⊕
      (Bool × Fin 2 × Fin (cliqueMu (k + 1) + 1)) ⊕
      (Bool × Fin 2 × Bool × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) ⊕
      (Bool × Fin 2 × Fin k) ⊕
      (Bool × Fin 2 × Fin (cliqueMu (k + 1) + 1)) ⊕
      (Fin 2 × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)) × Fin 14) where
  toFun
    | .center s => Sum.inl s
    | .bitNode s i ℓ => Sum.inr (Sum.inl (s, i, ℓ))
    | .bitGadget s i v j => Sum.inr (Sum.inr (Sum.inl (s, i, v, j)))
    | .clique s i ℓ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i, ℓ))))
    | .connector s i ℓ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i, ℓ)))))
    | .ringAux i j r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j, r)))))
  invFun
    | Sum.inl s => .center s
    | Sum.inr (Sum.inl (s, i, ℓ)) => .bitNode s i ℓ
    | Sum.inr (Sum.inr (Sum.inl (s, i, v, j))) => .bitGadget s i v j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i, ℓ)))) => .clique s i ℓ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, i, ℓ))))) => .connector s i ℓ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j, r))))) => .ringAux i j r
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with s | (⟨s, i, ℓ⟩ | ⟨s, i, v, j⟩ | ⟨s, i, ℓ⟩ | ⟨s, i, ℓ⟩ | ⟨i, j, r⟩) <;> rfl

noncomputable instance instFintypeLBVertex (k : ℕ) : Fintype (LBVertex k) :=
  Fintype.ofEquiv _ (lbVertexEquivSum k).symm

/-- Exact vertex count of `LBVertex k`. -/
theorem card_lbVertex (k : ℕ) :
    Fintype.card (LBVertex k) =
      2 + 8 * (cliqueMu (k + 1) + 1) + 4 * k + 36 * Nat.clog 2 (cliqueMu (k + 1) + 1) := by
  rw [Fintype.card_congr (lbVertexEquivSum k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Vertex embedding of `ring20Graph` (`Fin 20`) into `LBVertex k` for index `(i, j)`. -/
@[expose] def ringEmbed (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) (r : Fin 20) : LBVertex k :=
  if h : r.val < 14 then LBVertex.ringAux i j ⟨r.val, h⟩
  else if r.val = 14 then LBVertex.center false
  else if r.val = 15 then LBVertex.center true
  else if r.val = 16 then LBVertex.bitGadget false i false j
  else if r.val = 17 then LBVertex.bitGadget false i true j
  else if r.val = 18 then LBVertex.bitGadget true i false j
  else LBVertex.bitGadget true i true j

lemma ringEmbed_of_lt {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} {r : Fin 20} (h : r.val < 14) :
    ringEmbed k i j r = LBVertex.ringAux i j ⟨r.val, h⟩ := by
  simp [ringEmbed, h]

@[simp] lemma ringEmbed_14 (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    ringEmbed k i j 14 = LBVertex.center false := rfl

@[simp] lemma ringEmbed_15 (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    ringEmbed k i j 15 = LBVertex.center true := rfl

@[simp] lemma ringEmbed_16 (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    ringEmbed k i j 16 = LBVertex.bitGadget false i false j := rfl

@[simp] lemma ringEmbed_17 (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    ringEmbed k i j 17 = LBVertex.bitGadget false i true j := rfl

@[simp] lemma ringEmbed_18 (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    ringEmbed k i j 18 = LBVertex.bitGadget true i false j := rfl

@[simp] lemma ringEmbed_19 (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    ringEmbed k i j 19 = LBVertex.bitGadget true i true j := rfl

lemma ringEmbed_cases {k : ℕ} {i : Fin 2}
    {j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))} (r : Fin 20) :
    (∃ h : r.val < 14, ringEmbed k i j r = LBVertex.ringAux i j ⟨r.val, h⟩) ∨
    (r = 14 ∧ ringEmbed k i j r = LBVertex.center false) ∨
    (r = 15 ∧ ringEmbed k i j r = LBVertex.center true) ∨
    (r = 16 ∧ ringEmbed k i j r = LBVertex.bitGadget false i false j) ∨
    (r = 17 ∧ ringEmbed k i j r = LBVertex.bitGadget false i true j) ∨
    (r = 18 ∧ ringEmbed k i j r = LBVertex.bitGadget true i false j) ∨
    (r = 19 ∧ ringEmbed k i j r = LBVertex.bitGadget true i true j) := by
  by_cases h : r.val < 14
  · exact Or.inl ⟨h, ringEmbed_of_lt h⟩
  · have hr : r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 := by
      rcases r with ⟨v, hv⟩
      dsimp only at h
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

lemma ringEmbed_injective (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) :
    Function.Injective (ringEmbed k i j) := by
  intro r₁ r₂ h
  simp only [ringEmbed] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  · injection h with _ _ hr; exact Fin.ext (by simpa using congrArg Fin.val hr)
  all_goals first | exact Fin.ext (by omega) | cases h

/-- Alice–Bob vertex partition `lbInA k : LBVertex k → Bool` (`true` = Alice `V_A`,
`false` = Bob `V_B`). -/
@[expose] def lbInA (k : ℕ) : LBVertex k → Bool
  | .center s => !s
  | .bitNode s _ _ => !s
  | .bitGadget s _ _ _ => !s
  | .clique s _ _ => !s
  | .connector s _ _ => !s
  | .ringAux _ _ r => ring20InA ⟨r.val, by omega⟩

@[simp] lemma lbInA_center (k : ℕ) (s : Bool) : lbInA k (.center s) = !s := rfl
@[simp] lemma lbInA_bitNode (k : ℕ) (s : Bool) (i : Fin 2) (ℓ) :
    lbInA k (.bitNode s i ℓ) = !s := rfl
@[simp] lemma lbInA_bitGadget (k : ℕ) (s : Bool) (i : Fin 2) (v : Bool) (j) :
    lbInA k (.bitGadget s i v j) = !s := rfl
@[simp] lemma lbInA_clique (k : ℕ) (s : Bool) (i : Fin 2) (ℓ) :
    lbInA k (.clique s i ℓ) = !s := rfl
@[simp] lemma lbInA_connector (k : ℕ) (s : Bool) (i : Fin 2) (ℓ) :
    lbInA k (.connector s i ℓ) = !s := rfl
@[simp] lemma lbInA_ringAux (k : ℕ) (i : Fin 2) (j) (r : Fin 14) :
    lbInA k (.ringAux i j r) = ring20InA ⟨r.val, by omega⟩ := rfl

lemma lbInA_ringEmbed (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) (r : Fin 20) :
    lbInA k (ringEmbed k i j r) = ring20InA r := by
  fin_cases r <;> simp [ringEmbed, lbInA]

/-- Vertex embedding of `K_{k+1}` (`Fin (k + 1)`) onto `{center s} ∪ C_{s, i}`. -/
@[expose] def cliqueEmbed (k : ℕ) (s : Bool) (i : Fin 2) (u : Fin (k + 1)) : LBVertex k :=
  if h : u.val = 0 then LBVertex.center s else LBVertex.clique s i ⟨u.val - 1, by omega⟩

@[simp] lemma cliqueEmbed_zero (k : ℕ) (s : Bool) (i : Fin 2) :
    cliqueEmbed k s i 0 = LBVertex.center s := by
  simp [cliqueEmbed]

@[simp] lemma cliqueEmbed_succ (k : ℕ) (s : Bool) (i : Fin 2) (ℓ : Fin k) :
    cliqueEmbed k s i ⟨ℓ.val + 1, by omega⟩ = LBVertex.clique s i ℓ := by
  simp [cliqueEmbed]

lemma cliqueEmbed_injective (k : ℕ) (s : Bool) (i : Fin 2) :
    Function.Injective (cliqueEmbed k s i) := by
  intro u v h
  simp only [cliqueEmbed] at h
  by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0 <;> simp only [hu, hv, ↓reduceDIte] at h
  · exact Fin.ext (by omega)
  · cases h
  · cases h
  · injection h with _ _ hℓ
    exact Fin.ext (by have := congrArg Fin.val hℓ; dsimp at this; omega)

/-- Vertex embedding of `K_3` (`Fin 3`) onto the connector triangle
`{center s, bitNode s i ℓ, connector s i ℓ}`. -/
@[expose] def connTriEmbed (k : ℕ) (s : Bool) (i : Fin 2)
    (ℓ : Fin (cliqueMu (k + 1) + 1)) (u : Fin 3) : LBVertex k :=
  match u.val with
  | 0 => LBVertex.center s
  | 1 => LBVertex.bitNode s i ℓ
  | _ => LBVertex.connector s i ℓ

@[simp] lemma connTriEmbed_0 (k : ℕ) (s : Bool) (i : Fin 2) (ℓ) :
    connTriEmbed k s i ℓ 0 = LBVertex.center s := rfl

@[simp] lemma connTriEmbed_1 (k : ℕ) (s : Bool) (i : Fin 2) (ℓ) :
    connTriEmbed k s i ℓ 1 = LBVertex.bitNode s i ℓ := rfl

@[simp] lemma connTriEmbed_2 (k : ℕ) (s : Bool) (i : Fin 2) (ℓ) :
    connTriEmbed k s i ℓ 2 = LBVertex.connector s i ℓ := rfl

lemma connTriEmbed_injective (k : ℕ) (s : Bool) (i : Fin 2)
    (ℓ : Fin (cliqueMu (k + 1) + 1)) :
    Function.Injective (connTriEmbed k s i ℓ) := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp [connTriEmbed] at h ⊢

/-- Helper predicate: non-ring vertices owned by center `s`. -/
@[expose] def isCentralNeighbor {k : ℕ} (s : Bool) : LBVertex k → Prop
  | .bitNode s' _ _ => s' = s
  | .bitGadget s' _ _ _ => s' = s
  | .clique s' _ _ => s' = s
  | .connector s' _ _ => s' = s
  | _ => False

@[simp] lemma isCentralNeighbor_center {k : ℕ} (s s' : Bool) :
    isCentralNeighbor (k := k) s (.center s') ↔ False := Iff.rfl

@[simp] lemma isCentralNeighbor_bitNode {k : ℕ} (s s' : Bool) (i : Fin 2) (ℓ) :
    isCentralNeighbor (k := k) s (.bitNode s' i ℓ) ↔ s' = s := Iff.rfl

@[simp] lemma isCentralNeighbor_bitGadget {k : ℕ} (s s' : Bool) (i : Fin 2) (v : Bool) (j) :
    isCentralNeighbor (k := k) s (.bitGadget s' i v j) ↔ s' = s := Iff.rfl

@[simp] lemma isCentralNeighbor_clique {k : ℕ} (s s' : Bool) (i : Fin 2) (ℓ) :
    isCentralNeighbor (k := k) s (.clique s' i ℓ) ↔ s' = s := Iff.rfl

@[simp] lemma isCentralNeighbor_connector {k : ℕ} (s s' : Bool) (i : Fin 2) (ℓ) :
    isCentralNeighbor (k := k) s (.connector s' i ℓ) ↔ s' = s := Iff.rfl

@[simp] lemma isCentralNeighbor_ringAux {k : ℕ} (s : Bool) (i : Fin 2) (j) (r : Fin 14) :
    isCentralNeighbor (k := k) s (.ringAux i j r) ↔ False := Iff.rfl

/-- Directed bit-edge relation between `bitNode` and `bitGadget`. -/
@[expose] def isBitEdgeDir {k : ℕ} : LBVertex k → LBVertex k → Prop
  | .bitNode s i ℓ, .bitGadget s' i' val j =>
      s = s' ∧ i = i' ∧ val = Nat.testBit ℓ.val j.val
  | _, _ => False

lemma isBitEdgeDir_iff {k : ℕ} {u v : LBVertex k} :
    isBitEdgeDir u v ↔
      ∃ s i ℓ val j,
        u = .bitNode s i ℓ ∧ v = .bitGadget s i val j ∧ val = Nat.testBit ℓ.val j.val := by
  cases u <;> cases v <;> simp only [isBitEdgeDir, false_iff, not_exists]
  case bitNode.bitGadget s i ℓ s' i' val j =>
    constructor
    · rintro ⟨rfl, rfl, h⟩; exact ⟨s, i, ℓ, val, j, rfl, rfl, h⟩
    · rintro ⟨_, _, _, _, _, h1, h2, h3⟩
      cases h1; cases h2; exact ⟨rfl, rfl, h3⟩
  all_goals intro _ _ _ _ _ ⟨h1, h2, _⟩; simp_all

/-- Directed connector-edge relation between `connector` and `bitNode`/`clique`. -/
@[expose] def isConnEdgeDir {k : ℕ} : LBVertex k → LBVertex k → Prop
  | .connector s i ℓ, .bitNode s' i' ℓ' => s = s' ∧ i = i' ∧ ℓ = ℓ'
  | .connector s i ℓ, .clique s' i' c => s = s' ∧ i = i' ∧ ℓ.val = c.val
  | _, _ => False

lemma isConnEdgeDir_iff {k : ℕ} {u v : LBVertex k} :
    isConnEdgeDir u v ↔
      (∃ s i ℓ, u = .connector s i ℓ ∧ v = .bitNode s i ℓ) ∨
      (∃ s i ℓ c, u = .connector s i ℓ ∧ v = .clique s i c ∧ ℓ.val = c.val) := by
  cases u <;> cases v <;> simp only [isConnEdgeDir, false_iff, not_or, not_exists]
  case connector.bitNode s i ℓ s' i' ℓ' =>
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨s, i, ℓ, rfl, rfl⟩
    · rintro (⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, _, h2, _⟩)
      · cases h1; cases h2; exact ⟨rfl, rfl, rfl⟩
      · cases h2
  case connector.clique s i ℓ s' i' c =>
    constructor
    · rintro ⟨rfl, rfl, h⟩; exact Or.inr ⟨s, i, ℓ, c, rfl, rfl, h⟩
    · rintro (⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, h1, h2, h3⟩)
      · cases h2
      · cases h1; cases h2; exact ⟨rfl, rfl, h3⟩
  all_goals
    exact ⟨fun _ _ _ ⟨h1, h2⟩ => (by simp_all),
      fun _ _ _ _ ⟨h1, h2, _⟩ => (by simp_all)⟩

/-- Adjacency relation of the fixed graph `G` (Section 5). -/
@[expose] def fixedAdj (k : ℕ) (u v : LBVertex k) : Prop :=
  (∃ s, (u = .center s ∧ isCentralNeighbor s v) ∨ (v = .center s ∧ isCentralNeighbor s u)) ∨
  (∃ s i ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ ∧ u = .clique s i ℓ₁ ∧ v = .clique s i ℓ₂) ∨
  (isBitEdgeDir u v ∨ isBitEdgeDir v u) ∨
  (isConnEdgeDir u v ∨ isConnEdgeDir v u) ∨
  (∃ i j r₁ r₂, ring20Graph.Adj r₁ r₂ ∧ u = ringEmbed k i j r₁ ∧ v = ringEmbed k i j r₂)

/-- The fixed lower-bound graph `G` of Section 5 (`k ≥ 2`). -/
@[expose] def fixedGraph (k : ℕ) : SimpleGraph (LBVertex k) where
  Adj := fixedAdj k
  symm := ⟨by
    intro u v h
    rcases h with ⟨s, h1 | h2⟩ | ⟨s, i, ℓ₁, ℓ₂, hne, rfl, rfl⟩ | (h | h) | (h | h) |
      ⟨i, j, r₁, r₂, hadj, rfl, rfl⟩
    · exact Or.inl ⟨s, Or.inr h1⟩
    · exact Or.inl ⟨s, Or.inl h2⟩
    · exact Or.inr (Or.inl ⟨s, i, ℓ₂, ℓ₁, hne.symm, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, r₂, r₁, hadj.symm, rfl, rfl⟩)))⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨s, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ | ⟨s, i, ℓ₁, ℓ₂, hne, h1, h2⟩ |
      (h | h) | (h | h) | ⟨i, j, r₁, r₂, hadj, h1, h2⟩
    · exact hc
    · exact hc
    · rw [h1] at h2; injection h2 with _ _ hℓ; exact hne hℓ
    · cases v <;> exact h
    · cases v <;> exact h
    · cases v <;> exact h
    · cases v <;> exact h
    · have hr := ringEmbed_injective k i j (h1.symm.trans h2)
      exact ring20Graph.ne_of_adj hadj hr⟩

/-- Canonical flat index `pairIdx p q : Fin ((m + 1) * (m + 1))` for `(p, q) : Fin (m + 1)^2`. -/
@[expose] def pairIdx {m : ℕ} (p q : Fin (m + 1)) : Fin ((m + 1) * (m + 1)) :=
  ⟨p.val * (m + 1) + q.val, by nlinarith [p.isLt, q.isLt]⟩

/-- Unpack a flat index `idx : Fin ((m + 1) * (m + 1))` back into `(p, q)`. -/
@[expose] def unpairIdx {m : ℕ} (idx : Fin ((m + 1) * (m + 1))) : Fin (m + 1) × Fin (m + 1) :=
  (⟨idx.val / (m + 1), Nat.div_lt_of_lt_mul idx.isLt⟩,
   ⟨idx.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

lemma pairIdx_unpairIdx {m : ℕ} (idx : Fin ((m + 1) * (m + 1))) :
    pairIdx (unpairIdx idx).1 (unpairIdx idx).2 = idx := by
  apply Fin.ext
  dsimp [pairIdx, unpairIdx]
  have h := Nat.div_add_mod idx.val (m + 1)
  linarith

/-- Input-dependent edges added to `fixedGraph k` for bit strings `x, y ∈ {0, 1}^{(μ_{k+1}+1)^2}`:
`{a_1^p, a_2^q}` iff `x (pairIdx p q) = false`, and `{b_1^p, b_2^q}` iff `y (pairIdx p q) = false`.
-/
@[expose] def inputAdj {k : ℕ}
    (x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool)
    (u v : LBVertex k) : Prop :=
  (∃ p q, x (pairIdx p q) = false ∧
    ((u = .bitNode false 0 p ∧ v = .bitNode false 1 q) ∨
     (u = .bitNode false 1 q ∧ v = .bitNode false 0 p))) ∨
  (∃ p q, y (pairIdx p q) = false ∧
    ((u = .bitNode true 0 p ∧ v = .bitNode true 1 q) ∨
     (u = .bitNode true 1 q ∧ v = .bitNode true 0 p)))

/-- The lower-bound graph `G_{x,y}` of Section 5 for inputs
`x, y : Fin ((μ_{k+1} + 1) * (μ_{k+1} + 1)) → Bool`. -/
@[expose] def disjGraph (k : ℕ)
    (x y : Fin ((cliqueMu (k + 1) + 1) * (cliqueMu (k + 1) + 1)) → Bool) :
    SimpleGraph (LBVertex k) where
  Adj u v := (fixedGraph k).Adj u v ∨ inputAdj x y u v
  symm := ⟨by
    intro u v h
    rcases h with hf | (⟨p, q, hx, h1 | h2⟩ | ⟨p, q, hy, h1 | h2⟩)
    · exact Or.inl hf.symm
    · exact Or.inr (Or.inl ⟨p, q, hx, Or.inr ⟨h1.2, h1.1⟩⟩)
    · exact Or.inr (Or.inl ⟨p, q, hx, Or.inl ⟨h2.2, h2.1⟩⟩)
    · exact Or.inr (Or.inr ⟨p, q, hy, Or.inr ⟨h1.2, h1.1⟩⟩)
    · exact Or.inr (Or.inr ⟨p, q, hy, Or.inl ⟨h2.2, h2.1⟩⟩)⟩
  loopless := ⟨by
    intro v h
    rcases h with hf | (⟨p, q, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨p, q, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact (fixedGraph k).loopless.irrefl v hf
    · rw [h1] at h2; exact nomatch h2
    · rw [h1] at h2; exact nomatch h2
    · rw [h1] at h2; exact nomatch h2
    · rw [h1] at h2; exact nomatch h2⟩

/-! ### Disjoint edge-set decomposition (Claim 5 and Corollary 2) -/

/-- Target MTET size `M = 4 * τ(K_{k+1}) + 4 * (μ_{k+1} + 1) + 20 * ⌈log_2(μ_{k+1} + 1)⌉`. -/
@[expose] noncomputable def lbTarget (k : ℕ) : ℕ :=
  4 * mtetNum (⊤ : SimpleGraph (Fin (k + 1))) +
    4 * (cliqueMu (k + 1) + 1) +
    20 * Nat.clog 2 (cliqueMu (k + 1) + 1)

/-- Edge set of clique `(s, i)` (`C_{s,i} ∪ {center s}`). -/
@[expose] noncomputable def cliquePieceEdges (k : ℕ) (s : Bool) (i : Fin 2) :
    Finset (Sym2 (LBVertex k)) :=
  (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset.image (Sym2.map (cliqueEmbed k s i))

/-- Edge set of connector triangle `{center s, bitNode s i ℓ, connector s i ℓ}`. -/
@[expose] noncomputable def connPieceEdges (k : ℕ) (s : Bool) (i : Fin 2)
    (ℓ : Fin (cliqueMu (k + 1) + 1)) : Finset (Sym2 (LBVertex k)) :=
  (⊤ : SimpleGraph (Fin 3)).edgeFinset.image (Sym2.map (connTriEmbed k s i ℓ))

/-- Edge set of `20`-ring `(i, j)`. -/
@[expose] noncomputable def ringPieceEdges (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) : Finset (Sym2 (LBVertex k)) :=
  ring20Graph.edgeFinset.image (Sym2.map (ringEmbed k i j))

/-- Index type for all `4 + 4*(μ_{k+1}+1) + 2*L` edge-disjoint subgraphs of `fixedGraph k`. -/
inductive PieceIdx (k : ℕ) : Type
  | clique (s : Bool) (i : Fin 2)
  | conn (s : Bool) (i : Fin 2) (ℓ : Fin (cliqueMu (k + 1) + 1))
  | ring (i : Fin 2) (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)))

noncomputable instance instDecidableEqPieceIdx (k : ℕ) : DecidableEq (PieceIdx k) :=
  Classical.decEq _

/-- Explicit equivalence of `PieceIdx k` with a sum of finite product types. -/
noncomputable def pieceIdxEquiv (k : ℕ) :
    PieceIdx k ≃
      (Bool × Fin 2) ⊕
      (Bool × Fin 2 × Fin (cliqueMu (k + 1) + 1)) ⊕
      (Fin 2 × Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) where
  toFun
    | .clique s i => Sum.inl (s, i)
    | .conn s i ℓ => Sum.inr (Sum.inl (s, i, ℓ))
    | .ring i j => Sum.inr (Sum.inr (i, j))
  invFun
    | Sum.inl (s, i) => .clique s i
    | Sum.inr (Sum.inl (s, i, ℓ)) => .conn s i ℓ
    | Sum.inr (Sum.inr (i, j)) => .ring i j
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with ⟨s, i⟩ | ⟨s, i, ℓ⟩ | ⟨i, j⟩ <;> rfl

noncomputable instance instFintypePieceIdx (k : ℕ) : Fintype (PieceIdx k) :=
  Fintype.ofEquiv _ (pieceIdxEquiv k).symm

/-- Edges of the indexed subgraph piece `p` in `fixedGraph k`. -/
@[expose] noncomputable def pieceEdges (k : ℕ) : PieceIdx k → Finset (Sym2 (LBVertex k))
  | .clique s i => cliquePieceEdges k s i
  | .conn s i ℓ => connPieceEdges k s i ℓ
  | .ring i j => ringPieceEdges k i j

lemma cliqueEmbed_adj (k : ℕ) (s : Bool) (i : Fin 2) (a b : Fin (k + 1))
    (hab : (⊤ : SimpleGraph (Fin (k + 1))).Adj a b) :
    (fixedGraph k).Adj (cliqueEmbed k s i a) (cliqueEmbed k s i b) := by
  have hne : a ≠ b := hab
  simp only [cliqueEmbed]
  split_ifs with ha hb hb
  · exact (hne (Fin.ext (by omega))).elim
  · exact Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩
  · refine Or.inr (Or.inl ⟨s, i, ⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩, ?_, rfl, rfl⟩)
    intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

lemma connTriEmbed_adj (k : ℕ) (s : Bool) (i : Fin 2)
    (ℓ : Fin (cliqueMu (k + 1) + 1)) (a b : Fin 3)
    (hab : (⊤ : SimpleGraph (Fin 3)).Adj a b) :
    (fixedGraph k).Adj (connTriEmbed k s i ℓ a) (connTriEmbed k s i ℓ b) := by
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · exact Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩
  · exact (hab rfl).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))))
  · exact Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))))
  · exact (hab rfl).elim

lemma ringEmbed_adj (k : ℕ) (i : Fin 2)
    (j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1))) (r₁ r₂ : Fin 20)
    (hr : ring20Graph.Adj r₁ r₂) :
    (fixedGraph k).Adj (ringEmbed k i j r₁) (ringEmbed k i j r₂) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, r₁, r₂, hr, rfl, rfl⟩)))

private lemma mtetNum_K3 : mtetNum (⊤ : SimpleGraph (Fin 3)) = 1 := by
  apply le_antisymm
  · refine mtetNum_le_card (S := {s((0 : Fin 3), 1)}) ?_
    rw [isTriangleEdgeTransversal_iff]
    refine ⟨by intro e he; simp only [Finset.mem_singleton] at he; subst he; decide, ?_⟩
    intro t ht
    have htuniv : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using ht.2)
    refine ⟨s(0, 1), Finset.mem_singleton_self _, edgeCoversTriangle_mk_iff.mpr ?_⟩
    rw [htuniv]; simp
  · obtain ⟨S, hS, hcard⟩ := exists_isMinTriangleEdgeTransversal (⊤ : SimpleGraph (Fin 3))
    rw [← hcard]
    have htri : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ :=
      ⟨fun _ _ _ _ h => h, by simp⟩
    obtain ⟨e, he, _⟩ := hS.isTET.covers htri
    exact Finset.card_pos.mpr ⟨e, he⟩

/-- Classification of the endpoints of an edge in `pieceEdges k p`: determines the unique piece `p`
that can contain `e`. -/
@[expose] noncomputable def edgePieceOwner {k : ℕ} : LBVertex k → LBVertex k → Option (PieceIdx k)
  | .clique s i _, .clique s' i' _ => if s = s' ∧ i = i' then some (.clique s i) else none
  | .center s, .clique s' i _ => if s = s' then some (.clique s i) else none
  | .clique s' i _, .center s => if s = s' then some (.clique s i) else none
  | .center s, .bitNode s' i ℓ => if s = s' then some (.conn s i ℓ) else none
  | .bitNode s' i ℓ, .center s => if s = s' then some (.conn s i ℓ) else none
  | .center s, .connector s' i ℓ => if s = s' then some (.conn s i ℓ) else none
  | .connector s' i ℓ, .center s => if s = s' then some (.conn s i ℓ) else none
  | .bitNode s i ℓ, .connector s' i' ℓ' =>
      if s = s' ∧ i = i' ∧ ℓ = ℓ' then some (.conn s i ℓ) else none
  | .connector s' i' ℓ', .bitNode s i ℓ =>
      if s = s' ∧ i = i' ∧ ℓ = ℓ' then some (.conn s i ℓ) else none
  | .ringAux i j _, _ => some (.ring i j)
  | _, .ringAux i j _ => some (.ring i j)
  | .center _, .bitGadget _ i _ j => some (.ring i j)
  | .bitGadget _ i _ j, .center _ => some (.ring i j)
  | _, _ => none

@[simp] lemma edgePieceOwner_bitNode_bitNode {k : ℕ} (s₁ : Bool) (i₁ : Fin 2) (ℓ₁)
    (s₂ : Bool) (i₂ : Fin 2) (ℓ₂) :
    edgePieceOwner (k := k) (.bitNode s₁ i₁ ℓ₁) (.bitNode s₂ i₂ ℓ₂) = none := rfl

lemma ring20_no_center_center : ¬ ring20Graph.Adj 14 15 ∧ ¬ ring20Graph.Adj 15 14 := by
  decide

lemma ring20_no_gadget_gadget :
    ∀ r₁ r₂ : Fin 20, 16 ≤ r₁.val → 16 ≤ r₂.val → ¬ ring20Graph.Adj r₁ r₂ := by
  decide

private lemma edgePieceOwner_of_mem_pieceEdges {k : ℕ} {p : PieceIdx k} {u v : LBVertex k}
    (he : s(u, v) ∈ pieceEdges k p) :
    edgePieceOwner u v = some p := by
  cases p with
  | clique s i =>
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, heq⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := SimpleGraph.mem_edgeFinset.mp he₀
      rw [sym2_map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [cliqueEmbed]
        split_ifs with ha hb hb
        · exact (hab (Fin.ext (by omega))).elim
        · simp [edgePieceOwner]
        · simp [edgePieceOwner]
        · simp [edgePieceOwner]
      · simp only [cliqueEmbed]
        split_ifs with ha hb hb
        · exact (hab (Fin.ext (by omega))).elim
        · simp [edgePieceOwner]
        · simp [edgePieceOwner]
        · simp [edgePieceOwner]
  | conn s i ℓ =>
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, heq⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := SimpleGraph.mem_edgeFinset.mp he₀
      rw [sym2_map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · fin_cases a <;> fin_cases b <;> simp [connTriEmbed, edgePieceOwner] at hab ⊢
      · fin_cases a <;> fin_cases b <;> simp [connTriEmbed, edgePieceOwner] at hab ⊢
  | ring i j =>
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, heq⟩
    induction e₀ using Sym2.ind with
    | _ r₁ r₂ =>
      have hr : ring20Graph.Adj r₁ r₂ := SimpleGraph.mem_edgeFinset.mp he₀
      have howner : ∀ a b : Fin 20, ring20Graph.Adj a b →
          edgePieceOwner (ringEmbed k i j a) (ringEmbed k i j b) = some (.ring i j) := by
        intro a b hab
        by_cases ha : a.val < 14
        · simp [ringEmbed, ha, edgePieceOwner]
        · by_cases hb : b.val < 14
          · simp only [ringEmbed, ha, hb, ↓reduceDIte]
            split_ifs <;> simp [edgePieceOwner]
          · have h14 : (a.val = 14 ∨ a.val = 15) ∨ 16 ≤ a.val := by omega
            have h14b : (b.val = 14 ∨ b.val = 15) ∨ 16 ≤ b.val := by omega
            rcases h14 with (ha14 | ha15) | ha16 <;> rcases h14b with (hb14 | hb15) | hb16
            · exact (ring20Graph.ne_of_adj hab (Fin.ext (by omega))).elim
            · have : a = 14 := Fin.ext ha14; have : b = 15 := Fin.ext hb15
              subst this; subst ‹a = 14›; exact (ring20_no_center_center.1 hab).elim
            · simp only [ringEmbed, hb, ↓reduceDIte, ha14]
              split_ifs <;> (try omega) <;> simp [edgePieceOwner]
            · have : a = 15 := Fin.ext ha15; have : b = 14 := Fin.ext hb14
              subst this; subst ‹a = 15›; exact (ring20_no_center_center.2 hab).elim
            · exact (ring20Graph.ne_of_adj hab (Fin.ext (by omega))).elim
            · simp only [ringEmbed, hb, ↓reduceDIte, ha15]
              split_ifs <;> (try omega) <;> simp [edgePieceOwner]
            · simp only [ringEmbed, ha, ↓reduceDIte, hb14]
              split_ifs <;> (try omega) <;> simp [edgePieceOwner]
            · simp only [ringEmbed, ha, ↓reduceDIte, hb15]
              split_ifs <;> (try omega) <;> simp [edgePieceOwner]
            · exact (ring20_no_gadget_gadget a b ha16 hb16 hab).elim
      rw [sym2_map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact howner r₁ r₂ hr
      · exact howner r₂ r₁ hr.symm

lemma pieceEdges_pairwiseDisjoint (k : ℕ) :
    ((Finset.univ : Finset (PieceIdx k)) : Set (PieceIdx k)).PairwiseDisjoint (pieceEdges k) := by
  intro p₁ _ p₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ u v =>
    have h1 := edgePieceOwner_of_mem_pieceEdges he1
    have h2 := edgePieceOwner_of_mem_pieceEdges he2
    exact hne (Option.some.inj (h1.symm.trans h2))

lemma pieceEdges_mtetNum {k : ℕ} {G : SimpleGraph (LBVertex k)}
    (hG : fixedGraph k ≤ G) (p : PieceIdx k) :
    mtetNum (edgeSubgraph G (pieceEdges k p)) =
      match p with
      | .clique _ _ => mtetNum (⊤ : SimpleGraph (Fin (k + 1)))
      | .conn _ _ _ => 1
      | .ring _ _ => 10 := by
  cases p with
  | clique s i =>
    exact mtetNum_edgeSubgraph_of_embed (cliqueEmbed_injective k s i)
      (fun a b h => hG (cliqueEmbed_adj k s i a b h))
  | conn s i ℓ =>
    rw [pieceEdges, connPieceEdges,
      mtetNum_edgeSubgraph_of_embed (connTriEmbed_injective k s i ℓ)
        (fun a b h => hG (connTriEmbed_adj k s i ℓ a b h)),
      mtetNum_K3]
  | ring i j =>
    rw [pieceEdges, ringPieceEdges,
      mtetNum_edgeSubgraph_of_embed (ringEmbed_injective k i j)
        (fun a b h => hG (ringEmbed_adj k i j a b h)),
      ring20_mtetNum]

lemma sum_pieceEdges_mtetNum {k : ℕ} {G : SimpleGraph (LBVertex k)}
    (hG : fixedGraph k ≤ G) :
    (∑ p : PieceIdx k, mtetNum (edgeSubgraph G (pieceEdges k p))) = lbTarget k := by
  have h1 : (∑ p : PieceIdx k, mtetNum (edgeSubgraph G (pieceEdges k p))) =
      ∑ p : PieceIdx k,
        match p with
        | .clique _ _ => mtetNum (⊤ : SimpleGraph (Fin (k + 1)))
        | .conn _ _ _ => 1
        | .ring _ _ => 10 :=
    Finset.sum_congr rfl fun p _ => pieceEdges_mtetNum hG p
  rw [h1]
  rw [Fintype.sum_equiv (pieceIdxEquiv k) _
    (fun x => match x with
      | Sum.inl _ => mtetNum (⊤ : SimpleGraph (Fin (k + 1)))
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => 10)
    (fun p => by cases p <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, smul_eq_mul, lbTarget]
  ring

/-- **Claim 5 (`clm:transversal lower bound partition`)**: Any triangle edge transversal `S` of
`fixedGraph k` (or any supergraph `G ≥ fixedGraph k`) contains at least `τ(K_{k+1})` edges of
each of the 4 cliques, `10` edges of each of the `2 * ⌈log_2(μ_{k+1}+1)⌉` rings, and `1` edge of
each of the `4 * (μ_{k+1}+1)` connector triangles. -/
theorem fixedGraph_tet_piece_bounds {k : ℕ} {G : SimpleGraph (LBVertex k)}
    (hG : fixedGraph k ≤ G) {S : Finset (Sym2 (LBVertex k))}
    (hS : IsTriangleEdgeTransversal G S) :
    (∀ s i, mtetNum (⊤ : SimpleGraph (Fin (k + 1))) ≤ (S ∩ cliquePieceEdges k s i).card) ∧
    (∀ i j, 10 ≤ (S ∩ ringPieceEdges k i j).card) ∧
    (∀ s i ℓ, 1 ≤ (S ∩ connPieceEdges k s i ℓ).card) := by
  refine ⟨fun s i => ?_, fun i j => ?_, fun s i ℓ => ?_⟩
  · have h := mtetNum_le_card_inter_of_subgraph (E' := pieceEdges k (.clique s i)) hS
    rw [pieceEdges_mtetNum hG] at h
    exact h
  · have h := mtetNum_le_card_inter_of_subgraph (E' := pieceEdges k (.ring i j)) hS
    rw [pieceEdges_mtetNum hG] at h
    exact h
  · have h := mtetNum_le_card_inter_of_subgraph (E' := pieceEdges k (.conn s i ℓ)) hS
    rw [pieceEdges_mtetNum hG] at h
    exact h

/-- **Corollary 2 (`col:fixed_graph_MTET_lower_bound`)**: Every triangle edge transversal `S` of
`fixedGraph k` (or any supergraph `G ≥ fixedGraph k`) has cardinality at least `lbTarget k`. -/
theorem fixedGraph_mtet_lower_bound {k : ℕ} {G : SimpleGraph (LBVertex k)}
    (hG : fixedGraph k ≤ G) {S : Finset (Sym2 (LBVertex k))}
    (hS : IsTriangleEdgeTransversal G S) :
    lbTarget k ≤ S.card := by
  rw [← sum_pieceEdges_mtetNum hG]
  exact (sum_mtetNum_le_card_of_disjoint_subgraphs Finset.univ (pieceEdges k)
    (pieceEdges_pairwiseDisjoint k) hS).2

/-! ### Bit correspondence (Claim 8) -/

/-- Exact-tightness lemma: if `|S| = lbTarget k`, then `S` hits every piece with its exact
minimum cardinality and contains no edge outside the union of pieces. -/
private lemma tight_tet_properties {k : ℕ} {G : SimpleGraph (LBVertex k)}
    (hG : fixedGraph k ≤ G) {S : Finset (Sym2 (LBVertex k))}
    (hS : IsTriangleEdgeTransversal G S) (hcard : S.card = lbTarget k) :
    (∀ p : PieceIdx k, (S ∩ pieceEdges k p).card = mtetNum (edgeSubgraph G (pieceEdges k p))) ∧
    (∀ e ∈ S, ∃ p : PieceIdx k, e ∈ pieceEdges k p) := by
  have hle : ∀ p : PieceIdx k,
      mtetNum (edgeSubgraph G (pieceEdges k p)) ≤ (S ∩ pieceEdges k p).card :=
    fun p => mtetNum_le_card_inter_of_subgraph hS
  let U : Finset (Sym2 (LBVertex k)) :=
    Finset.univ.biUnion (fun p : PieceIdx k => S ∩ pieceEdges k p)
  have hdisj : ((Finset.univ : Finset (PieceIdx k)) : Set (PieceIdx k)).PairwiseDisjoint
      (fun p => S ∩ pieceEdges k p) := by
    intro p₁ hp₁ p₂ hp₂ hne
    exact (pieceEdges_pairwiseDisjoint k hp₁ hp₂ hne).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have hU_card : U.card = ∑ p : PieceIdx k, (S ∩ pieceEdges k p).card :=
    Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hdisj hp₁ hp₂ hne)
  have hU_sub : U ⊆ S := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨p, _, hp⟩
    exact (Finset.mem_inter.mp hp).1
  have hsum_eq : (∑ p : PieceIdx k, (S ∩ pieceEdges k p).card) =
      ∑ p : PieceIdx k, mtetNum (edgeSubgraph G (pieceEdges k p)) := by
    apply le_antisymm
    · rw [← hU_card, sum_pieceEdges_mtetNum hG, ← hcard]
      exact Finset.card_le_card hU_sub
    · exact Finset.sum_le_sum fun p _ => hle p
  have hpiece_eq : ∀ p : PieceIdx k,
      (S ∩ pieceEdges k p).card = mtetNum (edgeSubgraph G (pieceEdges k p)) := by
    intro p
    by_contra hne
    have hlt : mtetNum (edgeSubgraph G (pieceEdges k p)) < (S ∩ pieceEdges k p).card :=
      lt_of_le_of_ne (hle p) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun q _ => hle q) ⟨p, Finset.mem_univ p, hlt⟩
    omega
  have hU_eq : U = S := by
    refine Finset.eq_of_subset_of_card_le hU_sub ?_
    rw [hU_card, hsum_eq, sum_pieceEdges_mtetNum hG, hcard]
  refine ⟨hpiece_eq, fun e he => ?_⟩
  rw [← hU_eq, Finset.mem_biUnion] at he
  rcases he with ⟨p, _, hp⟩
  exact ⟨p, (Finset.mem_inter.mp hp).2⟩

/-- For any edge outside the union of `pieceEdges`, `edgePieceOwner` is `none`. -/
lemma not_mem_tight_of_owner_none {k : ℕ} {G : SimpleGraph (LBVertex k)}
    (hG : fixedGraph k ≤ G) {S : Finset (Sym2 (LBVertex k))}
    (hS : IsTriangleEdgeTransversal G S) (hcard : S.card = lbTarget k)
    {u v : LBVertex k} (hnone : edgePieceOwner u v = none) :
    s(u, v) ∉ S := by
  intro hmem
  obtain ⟨p, hp⟩ := (tight_tet_properties hG hS hcard).2 s(u, v) hmem
  have hsome := edgePieceOwner_of_mem_pieceEdges hp
  rw [hnone] at hsome
  cases hsome

/-- For a tight TET `S`, each clique `(s, i)` leaves at least one index `ℓ₀ : Fin (μ_{k+1} + 1)`
such that `{center s, bitNode s i ℓ₀} ∉ S` and every bit-gadget edge matching `ℓ₀` is in `S`. -/
private lemma tight_tet_exists_omitted_bitNode {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (LBVertex k)} (hG : fixedGraph k ≤ G)
    {S : Finset (Sym2 (LBVertex k))}
    (hS : IsTriangleEdgeTransversal G S) (hcard : S.card = lbTarget k)
    (s : Bool) (i : Fin 2) :
    ∃ ℓ₀ : Fin (cliqueMu (k + 1) + 1),
      s(LBVertex.center s, LBVertex.bitNode s i ℓ₀) ∉ S ∧
      ∀ j : Fin (Nat.clog 2 (cliqueMu (k + 1) + 1)),
        s(LBVertex.center s, LBVertex.bitGadget s i (Nat.testBit ℓ₀.val j.val) j) ∈ S := by
  have hm_lt : cliqueMu (k + 1) < k := cliqueMu_lt_of_ge_two hk
  have htight := (tight_tet_properties hG hS hcard).1
  -- Step 1: Pull back clique (s, i) to an MTET of K_{k+1}
  have hcl_card : (S ∩ cliquePieceEdges k s i).card = mtetNum (⊤ : SimpleGraph (Fin (k + 1))) := by
    have h1 := htight (.clique s i)
    rw [pieceEdges_mtetNum hG] at h1
    exact h1
  obtain ⟨S₀, hS₀, hS₀_img⟩ := pullback_mtet_of_embed (cliqueEmbed_injective k s i)
    (fun a b h => hG (cliqueEmbed_adj k s i a b h)) hS hcl_card
  -- Step 2: Count edges incident to center s inside {c_{s,i}^ℓ : 0 ≤ ℓ ≤ μ_{k+1}}
  let chosen : Finset (Fin (cliqueMu (k + 1) + 1)) :=
    Finset.univ.filter fun ℓ =>
      s(LBVertex.center s, LBVertex.clique s i ⟨ℓ.val, by omega⟩) ∈ S
  have hchosen_le : chosen.card ≤ cliqueMu (k + 1) := by
    let mapFin : Fin (cliqueMu (k + 1) + 1) → Sym2 (Fin (k + 1)) :=
      fun ℓ => s(⟨0, Nat.succ_pos k⟩, ⟨ℓ.val + 1, by omega⟩)
    have hinj : Function.Injective mapFin := by
      intro a b h
      simp only [mapFin, Sym2.eq_iff, Fin.ext_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Fin.ext (by omega); omega]
    have hsub : chosen.image mapFin ⊆ incidentIn ⟨0, Nat.succ_pos k⟩ S₀ := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨ℓ, hℓ, rfl⟩
      have hmemS : s(LBVertex.center s, LBVertex.clique s i ⟨ℓ.val, by omega⟩) ∈ S :=
        (Finset.mem_filter.mp hℓ).2
      have hpair : Sym2.map (cliqueEmbed k s i) (mapFin ℓ) =
          s(LBVertex.center s, LBVertex.clique s i ⟨ℓ.val, by omega⟩) := by
        simp [mapFin, cliqueEmbed]
      have hmemE : s(LBVertex.center s, LBVertex.clique s i ⟨ℓ.val, by omega⟩) ∈
          cliquePieceEdges k s i := by
        rw [← hpair]
        refine Finset.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr ?_)
        simp [mapFin]
      have hmemImg : Sym2.map (cliqueEmbed k s i) (mapFin ℓ) ∈
          S₀.image (Sym2.map (cliqueEmbed k s i)) := by
        rw [← hS₀_img, hpair]
        exact Finset.mem_inter.mpr ⟨hmemS, hmemE⟩
      rcases Finset.mem_image.mp hmemImg with ⟨e₀, he₀, heq⟩
      have hEq := Sym2.map.injective (cliqueEmbed_injective k s i) heq
      exact mem_incidentIn.mpr ⟨hEq ▸ he₀, by simp [mapFin]⟩
    calc chosen.card = (chosen.image mapFin).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (incidentIn ⟨0, Nat.succ_pos k⟩ S₀).card := Finset.card_le_card hsub
      _ ≤ maxIncidentInMTET (⊤ : SimpleGraph (Fin (k + 1))) ⟨0, Nat.succ_pos k⟩ :=
          card_incidentIn_le_maxIncidentInMTET hS₀
      _ = cliqueMu (k + 1) := (cliqueMu_of_pos (Nat.succ_pos k)).symm
  -- Pigeonhole: some ℓ₀ ∉ chosen
  have hex : ∃ ℓ₀ : Fin (cliqueMu (k + 1) + 1), ℓ₀ ∉ chosen := by
    by_contra hall
    push Not at hall
    have huniv : chosen = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hc := Finset.card_fin (cliqueMu (k + 1) + 1)
    rw [← huniv] at hc
    omega
  obtain ⟨ℓ₀, hℓ₀_not⟩ := hex
  have hcl_not : s(LBVertex.center s, LBVertex.clique s i ⟨ℓ₀.val, by omega⟩) ∉ S := by
    simpa [chosen] using hℓ₀_not
  -- Step 3: Triangle {center s, connector s i ℓ₀, clique s i ℓ₀} forces {center s, connector} ∈ S
  let c₀ : LBVertex k := LBVertex.clique s i ⟨ℓ₀.val, by omega⟩
  let h₀ : LBVertex k := LBVertex.connector s i ℓ₀
  let b₀ : LBVertex k := LBVertex.bitNode s i ℓ₀
  have htri_hc : G.IsNClique 3 {LBVertex.center s, h₀, c₀} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hG (Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩)
      · exact hG (Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩)
      · exact hG (Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩)
      · exact (hxy rfl).elim
      · exact hG (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)))))
      · exact hG (Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩)
      · exact hG (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)))))
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h₀, c₀]
      · simp [h₀, c₀]
  have hconn_cl_not : s(h₀, c₀) ∉ S :=
    not_mem_tight_of_owner_none hG hS hcard (by simp [h₀, c₀, edgePieceOwner])
  obtain ⟨e₁, he₁S, he₁cov⟩ := hS.covers htri_hc
  have hch_mem : s(LBVertex.center s, h₀) ∈ S := by
    induction e₁ using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (hS.subset_edgeSet s(u, v) he₁S)
      have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp he₁cov
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact he₁S
      · exact (hcl_not he₁S).elim
      · exact Sym2.eq_swap ▸ he₁S
      · exact (huv rfl).elim
      · exact (hconn_cl_not he₁S).elim
      · exact (hcl_not (Sym2.eq_swap ▸ he₁S)).elim
      · exact (hconn_cl_not (Sym2.eq_swap ▸ he₁S)).elim
      · exact (huv rfl).elim
  -- Step 4: Since |S ∩ connPieceEdges s i ℓ₀| = 1 and {center s, h₀} is in it, {center s, b₀} ∉ S
  have hconn_card : (S ∩ connPieceEdges k s i ℓ₀).card = 1 := by
    have h1 := htight (.conn s i ℓ₀)
    rw [pieceEdges_mtetNum hG] at h1
    exact h1
  have hch_in : s(LBVertex.center s, h₀) ∈ S ∩ connPieceEdges k s i ℓ₀ := by
    refine Finset.mem_inter.mpr ⟨hch_mem, Finset.mem_image.mpr ⟨s(0, 2), ?_, ?_⟩⟩
    · exact SimpleGraph.mem_edgeFinset.mpr (by decide)
    · simp [connTriEmbed, h₀]
  have hcb_in_piece : s(LBVertex.center s, b₀) ∈ connPieceEdges k s i ℓ₀ := by
    refine Finset.mem_image.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr (by decide), ?_⟩
    simp [connTriEmbed, b₀]
  have hcb_not : s(LBVertex.center s, b₀) ∉ S := by
    intro hcbS
    have hcb_in : s(LBVertex.center s, b₀) ∈ S ∩ connPieceEdges k s i ℓ₀ :=
      Finset.mem_inter.mpr ⟨hcbS, hcb_in_piece⟩
    have hEq := Finset.card_le_one.mp (le_of_eq hconn_card) _ hcb_in _ hch_in
    simp only [Sym2.eq_iff, b₀, h₀] at hEq
    rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2
    · cases h1
  -- Step 5: For every bit index j, triangle {center s, b₀, bitGadget} forces {center, gadget} ∈ S
  refine ⟨ℓ₀, hcb_not, fun j => ?_⟩
  let g₀ : LBVertex k := LBVertex.bitGadget s i (Nat.testBit ℓ₀.val j.val) j
  have htri_bg : G.IsNClique 3 {LBVertex.center s, b₀, g₀} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hG (Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩)
      · exact hG (Or.inl ⟨s, Or.inl ⟨rfl, rfl⟩⟩)
      · exact hG (Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩)
      · exact (hxy rfl).elim
      · exact hG (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact hG (Or.inl ⟨s, Or.inr ⟨rfl, rfl⟩⟩)
      · exact hG (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))))
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [b₀, g₀]
      · simp [b₀, g₀]
  have hbg_not : s(b₀, g₀) ∉ S :=
    not_mem_tight_of_owner_none hG hS hcard (by simp [b₀, g₀, edgePieceOwner])
  obtain ⟨e₂, he₂S, he₂cov⟩ := hS.covers htri_bg
  induction e₂ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (hS.subset_edgeSet s(u, v) he₂S)
    have ⟨hu, hv⟩ := edgeCoversTriangle_mk_iff.mp he₂cov
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact (hcb_not he₂S).elim
    · exact he₂S
    · exact (hcb_not (Sym2.eq_swap ▸ he₂S)).elim
    · exact (huv rfl).elim
    · exact (hbg_not he₂S).elim
    · exact Sym2.eq_swap ▸ he₂S
    · exact (hbg_not (Sym2.eq_swap ▸ he₂S)).elim
    · exact (huv rfl).elim

/-- **Claim 8 (`clm:bit_correspondence`)**: If `S` is a triangle edge transversal of `fixedGraph k`
(or any supergraph `G ≥ fixedGraph k`) of minimum possible size `lbTarget k`, then there exist
indices `p, q : Fin (μ_{k+1} + 1)` such that none of the four central bit-node edges
`{a, a_1^p}`, `{a, a_2^q}`, `{b, b_1^p}`, `{b, b_2^q}` belong to `S`. -/
theorem fixedGraph_bit_correspondence {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (LBVertex k)} (hG : fixedGraph k ≤ G)
    {S : Finset (Sym2 (LBVertex k))}
    (hS : IsTriangleEdgeTransversal G S) (hcard : S.card = lbTarget k) :
    ∃ p q : Fin (cliqueMu (k + 1) + 1),
      s(LBVertex.center false, LBVertex.bitNode false 0 p) ∉ S ∧
      s(LBVertex.center false, LBVertex.bitNode false 1 q) ∉ S ∧
      s(LBVertex.center true, LBVertex.bitNode true 0 p) ∉ S ∧
      s(LBVertex.center true, LBVertex.bitNode true 1 q) ∉ S := by
  have hmatch : ∀ i : Fin 2, ∃ ℓ : Fin (cliqueMu (k + 1) + 1),
      s(LBVertex.center false, LBVertex.bitNode false i ℓ) ∉ S ∧
      s(LBVertex.center true, LBVertex.bitNode true i ℓ) ∉ S := by
    intro i
    obtain ⟨ℓA, hA_not, hA_bits⟩ := tight_tet_exists_omitted_bitNode hk hG hS hcard false i
    obtain ⟨ℓB, hB_not, hB_bits⟩ := tight_tet_exists_omitted_bitNode hk hG hS hcard true i
    have heq : ℓA = ℓB := by
      apply Fin.ext
      refine eq_of_testBit_lt_two_pow
        (lt_of_lt_of_le ℓA.isLt (Nat.le_pow_clog (by decide) _))
        (lt_of_lt_of_le ℓB.isLt (Nat.le_pow_clog (by decide) _)) fun j => ?_
      have hring_card : (S ∩ ringPieceEdges k i j).card = mtetNum ring20Graph := by
        have h1 := (tight_tet_properties hG hS hcard).1 (.ring i j)
        rw [pieceEdges_mtetNum hG, ← ring20_mtetNum] at h1
        exact h1
      obtain ⟨S₀, hS₀, hS₀_img⟩ := pullback_mtet_of_embed (ringEmbed_injective k i j)
        (fun a b h => hG (ringEmbed_adj k i j a b h)) hS hring_card
      have hpar := ring20_mtet_parity hS₀
      have hmem_iff : ∀ a b : Fin 20, ring20Graph.Adj a b →
          (s(a, b) ∈ S₀ ↔ s(ringEmbed k i j a, ringEmbed k i j b) ∈ S) := by
        intro a b hab
        constructor
        · intro h
          have hmem : s(ringEmbed k i j a, ringEmbed k i j b) ∈
              S₀.image (Sym2.map (ringEmbed k i j)) :=
            Finset.mem_image.mpr ⟨s(a, b), h, rfl⟩
          rw [← hS₀_img] at hmem
          exact (Finset.mem_inter.mp hmem).1
        · intro h
          have hE : s(ringEmbed k i j a, ringEmbed k i j b) ∈ ringPieceEdges k i j :=
            Finset.mem_image.mpr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
          have hmem : Sym2.map (ringEmbed k i j) s(a, b) ∈
              S₀.image (Sym2.map (ringEmbed k i j)) := by
            rw [← hS₀_img]; exact Finset.mem_inter.mpr ⟨h, hE⟩
          rcases Finset.mem_image.mp hmem with ⟨e₀, he₀, heq'⟩
          exact (Sym2.map.injective (ringEmbed_injective k i j) heq') ▸ he₀
      have h1416 : ring20Graph.Adj 14 16 := by decide
      have h1417 : ring20Graph.Adj 14 17 := by decide
      have h1518 : ring20Graph.Adj 15 18 := by decide
      have h1519 : ring20Graph.Adj 15 19 := by decide
      have hA := hA_bits j
      have hB := hB_bits j
      cases hba : Nat.testBit ℓA.val j.val <;> cases hbb : Nat.testBit ℓB.val j.val
      · rfl
      · exfalso
        rw [hba] at hA; rw [hbb] at hB
        have h16 : s((14 : Fin 20), 16) ∈ S₀ :=
          (hmem_iff 14 16 h1416).mpr (by simpa [ringEmbed] using hA)
        have h19 : s((15 : Fin 20), 19) ∈ S₀ :=
          (hmem_iff 15 19 h1519).mpr (by simpa [ringEmbed] using hB)
        exact (hpar.2.2.mp (hpar.1.mpr h19)) h16
      · exfalso
        rw [hba] at hA; rw [hbb] at hB
        have h17 : s((14 : Fin 20), 17) ∈ S₀ :=
          (hmem_iff 14 17 h1417).mpr (by simpa [ringEmbed] using hA)
        have h18 : s((15 : Fin 20), 18) ∈ S₀ :=
          (hmem_iff 15 18 h1518).mpr (by simpa [ringEmbed] using hB)
        exact (hpar.2.2.mp h17) (hpar.2.1.mpr h18)
      · rfl
    exact ⟨ℓA, hA_not, heq ▸ hB_not⟩
  obtain ⟨p, hpA, hpB⟩ := hmatch 0
  obtain ⟨q, hqA, hqB⟩ := hmatch 1
  exact ⟨p, q, hpA, hqA, hpB, hqB⟩


end Papers.arxiv_2402_13985
