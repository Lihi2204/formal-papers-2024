module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# General Position Polynomials of Disjoint Unions and Partition Products

Formalization of the disjoint union and partition-product results in Section 3 (`sec:operations`)
of `arXiv:2401.05696` (*General Position Polynomials* by Vesna Iršič, Sandi Klavžar, Gregor Rus,
and James Tuite) under standard Lean axioms:

1. **Disjoint unions (Proposition 3.1, `prop:disjoint-union`)**: characterization of general
   position sets in binary disjoint sums `G ⊕g H` and indexed disjoint unions
   `SimpleGraph.disjointUnion G`, together with multiplicativity of `generalPositionPoly`.
2. **Partition-product characterization (Proposition 3.2, `prop:product`)**:
   - **Sufficiency**: if a partition `(V₁, V₂)` of `V` has no cross-edges or `G = ⊤`, then
     `generalPositionPoly G` equals
     `generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂)`.
   - **Disproof of necessity**: Proposition 3.2 claims the converse, which is false even when
     `G`, `G[V₁]`, and `G[V₂]` are all connected. We formalize both a 3-vertex disconnected
     counterexample (`K_2 ⊔ K_1`) and a 7-vertex all-connected counterexample, plus a non-vacuity
     witness (`K_2 ⊔ K_2`).

## Main declarations

- `Papers.arxiv_2401_05696.isGeneralPositionSet_sum_iff`,
  `Papers.arxiv_2401_05696.generalPositionPoly_sum`,
  `Papers.arxiv_2401_05696.isGeneralPositionSet_disjointUnion_iff`,
  `Papers.arxiv_2401_05696.generalPositionPoly_disjointUnion_fintype`,
  `Papers.arxiv_2401_05696.generalPositionPoly_disjointUnion`
- `Papers.arxiv_2401_05696.generalPositionPoly_eq_one_add_X_pow_of_card_le_two`,
  `Papers.arxiv_2401_05696.generalPositionPoly_eq_mul_of_no_cross_adj_or_top`,
  `Papers.arxiv_2401_05696.not_prop_product_necessity_disconnected`,
  `Papers.arxiv_2401_05696.not_prop_product_necessity_connected`,
  `Papers.arxiv_2401_05696.prop_product_nonvacuity`

## Source correspondence

- `main.tex`, Section 3 (`sec:operations`, lines 274–293):
  - Proposition 3.1 (`prop:disjoint-union`, lines 274–280): `isGeneralPositionSet_sum_iff`,
    `generalPositionPoly_sum` (two-factor case), `isGeneralPositionSet_disjointUnion_iff`,
    `generalPositionPoly_disjointUnion`.
  - Proposition 3.2 (`prop:product`, lines 284–293):
    `generalPositionPoly_eq_mul_of_no_cross_adj_or_top`,
    `not_prop_product_necessity_disconnected`, `not_prop_product_necessity_connected`,
    `prop_product_nonvacuity`.

## Formalization Notes

- In Proposition 3.2 (`prop:product`), the necessity direction is false as stated (and remains
  false even under connectivity of `G`, `G[V₁]`, and `G[V₂]`).
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section DisjointUnion

private lemma walk_sum_inl_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (p : (G ⊕g H).Walk x y) :
    ∀ {a : V}, x = .inl a → ∃ b, y = .inl b ∧ ∃ q : G.Walk a b, q.length = p.length := by
  induction p with
  | nil =>
    rintro a rfl
    exact ⟨a, rfl, .nil, rfl⟩
  | @cons x z w hadj q ih =>
    rintro a rfl
    rcases z with b | b
    · obtain ⟨c, rfl, q', hlen⟩ := ih rfl
      exact ⟨c, rfl, .cons (sum_adj_inl.mp hadj) q', by simp [hlen]⟩
    · exact False.elim (not_adj_sum_inl_inr _ _ hadj)

private lemma walk_sum_inr_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ W} (p : (G ⊕g H).Walk x y) :
    ∀ {a : W}, x = .inr a → ∃ b, y = .inr b ∧ ∃ q : H.Walk a b, q.length = p.length := by
  induction p with
  | nil =>
    rintro a rfl
    exact ⟨a, rfl, .nil, rfl⟩
  | @cons x z w hadj q ih =>
    rintro a rfl
    rcases z with b | b
    · exact False.elim (not_adj_sum_inl_inr _ _ hadj.symm)
    · obtain ⟨c, rfl, q', hlen⟩ := ih rfl
      exact ⟨c, rfl, .cons (sum_adj_inr.mp hadj) q', by simp [hlen]⟩

private lemma reachable_sum_inl_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V} : (G ⊕g H).Reachable (.inl a) (.inl b) ↔ G.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map Embedding.sumInl.toHom⟩
  obtain ⟨b', hb', q, _⟩ := walk_sum_inl_aux p rfl
  cases hb'
  exact ⟨q⟩

private lemma reachable_sum_inr_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : W} : (G ⊕g H).Reachable (.inr a) (.inr b) ↔ H.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map Embedding.sumInr.toHom⟩
  obtain ⟨b', hb', q, _⟩ := walk_sum_inr_aux p rfl
  cases hb'
  exact ⟨q⟩

private lemma dist_sum_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (a b : V) :
    (G ⊕g H).dist (.inl a) (.inl b) = G.dist a b := by
  by_cases hr : G.Reachable a b
  · refine le_antisymm ?_ ?_
    · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      exact (dist_le (q.map Embedding.sumInl.toHom)).trans (by simp [hq])
    · obtain ⟨p, hp⟩ := (reachable_sum_inl_iff.mpr hr).exists_walk_length_eq_dist
      obtain ⟨b', hb', q, hlen⟩ := walk_sum_inl_aux p rfl
      cases hb'
      rw [← hp, ← hlen]
      exact dist_le q
  · rw [dist_eq_zero_of_not_reachable hr,
      dist_eq_zero_of_not_reachable (fun h ↦ hr (reachable_sum_inl_iff.mp h))]

private lemma dist_sum_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (a b : W) :
    (G ⊕g H).dist (.inr a) (.inr b) = H.dist a b := by
  by_cases hr : H.Reachable a b
  · refine le_antisymm ?_ ?_
    · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      exact (dist_le (q.map Embedding.sumInr.toHom)).trans (by simp [hq])
    · obtain ⟨p, hp⟩ := (reachable_sum_inr_iff.mpr hr).exists_walk_length_eq_dist
      obtain ⟨b', hb', q, hlen⟩ := walk_sum_inr_aux p rfl
      cases hb'
      rw [← hp, ← hlen]
      exact dist_le q
  · rw [dist_eq_zero_of_not_reachable hr,
      dist_eq_zero_of_not_reachable (fun h ↦ hr (reachable_sum_inr_iff.mp h))]

/-- A subset `S` of `V ⊕ W` is a general position set of `G ⊕g H` if and only if its left
restriction is in general position in `G` and its right restriction is in general position in
`H`. -/
theorem isGeneralPositionSet_sum_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V ⊕ W)} :
    IsGeneralPositionSet (G ⊕g H) S ↔
      IsGeneralPositionSet G (Sum.inl ⁻¹' S) ∧ IsGeneralPositionSet H (Sum.inr ⁻¹' S) := by
  simp only [isGeneralPositionSet_iff_dist]
  refine ⟨fun h ↦ ⟨fun u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_,
      fun u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_⟩,
    fun ⟨hG, hH⟩ u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_⟩
  · refine h hu hv hw (fun e ↦ huv (Sum.inl.inj e)) (fun e ↦ huw (Sum.inl.inj e))
      (fun e ↦ hvw (Sum.inl.inj e)) ⟨reachable_sum_inl_iff.mpr hr, ?_⟩
    simpa [dist_sum_inl] using hd
  · refine h hu hv hw (fun e ↦ huv (Sum.inr.inj e)) (fun e ↦ huw (Sum.inr.inj e))
      (fun e ↦ hvw (Sum.inr.inj e)) ⟨reachable_sum_inr_iff.mpr hr, ?_⟩
    simpa [dist_sum_inr] using hd
  · have hpos : 0 < (G ⊕g H).dist u v := hr.pos_dist_of_ne huv
    rcases u with u | u <;> rcases v with v | v
    · rcases w with w | w
      · refine hG hu hv hw (fun e ↦ huv (congrArg Sum.inl e))
          (fun e ↦ huw (congrArg Sum.inl e)) (fun e ↦ hvw (congrArg Sum.inl e))
          ⟨reachable_sum_inl_iff.mp hr, ?_⟩
        simpa [dist_sum_inl] using hd
      · have h1 : (G ⊕g H).dist (.inl u) (.inr w) = 0 :=
          dist_eq_zero_of_not_reachable (not_reachable_sum_inl_inr u w)
        have h2 : (G ⊕g H).dist (.inr w) (.inl v) = 0 :=
          dist_eq_zero_of_not_reachable (fun h' ↦ not_reachable_sum_inl_inr v w h'.symm)
        omega
    · exact not_reachable_sum_inl_inr u v hr
    · exact not_reachable_sum_inl_inr v u hr.symm
    · rcases w with w | w
      · have h1 : (G ⊕g H).dist (.inr u) (.inl w) = 0 :=
          dist_eq_zero_of_not_reachable (fun h' ↦ not_reachable_sum_inl_inr w u h'.symm)
        have h2 : (G ⊕g H).dist (.inl w) (.inr v) = 0 :=
          dist_eq_zero_of_not_reachable (not_reachable_sum_inl_inr w v)
        omega
      · refine hH hu hv hw (fun e ↦ huv (congrArg Sum.inr e))
          (fun e ↦ huw (congrArg Sum.inr e)) (fun e ↦ hvw (congrArg Sum.inr e))
          ⟨reachable_sum_inr_iff.mp hr, ?_⟩
        simpa [dist_sum_inr] using hd

private def finsetSumEquiv {V W : Type*} :
    Finset (V ⊕ W) ≃ Finset V × Finset W where
  toFun S := (S.toLeft, S.toRight)
  invFun p := p.1.disjSum p.2
  left_inv S := by ext x; cases x <;> simp
  right_inv p := by ext x <;> simp

/-- General position polynomial of a binary disjoint sum `G ⊕g H`. -/
theorem generalPositionPoly_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    generalPositionPoly (G ⊕g H) = generalPositionPoly G * generalPositionPoly H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  rw [generalPositionPoly_eq_sum_filter, generalPositionPoly_eq_sum_filter,
    generalPositionPoly_eq_sum_filter]
  simp only [Finset.sum_filter]
  rw [Fintype.sum_equiv finsetSumEquiv _ (fun p : Finset V × Finset W ↦
      if IsGeneralPositionSet G (p.1 : Set V) ∧ IsGeneralPositionSet H (p.2 : Set W) then
        Polynomial.X ^ (p.1.card + p.2.card)
      else 0) (fun S ↦ by
    have hL : Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext u; simp
    have hR : Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext v; simp
    simp [finsetSumEquiv, isGeneralPositionSet_sum_iff, hL, hR,
      Finset.card_toLeft_add_card_toRight])]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  by_cases h1 : IsGeneralPositionSet G (S₁ : Set V) <;>
    by_cases h2 : IsGeneralPositionSet H (S₂ : Set W) <;>
    simp [h1, h2, pow_add]

private lemma walk_disjointUnion_aux {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    {x y : Σ i, W i} (p : (disjointUnion G).Walk x y) :
    ∃ h : x.1 = y.1, ∃ q : (G x.1).Walk x.2 (h ▸ y.2), q.length = p.length := by
  induction p with
  | nil => exact ⟨rfl, .nil, rfl⟩
  | @cons x y z hadj q ih =>
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    obtain ⟨h1, hadj'⟩ := (disjointUnion_adj G _ _).mp hadj
    dsimp only at h1 hadj'
    subst h1
    obtain ⟨h2, q', hlen⟩ := ih
    exact ⟨h2, .cons hadj' q', by simp [hlen]⟩

private def disjointUnionHom {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) (i : ι) :
    G i →g disjointUnion G where
  toFun u := ⟨i, u⟩
  map_rel' h := (disjointUnion_adj_mk_mk G i _ _).mpr h

private lemma reachable_disjointUnion_mk_iff {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} {i : ι} {u v : W i} :
    (disjointUnion G).Reachable ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map (disjointUnionHom G i)⟩
  obtain ⟨_, q, _⟩ := walk_disjointUnion_aux p
  exact ⟨q⟩

private lemma not_reachable_disjointUnion_of_ne {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} {x y : Σ i, W i} (h : x.1 ≠ y.1) :
    ¬ (disjointUnion G).Reachable x y := by
  rintro ⟨p⟩
  obtain ⟨heq, _⟩ := walk_disjointUnion_aux p
  exact h heq

private lemma dist_disjointUnion_mk {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    {i : ι} (u v : W i) :
    (disjointUnion G).dist ⟨i, u⟩ ⟨i, v⟩ = (G i).dist u v := by
  by_cases hr : (G i).Reachable u v
  · refine le_antisymm ?_ ?_
    · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      exact (dist_le (q.map (disjointUnionHom G i))).trans (by simp [hq])
    · obtain ⟨p, hp⟩ := (reachable_disjointUnion_mk_iff.mpr hr).exists_walk_length_eq_dist
      obtain ⟨h, q, hlen⟩ := walk_disjointUnion_aux p
      have h' : h = rfl := Subsingleton.elim _ _
      subst h'
      rw [← hp, ← hlen]
      exact dist_le q
  · rw [dist_eq_zero_of_not_reachable hr,
      dist_eq_zero_of_not_reachable (fun h ↦ hr (reachable_disjointUnion_mk_iff.mp h))]

/-- A subset `S` of `Σ i, W i` is a general position set of `SimpleGraph.disjointUnion G` if and
only if its restriction to each component `W i` is a general position set of `G i`. -/
theorem isGeneralPositionSet_disjointUnion_iff {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} {S : Set (Σ i, W i)} :
    IsGeneralPositionSet (SimpleGraph.disjointUnion G) S ↔
      ∀ i, IsGeneralPositionSet (G i) (Sigma.mk i ⁻¹' S) := by
  simp only [isGeneralPositionSet_iff_dist]
  refine ⟨fun h i u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_,
    fun h u v w hu hv hw huv huw hvw ⟨hr, hd⟩ ↦ ?_⟩
  · refine h hu hv hw (fun e ↦ huv (by cases e; rfl)) (fun e ↦ huw (by cases e; rfl))
      (fun e ↦ hvw (by cases e; rfl)) ⟨reachable_disjointUnion_mk_iff.mpr hr, ?_⟩
    simpa [dist_disjointUnion_mk] using hd
  · have hpos : 0 < (disjointUnion G).dist u v := hr.pos_dist_of_ne huv
    have huv1 : u.1 = v.1 := by
      obtain ⟨p⟩ := hr
      exact (walk_disjointUnion_aux p).1
    rcases u with ⟨i, u⟩
    rcases v with ⟨j, v⟩
    dsimp only at huv1
    subst huv1
    by_cases hiw : i = w.1
    · rcases w with ⟨k, w⟩
      dsimp only at hiw
      subst hiw
      refine h i hu hv hw (fun e ↦ huv (congrArg (Sigma.mk i) e))
        (fun e ↦ huw (congrArg (Sigma.mk i) e)) (fun e ↦ hvw (congrArg (Sigma.mk i) e))
        ⟨reachable_disjointUnion_mk_iff.mp hr, ?_⟩
      simpa [dist_disjointUnion_mk] using hd
    · have h1 : (disjointUnion G).dist ⟨i, u⟩ w = 0 :=
        dist_eq_zero_of_not_reachable (not_reachable_disjointUnion_of_ne hiw)
      have h2 : (disjointUnion G).dist w ⟨i, v⟩ = 0 :=
        dist_eq_zero_of_not_reachable (not_reachable_disjointUnion_of_ne (Ne.symm hiw))
      omega

private def finsetSigmaEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] :
    (∀ i : ι, Finset (W i)) ≃ Finset (Σ i, W i) where
  toFun f := Finset.univ.sigma f
  invFun S i := Finset.univ.filter (fun u ↦ ⟨i, u⟩ ∈ S)
  left_inv f := by
    ext i u
    simp
  right_inv S := by
    ext ⟨i, u⟩
    simp

/-- General position polynomial of an arbitrary finite indexed disjoint union of simple graphs. -/
theorem generalPositionPoly_disjointUnion_fintype {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    generalPositionPoly (SimpleGraph.disjointUnion G) = ∏ i : ι, generalPositionPoly (G i) := by
  classical
  let _ : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  rw [generalPositionPoly_eq_sum_filter]
  simp_rw [generalPositionPoly_eq_sum_filter, Finset.sum_filter]
  rw [← Fintype.sum_equiv finsetSigmaEquiv (fun f : ∀ i, Finset (W i) ↦
      if ∀ i, IsGeneralPositionSet (G i) (f i : Set (W i)) then
        ∏ i : ι, Polynomial.X ^ (f i).card
      else 0) _ (fun f ↦ by
    have hpre : ∀ i, Sigma.mk i ⁻¹' ((finsetSigmaEquiv f : Finset (Σ i, W i)) :
        Set (Σ i, W i)) = (f i : Set (W i)) := fun i ↦ by
      ext u
      simp [finsetSigmaEquiv]
    simp only [isGeneralPositionSet_disjointUnion_iff, hpre]
    simp [finsetSigmaEquiv, Finset.card_sigma, Finset.prod_pow_eq_pow_sum])]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : ∀ i, IsGeneralPositionSet (G i) (f i : Set (W i))
  · simp [hf]
  · simp only [hf, ↓reduceIte]
    obtain ⟨i, hi⟩ := by
      push Not at hf
      exact hf
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- The general position polynomial of a disjoint union of `r` finite simple graphs equals the
product of their general position polynomials. -/
theorem generalPositionPoly_disjointUnion {r : ℕ} {W : Fin r → Type*} [∀ i, Finite (W i)]
    (G : ∀ i, SimpleGraph (W i)) :
    generalPositionPoly (SimpleGraph.disjointUnion G) =
      ∏ i : Fin r, generalPositionPoly (G i) :=
  generalPositionPoly_disjointUnion_fintype G

end DisjointUnion

section ProductCharacterization

private lemma generalPositionPoly_top_aux {V : Type*} [Finite V] :
    generalPositionPoly (⊤ : SimpleGraph V) = (1 + Polynomial.X) ^ Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  ext k
  rw [generalPositionPoly_coeff_eq_card_filter, Nat.card_eq_fintype_card,
    add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦
        IsGeneralPositionSet (⊤ : SimpleGraph V) (S : Set V) ∧ S.card = k) =
        Finset.univ.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, and_iff_right_iff_imp]
    intro _
    exact IsClique.isGeneralPositionSet (by simp : (⊤ : SimpleGraph V).IsClique (S : Set V))
  rw [heq, Finset.card_powersetCard, Finset.card_univ]

/-- Any finite graph on at most `2` vertices has general position polynomial `(1 + X)^|V|`. -/
theorem generalPositionPoly_eq_one_add_X_pow_of_card_le_two {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 2) :
    generalPositionPoly G = (1 + Polynomial.X) ^ Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV ⊢
  ext k
  rw [generalPositionPoly_coeff_eq_card_filter,
    add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
  have heq :
      Finset.univ.filter (fun S : Finset V ↦
        IsGeneralPositionSet G (S : Set V) ∧ S.card = k) =
        Finset.univ.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, and_iff_right_iff_imp]
    intro hcard
    exact isGeneralPositionSet_of_card_le_two (hcard ▸ S.card_le_univ.trans hV)
  rw [heq, Finset.card_powersetCard, Finset.card_univ]

private lemma generalPositionPoly_pathGraph_aux (n : ℕ) :
    generalPositionPoly (pathGraph n) =
      1 + (n : ℤ) • Polynomial.X + ((n.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 := by
  have hnum : generalPositionNum (pathGraph n) ≤ 2 := by
    rw [generalPositionNum_def]
    refine csSup_le ⟨0, ∅, by simp⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    by_contra! hgt
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hgt
    rw [isGeneralPositionSet_iff_dist] at hS
    have htriple : ∀ a b c : Fin n, a ∈ S → b ∈ S → c ∈ S →
        a.val < b.val → b.val < c.val → False := by
      intro a b c ha hb hc hab hbc
      have hac : a ≠ c := fun h ↦ by omega
      have hab' : a ≠ b := fun h ↦ by omega
      have hbc' : b ≠ c := fun h ↦ by omega
      refine hS ha hc hb hac hab' hbc'.symm ⟨preconnected_pathGraph n a c, ?_⟩
      rw [dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist, dist_pathGraph_eq_natDist,
        Nat.dist, Nat.dist, Nat.dist]
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with huv_lt | hvu_lt
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with huw_lt | hwu_lt
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with hvw_lt | hwv_lt
        · exact htriple u v w hu hv hw huv_lt hvw_lt
        · exact htriple u w v hu hw hv huw_lt hwv_lt
      · exact htriple w u v hw hu hv hwu_lt huv_lt
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with hvw_lt | hwv_lt
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with huw_lt | hwu_lt
        · exact htriple v u w hv hu hw hvu_lt huw_lt
        · exact htriple v w u hv hw hu hvw_lt hwu_lt
      · exact htriple w v u hw hv hu hwv_lt hvu_lt
  have hIcc : Finset.Icc 3 (generalPositionNum (pathGraph n)) = ∅ :=
    Finset.Icc_eq_empty (by omega)
  have h := generalPositionPoly_eq_one_add_linear_add_quad_add (pathGraph n)
  rw [hIcc, Finset.sum_empty, add_zero, Nat.card_fin] at h
  exact h

/-- If `(V₁, V₂)` partitions `V` and either there are no edges between `V₁` and `V₂` or `G` is
complete, then
`generalPositionPoly G = generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂)`.
-/
theorem generalPositionPoly_eq_mul_of_no_cross_adj_or_top {V : Type*} [Finite V]
    (G : SimpleGraph V) (V₁ V₂ : Set V) (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (h : (∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v) ∨ G = ⊤) :
    generalPositionPoly G =
      generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂) := by
  classical
  have hmem : ∀ x : V, x ∈ V₁ ∨ x ∈ V₂ := fun x ↦ by
    have : x ∈ V₁ ∪ V₂ := huniv.symm ▸ Set.mem_univ x
    exact this
  rcases h with hno | rfl
  · let e : G ≃g (G.induce V₁) ⊕g (G.induce V₂) :=
      { toFun := fun x ↦ if hx : x ∈ V₁ then .inl ⟨x, hx⟩
          else .inr ⟨x, (hmem x).resolve_left hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by by_cases hx : x ∈ V₁ <;> simp [hx]
        right_inv := by
          rintro (⟨u, hu⟩ | ⟨v, hv⟩)
          · simp [hu]
          · simp [Set.disjoint_right.mp hdisj hv]
        map_rel_iff' := by
          intro x y
          by_cases hx : x ∈ V₁ <;> by_cases hy : y ∈ V₁ <;>
            simp only [hx, hy, ↓reduceDIte, Equiv.coe_fn_mk, sum_adj, comap_adj,
              Function.Embedding.subtype_apply]
          · exact ⟨False.elim, hno x hx y ((hmem y).resolve_left hy)⟩
          · exact ⟨False.elim, fun h' ↦ hno y hy x ((hmem x).resolve_left hx) h'.symm⟩ }
    rw [Iso.generalPositionPoly_eq e, generalPositionPoly_sum]
  · have htop1 : (⊤ : SimpleGraph V).induce V₁ = ⊤ := by
      ext x y
      simp [Subtype.ext_iff]
    have htop2 : (⊤ : SimpleGraph V).induce V₂ = ⊤ := by
      ext x y
      simp [Subtype.ext_iff]
    have eV : V ≃ V₁ ⊕ V₂ :=
      { toFun := fun x ↦ if hx : x ∈ V₁ then .inl ⟨x, hx⟩
          else .inr ⟨x, (hmem x).resolve_left hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by by_cases hx : x ∈ V₁ <;> simp [hx]
        right_inv := by
          rintro (⟨u, hu⟩ | ⟨v, hv⟩)
          · simp [hu]
          · simp [Set.disjoint_right.mp hdisj hv] }
    have hcard : Nat.card V = Nat.card V₁ + Nat.card V₂ := by
      rw [Nat.card_congr eV, Nat.card_sum]
    rw [htop1, htop2, generalPositionPoly_top_aux, generalPositionPoly_top_aux,
      generalPositionPoly_top_aux, hcard, pow_add]

private def counterGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm.symm _ _ h := by tauto
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma walk_counterGraph3_zero_aux {a x : Fin 3} (p : counterGraph3.Walk a x) :
    a = 0 → x = 0 := by
  induction p with
  | nil => exact id
  | @cons u v w hadj _ ih =>
    rintro rfl
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-- There exist a `3`-vertex graph `G` (isomorphic to `K_2 ⊔ K_1`) and a nonempty partition
`(V₁, V₂)` with cross-edges and `G ≠ ⊤` such that
`generalPositionPoly G = generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂)`.
-/
theorem not_prop_product_necessity_disconnected :
    ∃ (G : SimpleGraph (Fin 3)) (V₁ V₂ : Set (Fin 3)),
      V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        generalPositionPoly G =
          generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂) ∧
        (∃ u ∈ V₁, ∃ v ∈ V₂, G.Adj u v) ∧ G ≠ ⊤ := by
  let V₁ : Set (Fin 3) := {0, 2}
  let V₂ : Set (Fin 3) := {1}
  refine ⟨counterGraph3, V₁, V₂, ⟨0, by simp [V₁]⟩, ⟨1, rfl⟩, ?_, ?_, ?_,
    ⟨2, by simp [V₁], 1, rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  · rw [Set.disjoint_right]
    rintro x rfl
    simp [V₁]
  · ext x
    fin_cases x <;> simp [V₁, V₂]
  · have hdist : ∀ u v : Fin 3, counterGraph3.Reachable u v → counterGraph3.dist u v ≤ 1 := by
      intro u v ⟨p⟩
      by_cases huv : u = v
      · subst huv
        simp
      · have hu0 : u ≠ 0 := fun h ↦ by
          subst h
          exact huv (walk_counterGraph3_zero_aux p rfl).symm
        have hv0 : v ≠ 0 := fun h ↦ by
          subst h
          exact huv (walk_counterGraph3_zero_aux p.reverse rfl)
        have hadj : counterGraph3.Adj u v := by
          fin_cases u <;> fin_cases v <;> simp_all [counterGraph3]
        rw [dist_eq_one_iff_adj.mpr hadj]
    have hgp : ∀ S : Finset (Fin 3), IsGeneralPositionSet counterGraph3 (S : Set (Fin 3)) := by
      intro S
      rw [isGeneralPositionSet_iff_dist]
      rintro u v w _ _ _ huv huw hvw ⟨hr, hd⟩
      have hpos : 0 < counterGraph3.dist u v := hr.pos_dist_of_ne huv
      have huw_r : counterGraph3.Reachable u w := by
        by_contra hnr
        rw [dist_eq_zero_of_not_reachable hnr, zero_add] at hd
        have hwv_r : counterGraph3.Reachable w v := by
          by_contra hnr2
          rw [dist_eq_zero_of_not_reachable hnr2] at hd
          omega
        exact hnr (hr.trans hwv_r.symm)
      have hwv_r : counterGraph3.Reachable w v := (hr.symm.trans huw_r).symm
      have hpos1 : 0 < counterGraph3.dist u w := huw_r.pos_dist_of_ne huw
      have hpos2 : 0 < counterGraph3.dist w v := hwv_r.pos_dist_of_ne hvw.symm
      have hle : counterGraph3.dist u v ≤ 1 := hdist u v hr
      omega
    have hG : generalPositionPoly counterGraph3 = (1 + Polynomial.X) ^ 3 := by
      classical
      ext k
      rw [generalPositionPoly_coeff_eq_card_filter,
        add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
      have heq :
          Finset.univ.filter (fun S : Finset (Fin 3) ↦
            IsGeneralPositionSet counterGraph3 (S : Set (Fin 3)) ∧ S.card = k) =
            Finset.univ.powersetCard k := by
        ext S
        simp [hgp S]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hV1_card : Nat.card V₁ = 2 := by
      have e : V₁ ≃ Fin 2 :=
        { toFun := fun x ↦ if x.1 = 0 then 0 else 1
          invFun := fun i ↦ if i = 0 then ⟨0, by simp [V₁]⟩ else ⟨2, by simp [V₁]⟩
          left_inv := by
            rintro ⟨x, hx⟩
            fin_cases x
            · simp
            · simp [V₁] at hx
            · simp
          right_inv := by
            intro i
            fin_cases i <;> rfl }
      rw [Nat.card_congr e, Nat.card_fin]
    have hV2_card : Nat.card V₂ = 1 := by
      rw [show V₂ = ({1} : Set (Fin 3)) from rfl]
      exact Nat.card_unique
    rw [hG, generalPositionPoly_eq_one_add_X_pow_of_card_le_two _ (by omega),
      generalPositionPoly_eq_one_add_X_pow_of_card_le_two _ (by omega), hV1_card, hV2_card]
    ring
  · intro htop
    have h01 : counterGraph3.Adj 0 1 := by
      rw [htop]
      decide
    rcases h01 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

private def d7Row0 : Fin 7 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 2
private def d7Row1 : Fin 7 → ℕ
  | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 3 | 6 => 3
private def d7Row2 : Fin 7 → ℕ
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 2 | 6 => 2
private def d7Row3 : Fin 7 → ℕ
  | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 2 | 6 => 1
private def d7Row4 : Fin 7 → ℕ
  | 0 => 2 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 0 | 5 => 1 | 6 => 2
private def d7Row5 : Fin 7 → ℕ
  | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 1
private def d7Row6 : Fin 7 → ℕ
  | 0 => 2 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 0

private def d7 : Fin 7 → Fin 7 → ℕ
  | 0 => d7Row0 | 1 => d7Row1 | 2 => d7Row2 | 3 => d7Row3
  | 4 => d7Row4 | 5 => d7Row5 | 6 => d7Row6

private lemma d7_self : ∀ u : Fin 7, d7 u u = 0 := by decide
private lemma d7_symm : ∀ u v : Fin 7, d7 u v = d7 v u := by decide
private lemma d7_triangle : ∀ u v w : Fin 7, d7 u w ≤ d7 u v + d7 v w := by decide
private lemma d7_eq_zero : ∀ u v : Fin 7, d7 u v = 0 → u = v := by decide
private lemma d7_le_four : ∀ u v : Fin 7, d7 u v ≤ 4 := by decide

private def counterGraph7 : SimpleGraph (Fin 7) where
  Adj u v := d7 u v = 1
  symm.symm u v h := by rw [d7_symm]; exact h
  loopless := ⟨fun u h ↦ by rw [d7_self] at h; cases h⟩

private instance instDecidableRelCounterGraph7Adj : DecidableRel counterGraph7.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (d7 u v = 1))

private lemma d7_step :
    ∀ k < 4, ∀ u v : Fin 7, d7 u v = k + 1 →
      ∃ w : Fin 7, counterGraph7.Adj u w ∧ d7 w v = k := by
  decide

private lemma counterGraph7_walk_of_d7 :
    ∀ k : ℕ, ∀ u v : Fin 7, d7 u v = k → ∃ p : counterGraph7.Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h
    obtain rfl : u = v := d7_eq_zero u v h
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro u v h
    have hk : k < 4 := by
      have := d7_le_four u v
      omega
    obtain ⟨w, hadj, hwv⟩ := d7_step k hk u v h
    obtain ⟨q, hq⟩ := ih w v hwv
    exact ⟨.cons hadj q, by simp [hq]⟩

private lemma d7_le_walk_length {u v : Fin 7} (p : counterGraph7.Walk u v) :
    d7 u v ≤ p.length := by
  induction p with
  | nil => simp [d7_self]
  | @cons a b c hadj q ih =>
    have h1 : d7 a b = 1 := hadj
    have htri := d7_triangle a b c
    rw [Walk.length_cons]
    omega

private lemma counterGraph7_connected : counterGraph7.Connected :=
  ⟨fun u v ↦ let ⟨p, _⟩ := counterGraph7_walk_of_d7 (d7 u v) u v rfl; ⟨p⟩⟩

private lemma counterGraph7_dist (u v : Fin 7) : counterGraph7.dist u v = d7 u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := counterGraph7_walk_of_d7 (d7 u v) u v rfl
    exact (dist_le p).trans (le_of_eq hp)
  · obtain ⟨p, hp⟩ := counterGraph7_connected.exists_walk_length_eq_dist u v
    rw [← hp]
    exact d7_le_walk_length p

private def isGP3 (a b c : Fin 7) : Bool :=
  decide (d7 a c + d7 c b ≠ d7 a b ∧ d7 a b + d7 b c ≠ d7 a c ∧ d7 b a + d7 a c ≠ d7 b c)

private lemma isGP3_of_mem {S : Set (Fin 7)} (hS : IsGeneralPositionSet counterGraph7 S)
    {a b c : Fin 7} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : isGP3 a b c = true := by
  rw [isGeneralPositionSet_iff_dist] at hS
  simp only [isGP3, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    exact hS ha hb hc hab hac hbc
      ⟨counterGraph7_connected a b, by simpa [counterGraph7_dist] using hd⟩
  · intro hd
    exact hS ha hc hb hac hab hbc.symm
      ⟨counterGraph7_connected a c, by simpa [counterGraph7_dist] using hd⟩
  · intro hd
    exact hS hb hc ha hbc hab.symm hac.symm
      ⟨counterGraph7_connected b c, by simpa [counterGraph7_dist] using hd⟩

private lemma not_four_isGP3 :
    ∀ a b c d : Fin 7, a < b → b < c → c < d →
      ¬ (isGP3 a b c = true ∧ isGP3 a b d = true ∧ isGP3 a c d = true ∧
          isGP3 b c d = true) := by
  decide

private lemma counterGraph7_card_le_three (S : Finset (Fin 7))
    (hS : IsGeneralPositionSet counterGraph7 (S : Set (Fin 7))) : S.card ≤ 3 := by
  by_contra! hgt
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
  let e := T.orderEmbOfFin hT
  have hm : ∀ i : Fin 4, e i ∈ S := fun i ↦ hTS (T.orderEmbOfFin_mem hT i)
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  exact not_four_isGP3 (e 0) (e 1) (e 2) (e 3) h01 h12 h23
    ⟨isGP3_of_mem hS (hm 0) (hm 1) (hm 2) h01.ne (h01.trans h12).ne h12.ne,
     isGP3_of_mem hS (hm 0) (hm 1) (hm 3) h01.ne (h01.trans (h12.trans h23)).ne
       (h12.trans h23).ne,
     isGP3_of_mem hS (hm 0) (hm 2) (hm 3) (h01.trans h12).ne
       (h01.trans (h12.trans h23)).ne h23.ne,
     isGP3_of_mem hS (hm 1) (hm 2) (hm 3) h12.ne (h12.trans h23).ne h23.ne⟩

private lemma isGeneralPositionSet_counterGraph7_triple {a b c : Fin 7}
    (hab : a < b) (hbc : b < c) (hgp : isGP3 a b c = true) :
    IsGeneralPositionSet counterGraph7 (({a, b, c} : Finset (Fin 7)) : Set (Fin 7)) := by
  rw [isGeneralPositionSet_iff_dist]
  intro u v w hu hv hw huv huw hvw ⟨_, hd⟩
  simp only [isGP3, decide_eq_true_eq] at hgp
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv hw
  simp only [counterGraph7_dist] at hd
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;>
    first
    | exact absurd rfl huv
    | exact absurd rfl huw
    | exact absurd rfl hvw
    | exact hgp.1 hd
    | exact hgp.2.1 hd
    | exact hgp.2.2 hd
    | (rw [d7_symm u w, d7_symm w v, d7_symm u v, add_comm] at hd
       first | exact hgp.1 hd | exact hgp.2.1 hd | exact hgp.2.2 hd)

private lemma counterGraph7_coeff_three :
    (generalPositionPoly counterGraph7).coeff 3 = 15 := by
  classical
  rw [generalPositionPoly_coeff_eq_card_filter]
  let T₃ : Finset (Fin 7 × Fin 7 × Fin 7) :=
    Finset.univ.filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ isGP3 t.1 t.2.1 t.2.2 = true)
  have hT₃ : T₃.card = 15 := by decide
  have hbij :
      T₃.card =
        (Finset.univ.filter (fun S : Finset (Fin 7) ↦
          IsGeneralPositionSet counterGraph7 (S : Set (Fin 7)) ∧ S.card = 3)).card := by
    refine Finset.card_bij (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 7))) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ ht
      simp only [T₃, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hab, hbc, hgp⟩
      have hcard : ({a, b, c} : Finset (Fin 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
        simp [hab.ne, (hab.trans hbc).ne]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isGeneralPositionSet_counterGraph7_triple hab hbc hgp, hcard⟩
    · rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' h
      simp only [T₃, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
      have h1 : a ∈ ({a', b', c'} : Finset (Fin 7)) := h ▸ by simp
      have h1' : a' ∈ ({a, b, c} : Finset (Fin 7)) := h ▸ by simp
      have h3 : c ∈ ({a', b', c'} : Finset (Fin 7)) := h ▸ by simp
      have h3' : c' ∈ ({a, b, c} : Finset (Fin 7)) := h ▸ by simp
      have h2 : b ∈ ({a', b', c'} : Finset (Fin 7)) := h ▸ by simp
      have ha : a = a' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h1'
        apply Fin.ext
        rcases ht with ⟨hab, hbc, _⟩
        rcases ht' with ⟨hab', hbc', _⟩
        omega
      have hc : c = c' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3 h3'
        apply Fin.ext
        rcases ht with ⟨hab, hbc, _⟩
        rcases ht' with ⟨hab', hbc', _⟩
        omega
      have hb : b = b' := by
        subst ha hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact False.elim (ht.1.ne rfl)
        · rfl
        · exact False.elim (ht.2.1.ne rfl)
      subst ha hb hc
      rfl
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨hgp, hcard⟩
      let e := S.orderEmbOfFin hcard
      have h01 : e 0 < e 1 := e.strictMono (by decide)
      have h12 : e 1 < e 2 := e.strictMono (by decide)
      have hm0 : e 0 ∈ S := S.orderEmbOfFin_mem hcard 0
      have hm1 : e 1 ∈ S := S.orderEmbOfFin_mem hcard 1
      have hm2 : e 2 ∈ S := S.orderEmbOfFin_mem hcard 2
      have hgp3 : isGP3 (e 0) (e 1) (e 2) = true :=
        isGP3_of_mem hgp hm0 hm1 hm2 h01.ne (h01.trans h12).ne h12.ne
      refine ⟨(e 0, e 1, e 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h12, hgp3⟩, ?_⟩
      have hsub : ({e 0, e 1, e 2} : Finset (Fin 7)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({e 0, e 1, e 2} : Finset (Fin 7)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12.ne]
        simp [h01.ne, (h01.trans h12).ne]
      exact Finset.eq_of_subset_of_card_le hsub (hcard3.symm ▸ hcard.le)
  rw [← hbij, hT₃]
  rfl

private def path6ToV1 : Fin 6 → {v : Fin 7 // v ≠ 0}
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩

private def v1ToPath6 (v : {v : Fin 7 // v ≠ 0}) : Fin 6 :=
  match v.1 with
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 6 => 3
  | 5 => 4
  | _ => 5

private lemma path6_induce_left_inv : ∀ i : Fin 6, v1ToPath6 (path6ToV1 i) = i := by
  decide

private lemma path6_induce_right_inv :
    ∀ v : Fin 7, (hv : v ≠ 0) → path6ToV1 (v1ToPath6 ⟨v, hv⟩) = ⟨v, hv⟩ := by
  decide

private lemma path6_induce_adj_iff :
    ∀ i j : Fin 6,
      (counterGraph7.induce {v : Fin 7 | v ≠ 0}).Adj (path6ToV1 i) (path6ToV1 j) ↔
        (pathGraph 6).Adj i j := by
  decide

/-- There exist a connected `7`-vertex graph `G` and a nonempty partition `(V₁, V₂)` with
`G[V₁]` (isomorphic to `P_6`) and `G[V₂]` (isomorphic to `K_1`) both connected, cross-edges
between `V₁` and `V₂`, and `G ≠ ⊤`, such that
`generalPositionPoly G = generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂)`.
-/
theorem not_prop_product_necessity_connected :
    ∃ (G : SimpleGraph (Fin 7)) (V₁ V₂ : Set (Fin 7)),
      G.Connected ∧ (G.induce V₁).Connected ∧ (G.induce V₂).Connected ∧
        V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        generalPositionPoly G =
          generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂) ∧
        (∃ u ∈ V₁, ∃ v ∈ V₂, G.Adj u v) ∧ G ≠ ⊤ := by
  let V₁ : Set (Fin 7) := {v : Fin 7 | v ≠ 0}
  let V₂ : Set (Fin 7) := {0}
  have e1 : pathGraph 6 ≃g counterGraph7.induce V₁ :=
    { toFun := path6ToV1
      invFun := v1ToPath6
      left_inv := path6_induce_left_inv
      right_inv := fun ⟨v, hv⟩ ↦ path6_induce_right_inv v hv
      map_rel_iff' := fun {i j} ↦ path6_induce_adj_iff i j }
  have hV1_conn : (counterGraph7.induce V₁).Connected :=
    (Iso.connected_iff e1).mp (connected_pathGraph.mpr (by decide))
  have hV2_conn : (counterGraph7.induce V₂).Connected := by
    have : Nonempty V₂ := ⟨⟨0, rfl⟩⟩
    have : Subsingleton V₂ := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by subst ha hb; rfl⟩
    exact Connected.of_subsingleton
  refine ⟨counterGraph7, V₁, V₂, counterGraph7_connected, hV1_conn, hV2_conn,
    ⟨1, by decide⟩, ⟨0, rfl⟩, ?_, ?_, ?_, ⟨2, by decide, 0, rfl, by decide⟩, ?_⟩
  · rw [Set.disjoint_right]
    rintro x rfl h
    exact h rfl
  · ext x
    simp [V₁, V₂, eq_or_ne]
  · have hnum_le : generalPositionNum counterGraph7 ≤ 3 := by
      rw [generalPositionNum_def]
      refine csSup_le ⟨0, ∅, by simp⟩ ?_
      rintro k ⟨S, hS, rfl⟩
      exact counterGraph7_card_le_three S hS
    have hnum_ge : 3 ≤ generalPositionNum counterGraph7 := by
      rw [← natDegree_generalPositionPoly]
      exact Polynomial.le_natDegree_of_ne_zero (by rw [counterGraph7_coeff_three]; decide)
    have hnum : generalPositionNum counterGraph7 = 3 := le_antisymm hnum_le hnum_ge
    have hpoly7 :
        generalPositionPoly counterGraph7 =
          1 + (7 : ℤ) • Polynomial.X + (21 : ℤ) • Polynomial.X ^ 2 +
            (15 : ℤ) • Polynomial.X ^ 3 := by
      have h := generalPositionPoly_eq_one_add_linear_add_quad_add counterGraph7
      rw [hnum, show Finset.Icc 3 3 = {3} from rfl, Finset.sum_singleton,
        counterGraph7_coeff_three, Nat.card_fin] at h
      simpa [show (7 : ℕ).choose 2 = 21 from by decide] using h
    have hV2_card : Nat.card V₂ = 1 := by
      rw [show V₂ = ({0} : Set (Fin 7)) from rfl]
      exact Nat.card_unique
    rw [hpoly7, ← Iso.generalPositionPoly_eq e1, generalPositionPoly_pathGraph_aux 6,
      generalPositionPoly_eq_one_add_X_pow_of_card_le_two _ (by omega), hV2_card]
    simp only [zsmul_eq_mul, Int.cast_ofNat, pow_one, show (6 : ℕ).choose 2 = 15 from by decide]
    ring
  · intro htop
    have h01 : counterGraph7.Adj 0 1 := by
      rw [htop]
      decide
    exact absurd h01 (by decide)

/-- Non-vacuity witness on `Fin 4` (`K_2 ⊔ K_2`): a nonempty partition `(V₁, V₂)` with no
cross-edges and `G ≠ ⊤` satisfying
`generalPositionPoly G = generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂)`.
-/
theorem prop_product_nonvacuity :
    ∃ (G : SimpleGraph (Fin 4)) (V₁ V₂ : Set (Fin 4)),
      V₁.Nonempty ∧ V₂.Nonempty ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        (∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v) ∧
        G ≠ ⊤ ∧
        generalPositionPoly G =
          generalPositionPoly (G.induce V₁) * generalPositionPoly (G.induce V₂) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.val / 2 = v.val / 2
      symm.symm := fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let V₁ : Set (Fin 4) := {v : Fin 4 | v.val < 2}
  let V₂ : Set (Fin 4) := {v : Fin 4 | 2 ≤ v.val}
  have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    dsimp only [V₁, V₂, Set.mem_ofPred_eq] at h1 h2
    omega
  have huniv : V₁ ∪ V₂ = Set.univ := by
    ext x
    simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega
  have hno : ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v := fun u hu v hv ⟨_, hdiv⟩ ↦ by
    dsimp only [V₁, V₂, Set.mem_ofPred_eq] at hu hv
    have hu' := u.isLt
    have hv' := v.isLt
    omega
  refine ⟨G, V₁, V₂, ⟨0, by decide⟩, ⟨2, by decide⟩, hdisj, huniv, hno, ?_, ?_⟩
  · intro htop
    have h02 : G.Adj 0 2 := by
      rw [htop]
      decide
    exact absurd h02 (by decide)
  · exact generalPositionPoly_eq_mul_of_no_cross_adj_or_top G V₁ V₂ hdisj huniv (Or.inl hno)

end ProductCharacterization

end Papers.arxiv_2401_05696
