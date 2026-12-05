module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.DirectProduct

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Column-Padding Induced Extensions for Direct Products with Paths and Cycles

Full-column induced-subgraph isomorphisms and $\ell$-leaky forcing upper bounds connecting
$K_n \times P_m$ to longer path products $K_n \times P_k$ ($m \le k$), single-column cycle
closures $K_n \times C_{m + 1}$ ($m \ge 2$), and two-column cycle closures $K_n \times C_{m + 2}$
($m \ge 1$), formalized under standard Lean axioms from Rebekah Herrman and Grace Wisdom, *Leaky
forcing and resilience of Cartesian products of $K_n$* (`arXiv:2411.03178v1`).

## Main declarations

- **Induced slice isomorphisms**:
  `Papers.arxiv_2411_03178.inducePathPrefixIso`,
  `Papers.arxiv_2411_03178.induceCycleDropLastIso`, and
  `Papers.arxiv_2411_03178.induceCycleInteriorIso`.
- **Full-column forcing-set extensions & upper bounds**:
  `Papers.arxiv_2411_03178.exists_isLeakyForcingSet_complete_tensor_path_of_le`,
  `Papers.arxiv_2411_03178.exists_isLeakyForcingSet_complete_tensor_cycle_succ`,
  `Papers.arxiv_2411_03178.exists_isLeakyForcingSet_complete_tensor_cycle_add_two`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_complete_tensor_path_le_add_mul_sub`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_complete_tensor_cycle_succ_le`, and
  `Papers.arxiv_2411_03178.leakyForcingNumber_complete_tensor_cycle_add_two_le`.

## Source correspondence

Corresponds to `LeakyForcing.tex`:
- Direct products of complete graphs and paths: extending an
  even-path $1$-leaky forcing set by one completely colored end column.
- Direct products of complete graphs and cycles: extending an even-path $1$-leaky forcing set
  by one full wraparound column (odd cycles) or two full boundary columns (even cycles).

## Formalization Notes

None in the column-padding reductions formalized in this module.
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

private lemma fin_val_add_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) :
    (u + 1).val = if u.val + 1 < n then u.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · simp [show u.val + 1 = n by omega]

private lemma cycleGraph_adj_val_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  have _ : NeZero n := ⟨by omega⟩
  have hstep : ∀ a b : Fin n, b = a + 1 ↔ a.val + 1 = b.val ∨ (a.val = n - 1 ∧ b.val = 0) := by
    intro a b; rw [Fin.ext_iff, fin_val_add_one_of_two_le (by omega) a]; split_ifs <;> omega
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
    · exact ((hstep u v).mp h1).elim Or.inl fun ⟨hu, hv⟩ ↦ Or.inr (Or.inr (Or.inr ⟨hv, hu⟩))
    · exact ((hstep v u).mp h2).elim (Or.inr ∘ Or.inl)
        fun ⟨hv, hu⟩ ↦ Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
  · rcases h with h1 | h2 | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact (hstep u v).mpr (Or.inl h1) ▸ TauCeti.cycleGraph_adj_add_one hn u
    · exact ((hstep v u).mpr (Or.inl h2) ▸ TauCeti.cycleGraph_adj_add_one hn v).symm
    · exact ((hstep v u).mpr (Or.inr ⟨hv, hu⟩) ▸ TauCeti.cycleGraph_adj_add_one hn v).symm
    · exact (hstep u v).mpr (Or.inr ⟨hu, hv⟩) ▸ TauCeti.cycleGraph_adj_add_one hn u

/-- Induced prefix isomorphism identifying the first `m` columns of $K_n \times P_k$ (`m ≤ k`) with
$K_n \times P_m$. -/
def inducePathPrefixIso (n m k : ℕ) (hmk : m ≤ k) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph k)).induce
      {p : Fin n × Fin k | p.2.val < m} ≃g
      (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m) where
  toFun p := (p.1.1, ⟨p.1.2.val, p.2⟩)
  invFun q := ⟨(q.1, ⟨q.2.val, lt_of_lt_of_le q.2.isLt hmk⟩), q.2.isLt⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
  right_inv _ := Prod.ext rfl (Fin.ext rfl)
  map_rel_iff' := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [SimpleGraph.tensorProd_adj, SimpleGraph.pathGraph_adj]

@[simp]
lemma inducePathPrefixIso_apply (n m k : ℕ) (hmk : m ≤ k)
    (p : {p : Fin n × Fin k | p.2.val < m}) :
    inducePathPrefixIso n m k hmk p = (p.1.1, ⟨p.1.2.val, p.2⟩) := by rfl

@[simp]
lemma inducePathPrefixIso_symm_apply (n m k : ℕ) (hmk : m ≤ k) (q : Fin n × Fin m) :
    (inducePathPrefixIso n m k hmk).symm q =
      ⟨(q.1, ⟨q.2.val, lt_of_lt_of_le q.2.isLt hmk⟩), q.2.isLt⟩ := by rfl

/-- Induced isomorphism identifying the first `m` columns of $K_n \times C_{m + 1}$ (`2 ≤ m`) with
$K_n \times P_m$ once the wraparound column `m` is removed. -/
def induceCycleDropLastIso (n m : ℕ) (hm : 2 ≤ m) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph (m + 1))).induce
      {p : Fin n × Fin (m + 1) | p.2.val < m} ≃g
      (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m) where
  toFun p := (p.1.1, ⟨p.1.2.val, p.2⟩)
  invFun q := ⟨(q.1, ⟨q.2.val, by omega⟩), q.2.isLt⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
  right_inv _ := Prod.ext rfl (Fin.ext rfl)
  map_rel_iff' := by
    rintro ⟨⟨i₁, c₁⟩, hc₁⟩ ⟨⟨i₂, c₂⟩, hc₂⟩
    rw [SimpleGraph.induce_adj, SimpleGraph.tensorProd_adj, SimpleGraph.tensorProd_adj,
      SimpleGraph.pathGraph_adj, cycleGraph_adj_val_iff (by omega : 3 ≤ m + 1)]
    change (⊤ : SimpleGraph (Fin n)).Adj i₁ i₂ ∧ (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) ↔
      (⊤ : SimpleGraph (Fin n)).Adj i₁ i₂ ∧
        (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val ∨
          (c₁.val = 0 ∧ c₂.val = (m + 1) - 1) ∨ (c₂.val = 0 ∧ c₁.val = (m + 1) - 1))
    change c₁.val < m at hc₁; change c₂.val < m at hc₂
    exact and_congr_right fun _ ↦ by omega

@[simp]
lemma induceCycleDropLastIso_apply (n m : ℕ) (hm : 2 ≤ m)
    (p : {p : Fin n × Fin (m + 1) | p.2.val < m}) :
    induceCycleDropLastIso n m hm p = (p.1.1, ⟨p.1.2.val, p.2⟩) := by rfl

@[simp]
lemma induceCycleDropLastIso_symm_apply (n m : ℕ) (hm : 2 ≤ m) (q : Fin n × Fin m) :
    (induceCycleDropLastIso n m hm).symm q = ⟨(q.1, ⟨q.2.val, by omega⟩), q.2.isLt⟩ := by rfl

/-- Induced interior isomorphism identifying columns `1, ..., m` of $K_n \times C_{m + 2}$
(`1 ≤ m`) with $K_n \times P_m$ once boundary columns `0` and `m + 1` are removed. -/
def induceCycleInteriorIso (n m : ℕ) (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph (m + 2))).induce
      {p : Fin n × Fin (m + 2) | 1 ≤ p.2.val ∧ p.2.val ≤ m} ≃g
      (⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m) where
  toFun p := (p.1.1, ⟨p.1.2.val - 1, by have hp := p.2.2; dsimp at hp; omega⟩)
  invFun q := ⟨(q.1, ⟨q.2.val + 1, by omega⟩), ⟨by dsimp; omega, by dsimp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨_, _⟩, hc₁, _⟩; exact Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp at hc₁ ⊢; omega)))
  right_inv := by rintro ⟨_, _⟩; exact Prod.ext rfl (Fin.ext rfl)
  map_rel_iff' := by
    rintro ⟨⟨i₁, c₁⟩, hc₁⟩ ⟨⟨i₂, c₂⟩, hc₂⟩
    rw [SimpleGraph.induce_adj, SimpleGraph.tensorProd_adj, SimpleGraph.tensorProd_adj,
      SimpleGraph.pathGraph_adj, cycleGraph_adj_val_iff (by omega : 3 ≤ m + 2)]
    change (⊤ : SimpleGraph (Fin n)).Adj i₁ i₂ ∧
        ((c₁.val - 1) + 1 = c₂.val - 1 ∨ (c₂.val - 1) + 1 = c₁.val - 1) ↔
      (⊤ : SimpleGraph (Fin n)).Adj i₁ i₂ ∧
        (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val ∨
          (c₁.val = 0 ∧ c₂.val = (m + 2) - 1) ∨ (c₂.val = 0 ∧ c₁.val = (m + 2) - 1))
    change 1 ≤ c₁.val ∧ c₁.val ≤ m at hc₁; change 1 ≤ c₂.val ∧ c₂.val ≤ m at hc₂
    exact and_congr_right fun _ ↦ by omega

@[simp]
lemma induceCycleInteriorIso_apply (n m : ℕ) (hm : 1 ≤ m)
    (p : {p : Fin n × Fin (m + 2) | 1 ≤ p.2.val ∧ p.2.val ≤ m}) :
    induceCycleInteriorIso n m hm p =
      (p.1.1, ⟨p.1.2.val - 1, by have hp := p.2.2; dsimp at hp; omega⟩) := by rfl

@[simp]
lemma induceCycleInteriorIso_symm_apply (n m : ℕ) (hm : 1 ≤ m) (q : Fin n × Fin m) :
    (induceCycleInteriorIso n m hm).symm q =
      ⟨(q.1, ⟨q.2.val + 1, by omega⟩), ⟨by dsimp; omega, by dsimp; omega⟩⟩ := by rfl

private lemma ncard_compl_of_equiv_fin_prod {V : Type*} [Fintype V] (U : Set V) {n m : ℕ}
    (e : U ≃ Fin n × Fin m) : Uᶜ.ncard = Fintype.card V - n * m := by
  have hU : U.ncard = n * m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hsum := Set.ncard_add_ncard_compl U
  rw [hU, Nat.card_eq_fintype_card] at hsum; omega

/-- Extending an $\ell$-leaky forcing set `B₀` of $K_n \times P_m$ (`m ≤ k`) by all `n * (k - m)`
vertices in the remaining columns produces an $\ell$-leaky forcing set of $K_n \times P_k$. -/
theorem exists_isLeakyForcingSet_complete_tensor_path_of_le {n m k ℓ : ℕ} (hmk : m ≤ k)
    {B₀ : Set (Fin n × Fin m)}
    (hB₀ :
      IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m)) ℓ B₀) :
    ∃ B : Set (Fin n × Fin k),
      IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph k)) ℓ B ∧
        B.ncard = B₀.ncard + n * (k - m) := by
  let U : Set (Fin n × Fin k) := {p | p.2.val < m}
  let e := inducePathPrefixIso n m k hmk
  refine ⟨(Subtype.val '' (e.symm '' B₀)) ∪ Uᶜ,
    isLeakyForcingSet_union_compl_of_induce_iso U e hB₀, ?_⟩
  rw [ncard_union_compl_of_induce_iso U e B₀,
    ncard_compl_of_equiv_fin_prod U e.toEquiv,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.mul_sub_left_distrib]

/-- Extending an $\ell$-leaky forcing set `B₀` of $K_n \times P_m$ (`2 ≤ m`) by one full column of
`n` vertices produces an $\ell$-leaky forcing set of $K_n \times C_{m + 1}$ of size
`B₀.ncard + n`. -/
theorem exists_isLeakyForcingSet_complete_tensor_cycle_succ {n m ℓ : ℕ} (hm : 2 ≤ m)
    {B₀ : Set (Fin n × Fin m)}
    (hB₀ :
      IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m)) ℓ B₀) :
    ∃ B : Set (Fin n × Fin (m + 1)),
      IsLeakyForcingSet
        ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph (m + 1))) ℓ B ∧
        B.ncard = B₀.ncard + n := by
  let U : Set (Fin n × Fin (m + 1)) := {p | p.2.val < m}
  let e := induceCycleDropLastIso n m hm
  refine ⟨(Subtype.val '' (e.symm '' B₀)) ∪ Uᶜ,
    isLeakyForcingSet_union_compl_of_induce_iso U e hB₀, ?_⟩
  rw [ncard_union_compl_of_induce_iso U e B₀,
    ncard_compl_of_equiv_fin_prod U e.toEquiv,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_add, Nat.mul_one,
    Nat.add_sub_cancel_left]

/-- Extending an $\ell$-leaky forcing set `B₀` of $K_n \times P_m$ (`1 ≤ m`) by two full boundary
columns of `2 * n` vertices produces an $\ell$-leaky forcing set of $K_n \times C_{m + 2}$ of size
`B₀.ncard + 2 * n`. -/
theorem exists_isLeakyForcingSet_complete_tensor_cycle_add_two {n m ℓ : ℕ} (hm : 1 ≤ m)
    {B₀ : Set (Fin n × Fin m)}
    (hB₀ :
      IsLeakyForcingSet ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m)) ℓ B₀) :
    ∃ B : Set (Fin n × Fin (m + 2)),
      IsLeakyForcingSet
        ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph (m + 2))) ℓ B ∧
        B.ncard = B₀.ncard + 2 * n := by
  let U : Set (Fin n × Fin (m + 2)) := {p | 1 ≤ p.2.val ∧ p.2.val ≤ m}
  let e := induceCycleInteriorIso n m hm
  refine ⟨(Subtype.val '' (e.symm '' B₀)) ∪ Uᶜ,
    isLeakyForcingSet_union_compl_of_induce_iso U e hB₀, ?_⟩
  rw [ncard_union_compl_of_induce_iso U e B₀,
    ncard_compl_of_equiv_fin_prod U e.toEquiv,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_add, Nat.add_sub_cancel_left,
    Nat.mul_comm]

/-- Prefix-extension upper bound: for $m \le k$,
$Z_{(\ell)}(K_n \times P_k) \le Z_{(\ell)}(K_n \times P_m) + n(k - m)$. -/
theorem leakyForcingNumber_complete_tensor_path_le_add_mul_sub {n m k : ℕ} (hmk : m ≤ k) (ℓ : ℕ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph k)) ℓ ≤
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m)) ℓ +
        n * (k - m) :=
  leakyForcingNumber_le_of_induce_iso _ (inducePathPrefixIso n m k hmk) ℓ |>.trans_eq <|
    by rw [ncard_compl_of_equiv_fin_prod _ (inducePathPrefixIso n m k hmk).toEquiv,
         Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.mul_sub_left_distrib]

/-- Single-column cycle-extension upper bound: for $m \ge 2$,
$Z_{(\ell)}(K_n \times C_{m + 1}) \le Z_{(\ell)}(K_n \times P_m) + n$. -/
theorem leakyForcingNumber_complete_tensor_cycle_succ_le {n m : ℕ} (hm : 2 ≤ m) (ℓ : ℕ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph (m + 1))) ℓ ≤
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m)) ℓ + n :=
  leakyForcingNumber_le_of_induce_iso _ (induceCycleDropLastIso n m hm) ℓ |>.trans_eq <|
    by rw [ncard_compl_of_equiv_fin_prod _ (induceCycleDropLastIso n m hm).toEquiv,
         Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_add, Nat.mul_one,
         Nat.add_sub_cancel_left]

/-- Two-column cycle-extension upper bound: for $m \ge 1$,
$Z_{(\ell)}(K_n \times C_{m + 2}) \le Z_{(\ell)}(K_n \times P_m) + 2n$. -/
theorem leakyForcingNumber_complete_tensor_cycle_add_two_le {n m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.cycleGraph (m + 2))) ℓ ≤
      leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd (SimpleGraph.pathGraph m)) ℓ +
        2 * n :=
  leakyForcingNumber_le_of_induce_iso _ (induceCycleInteriorIso n m hm) ℓ |>.trans_eq <|
    by rw [ncard_compl_of_equiv_fin_prod _ (induceCycleInteriorIso n m hm).toEquiv,
         Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_add,
         Nat.add_sub_cancel_left, Nat.mul_comm]

end Papers.arxiv_2411_03178
