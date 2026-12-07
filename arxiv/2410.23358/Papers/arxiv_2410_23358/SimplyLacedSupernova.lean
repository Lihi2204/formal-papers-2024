module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.SupernovaEnum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Data.Multiset.Sort

/-!
# Simply-Laced Supernova Graphs, Lemmas 8–9, and Corollary 10 (§4)

This module formalizes the enumeration of simply-laced ($k = 1$) supernova graphs from §4
(`lines 1197–1335`) of Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs*
(`arXiv:2410.23358v3`):

1. **Cumulative partition sums $\theta(m)$ (`theta`)**: $\theta(m) = \sum_{i = 0}^m p(i)$
   (`OEIS A000070`, `counting.tex:1234–1239`).
2. **Star-shaped trees (`IsStarShapedTree`)**: finite trees with at most one vertex of degree $> 2$,
   together with `not_isTree_cycleGraph_three` clarifying why the cyclic graph $C_3$ (whose
   vertices all have degree $2$) is excluded (`counting.tex:1244–1245`).
3. **Lemma 8 (`lemma8_N1_formula`)**: the count $N_1(n)$ of equipped star-shaped rank-$n$ fission
   graphs satisfies
   $$N_1(n) = \lfloor n/2 \rfloor + \sum_{k = 2}^{n - 1} p(k) + 2 - n =
     \theta(n - 1) - \lceil n/2 \rceil.$$
4. **Lemma 9 (`lemma9_N2_star_shaped_count`)**: the count $N_2(n)$ of star-shaped simply-laced
   supernova graphs with $n \ge 2$ nodes satisfies
   $$N_2(n) = p(n - 1) - \lfloor (n - 1)/2 \rfloor.$$
5. **Corollary 10 (`corollary10_sigma_one_eq`)**:
   $$\sigma(1, n) = \psi(2, n) - N_1(n) + N_2(n) = \psi(2, n) + 1 - \theta(n - 2).$$
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Cumulative partition sums $\theta(m)$ (`counting.tex:1234–1239`) -/

/-- Cumulative partition sum $\theta(m) = \sum_{i = 0}^m p(i)$ (`OEIS A000070`,
`counting.tex:1234–1239`). -/
def theta (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), Fintype.card i.Partition

@[simp] theorem theta_zero : theta 0 = 1 := by
  simp [theta]

@[simp] theorem theta_one : theta 1 = 2 := by
  simp [theta, Finset.sum_range_succ]

theorem theta_succ (m : ℕ) : theta (m + 1) = theta m + Fintype.card (m + 1).Partition := by
  simp [theta, Finset.sum_range_succ]

/-- Decomposition $\theta(m) = 2 + \sum_{i = 2}^m p(i)$ for $m \ge 1$ (`counting.tex:1234`). -/
theorem theta_eq_two_add_sum {m : ℕ} (hm : 1 ≤ m) :
    theta m = 2 + ∑ i ∈ Finset.Icc 2 m, Fintype.card i.Partition := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [theta_succ, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ k + 1),
      Finset.sum_insert (by simp)]
    omega

/-- Dynamic-programming evaluation of $\theta(m)$ via `PhiTable 2`. -/
theorem theta_eq_sum_PhiTable (m : ℕ) :
    theta m = ∑ i ∈ Finset.range (m + 1), if i = 0 then 1 else PhiTable 2 i := by
  unfold theta
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | i'
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [← Phi_two_eq_partition (Nat.succ_pos i'), Phi_eq_PhiTable]

/-! ### Star-shaped trees and cyclic graph clarification (`counting.tex:1244–1245`) -/

/-- A simple graph is a *star-shaped tree* if it is a tree (`SimpleGraph.IsTree`) with at most one
vertex of degree `> 2` (`counting.tex:1244–1245`). -/
def IsStarShapedTree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∃ c : V, ∀ v : V, v ≠ c → Nat.card (G.neighborSet v) ≤ 2

private theorem cycleGraph_three_degree (v : Fin 3) : (SimpleGraph.cycleGraph 3).degree v = 2 :=
  SimpleGraph.cycleGraph_degree_three_le (n := 0)

/-- `SimpleGraph.cycleGraph 3` is not a tree (`counting.tex:1245` clarification: a finite
connected simple graph with all degrees $\le 2$ can be cyclic, whereas star-shaped trees in Lemma 9
are acyclic trees). -/
theorem not_isTree_cycleGraph_three : ¬ (SimpleGraph.cycleGraph 3).IsTree := by
  intro htree
  let G := SimpleGraph.cycleGraph 3
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  let w : G.Walk 0 0 := SimpleGraph.Walk.cons h01
    (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))
  have hw : w.IsCycle :=
    { edges_nodup := by simp [w, SimpleGraph.Walk.edges]
      ne_nil := by simp [w]
      support_nodup := by simp [w, SimpleGraph.Walk.support] }
  exact htree.isAcyclic w hw

/-! ### Partition counting helpers for $1$-part and $2$-part partitions -/

/-- For every $n \ge 1$, there is a unique partition of $n$ into $1$ part (`indiscrete n`). -/
theorem card_partition_parts_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {P : n.Partition // P.parts.card = 1} = 1 := by
  have huniq : Unique {P : n.Partition // P.parts.card = 1} :=
    { default := ⟨Nat.Partition.indiscrete n, by
        rw [Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]⟩
      uniq := by
        rintro ⟨P, hcard⟩
        apply Subtype.ext
        apply Nat.Partition.ext
        rw [Nat.Partition.indiscrete_parts (by omega)]
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
        have hsum := P.parts_sum
        rw [ha, Multiset.sum_singleton] at hsum
        subst hsum
        exact ha }
  exact Nat.card_unique

/-- Explicit bijection between $2$-part partitions of $n$ and `Fin (n / 2)`. -/
def twoPartPartitionEquivFin (n : ℕ) :
    {P : n.Partition // P.parts.card = 2} ≃ Fin (n / 2) where
  toFun P :=
    ⟨(P.1.parts.sort (· ≤ ·)).headD 0 - 1, by
      have hlen : (P.1.parts.sort (· ≤ ·)).length = 2 := by
        rw [Multiset.length_sort, P.2]
      rcases hsort : P.1.parts.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp [hsort] at hlen
      have hpair : [a, b].Pairwise (· ≤ ·) := by
        rw [← hsort]
        exact Multiset.pairwise_sort P.1.parts (· ≤ ·)
      have hab : a ≤ b := List.rel_of_pairwise_cons hpair (by simp)
      have hcoe : (([a, b] : List ℕ) : Multiset ℕ) = P.1.parts := by
        rw [← hsort, Multiset.sort_eq]
      have hsum : a + b = n := by
        have hs := congrArg Multiset.sum hcoe
        rw [P.1.parts_sum] at hs
        simpa using hs
      have ha_mem : a ∈ P.1.parts := by
        rw [← Multiset.mem_sort (· ≤ ·), hsort]
        simp
      have ha1 : 1 ≤ a := P.1.parts_pos ha_mem
      simp only [List.headD_cons]
      omega⟩
  invFun i :=
    ⟨Nat.Partition.ofSums n {i.val + 1, n - (i.val + 1)} (by
      have hi := i.isLt
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega), by
      have hi := i.isLt
      have hne : n - (i.val + 1) ≠ 0 := by omega
      have hparts : (Nat.Partition.ofSums n {i.val + 1, n - (i.val + 1)} (by
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          omega)).parts = {i.val + 1, n - (i.val + 1)} := by
        ext x
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · rw [Nat.Partition.count_ofSums_zero]
          simp [Multiset.insert_eq_cons, hne.symm]
        · rw [Nat.Partition.count_ofSums_of_ne_zero _ (by omega)]
      rw [hparts]
      simp⟩
  left_inv P := by
    apply Subtype.ext
    apply Nat.Partition.ext
    ext x
    dsimp only
    have hlen : (P.1.parts.sort (· ≤ ·)).length = 2 := by
      rw [Multiset.length_sort, P.2]
    have hsort_ex : ∃ a b, P.1.parts.sort (· ≤ ·) = [a, b] := by
      rcases hsort : P.1.parts.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp [hsort] at hlen
      exact ⟨a, b, rfl⟩
    obtain ⟨a, b, hsort⟩ := hsort_ex
    have hcoe : (([a, b] : List ℕ) : Multiset ℕ) = P.1.parts := by
      rw [← hsort, Multiset.sort_eq]
    have hsum : a + b = n := by
      have hs := congrArg Multiset.sum hcoe
      rw [P.1.parts_sum] at hs
      simpa using hs
    have ha_mem : a ∈ P.1.parts := by
      rw [← Multiset.mem_sort (· ≤ ·), hsort]
      simp
    have ha1 : 1 ≤ a := P.1.parts_pos ha_mem
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [Nat.Partition.count_ofSums_zero, Multiset.count_eq_zero.mpr]
      intro h0
      exact absurd (P.1.parts_pos h0) (by omega)
    · rw [Nat.Partition.count_ofSums_of_ne_zero _ (by omega), hsort]
      simp only [List.headD_cons]
      have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel ha1
      have hb_sub : n - a = b := by omega
      rw [ha_sub, hb_sub, ← hcoe]
      rfl
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    have hne : n - (i.val + 1) ≠ 0 := by omega
    have hle : i.val + 1 ≤ n - (i.val + 1) := by omega
    set s : Multiset ℕ := {i.val + 1, n - (i.val + 1)}
    have hsort : s.sort (· ≤ ·) = [i.val + 1, n - (i.val + 1)] := by
      symm
      rw [Multiset.eq_sort_iff]
      refine ⟨?_, rfl⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨hle, by simp⟩
    have hparts : (Nat.Partition.ofSums n s (by
        simp only [s, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        omega)).parts = s := by
      ext x
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · rw [Nat.Partition.count_ofSums_zero]
        simp [s, Multiset.insert_eq_cons, hne.symm]
      · rw [Nat.Partition.count_ofSums_of_ne_zero _ (by omega)]
    rw [hparts, hsort]
    simp only [List.headD_cons]
    omega

/-- There are $\lfloor n / 2 \rfloor$ partitions of $n$ into $2$ parts
(`counting.tex:1223–1224`). -/
theorem card_partition_parts_eq_two (n : ℕ) :
    Nat.card {P : n.Partition // P.parts.card = 2} = n / 2 := by
  rw [Nat.card_congr (twoPartPartitionEquivFin n), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Number of partitions of $k \ge 1$ into at least $2$ parts equals $p(k) - 1$. -/
theorem card_partition_two_le_parts {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {P : k.Partition // 2 ≤ P.parts.card} = Fintype.card k.Partition - 1 := by
  have hsum : Nat.card {P : k.Partition // P.parts.card = 1} +
      Nat.card {P : k.Partition // 2 ≤ P.parts.card} = Fintype.card k.Partition := by
    rw [← Nat.card_sum, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x ↦ match x with | Sum.inl p => p.1 | Sum.inr p => p.1
        invFun := fun P ↦ if h : P.parts.card = 1 then Sum.inl ⟨P, h⟩ else Sum.inr ⟨P, by
          have hpos : 0 < P.parts.card := by
            by_contra h0
            have hemp : P.parts = 0 := Multiset.card_eq_zero.mp (by omega)
            have hs := P.parts_sum
            rw [hemp, Multiset.sum_zero] at hs
            omega
          omega⟩
        left_inv := fun x ↦ by
          rcases x with ⟨P, h⟩ | ⟨P, h⟩
          · simp [h]
          · simp [show P.parts.card ≠ 1 by omega]
        right_inv := fun P ↦ by
          dsimp only
          split_ifs <;> rfl }
  rw [card_partition_parts_eq_one hk] at hsum
  omega

/-! ### Star-shaped slope-$2$ fission graphs and Lemma 8 (`counting.tex:1204–1239`) -/

private theorem adj_support_fissionGraphOfTree_slope_two_iff {T : FissionTree} (hs : T.slope = 2)
    (i j : T.J 1) :
    (fissionGraphOfTree T).supportSimpleGraph.Adj i j ↔ T.π 1 i ≠ T.π 1 j := by
  change 0 < treeEdgeMult T i j ↔ T.π 1 i ≠ T.π 1 j
  by_cases hij : i = j
  · subst hij; rw [treeEdgeMult_self]; simp
  · have hle3 : branchHeight T i j ≤ 3 := by
      have h := branchHeight_le_slope_succ T i j; omega
    have h2 := two_le_branchHeight T hij
    have hanc2 : leafAncestor T ⟨2, by omega⟩ i = T.π 1 i := rfl
    have hanc2' : leafAncestor T ⟨2, by omega⟩ j = T.π 1 j := rfl
    rw [treeEdgeMult_of_ne T hij]
    constructor
    · intro hpos heq
      have hle2 : branchHeight T i j ≤ 2 :=
        (branchHeight_le_iff T i j 2 (by omega)).mpr (hanc2.trans (heq.trans hanc2'.symm))
      omega
    · intro hne
      have hnot2 : ¬ branchHeight T i j ≤ 2 := by
        rw [branchHeight_le_iff T i j 2 (by omega), hanc2, hanc2']
        exact hne
      omega

/-- A slope-$2$ fission graph $\Gamma(T)$ has a star-shaped support tree iff $|J_2| = 2$ and at
least one of the two fibers of $\pi_1 : J_1 \twoheadrightarrow J_2$ has size $1$
(`counting.tex:1219–1222`). -/
theorem isStarShapedTree_support_fissionGraphOfTree_iff {T : FissionTree} (hs : T.slope = 2) :
    IsStarShapedTree (fissionGraphOfTree T).supportSimpleGraph ↔
      Nat.card (T.J 2) = 2 ∧ ∃ y : T.J 2, Nat.card {i : T.J 1 // T.π 1 i = y} = 1 := by
  classical
  let G := (fissionGraphOfTree T).supportSimpleGraph
  let _ := T.finiteJ 1
  let _ := T.finiteJ 2
  let _ := Fintype.ofFinite (T.J 1)
  let _ := Fintype.ofFinite (T.J 2)
  have hadj : ∀ i j : T.J 1, G.Adj i j ↔ T.π 1 i ≠ T.π 1 j :=
    adj_support_fissionGraphOfTree_slope_two_iff hs
  constructor
  · rintro ⟨htree, _⟩
    have hcard2_ge : 2 ≤ Nat.card (T.J 2) :=
      T.two_le_card_J_of_le_slope (h := 2) (by change 2 ≤ T.slope; omega)
    have hcard2_le : Nat.card (T.J 2) ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ Fintype.card (T.J 2) := by
        rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨y₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (T.J 2))
      have h2 : 2 ≤ Fintype.card {y : T.J 2 // y ≠ y₁} := by
        rw [Fintype.card_subtype_compl]
        simp only [Fintype.card_unique]
        omega
      obtain ⟨⟨y₂, hy21⟩, ⟨y₃, hy31⟩, hy23⟩ :=
        Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {y : T.J 2 // y ≠ y₁})
      have hy23' : y₂ ≠ y₃ := fun h ↦ hy23 (Subtype.ext h)
      obtain ⟨i₁, hi1⟩ := T.surjective_π 1 y₁
      obtain ⟨i₂, hi2⟩ := T.surjective_π 1 y₂
      obtain ⟨i₃, hi3⟩ := T.surjective_π 1 y₃
      have h12 : G.Adj i₁ i₂ := (hadj i₁ i₂).mpr (by rw [hi1, hi2]; exact hy21.symm)
      have h23 : G.Adj i₂ i₃ := (hadj i₂ i₃).mpr (by rw [hi2, hi3]; exact hy23')
      have h31 : G.Adj i₃ i₁ := (hadj i₃ i₁).mpr (by rw [hi3, hi1]; exact hy31)
      have hw : (SimpleGraph.Walk.cons h12
          (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h31 .nil))).IsCycle := by
        have hi12 : i₁ ≠ i₂ := G.ne_of_adj h12
        have hi23 : i₂ ≠ i₃ := G.ne_of_adj h23
        have hi31 : i₃ ≠ i₁ := G.ne_of_adj h31
        refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
        · change [s(i₁, i₂), s(i₂, i₃), s(i₃, i₁)].Nodup
          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil,
            and_true, not_or]
          simp [hi12, hi12.symm, hi23, hi31, hi31.symm]
        · change [i₂, i₃, i₁].Nodup
          rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
          simp [hi23, hi12.symm, hi31]
      exact htree.isAcyclic _ hw
    have hcard2 : Nat.card (T.J 2) = 2 := by omega
    refine ⟨hcard2, ?_⟩
    have hfc2 : Fintype.card (T.J 2) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard2
    obtain ⟨y₁, y₂, hy12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (T.J 2))
    by_contra hnone
    push Not at hnone
    have hpos1 : 0 < Fintype.card {i : T.J 1 // T.π 1 i = y₁} := by
      obtain ⟨i, hi⟩ := T.surjective_π 1 y₁
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hpos2 : 0 < Fintype.card {i : T.J 1 // T.π 1 i = y₂} := by
      obtain ⟨i, hi⟩ := T.surjective_π 1 y₂
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hne1 : Nat.card {i : T.J 1 // T.π 1 i = y₁} ≠ 1 := hnone y₁
    have hne2 : Nat.card {i : T.J 1 // T.π 1 i = y₂} ≠ 1 := hnone y₂
    rw [Nat.card_eq_fintype_card] at hne1 hne2
    obtain ⟨⟨a₁, ha1⟩, ⟨a₂, ha2⟩, ha12⟩ :=
      Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {i : T.J 1 // T.π 1 i = y₁})
    obtain ⟨⟨b₁, hb1⟩, ⟨b₂, hb2⟩, hb12⟩ :=
      Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card {i : T.J 1 // T.π 1 i = y₂})
    have ha12' : a₁ ≠ a₂ := fun h ↦ ha12 (Subtype.ext h)
    have hb12' : b₁ ≠ b₂ := fun h ↦ hb12 (Subtype.ext h)
    have hab11 : G.Adj a₁ b₁ := (hadj a₁ b₁).mpr (by rw [ha1, hb1]; exact hy12)
    have hba12 : G.Adj b₁ a₂ := (hadj b₁ a₂).mpr (by rw [hb1, ha2]; exact hy12.symm)
    have hab22 : G.Adj a₂ b₂ := (hadj a₂ b₂).mpr (by rw [ha2, hb2]; exact hy12)
    have hba21 : G.Adj b₂ a₁ := (hadj b₂ a₁).mpr (by rw [hb2, ha1]; exact hy12.symm)
    have hne_ab : ∀ x y : T.J 1, T.π 1 x = y₁ → T.π 1 y = y₂ → x ≠ y := fun x y hx hy hxy ↦
      hy12 (hx.symm.trans ((congrArg (T.π 1) hxy).trans hy))
    have ha1b1 := hne_ab a₁ b₁ ha1 hb1
    have ha1b2 := hne_ab a₁ b₂ ha1 hb2
    have ha2b1 := hne_ab a₂ b₁ ha2 hb1
    have ha2b2 := hne_ab a₂ b₂ ha2 hb2
    have hw : (SimpleGraph.Walk.cons hab11 (SimpleGraph.Walk.cons hba12
        (SimpleGraph.Walk.cons hab22 (SimpleGraph.Walk.cons hba21 .nil)))).IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
      · change [s(a₁, b₁), s(b₁, a₂), s(a₂, b₂), s(b₂, a₁)].Nodup
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil,
          and_true, not_or]
        simp [ha12', ha12'.symm, hb12', ha1b1, ha1b1.symm, ha1b2, ha1b2.symm,
          ha2b1.symm, ha2b2]
      · change [b₁, a₂, b₂, a₁].Nodup
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp [ha2b1.symm, hb12', ha1b1.symm, ha2b2, ha12'.symm, ha1b2.symm]
    exact htree.isAcyclic _ hw
  · rintro ⟨hcard2, y₁, hfib1⟩
    have hfc2 : Fintype.card (T.J 2) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard2
    rw [Nat.card_eq_fintype_card] at hfib1
    obtain ⟨⟨x₀, hx₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hfib1
    have hstar : ∀ u v : T.J 1, G.Adj u v ↔ (u = x₀ ∧ v ≠ x₀) ∨ (v = x₀ ∧ u ≠ x₀) := by
      intro u v
      rw [hadj]
      have hiff : ∀ w : T.J 1, T.π 1 w = y₁ ↔ w = x₀ := fun w ↦
        ⟨fun hw ↦ congrArg Subtype.val (huniq ⟨w, hw⟩), fun hw ↦ hw ▸ hx₀⟩
      by_cases hu : u = x₀ <;> by_cases hv : v = x₀
      · subst hu hv; simp
      · subst hu
        have hv1 : T.π 1 v ≠ y₁ := fun h ↦ hv ((hiff v).mp h)
        rw [hx₀]
        exact ⟨fun _ ↦ Or.inl ⟨rfl, hv⟩, fun _ ↦ hv1.symm⟩
      · subst hv
        have hu1 : T.π 1 u ≠ y₁ := fun h ↦ hu ((hiff u).mp h)
        rw [hx₀]
        exact ⟨fun _ ↦ Or.inr ⟨rfl, hu⟩, fun _ ↦ hu1⟩
      · have hu1 : T.π 1 u ≠ y₁ := fun h ↦ hu ((hiff u).mp h)
        have hv1 : T.π 1 v ≠ y₁ := fun h ↦ hv ((hiff v).mp h)
        have htwo : ∀ a b : T.J 2, a ≠ y₁ → b ≠ y₁ → a = b := by
          intro a b ha hb
          by_contra hab
          have hinj : Function.Injective (fun i : Fin 3 ↦ ![y₁, a, b] i) := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> dsimp only at hij <;>
              first | rfl | exact absurd hij ha.symm | exact absurd hij hb.symm |
                exact absurd hij ha | exact absurd hij hb | exact absurd hij hab |
                exact absurd hij (Ne.symm hab)
          have hle := Fintype.card_le_of_injective _ hinj
          simp [hfc2] at hle
        simp [hu, hv, htwo (T.π 1 u) (T.π 1 v) hu1 hv1]
    refine ⟨⟨(isConnected_fissionGraphOfTree_of_two_le_slope (by omega)).2, ?_⟩, x₀, ?_⟩
    · intro u w hw
      rcases w with _ | @⟨_, v, z, huv, hvz⟩
      · exact absurd rfl hw.ne_nil
      · rcases hvz with _ | @⟨_, a, b, hva, hab⟩
        · exact G.loopless.irrefl _ huv
        · rcases (hstar u v).mp huv with ⟨hux0, hvx0⟩ | ⟨hvx0, hux0⟩
          · rcases (hstar v a).mp hva with ⟨hvx0', _⟩ | ⟨hax0, _⟩
            · exact hvx0 hvx0'
            · have hsame : u = a := hux0.trans hax0.symm
              subst hsame
              have hedg : s(u, v) = s(v, u) := Sym2.eq_swap
              have hnd := hw.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons,
                not_or] at hnd
              exact hnd.1.1 hedg
          · rcases (hstar v a).mp hva with ⟨_, hax0⟩ | ⟨_, hvx0'⟩
            · rcases hab with _ | @⟨_, c, d, hac, hcd⟩
              · have hedg : s(u, v) = s(v, u) := Sym2.eq_swap
                have hnd := hw.edges_nodup
                simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons,
                  not_or] at hnd
                exact hnd.1.1 hedg
              · rcases (hstar a c).mp hac with ⟨hax0', _⟩ | ⟨hcx0, _⟩
                · exact hax0 hax0'
                · have hnd := hw.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
                  exact hnd.1 (List.mem_cons_of_mem a
                    (by rw [hvx0.trans hcx0.symm]; exact hcd.start_mem_support))
            · exact hvx0' hvx0
    · intro v hv
      have hsub : G.neighborSet v ⊆ {x₀} := by
        intro w hw
        have hw' : G.Adj v w := hw
        rcases (hstar v w).mp hw' with ⟨hvx, _⟩ | ⟨hwx, _⟩
        · exact absurd hvx hv
        · exact Set.mem_singleton_iff.mpr hwx
      refine (Nat.card_le_card_of_injective
        (fun x : G.neighborSet v ↦ (⟨x.1, hsub x.2⟩ : ({x₀} : Set (T.J 1))))
        (fun _ _ h ↦ Subtype.ext
          (congrArg (Subtype.val : ({x₀} : Set (T.J 1)) → T.J 1) h))).trans ?_
      rw [Nat.card_unique]
      omega

/-- $N_1(n)$: the number of isomorphism classes of equipped, star-shaped, rank-$n$ fission graphs
(`counting.tex:1205`). -/
noncomputable def N1 (n : ℕ) : ℕ :=
  Nat.card {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 1 ∧
    ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c ∧
      IsRealizedFissionGraph E.toFissionGraph ∧
      IsStarShapedTree E.toFissionGraph.supportSimpleGraph}

/-- Level-`h` node carrier of a canonical slope-`2` fission tree with leaves `A` and height-`2`
nodes `B`. -/
def slopeTwoJ (A B : Type) (h : ℕ+) : Type :=
  if h = 1 then A else if h = 2 then B else PUnit

theorem slopeTwoJ_def (A B : Type) (h : ℕ+) :
    slopeTwoJ A B h = if h = 1 then A else if h = 2 then B else PUnit := rfl

theorem slopeTwoJ_of_ne_one_two (A B : Type) {h : ℕ+} (h1 : h ≠ 1) (h2 : h ≠ 2) :
    slopeTwoJ A B h = PUnit := by
  simp [slopeTwoJ, h1, h2]

/-- Parent transition map at height `h` of a canonical slope-`2` fission tree induced by
`p : A → B`. -/
def slopeTwoPi {A B : Type} (p : A → B) (h : ℕ+) :
    slopeTwoJ A B h → slopeTwoJ A B (h + 1) :=
  if h1 : h = 1 then by
    subst h1
    have h12 : (1 : ℕ+) + 1 = 2 := by decide
    rw [h12]
    exact p
  else by
    have hs1 : h + 1 ≠ 1 := fun e ↦ by
      have hval := congrArg PNat.val e
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.add_eq_right] at hval
      exact h.ne_zero hval
    have hs2 : h + 1 ≠ 2 := fun e ↦ by
      have hval := congrArg PNat.val e
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.reduceEqDiff] at hval
      exact h1 (Subtype.ext hval)
    rw [slopeTwoJ_of_ne_one_two A B hs1 hs2]
    exact fun _ ↦ PUnit.unit

theorem slopeTwoPi_def {A B : Type} (p : A → B) (h : ℕ+) :
    slopeTwoPi p h =
      if h1 : h = 1 then by
        subst h1
        have h12 : (1 : ℕ+) + 1 = 2 := by decide
        rw [h12]
        exact p
      else by
        have hs1 : h + 1 ≠ 1 := fun e ↦ by
          have hval := congrArg PNat.val e
          simp only [PNat.add_coe, PNat.val_ofNat, Nat.add_eq_right] at hval
          exact h.ne_zero hval
        have hs2 : h + 1 ≠ 2 := fun e ↦ by
          have hval := congrArg PNat.val e
          simp only [PNat.add_coe, PNat.val_ofNat, Nat.reduceEqDiff] at hval
          exact h1 (Subtype.ext hval)
        rw [slopeTwoJ_of_ne_one_two A B hs1 hs2]
        exact fun _ ↦ PUnit.unit := rfl

theorem heq_slopeTwoPi_one {A B : Type} (p : A → B) (x : A) :
    HEq (slopeTwoPi p 1 x) (p x) := by
  unfold slopeTwoPi
  simp only [↓reduceDIte]
  have h12 : (1 : ℕ+) + 1 = 2 := by decide
  have h : ∀ (m : ℕ+) (hm : m = 2) (e : (A → slopeTwoJ A B m) = (A → B)) (f : A → B) (a : A),
      HEq ((e.mpr f) a) (f a) := by
    intro m hm; subst hm; intro e f a; exact HEq.rfl
  exact h ((1 : ℕ+) + 1) h12 _ p x

theorem surjective_slopeTwoPi {A B : Type} [Nonempty B] (p : A → B)
    (hp : Function.Surjective p) (h : ℕ+) :
    Function.Surjective (slopeTwoPi p h) := by
  unfold slopeTwoPi
  split_ifs with h1
  · subst h1
    dsimp only
    have h12 : (1 : ℕ+) + 1 = 2 := by decide
    have hcast : slopeTwoJ A B ((1 : ℕ+) + 1) = B := by rw [h12]; rfl
    intro y
    revert y
    cases hcast
    intro y
    exact hp y
  · dsimp only
    have hs1 : h + 1 ≠ 1 := fun e ↦ by
      have hval := congrArg PNat.val e
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.add_eq_right] at hval
      exact h.ne_zero hval
    have hs2 : h + 1 ≠ 2 := fun e ↦ by
      have hval := congrArg PNat.val e
      simp only [PNat.add_coe, PNat.val_ofNat, Nat.reduceEqDiff] at hval
      exact h1 (Subtype.ext hval)
    intro y
    have hy : slopeTwoJ A B (h + 1) = PUnit := slopeTwoJ_of_ne_one_two A B hs1 hs2
    have y' : PUnit := hy ▸ y
    rcases y' with ⟨⟩
    have hsub : Subsingleton (slopeTwoJ A B (h + 1)) := by
      rw [hy]; exact inferInstance
    refine ⟨?_, Subsingleton.elim _ _⟩
    by_cases h2 : h = 2
    · subst h2; exact Classical.arbitrary B
    · rw [slopeTwoJ_of_ne_one_two A B h1 h2]; exact PUnit.unit

/-- Two-level fission tree of slope `2` induced by a surjection `p : A → B` with `|B| ≥ 2`. -/
noncomputable def slopeTwoTree {A B : Type} [Finite A] [Finite B] [Nonempty B]
    (p : A → B) (hp : Function.Surjective p) : FissionTree where
  J := slopeTwoJ A B
  finiteJ h := by
    by_cases h1 : h = 1
    · subst h1; exact ‹Finite A›
    · by_cases h2 : h = 2
      · subst h2; exact ‹Finite B›
      · rw [slopeTwoJ_of_ne_one_two A B h1 h2]; exact inferInstance
  π := slopeTwoPi p
  surjective_π := surjective_slopeTwoPi p hp
  eventually_card_one := ⟨3, fun h hh ↦ by
    have h1 : h ≠ 1 := fun e ↦ by subst e; exact absurd hh (by decide)
    have h2 : h ≠ 2 := fun e ↦ by subst e; exact absurd hh (by decide)
    rw [slopeTwoJ_of_ne_one_two A B h1 h2]
    exact Nat.card_unique⟩

theorem slopeTwoTree_J {A B : Type} [Finite A] [Finite B] [Nonempty B]
    (p : A → B) (hp : Function.Surjective p) (h : ℕ+) :
    (slopeTwoTree p hp).J h = slopeTwoJ A B h := rfl

theorem slopeTwoTree_pi {A B : Type} [Finite A] [Finite B] [Nonempty B]
    (p : A → B) (hp : Function.Surjective p) (h : ℕ+) :
    (slopeTwoTree p hp).π h = slopeTwoPi p h := rfl

theorem slope_slopeTwoTree {A B : Type} [Finite A] [Finite B] [Nonempty B]
    (p : A → B) (hp : Function.Surjective p) (hb : 2 ≤ Nat.card B) :
    (slopeTwoTree p hp).slope = 2 := by
  apply le_antisymm
  · rw [(slopeTwoTree p hp).slope_le_iff 2]
    have h3 : (2 : ℕ).succPNat = 3 := by decide
    rw [h3]
    change Nat.card (slopeTwoJ A B 3) = 1
    rw [slopeTwoJ_of_ne_one_two A B (by decide) (by decide)]
    exact Nat.card_unique
  · by_contra hlt
    have hs1 : (slopeTwoTree p hp).slope ≤ 1 := by omega
    have hc := ((slopeTwoTree p hp).slope_le_iff 1).mp hs1
    have h2 : (1 : ℕ).succPNat = 2 := by decide
    rw [h2] at hc
    change Nat.card (slopeTwoJ A B 2) = 1 at hc
    simp only [slopeTwoJ, show (2 : ℕ+) ≠ 1 by decide, ↓reduceIte] at hc
    omega

/-- Canonical two-leaf weighted fission tree of slope `2` with leaf weights `a` and `b`. -/
noncomputable def canonTwoLeafWeightedTree (a b : ℕ+) : WeightedFissionTree where
  toFissionTree := slopeTwoTree (id : Fin 2 → Fin 2) Function.surjective_id
  mult (x : Fin 2) := if x = 0 then a else b

theorem canonTwoLeafWeightedTree_J (a b : ℕ+) (h : ℕ+) :
    (canonTwoLeafWeightedTree a b).J h = slopeTwoJ (Fin 2) (Fin 2) h := rfl

theorem canonTwoLeafWeightedTree_pi (a b : ℕ+) (h : ℕ+) :
    (canonTwoLeafWeightedTree a b).π h = slopeTwoPi (id : Fin 2 → Fin 2) h := rfl

theorem canonTwoLeafWeightedTree_mult (a b : ℕ+) (x : Fin 2) :
    (canonTwoLeafWeightedTree a b).mult x = if x = 0 then a else b := rfl

/-- Canonical star-shaped weighted fission tree of slope `2` with center weight `d₀` and leaf
weights `L`. -/
noncomputable def canonStarWeightedTree (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length) :
    WeightedFissionTree where
  toFissionTree := slopeTwoTree
    (fun (x : Option (Fin L.length)) ↦ match x with | none => false | some _ => true)
    (fun b ↦ match b with | false => ⟨none, rfl⟩ | true => ⟨some ⟨0, hL⟩, rfl⟩)
  mult (x : Option (Fin L.length)) := match x with | none => d₀ | some i => L[i]

theorem canonStarWeightedTree_J (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length) (h : ℕ+) :
    (canonStarWeightedTree d₀ L hL).J h = slopeTwoJ (Option (Fin L.length)) Bool h := rfl

theorem canonStarWeightedTree_pi (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length) (h : ℕ+) :
    (canonStarWeightedTree d₀ L hL).π h = slopeTwoPi
      (fun (x : Option (Fin L.length)) ↦ match x with | none => false | some _ => true) h := rfl

theorem canonStarWeightedTree_mult (d₀ : ℕ+) (L : List ℕ+) (hL : 0 < L.length)
    (x : Option (Fin L.length)) :
    (canonStarWeightedTree d₀ L hL).mult x = match x with | none => d₀ | some i => L[i] := rfl

end Papers.arxiv_2410_23358
