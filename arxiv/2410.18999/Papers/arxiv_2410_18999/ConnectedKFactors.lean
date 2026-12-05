module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asish Mukhopadhyay, Daniel John, Lucas
   Sarweh, "On generating $k$-factorable graphic sequences with connected (resp.no connected)
   $k$-factors", arXiv:2410.18999 (v1), https://arxiv.org/abs/2410.18999. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18999.ErdosGallai
public import Papers.arxiv_2410_18999.KunduKFactor
public import Papers.arxiv_2410_18999.RaoRaoConnected

/-!
# Section 2: Connected $k$-Factors, Algorithms 1–2, and Examples (`arXiv:2410.18999v1`)

This module formalizes Section 2 (including Subsection 2.1, Algorithms 1–2, the general
$k = 2, a = 3, b = 2$ packing construction, and Examples 1–2) together with the equality-domination
converse to Theorem 4 of Mukhopadhyay, John, and Sarweh (`arXiv:2410.18999v1`):

1. **Rao–Rao Characterization (Equation 2, lines 113–118)**:
   - `IsRealization.sum_prefix_le_rao_rhs` and `IsRealization.of_not_raoInequalityAt`: necessity
     and equality-domination structure when Equation (2) fails.
   - `HasConnectedKFactor.satisfiesRaoInequalities` and
     `hasConnectedKFactor_iff_satisfiesRaoInequalities`: the full Rao–Rao equivalence for antitone
     $k$-factorable sequences with `0 < n` and `2 ≤ k`.
2. **Equality-domination companion to Theorem 4**:
   - `rao_rao_two_component_domination_of_not_rao` and
     `not_raoInequalityAt_of_componentDominates_prefix_suffix`.
3. **Algorithms 1–2 and Subsection 2.1 bounds**:
   - `algorithm1_soundness` (Algorithm 1, lines 133–146).
   - `satisfiesRaoInequalities_of_inClassK_of_bound`,
     `satisfiesRaoInequalities_of_inClassK_of_zverovichLength`, Erratum #1 counterexample
     `rat_div_lt_and_not_rat_bound_of_two_lt_sub`, sharp repair
     `rat_bound_iff_gt_div_of_sub_lt_two`, `algo2LastEntry_bounds_and_even`, and
     `algorithm2_soundness` (Algorithm 2, lines 174–203).
   - General Subsection 2.1 packing construction (`threeTwoSeq`, `arePackable_threeTwoSeq`,
     `hasConnectedKFactor_threeTwoSeq`, lines 238–244).
4. **Concrete examples (`dSix` Figs. 1 & 4, Example 2 Fig. 3, and Example 1 Fig. 2)**:
   - `dSix`: connected and disconnected 2-factors and packing.
   - `ex2Seq`: connected 2-factor (`hasConnectedKFactor_ex2Seq`) and disconnected 2-factor
     (`exists_disconnected_twoFactor_ex2Seq`).
   - `ex1Seq`: class $K(10, 3)$, Erdős–Gallai, Rao–Rao inequalities, and connected 3-factor
     (`hasConnectedKFactor_ex1Seq`).
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Section 2: Necessity of Rao–Rao Inequalities (Equation 2) and Equality Domination -/

/-- If a vertex subset `S` is closed under adjacency in `F`, then any `F`-walk starting in `S`
ends in `S`. -/
theorem Walk.snd_mem_of_closed {V : Type*} {F : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ x ∈ S, ∀ y, F.Adj x y → y ∈ S) {u v : V} (p : F.Walk u v) (hu : u ∈ S) :
    v ∈ S := by
  induction p with
  | nil => exact hu
  | @cons x y z hxy rest ih => exact ih (hclosed x hu y hxy)

/-- If a vertex subset `S` is closed under adjacency in `F` and misses at least one vertex while
containing another, then `F` is not connected. -/
theorem not_connected_of_closed_subset {V : Type*} {F : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ x ∈ S, ∀ y, F.Adj x y → y ∈ S) {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    ¬ F.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected u v
  exact hv (Walk.snd_mem_of_closed hclosed p hu)

/-- Double-counting edges between two vertex subsets `A` and `B` in a simple graph `H`. -/
private theorem sum_card_neighborFinset_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    ∑ u ∈ A, #(H.neighborFinset u ∩ B) = ∑ w ∈ B, #(H.neighborFinset w ∩ A) := by
  have hcard_inter : ∀ (X Y : Finset V), #(X ∩ Y) = ∑ x ∈ Y, if x ∈ X then 1 else 0 := by
    intro X Y
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  simp_rw [hcard_inter (H.neighborFinset _)]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ sum_congr rfl fun u _ ↦ ?_
  simp [mem_neighborFinset, H.adj_comm]

/-- For `2 * s ≤ n`, the prefix `A₂ = {i | i < s}` and suffix `A₁ = {i | n - s ≤ i}` are
disjoint. -/
theorem disjoint_filter_lt_filter_sub_le {n s : ℕ} (h2s : 2 * s ≤ n) :
    Disjoint (univ.filter (fun i : Fin n ↦ i.val < s))
      (univ.filter (fun i : Fin n ↦ n - s ≤ i.val)) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_filter] at hi1 hi2
  omega

/-- For any `u` outside `A₁ = {i : Fin n | n - s ≤ i.val}` (where `s ≤ n`), the complement of
`insert u A₁` has cardinality `n - s - 1`, and `G.neighborFinset u \ A₁ ⊆ (insert u A₁)ᶜ`. -/
private theorem neighborFinset_sdiff_subset_compl_insert {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hs : s ≤ n)
    {u : Fin n} (hu : u ∉ univ.filter (fun i : Fin n ↦ n - s ≤ i.val)) :
    G.neighborFinset u \ univ.filter (fun i : Fin n ↦ n - s ≤ i.val) ⊆
      (insert u (univ.filter (fun i : Fin n ↦ n - s ≤ i.val)))ᶜ ∧
    #((insert u (univ.filter (fun i : Fin n ↦ n - s ≤ i.val)))ᶜ) = n - s - 1 := by
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hsub : G.neighborFinset u \ A₁ ⊆ (insert u A₁)ᶜ := by
    intro v hv
    rw [mem_sdiff, mem_neighborFinset] at hv
    rw [mem_compl, mem_insert, not_or]
    exact ⟨hv.1.ne.symm, hv.2⟩
  have hcard : #((insert u A₁)ᶜ) = n - s - 1 := by
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem hu, card_filter_sub_le_val hs]
    omega
  exact ⟨hsub, hcard⟩

/-- **Universal Rao–Rao upper bound**: In any realization `G` of `d : Fin n → ℕ`, for every `s`
with `2 * s ≤ n`,
$\sum_{i < s} d_i \le s(n - s - 1) + \sum_{i \ge n - s} d_i$. -/
theorem IsRealization.sum_prefix_le_rao_rhs {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) {s : ℕ} (h2s : 2 * s ≤ n) :
    ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < s), d i ≤
      s * (n - s - 1) + ∑ i ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val), d i := by
  classical
  have hdeg := (isRealization_iff_degree G d).mp hG
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hdisj : Disjoint A₂ A₁ := disjoint_filter_lt_filter_sub_le h2s
  have hsplit : ∀ u ∈ A₂,
      d u = #(G.neighborFinset u \ A₁) + #(G.neighborFinset u ∩ A₁) := by
    intro u _
    rw [← hdeg u, ← G.card_neighborFinset_eq_degree, card_sdiff_add_card_inter]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hleft : ∑ u ∈ A₂, #(G.neighborFinset u \ A₁) ≤ s * (n - s - 1) := by
    calc
      ∑ u ∈ A₂, #(G.neighborFinset u \ A₁) ≤ ∑ _u ∈ A₂, (n - s - 1) := by
        refine sum_le_sum fun u hu ↦ ?_
        have huA₁ : u ∉ A₁ := Finset.disjoint_left.mp hdisj hu
        obtain ⟨hsub, hcard⟩ := neighborFinset_sdiff_subset_compl_insert G (by omega) huA₁
        exact hcard ▸ card_le_card hsub
      _ = s * (n - s - 1) := by
        rw [sum_const, smul_eq_mul, card_filter_val_lt (by omega)]
  have hright : ∑ u ∈ A₂, #(G.neighborFinset u ∩ A₁) ≤ ∑ w ∈ A₁, d w := by
    rw [sum_card_neighborFinset_inter_eq G A₂ A₁]
    refine sum_le_sum fun w _ ↦ ?_
    rw [← hdeg w, ← G.card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  exact add_le_add hleft hright

/-- **Equality and domination structure when Equation (2) fails (`arXiv:2410.18999v1`, Section 2 &
Theorem 4)**: If `G` realizes `d`, `1 ≤ s`, `2 * s < n`, and `¬ RaoInequalityAt d s`, then setting
`A₂ = {i | i.val < s}` and `A₁ = {i | n - s ≤ i.val}`:
1. Every `w ∈ A₁` has all its `G`-neighbors in `A₂` (`G.neighborFinset w ⊆ A₂`).
2. Every `u ∈ A₂` is adjacent in `G` to every `v ∉ A₁` with `v ≠ u`.
3. For every $k$-factor `F` of `G`, `F` maps `A₁` into `A₂` and `A₂` into `A₁`, so `A₁ ∪ A₂` is
   closed under `F.Adj` and `F` is disconnected (`¬ F.Connected`). -/
theorem IsRealization.of_not_raoInequalityAt {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {d : Fin n → ℕ} (hG : IsRealization G d)
    {s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < n) (hnot : ¬ RaoInequalityAt d s) :
    let A₂ := univ.filter (fun i : Fin n ↦ i.val < s)
    let A₁ := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
    (∀ w ∈ A₁, G.neighborFinset w ⊆ A₂) ∧
    (∀ u ∈ A₂, ∀ v ∉ A₁, v ≠ u → G.Adj u v) ∧
    (∀ (k : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], G.IsKFactor F k →
      (∀ w ∈ A₁, F.neighborFinset w ⊆ A₂) ∧
      (∀ u ∈ A₂, F.neighborFinset u ⊆ A₁) ∧
      (∀ x ∈ A₁ ∪ A₂, ∀ y, F.Adj x y → y ∈ A₁ ∪ A₂) ∧
      ¬ F.Connected) := by
  dsimp only
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hdeg := (isRealization_iff_degree G d).mp hG
  have hdisj : Disjoint A₂ A₁ := disjoint_filter_lt_filter_sub_le (by omega)
  have hcardA₂ : #A₂ = s := card_filter_val_lt (by omega)
  have hcardA₁ : #A₁ = s := card_filter_sub_le_val (by omega)
  have heq_total : ∑ u ∈ A₂, d u = s * (n - s - 1) + ∑ w ∈ A₁, d w :=
    le_antisymm (hG.sum_prefix_le_rao_rhs (s := s) (by omega)) (not_lt.mp hnot)
  have hsplit : ∀ u ∈ A₂, d u = #(G.neighborFinset u \ A₁) + #(G.neighborFinset u ∩ A₁) :=
    fun u _ ↦ by rw [← hdeg u, ← G.card_neighborFinset_eq_degree, card_sdiff_add_card_inter]
  have hterm_left : ∀ u ∈ A₂, #(G.neighborFinset u \ A₁) ≤ n - s - 1 := fun u hu ↦ by
    obtain ⟨hsub, hcard⟩ :=
      neighborFinset_sdiff_subset_compl_insert G (by omega) (Finset.disjoint_left.mp hdisj hu)
    exact hcard ▸ card_le_card hsub
  have hsum_left_le : ∑ u ∈ A₂, #(G.neighborFinset u \ A₁) ≤ s * (n - s - 1) := by
    refine le_trans (sum_le_sum hterm_left) ?_
    rw [sum_const, smul_eq_mul, hcardA₂]
  have hterm_right : ∀ w ∈ A₁, #(G.neighborFinset w ∩ A₂) ≤ d w := fun w _ ↦ by
    rw [← hdeg w, ← G.card_neighborFinset_eq_degree]; exact card_le_card inter_subset_left
  have hswap := sum_card_neighborFinset_inter_eq G A₂ A₁
  have hsum_right_le : ∑ u ∈ A₂, #(G.neighborFinset u ∩ A₁) ≤ ∑ w ∈ A₁, d w :=
    hswap ▸ sum_le_sum hterm_right
  have hsum_split :
      (∑ u ∈ A₂, #(G.neighborFinset u \ A₁)) + (∑ u ∈ A₂, #(G.neighborFinset u ∩ A₁)) =
        s * (n - s - 1) + ∑ w ∈ A₁, d w := by
    rw [← sum_add_distrib, ← sum_congr rfl hsplit, heq_total]
  have hsum_left_eq : ∑ u ∈ A₂, #(G.neighborFinset u \ A₁) = ∑ _u ∈ A₂, (n - s - 1) := by
    rw [sum_const, smul_eq_mul, hcardA₂]; omega
  have hsum_right_eq : ∑ w ∈ A₁, #(G.neighborFinset w ∩ A₂) = ∑ w ∈ A₁, d w := by omega
  have hall_left := (sum_eq_sum_iff_of_le hterm_left).mp hsum_left_eq
  have hall_right := (sum_eq_sum_iff_of_le hterm_right).mp hsum_right_eq
  have hA₁_sub : ∀ w ∈ A₁, G.neighborFinset w ⊆ A₂ := fun w hw ↦ by
    have hcard_eq : #(G.neighborFinset w ∩ A₂) = #(G.neighborFinset w) := by
      rw [hall_right w hw, ← hdeg w, G.card_neighborFinset_eq_degree]
    rw [← eq_of_subset_of_card_le inter_subset_left (ge_of_eq hcard_eq)]
    exact inter_subset_right
  have hA₂_adj : ∀ u ∈ A₂, ∀ v ∉ A₁, v ≠ u → G.Adj u v := fun u hu v hvA₁ hvu ↦ by
    obtain ⟨hsub, hcard⟩ :=
      neighborFinset_sdiff_subset_compl_insert G (by omega) (Finset.disjoint_left.mp hdisj hu)
    have heq_set : G.neighborFinset u \ A₁ = (insert u A₁)ᶜ :=
      eq_of_subset_of_card_le hsub (by rw [hcard, hall_left u hu])
    have hv_mem : v ∈ (insert u A₁)ᶜ := by rw [mem_compl, mem_insert, not_or]; exact ⟨hvu, hvA₁⟩
    rw [← heq_set, mem_sdiff, mem_neighborFinset] at hv_mem; exact hv_mem.1
  refine ⟨hA₁_sub, hA₂_adj, fun k F _ hF ↦ ?_⟩
  obtain ⟨hFG, hFreg⟩ := isKFactor_iff_isRegularOfDegree.mp hF
  have hFA₁_sub : ∀ w ∈ A₁, F.neighborFinset w ⊆ A₂ := fun w hw x hx ↦
    hA₁_sub w hw ((G.mem_neighborFinset w x).mpr (hFG ((F.mem_neighborFinset w x).mp hx)))
  have hFA₂_sub : ∀ u ∈ A₂, F.neighborFinset u ⊆ A₁ := by
    have hFA₁_inter : ∀ w ∈ A₁, #(F.neighborFinset w ∩ A₂) = k := fun w hw ↦ by
      rw [inter_eq_left.mpr (hFA₁_sub w hw), F.card_neighborFinset_eq_degree, hFreg w]
    have hFsum_inter : ∑ u ∈ A₂, #(F.neighborFinset u ∩ A₁) = ∑ u ∈ A₂, #(F.neighborFinset u) := by
      rw [sum_card_neighborFinset_inter_eq F A₂ A₁, sum_congr rfl hFA₁_inter, sum_const,
        smul_eq_mul, hcardA₁]
      have hFA₂_deg : ∀ u ∈ A₂, #(F.neighborFinset u) = k := fun u _ ↦ by
        rw [F.card_neighborFinset_eq_degree, hFreg u]
      rw [sum_congr rfl hFA₂_deg, sum_const, smul_eq_mul, hcardA₂]
    have hFall :=
      (sum_eq_sum_iff_of_le (fun _ _ ↦ card_le_card inter_subset_left)).mp hFsum_inter
    intro u hu
    rw [← eq_of_subset_of_card_le inter_subset_left (ge_of_eq (hFall u hu))]
    exact inter_subset_right
  have hclosed : ∀ x ∈ A₁ ∪ A₂, ∀ y, F.Adj x y → y ∈ A₁ ∪ A₂ := fun x hx y hxy ↦
    (mem_union.mp hx).elim
      (fun hx1 ↦ mem_union_right _ (hFA₁_sub x hx1 ((F.mem_neighborFinset x y).mpr hxy)))
      (fun hx2 ↦ mem_union_left _ (hFA₂_sub x hx2 ((F.mem_neighborFinset x y).mpr hxy)))
  have hnot_conn : ¬ F.Connected := by
    have hu₀ : (⟨0, by omega⟩ : Fin n) ∈ A₁ ∪ A₂ :=
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
    have hv₀ : (⟨s, by omega⟩ : Fin n) ∉ A₁ ∪ A₂ := by
      simp only [A₁, A₂, mem_union, mem_filter, mem_univ, true_and, not_or]; omega
    exact not_connected_of_closed_subset hclosed hu₀ hv₀
  exact ⟨hFA₁_sub, hFA₂_sub, hclosed, hnot_conn⟩

/-- If `d` violates the Rao–Rao inequality at some `1 ≤ s` with `2 * s < n`, then `d` has no
connected $k$-factor for any `k`. -/
theorem not_hasConnectedKFactor_of_not_raoInequalityAt {n k s : ℕ} {d : Fin n → ℕ}
    (hs : 1 ≤ s) (h2s : 2 * s < n) (hnot : ¬ RaoInequalityAt d s) :
    ¬ HasConnectedKFactor d k := by
  rintro ⟨G, F, hG, hF, hconn⟩
  classical
  have hdom := hG.of_not_raoInequalityAt hs h2s hnot
  exact (hdom.2.2 k F hF).2.2.2 hconn

/-- **Necessity of the Rao–Rao inequalities (`arXiv:2410.18999v1`, Section 2, Equation 2)**:
Every graphic sequence `d : Fin n → ℕ` that admits a connected $k$-factor satisfies the Rao–Rao
inequalities (2) for all `1 ≤ s < n / 2`. -/
theorem HasConnectedKFactor.satisfiesRaoInequalities {n k : ℕ} {d : Fin n → ℕ}
    (h : HasConnectedKFactor d k) : SatisfiesRaoInequalities d := by
  intro s hs h2s
  by_contra hnot
  exact not_hasConnectedKFactor_of_not_raoInequalityAt hs h2s hnot h

/-- **Rao–Rao Connected $k$-Factor Characterization (`arXiv:2410.18999v1`, Section 2,
lines 113–118 — Ramachandra Rao & S. Bhaskar Rao 1972)**:
A nonincreasing $k$-factorable degree sequence `d : Fin n → ℕ` (`0 < n`, `2 ≤ k`) admits a
connected $k$-factor (`HasConnectedKFactor d k`) if and only if it satisfies all Rao–Rao
inequalities (`SatisfiesRaoInequalities d`, Equation 2). -/
theorem hasConnectedKFactor_iff_satisfiesRaoInequalities {n k : ℕ} {d : Fin n → ℕ}
    (hn : 0 < n) (hant : Antitone d) (hk : 2 ≤ k) (hfac : IsKFactorableSequence d k) :
    HasConnectedKFactor d k ↔ SatisfiesRaoInequalities d :=
  ⟨HasConnectedKFactor.satisfiesRaoInequalities,
   hasConnectedKFactor_of_satisfiesRaoInequalities hn hant hk hfac⟩

/-! ### 2. Equality-Domination Companion to Theorem 4 -/

/-- **Equality-domination companion to Theorem 4**:
If `G` realizes `d`, `F` is a $k$-factor of `G` consisting of two connected components `C₁` and
`C₂`, and `d` does not satisfy the Rao–Rao inequalities (2), then either $C_1 \to C_2$ or
$C_2 \to C_1$. -/
theorem rao_rao_two_component_domination_of_not_rao {n k : ℕ} {G F : SimpleGraph (Fin n)}
    {d : Fin n → ℕ} {C₁ C₂ : Finset (Fin n)} (hG : IsRealization G d)
    (hF : IsTwoComponentKFactor G F k C₁ C₂) (hnot : ¬ SatisfiesRaoInequalities d) :
    ComponentDominates G C₁ C₂ ∨ ComponentDominates G C₂ C₁ := by
  classical
  rcases hF with ⟨hFk, _, _, hdisjC, hunionC, _, hconnC₁, hconnC₂⟩
  rw [satisfiesRaoInequalities_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨s, hs, h2s, hs_not⟩
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hdom := hG.of_not_raoInequalityAt hs h2s hs_not
  obtain ⟨hA₁_sub, hA₂_adj, hFprop⟩ := hdom
  obtain ⟨_, _, hclosed, _⟩ := hFprop k F hFk
  have hdisjA : Disjoint A₁ A₂ := (disjoint_filter_lt_filter_sub_le (by omega)).symm
  have hcardA₁ : #A₁ = s := card_filter_sub_le_val (by omega)
  have hcardA₂ : #A₂ = s := card_filter_val_lt (by omega)
  have hneA₁ : A₁.Nonempty :=
    ⟨⟨n - s, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩
  have hneA₂ : A₂.Nonempty :=
    ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩
  have hdom_of_eq : ∀ {D₁ D₂ : Finset (Fin n)},
      D₁ = A₁ ∪ A₂ → D₂ ⊆ (A₁ ∪ A₂)ᶜ → ComponentDominates G D₁ D₂ := by
    intro D₁ D₂ hD₁ hD₂
    refine ⟨A₁, A₂, hneA₁, hneA₂, hdisjA, hD₁, by rw [hcardA₁, hcardA₂], ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      exact Finset.disjoint_left.mp hdisjA hv (hA₁_sub u hu ((G.mem_neighborFinset u v).mpr huv))
    · intro u hu v hv huv
      have hv_not : v ∉ A₁ ∪ A₂ := mem_compl.mp (hD₂ hv)
      exact hv_not (mem_union_right _ (hA₁_sub u hu ((G.mem_neighborFinset u v).mpr huv)))
    · intro u hu v hv huv
      exact hA₂_adj u hu v (Finset.disjoint_right.mp hdisjA hv) huv.symm
    · intro u hu v hv
      have hv_not : v ∉ A₁ ∪ A₂ := mem_compl.mp (hD₂ hv)
      have hvA₁ : v ∉ A₁ := fun h ↦ hv_not (mem_union_left _ h)
      have hvA₂ : v ∉ A₂ := fun h ↦ hv_not (mem_union_right _ h)
      exact hA₂_adj u hu v hvA₁ fun hvu ↦ hvA₂ (hvu ▸ hu)
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨s, by omega⟩
  have hu₀S : u₀ ∈ A₁ ∪ A₂ :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by dsimp [u₀]; omega⟩)
  have hv₀S : v₀ ∉ A₁ ∪ A₂ := by
    simp only [A₁, A₂, v₀, mem_union, mem_filter, mem_univ, true_and, not_or]
    omega
  have hbranch : ∀ {D₁ D₂ : Finset (Fin n)}, D₁ ∪ D₂ = univ →
      (∀ u ∈ D₁, ∀ v ∈ D₁, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ D₁) →
      (∀ u ∈ D₂, ∀ v ∈ D₂, ∃ p : F.Walk u v, ∀ z ∈ p.support, z ∈ D₂) →
      u₀ ∈ D₁ → ComponentDominates G D₁ D₂ := by
    intro D₁ D₂ hunionD hconnD₁ hconnD₂ hu₀D₁
    have hD₁_sub : D₁ ⊆ A₁ ∪ A₂ := fun x hx ↦
      let ⟨p, _⟩ := hconnD₁ u₀ hu₀D₁ x hx; Walk.snd_mem_of_closed hclosed p hu₀S
    have hD₂_disj : D₂ ⊆ (A₁ ∪ A₂)ᶜ := fun y hy ↦ mem_compl.mpr fun hyS ↦
      have hD₂_sub : D₂ ⊆ A₁ ∪ A₂ := fun z hz ↦
        let ⟨p, _⟩ := hconnD₂ y hy z hz; Walk.snd_mem_of_closed hclosed p hyS
      hv₀S ((hunionD ▸ union_subset hD₁_sub hD₂_sub) (mem_univ v₀))
    have hD₁_eq : D₁ = A₁ ∪ A₂ := Subset.antisymm hD₁_sub fun x hx ↦
      (mem_union.mp (hunionD.symm ▸ mem_univ x)).resolve_right fun hx2 ↦
        (mem_compl.mp (hD₂_disj hx2)) hx
    exact hdom_of_eq hD₁_eq hD₂_disj
  rcases mem_union.mp (hunionC.symm ▸ mem_univ u₀) with hu₀C₁ | hu₀C₂
  · exact Or.inl (hbranch hunionC hconnC₁ hconnC₂ hu₀C₁)
  · exact Or.inr (hbranch (union_comm C₁ C₂ ▸ hunionC) hconnC₂ hconnC₁ hu₀C₂)

/-- **Converse domination obstruction to Equation (2)**: If `G` realizes `d`, `C₁` and `C₂`
partition `Fin n`, and `C₁` dominates `C₂` via the suffix `A₁ = {i | n - s ≤ i.val}` and prefix
`A₂ = {i | i.val < s}` (`1 ≤ s`, `2 * s < n`), then `¬ RaoInequalityAt d s` and `d` has no
connected $k$-factor. -/
theorem not_raoInequalityAt_of_componentDominates_prefix_suffix {n s k : ℕ}
    {G : SimpleGraph (Fin n)} {d : Fin n → ℕ} {C₁ C₂ : Finset (Fin n)}
    (hG : IsRealization G d) (hs : 1 ≤ s) (h2s : 2 * s < n)
    (hunion : C₁ ∪ C₂ = univ) (hdisj : Disjoint C₁ C₂)
    (hC₁ : C₁ = univ.filter (fun i : Fin n ↦ n - s ≤ i.val) ∪
      univ.filter (fun i : Fin n ↦ i.val < s))
    (hA₁_indep : ∀ u ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val),
      ∀ v ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val), ¬ G.Adj u v)
    (hA₁_C₂ : ∀ u ∈ univ.filter (fun i : Fin n ↦ n - s ≤ i.val), ∀ v ∈ C₂, ¬ G.Adj u v)
    (hA₂_clique : ∀ u ∈ univ.filter (fun i : Fin n ↦ i.val < s),
      ∀ v ∈ univ.filter (fun i : Fin n ↦ i.val < s), u ≠ v → G.Adj u v)
    (hA₂_C₂ : ∀ u ∈ univ.filter (fun i : Fin n ↦ i.val < s), ∀ v ∈ C₂, G.Adj u v) :
    ¬ RaoInequalityAt d s ∧ ¬ HasConnectedKFactor d k := by
  classical
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hC₂_iff : ∀ v : Fin n, v ∈ C₂ ↔ v ∉ C₁ := fun v ↦ by
    have hv_univ : v ∈ C₁ ∪ C₂ := hunion.symm ▸ mem_univ v
    have hd : v ∈ C₁ → v ∉ C₂ := fun hv ↦ Finset.disjoint_left.mp hdisj hv
    rw [mem_union] at hv_univ; tauto
  have hdeg := (isRealization_iff_degree G d).mp hG
  have hdisjA : Disjoint A₂ A₁ := disjoint_filter_lt_filter_sub_le (by omega)
  have hcardA₂ : #A₂ = s := card_filter_val_lt (by omega)
  have hsplit : ∀ u ∈ A₂, d u = #(G.neighborFinset u \ A₁) + #(G.neighborFinset u ∩ A₁) :=
    fun u _ ↦ by rw [← hdeg u, ← G.card_neighborFinset_eq_degree, card_sdiff_add_card_inter]
  have hsdiff_eq : ∀ u ∈ A₂, #(G.neighborFinset u \ A₁) = n - s - 1 := by
    intro u hu
    obtain ⟨hsub, hcard⟩ :=
      neighborFinset_sdiff_subset_compl_insert G (by omega) (Finset.disjoint_left.mp hdisjA hu)
    have hsup : (insert u A₁)ᶜ ⊆ G.neighborFinset u \ A₁ := by
      intro v hv
      rw [mem_compl, mem_insert, not_or] at hv
      rw [mem_sdiff, mem_neighborFinset]
      refine ⟨?_, hv.2⟩
      by_cases hvC₁ : v ∈ C₁
      · rw [hC₁, mem_union] at hvC₁
        exact hvC₁.elim (fun hv1 ↦ False.elim (hv.2 hv1))
          (fun hv2 ↦ hA₂_clique u hu v hv2 (Ne.symm hv.1))
      · exact hA₂_C₂ u hu v ((hC₂_iff v).mpr hvC₁)
    rw [Subset.antisymm hsub hsup, hcard]
  have hinter_eq : ∀ w ∈ A₁, #(G.neighborFinset w ∩ A₂) = d w := by
    intro w hw
    rw [← hdeg w, ← G.card_neighborFinset_eq_degree]
    refine congrArg Finset.card (inter_eq_left.mpr fun v hv ↦ ?_)
    rw [mem_neighborFinset] at hv
    by_cases hvC₁ : v ∈ C₁
    · rw [hC₁, mem_union] at hvC₁
      exact hvC₁.elim (fun hv1 ↦ False.elim (hA₁_indep w hw v hv1 hv)) id
    · exact False.elim (hA₁_C₂ w hw v ((hC₂_iff v).mpr hvC₁) hv)
  have hnot_rao : ¬ RaoInequalityAt d s := by
    rw [raoInequalityAt_def, sum_congr rfl hsplit, sum_add_distrib,
      sum_congr rfl hsdiff_eq, sum_const, smul_eq_mul, hcardA₂,
      sum_card_neighborFinset_inter_eq G A₂ A₁, sum_congr rfl hinter_eq]
    exact lt_irrefl _
  exact ⟨hnot_rao, not_hasConnectedKFactor_of_not_raoInequalityAt hs h2s hnot_rao⟩

/-! ### 3. Subsection 2.1: Sufficient Bounds and Algorithm 2 Parity Completion -/

/-- **Subsection 2.1 Sufficient Condition (`arXiv:2410.18999v1`, lines 167–172)**:
If `d : Fin n → ℕ` belongs to the Zverovich–Zverovich class $K(a, b)$ (`InClassK a b d`) and
$(a - b) n < 2 (n - 2)$, then `d` satisfies all Rao–Rao inequalities (Equation 2). -/
theorem satisfiesRaoInequalities_of_inClassK_of_bound {a b n : ℕ} {d : Fin n → ℕ}
    (hd : InClassK a b d) (hbound : (a - b) * n < 2 * (n - 2)) :
    SatisfiesRaoInequalities d := by
  rcases hd with ⟨_, hba, _, hbounds⟩
  intro s hs h2s
  rw [raoInequalityAt_def]
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hcardA₂ : #A₂ = s := card_filter_val_lt (by omega)
  have hcardA₁ : #A₁ = s := card_filter_sub_le_val (by omega)
  have hsumA₂ : ∑ i ∈ A₂, d i ≤ s * a := by
    calc
      ∑ i ∈ A₂, d i ≤ ∑ _i ∈ A₂, a := sum_le_sum fun i _ ↦ (hbounds i).2
      _ = s * a := by rw [sum_const, smul_eq_mul, hcardA₂]
  have hsumA₁ : s * b ≤ ∑ i ∈ A₁, d i := by
    calc
      s * b = ∑ _i ∈ A₁, b := by rw [sum_const, smul_eq_mul, hcardA₁]
      _ ≤ ∑ i ∈ A₁, d i := sum_le_sum fun i _ ↦ (hbounds i).1
  have h2sa : 2 * (s * (a - b)) ≤ (a - b) * n := by
    calc
      2 * (s * (a - b)) = (a - b) * (2 * s) := by ring
      _ ≤ (a - b) * n := Nat.mul_le_mul_left (a - b) (by omega)
  have hns_le : n - 2 ≤ s * (n - s - 1) := by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · omega
    · exact le_trans (by omega : n - 2 ≤ 2 * (n - s - 1)) (Nat.mul_le_mul_right _ hs2)
  have hsplit : s * a = s * (a - b) + s * b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hba]
  omega

/-- Rational formulation of the Subsection 2.1 sufficient bound $((a - b) n) / 2 < n - 2$ when
$a < b + 2$ ($a - b < 2$, as in Example 2 with $a = 6, b = 5$):
$((a - b) n) / 2 < n - 2 \iff 4 / (2 + b - a) < n$. -/
theorem rat_bound_iff_gt_div_of_sub_lt_two {a b n : ℕ} (hab : a < b + 2) :
    ((a : ℚ) - b) * (n : ℚ) / 2 < (n : ℚ) - 2 ↔
      (4 : ℚ) / (2 + (b : ℚ) - a) < (n : ℚ) := by
  have hpos : (0 : ℚ) < 2 + (b : ℚ) - a := by
    have : (a : ℚ) < (b : ℚ) + 2 := by exact_mod_cast hab
    linarith
  rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2), div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- When $a - b > 2$ ($b + 2 < a$, as in Example 1 with $a = 10, b = 3$) and $n > 0$, the
denominator $2 + b - a$ is negative, so $4 / (2 + b - a) < n$ holds trivially while
$((a - b) n) / 2 < n - 2$ is false. -/
theorem rat_div_lt_and_not_rat_bound_of_two_lt_sub {a b n : ℕ} (hab : b + 2 < a) (hn : 0 < n) :
    (4 : ℚ) / (2 + (b : ℚ) - a) < (n : ℚ) ∧
      ¬ (((a : ℚ) - b) * (n : ℚ) / 2 < (n : ℚ) - 2) := by
  have hneg : 2 + (b : ℚ) - a < 0 := by
    have : (b : ℚ) + 2 < (a : ℚ) := by exact_mod_cast hab
    linarith
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  refine ⟨lt_trans (div_neg_of_pos_of_neg (by norm_num) hneg) hn_pos, not_lt.mpr ?_⟩
  have hdiff : (2 : ℚ) ≤ (a : ℚ) - b := by
    have : (b : ℚ) + 2 ≤ (a : ℚ) := by exact_mod_cast le_of_lt hab
    linarith
  have := mul_le_mul_of_nonneg_right hdiff (le_of_lt hn_pos)
  linarith

/-- **Algorithm 1 Soundness (`arXiv:2410.18999v1`, Section 2, lines 133–146)**:
Any sequence `d : Fin n → ℕ` returned by Algorithm 1 (satisfying Theorem 3 in $K(a, b)$ with
`2 ≤ k`, `∀ i, k ≤ d i`, `d - k` graphical, and Equation (2)) admits a connected $k$-factor. -/
theorem algorithm1_soundness {a b n k : ℕ} {d : Fin n → ℕ}
    (hd : InClassK a b d) (heven : Even (∑ i : Fin n, d i))
    (hlen : zverovichLength a b ≤ (n : ℚ)) (hk : 2 ≤ k)
    (hkd : ∀ i : Fin n, k ≤ d i) (hsub : SimpleGraph.IsGraphical (fun i ↦ d i - k))
    (hrao : SatisfiesRaoInequalities d) : HasConnectedKFactor d k := by
  have hG : SimpleGraph.IsGraphical d := zverovich_zverovich_isGraphical hd heven hlen
  have hfac : IsKFactorableSequence d k :=
    (isKFactorableSequence_iff_isGraphical_sub hG).mpr ⟨hkd, hsub⟩
  have hn : 0 < n := by
    have h4bn := (zverovichLength_le_iff hd.1).mp hlen
    have hpos : 0 < (a + b + 1) ^ 2 := by positivity
    nlinarith
  exact hasConnectedKFactor_of_satisfiesRaoInequalities hn hd.2.2.1 hk hfac hrao

/-- Any sequence `d ∈ K(a, b)` meeting the Zverovich–Zverovich threshold `zverovichLength a b ≤ n`
already satisfies all Rao–Rao inequalities (Equation 2), since
$(a + b + 1)^2 - 4b(2(a - b) + 1) = (a - 3b)^2 + 2(a - b) + 1 > 0$. -/
theorem satisfiesRaoInequalities_of_inClassK_of_zverovichLength {a b n : ℕ} {d : Fin n → ℕ}
    (hd : InClassK a b d) (hlen : zverovichLength a b ≤ (n : ℚ)) :
    SatisfiesRaoInequalities d := by
  rcases hd with ⟨hb, hba, _, hbounds⟩
  have h4bn : (a + b + 1) ^ 2 ≤ 4 * b * n := (zverovichLength_le_iff hb).mp hlen
  have hgap : 2 * (a - b) + 1 < n := by
    have hstrict : 4 * b * (2 * (a - b) + 1) < (a + b + 1) ^ 2 := by
      rw [← Int.ofNat_lt]
      have hsub_cast : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := Int.ofNat_sub hba
      push_cast [hsub_cast]
      have hident : ((a : ℤ) + (b : ℤ) + 1) ^ 2 -
          4 * (b : ℤ) * (2 * ((a : ℤ) - (b : ℤ)) + 1) =
          ((a : ℤ) - 3 * (b : ℤ)) ^ 2 + 2 * ((a : ℤ) - (b : ℤ)) + 1 := by ring
      have hsq : 0 ≤ ((a : ℤ) - 3 * (b : ℤ)) ^ 2 := sq_nonneg _
      have hba_z : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
      linarith
    have hlt : 4 * b * (2 * (a - b) + 1) < 4 * b * n := lt_of_lt_of_le hstrict h4bn
    exact Nat.lt_of_mul_lt_mul_left hlt
  intro s hs h2s
  rw [raoInequalityAt_def]
  set A₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < s)
  set A₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ n - s ≤ i.val)
  have hsumA₂ : ∑ i ∈ A₂, d i ≤ s * a := by
    calc ∑ i ∈ A₂, d i ≤ ∑ _i ∈ A₂, a := sum_le_sum fun i _ ↦ (hbounds i).2
      _ = s * a := by rw [sum_const, smul_eq_mul, card_filter_val_lt (by omega)]
  have hsumA₁ : s * b ≤ ∑ i ∈ A₁, d i := by
    calc s * b = ∑ _i ∈ A₁, b := by rw [sum_const, smul_eq_mul, card_filter_sub_le_val (by omega)]
      _ ≤ ∑ i ∈ A₁, d i := sum_le_sum fun i _ ↦ (hbounds i).1
  have ha_lt : a < n - s - 1 + b := by omega
  have hmul : s * a < s * (n - s - 1) + s * b := by
    rw [← Nat.mul_add]
    exact Nat.mul_lt_mul_of_pos_left ha_lt (by omega)
  omega

/-- **Algorithm 2 Soundness (`arXiv:2410.18999v1`, Subsection 2.1, lines 174–203)**:
Under the repaired bound `a < b + 2` with `n > max (4 / (2 + b - a)) (zverovichLength a b)`, any
even-sum sequence `d ∈ K(a, b)` whose reduced sequence `d - k` (`2 ≤ k ≤ b`) is graphical admits
a connected $k$-factor. -/
theorem algorithm2_soundness {a b n k : ℕ} {d : Fin n → ℕ}
    (hd : InClassK a b d) (hab : a < b + 2) (heven : Even (∑ i : Fin n, d i))
    (hn1 : (4 : ℚ) / (2 + (b : ℚ) - a) < (n : ℚ))
    (hn2 : zverovichLength a b ≤ (n : ℚ))
    (hk : 2 ≤ k) (hkb : k ≤ b) (hsub : SimpleGraph.IsGraphical (fun i ↦ d i - k)) :
    HasConnectedKFactor d k := by
  have hrat := (rat_bound_iff_gt_div_of_sub_lt_two hab).mpr hn1
  have hnat : (a - b) * n < 2 * (n - 2) := by
    have hq : ((a : ℚ) - b) * (n : ℚ) < 2 * ((n : ℚ) - 2) := by linarith
    have hn_ge2 : 2 ≤ n := by
      have h4bn := (zverovichLength_le_iff hd.1).mp hn2
      have hba := hd.2.1
      nlinarith
    have hsub1 : ((a - b : ℕ) : ℚ) = (a : ℚ) - b := Nat.cast_sub hd.2.1
    have hsub2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub hn_ge2
    exact_mod_cast (by rwa [← hsub1, ← hsub2] at hq :
      ((a - b : ℕ) : ℚ) * (n : ℚ) < 2 * ((n - 2 : ℕ) : ℚ))
  exact algorithm1_soundness hd heven hn2 hk (fun i ↦ le_trans hkb (hd.2.2.2 i).1) hsub
    (satisfiesRaoInequalities_of_inClassK_of_bound hd hnat)

/-- **Subsection 2.1 General `(3, ..., 3, 2, ..., 2)` Family (`arXiv:2410.18999v1`,
lines 238–244)**:
The sequence of length `2 * m + r` consisting of an even number `2 * m` of `3`'s followed by `r`
entries equal to `2`. -/
def threeTwoSeq (m r : ℕ) : Fin (2 * m + r) → ℕ :=
  fun i ↦ if i.val < 2 * m then 3 else 2

/-- **Subsection 2.1 Packing and Connected 2-Factor Construction (lines 238–244)**:
Whenever `4 ≤ 2 * m + r`, `threeTwoSeq m r` admits an explicit packing of `threeTwoSeq m r - 2`
(a matching of `m` edges on the `2 * m` vertices of degree 3) with a Hamiltonian cycle
`(2, ..., 2)`, giving both `ArePackable` and `HasConnectedKFactor _ 2`. -/
theorem arePackable_and_hasConnectedKFactor_threeTwoSeq {m r : ℕ}
    (hn : 4 ≤ 2 * m + r) :
    ArePackable (fun i ↦ threeTwoSeq m r i - 2) (fun _ ↦ 2) ∧
      HasConnectedKFactor (threeTwoSeq m r) 2 := by
  let N := 2 * m + r
  classical
  -- Pull back the standard cycle `C_N` by a permutation placing matched pairs at non-adjacent
  -- positions along the cycle.
  let cycStd : SimpleGraph (Fin N) :=
    { Adj := fun u v ↦ (u.val + 1) % N = v.val ∨ (v.val + 1) % N = u.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        have := u.isLt
        rcases h with h | h <;>
        · by_cases h1 : u.val + 1 < N
          · rw [Nat.mod_eq_of_lt h1] at h; omega
          · rw [show u.val + 1 = N by omega, Nat.mod_self] at h; omega⟩ }
  have hcyc_deg : ∀ u : Fin N, (cycStd.neighborSet u).ncard = 2 := by
    intro u
    let p : Fin N := ⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    let q : Fin N := ⟨(u.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
    have hpq : p ≠ q := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [p, q] at hv
      have hu := u.isLt
      by_cases h0 : u.val = 0
      · rw [h0] at hv; simp [Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hv; omega
      · by_cases h1 : u.val + 1 = N
        · rw [h1, Nat.mod_self] at hv
          have : (u.val + N - 1) % N = u.val - 1 := by
            rw [show u.val + N - 1 = (u.val - 1) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < N)] at hv
          have : (u.val + N - 1) % N = u.val - 1 := by
            rw [show u.val + N - 1 = (u.val - 1) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [this] at hv; omega
    have hset : cycStd.neighborSet u = {p, q} := by
      ext v
      simp only [mem_neighborSet, cycStd, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
        p, q]
      have hu := u.isLt; have hv := v.isLt
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · right
          by_cases hv1 : v.val + 1 < N
          · rw [Nat.mod_eq_of_lt hv1] at h
            rw [show u.val + N - 1 = v.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          · have hv_eq : v.val = N - 1 := by omega
            rw [hv_eq, show N - 1 + 1 = N by omega, Nat.mod_self] at h
            rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)]
            exact hv_eq
      · rintro (h | h)
        · exact Or.inl h.symm
        · right
          by_cases hu0 : u.val = 0
          · rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega)] at h
            rw [h, show N - 1 + 1 = N by omega, Nat.mod_self, hu0]
          · have hq_eq : (u.val + N - 1) % N = u.val - 1 := by
              rw [show u.val + N - 1 = (u.val - 1) + N by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hq_eq] at h
            rw [h, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hu]
    rw [hset, Set.ncard_pair hpq]
  have hcyc_conn : cycStd.Connected := by
    have hreach : ∀ k (hk : k < N), cycStd.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ih =>
        intro hk
        have hadj : cycStd.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
          Or.inl (Nat.mod_eq_of_lt hk)
        exact (ih (by omega)).trans hadj.reachable
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact { preconnected := fun u v ↦ (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt) }
  -- Define an involution matching on `{i | i.val < 2 * m}` and a cycle `C` disjoint from it.
  -- If `m = 1`, swap vertices `1` and `2` in `cycStd` (`Equiv.swap 1 2`) and match `{0, 1}`.
  -- If `m ≠ 1`, keep `cycStd` and match `j` with `j + m` for `0 ≤ j < m`.
  let e : Equiv.Perm (Fin N) :=
    if m = 1 then Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩ else Equiv.refl (Fin N)
  let C : SimpleGraph (Fin N) := cycStd.comap e
  have hC_deg : IsRealization C (fun _ ↦ 2) := by
    intro u
    have hset : C.neighborSet u = e.symm '' (cycStd.neighborSet (e u)) := by
      ext v
      constructor
      · intro hv
        exact ⟨e v, hv, e.symm_apply_apply v⟩
      · rintro ⟨w, hw, rfl⟩
        simpa [C] using hw
    rw [hset, Set.ncard_image_of_injective _ e.symm.injective, hcyc_deg (e u)]
  have hC_conn : C.Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine { preconnected := fun u v ↦ ?_ }
    obtain ⟨p⟩ := hcyc_conn.preconnected (e u) (e v)
    have hmap : ∀ {a b : Fin N} (q : cycStd.Walk a b), C.Reachable (e.symm a) (e.symm b) := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hadj : C.Adj (e.symm x) (e.symm y) := by simpa [C] using hxy
        exact hadj.reachable.trans ih
    simpa using hmap p
  let M : SimpleGraph (Fin N) :=
    { Adj := fun u v ↦
        (u.val < m ∧ v.val = u.val + m) ∨ (v.val < m ∧ u.val = v.val + m)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩ }
  have hM_deg : IsRealization M (fun i ↦ threeTwoSeq m r i - 2) := by
    intro u
    dsimp [threeTwoSeq]
    split_ifs with hu
    · by_cases hlt : u.val < m
      · have hset : M.neighborSet u = {⟨u.val + m, by omega⟩} := by
          ext v; simp only [mem_neighborSet, M, Set.mem_singleton_iff, Fin.ext_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
          · intro h; exact Or.inl ⟨hlt, h⟩
        rw [hset, Set.ncard_singleton]
      · have hset : M.neighborSet u = {⟨u.val - m, by omega⟩} := by
          ext v; simp only [mem_neighborSet, M, Set.mem_singleton_iff, Fin.ext_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
          · intro h; exact Or.inr ⟨by omega, by omega⟩
        rw [hset, Set.ncard_singleton]
    · have hset : M.neighborSet u = ∅ := by
        ext v; simp only [mem_neighborSet, M, Set.mem_empty_iff_false, iff_false]
        rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
      rw [hset, Set.ncard_empty]
  have hdisj : Disjoint M C := by
    rw [SimpleGraph.disjoint_left]
    intro u v hM hC
    have hMC : ∀ a b : Fin N, a.val < m → b.val = a.val + m → ¬ C.Adj a b := by
      intro a b ha hb hCab
      by_cases hm1 : m = 1
      · have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hCab' : C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          simpa [ha0, hb1] using hCab
        have he0 : e ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          simp only [e, ite_eq_left hm1]
          exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        have he1 : e ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
          simp only [e, ite_eq_left hm1, Equiv.swap_apply_left]
        change cycStd.Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) at hCab'
        rw [he0, he1] at hCab'
        dsimp [cycStd] at hCab'
        rcases hCab' with h | h
        · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < N)] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega : 2 + 1 < N)] at h; omega
      · have hm2 : 2 ≤ m := by omega
        have he_id : e = Equiv.refl (Fin N) := ite_eq_right hm1
        change cycStd.Adj (e a) (e b) at hCab
        rw [he_id] at hCab
        dsimp [cycStd] at hCab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        rcases hCab with h | h
        · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < N)] at h; omega
        · by_cases hb1 : b.val + 1 < N
          · rw [Nat.mod_eq_of_lt hb1] at h; omega
          · have hb_eq : b.val + 1 = N := by omega
            rw [hb_eq, Nat.mod_self] at h; omega
    rcases hM with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hMC u v ha hb hC
    · exact hMC v u hb ha hC.symm
  have hpack : ArePackable (fun i ↦ threeTwoSeq m r i - 2) (fun _ ↦ 2) :=
    ⟨M, C, hM_deg, hC_deg, hdisj⟩
  obtain ⟨hsup, hfac⟩ := hM_deg.sup_of_disjoint hC_deg hdisj
  have heq : (fun i ↦ threeTwoSeq m r i - 2 + 2) = threeTwoSeq m r := by
    ext i; dsimp [threeTwoSeq]; split_ifs <;> omega
  rw [heq] at hsup
  exact ⟨hpack, M ⊔ C, C, hsup, (isSeqFactor_const_iff_isKFactor _ _ 2).mp hfac, hC_conn⟩

/-- **Algorithm 2 parity-completion step (`arXiv:2410.18999v1`, lines 186–198)**:
Given the partial sum `sum` of the first `n - 1` entries in $[b, a]$, the final entry appended by
Algorithm 2 is `b` if `sum` and `b` have the same parity, and `b + 1` otherwise. -/
def algo2LastEntry (sum b : ℕ) : ℕ :=
  if Even sum ↔ Even b then b else b + 1

/-- When $b < a$, Algorithm 2's final entry lies in $[b, a]$ and makes the total sum even. -/
theorem algo2LastEntry_bounds_and_even {sum a b : ℕ} (hba : b < a) :
    b ≤ algo2LastEntry sum b ∧ algo2LastEntry sum b ≤ a ∧
      Even (sum + algo2LastEntry sum b) := by
  dsimp [algo2LastEntry]
  split_ifs with h
  · exact ⟨le_rfl, le_of_lt hba, Nat.even_add.mpr h⟩
  · refine ⟨Nat.le_succ b, hba, ?_⟩
    rw [Nat.even_add, Nat.even_add_one]; tauto

/-! ### 4. Concrete Examples: `dSix` (Figs. 1 & 4), Example 2 (Fig. 3), and Example 1 (Fig. 2) -/

/-- Decidable filter characterization of `IsRealization` for finite graph verification. -/
private theorem isRealization_iff_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : Fin n → ℕ) :
    IsRealization G d ↔ ∀ i : Fin n, #(univ.filter (fun j : Fin n ↦ G.Adj i j)) = d i := by
  rw [isRealization_iff_degree]
  refine forall_congr' fun i ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  have h : G.neighborFinset i = univ.filter (fun j : Fin n ↦ G.Adj i j) := by
    ext j; simp [mem_neighborFinset]
  rw [h]

/-- Decidable filter characterization of `SimpleGraph.IsKFactor` for finite graph verification. -/
private theorem isKFactor_iff_card_filter {n : ℕ} (G F : SimpleGraph (Fin n))
    [DecidableRel F.Adj] (k : ℕ) :
    G.IsKFactor F k ↔
      (∀ u v : Fin n, F.Adj u v → G.Adj u v) ∧
      (∀ i : Fin n, #(univ.filter (fun j : Fin n ↦ F.Adj i j)) = k) := by
  rw [isKFactor_iff_isRegularOfDegree, IsRegularOfDegree]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  rw [← F.card_neighborFinset_eq_degree]
  have h : F.neighborFinset i = univ.filter (fun j : Fin n ↦ F.Adj i j) := by
    ext j; simp [mem_neighborFinset]
  rw [h]

/-- **The sequence `dSix = ⟨3, 3, 2, 2, 2, 2⟩` (`arXiv:2410.18999v1`, Section 2, line 120)**. -/
def dSix : Fin 6 → ℕ := ![3, 3, 2, 2, 2, 2]

/-- `dSix` belongs to the Zverovich–Zverovich class $K(3, 2)$. -/
theorem inClassK_dSix : InClassK 3 2 dSix := by
  refine ⟨by decide, by decide, fun i j hij ↦ ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- `dSix = ⟨3, 3, 2, 2, 2, 2⟩` satisfies all Rao–Rao inequalities (Equation 2). -/
theorem satisfiesRaoInequalities_dSix : SatisfiesRaoInequalities dSix := by
  intro s hs1 hs2
  have hs_lt : s < 3 := by omega
  interval_cases s <;> (rw [raoInequalityAt_def]; decide)

/-- The connected 2-factor of `dSix` from Figure 1 (`arXiv:2410.18999v1`, right panel of Fig. 1):
the 6-cycle $0 - 2 - 1 - 5 - 4 - 3 - 0$. -/
def dSixFig1Factor : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 0 && v == 2) || (u == 2 && v == 0) || (u == 2 && v == 1) || (u == 1 && v == 2) ||
     (u == 1 && v == 5) || (u == 5 && v == 1) || (u == 5 && v == 4) || (u == 4 && v == 5) ||
     (u == 4 && v == 3) || (u == 3 && v == 4) || (u == 3 && v == 0) || (u == 0 && v == 3)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelDSixFig1FactorAdj : DecidableRel dSixFig1Factor.Adj :=
  fun u v ↦ by dsimp [dSixFig1Factor]; infer_instance

/-- The single-edge matching graph on `{0, 1}` realizing `dSix - 2 = ⟨1, 1, 0, 0, 0, 0⟩`
(`arXiv:2410.18999v1`, Subsection 2.1 packing construction, lines 238–248). -/
def dSixMatchingGraph : SimpleGraph (Fin 6) where
  Adj u v := ((u == 0 && v == 1) || (u == 1 && v == 0)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelDSixMatchingGraphAdj : DecidableRel dSixMatchingGraph.Adj :=
  fun u v ↦ by dsimp [dSixMatchingGraph]; infer_instance

/-- The graphic realization of `dSix` from Figure 1 (`arXiv:2410.18999v1`, left panel of Fig. 1),
obtained by superposing `dSixMatchingGraph` and `dSixFig1Factor`. -/
def dSixFig1Graph : SimpleGraph (Fin 6) := dSixMatchingGraph ⊔ dSixFig1Factor

instance instDecidableRelDSixFig1GraphAdj : DecidableRel dSixFig1Graph.Adj :=
  fun u v ↦ by dsimp [dSixFig1Graph]; infer_instance

/-- **Subsection 2.1 Packing for `dSix` (lines 238–248)**: `dSix - 2 = ⟨1, 1, 0, 0, 0, 0⟩` and
`⟨2, 2, 2, 2, 2, 2⟩` pack via `dSixMatchingGraph` and `dSixFig1Factor`. -/
theorem arePackable_dSix_sub_two :
    ArePackable (fun i : Fin 6 ↦ dSix i - 2) (fun _ : Fin 6 ↦ 2) := by
  refine ⟨dSixMatchingGraph, dSixFig1Factor, ?_, ?_, ?_⟩
  · rw [isRealization_iff_card_filter]; decide
  · rw [isRealization_iff_card_filter]; decide
  · rw [SimpleGraph.disjoint_left]; decide

/-- `dSixFig1Factor` is connected (it is a Hamiltonian 6-cycle on `Fin 6`). -/
theorem connected_dSixFig1Factor : dSixFig1Factor.Connected := by
  have h0 : dSixFig1Factor.Reachable 0 0 := Reachable.refl 0
  have h2 : dSixFig1Factor.Reachable 0 2 := Adj.reachable (by decide)
  have h1 : dSixFig1Factor.Reachable 0 1 := h2.trans (Adj.reachable (by decide))
  have h5 : dSixFig1Factor.Reachable 0 5 := h1.trans (Adj.reachable (by decide))
  have h4 : dSixFig1Factor.Reachable 0 4 := h5.trans (Adj.reachable (by decide))
  have h3 : dSixFig1Factor.Reachable 0 3 := h4.trans (Adj.reachable (by decide))
  have hall : ∀ w : Fin 6, dSixFig1Factor.Reachable 0 w := fun w ↦ by fin_cases w <;> assumption
  exact { preconnected := fun u v ↦ (hall u).symm.trans (hall v) }

/-- **Figure 1 (`arXiv:2410.18999v1`, line 121)**: `dSix` has a graphic realization with a
connected 2-factor. -/
theorem hasConnectedKFactor_dSix : HasConnectedKFactor dSix 2 := by
  refine ⟨dSixFig1Graph, dSixFig1Factor, ?_, ?_, connected_dSixFig1Factor⟩
  · rw [isRealization_iff_card_filter]; decide
  · rw [isKFactor_iff_card_filter]; decide

/-- The disconnected 2-factor of `dSix` from Figure 4 (`arXiv:2410.18999v1`, right panel of Fig. 4):
two disjoint triangles $\{0, 2, 3\}$ and $\{1, 4, 5\}$. -/
def dSixFig4Factor : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 0 && v == 2) || (u == 2 && v == 0) || (u == 2 && v == 3) || (u == 3 && v == 2) ||
     (u == 3 && v == 0) || (u == 0 && v == 3) || (u == 1 && v == 4) || (u == 4 && v == 1) ||
     (u == 4 && v == 5) || (u == 5 && v == 4) || (u == 5 && v == 1) || (u == 1 && v == 5)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelDSixFig4FactorAdj : DecidableRel dSixFig4Factor.Adj :=
  fun u v ↦ by dsimp [dSixFig4Factor]; infer_instance

/-- The graphic realization of `dSix` from Figure 4 (`arXiv:2410.18999v1`, left panel of Fig. 4). -/
def dSixFig4Graph : SimpleGraph (Fin 6) := dSixMatchingGraph ⊔ dSixFig4Factor

instance instDecidableRelDSixFig4GraphAdj : DecidableRel dSixFig4Graph.Adj :=
  fun u v ↦ by dsimp [dSixFig4Graph]; infer_instance

/-- **Figure 4 (`arXiv:2410.18999v1`, line 229)**: `dSix` also admits a graphic realization
(`dSixFig4Graph`) with a disconnected 2-factor (`dSixFig4Factor`). -/
theorem exists_disconnected_twoFactor_dSix :
    IsRealization dSixFig4Graph dSix ∧
      dSixFig4Graph.IsKFactor dSixFig4Factor 2 ∧ ¬ dSixFig4Factor.Connected := by
  refine ⟨by rw [isRealization_iff_card_filter]; decide,
    by rw [isKFactor_iff_card_filter]; decide, ?_⟩
  have hclosed : ∀ x ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ y,
      dSixFig4Factor.Adj x y → y ∈ ({0, 2, 3} : Finset (Fin 6)) := by decide
  exact not_connected_of_closed_subset hclosed (u := 0) (v := 1) (by decide) (by decide)

/-- **Example 2 (`arXiv:2410.18999v1`, Subsection 2.1, lines 205–220 & Figure 3)**:
The sequence `d = (6, 6, 6, 6, 5, 5, 5, 5)` of length $n = 8$ in $K(6, 5)$. -/
def ex2Seq : Fin 8 → ℕ := ![6, 6, 6, 6, 5, 5, 5, 5]

/-- `ex2Seq` belongs to $K(6, 5)$, satisfies `zverovichLength 6 5 ≤ 8`, satisfies the Subsection
2.1 sufficient bound `(6 - 5) * 8 < 2 * (8 - 2)`, and therefore satisfies all Rao–Rao inequalities
(Equation 2). -/
theorem inClassK_and_satisfiesRaoInequalities_ex2Seq :
    InClassK 6 5 ex2Seq ∧ zverovichLength 6 5 ≤ 8 ∧
      (6 - 5) * 8 < 2 * (8 - 2) ∧ SatisfiesRaoInequalities ex2Seq := by
  have hK : InClassK 6 5 ex2Seq := by
    refine ⟨by decide, by decide, fun i j hij ↦ ?_, by decide⟩
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hzv : zverovichLength 6 5 ≤ (8 : ℚ) := by rw [zverovichLength_def]; norm_num
  have hbd : (6 - 5) * 8 < 2 * (8 - 2) := by decide
  exact ⟨hK, hzv, hbd, satisfiesRaoInequalities_of_inClassK_of_bound hK hbd⟩

/-- The connected 2-factor of `ex2Seq` from Figure 3b (`arXiv:2410.18999v1`, right panel of Fig. 3):
the Hamiltonian 8-cycle $0 - 6 - 3 - 5 - 1 - 4 - 2 - 7 - 0$. -/
def ex2Fig3Factor : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u == 0 && v == 6) || (u == 6 && v == 0) || (u == 6 && v == 3) || (u == 3 && v == 6) ||
     (u == 3 && v == 5) || (u == 5 && v == 3) || (u == 5 && v == 1) || (u == 1 && v == 5) ||
     (u == 1 && v == 4) || (u == 4 && v == 1) || (u == 4 && v == 2) || (u == 2 && v == 4) ||
     (u == 2 && v == 7) || (u == 7 && v == 2) || (u == 7 && v == 0) || (u == 0 && v == 7)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelEx2Fig3FactorAdj : DecidableRel ex2Fig3Factor.Adj :=
  fun u v ↦ by dsimp [ex2Fig3Factor]; infer_instance

/-- The graphic realization of `ex2Seq` from Figure 3a (`arXiv:2410.18999v1`, left panel of
Fig. 3), obtained from $K_8$ by removing $\{1, 3\}, \{0, 5\}, \{2, 6\}, \{4, 6\}, \{4, 7\},
\{5, 7\}$. -/
def ex2Fig3Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u != v &&
     !((u == 1 && v == 3) || (u == 3 && v == 1) || (u == 0 && v == 5) || (u == 5 && v == 0) ||
       (u == 2 && v == 6) || (u == 6 && v == 2) || (u == 4 && v == 6) || (u == 6 && v == 4) ||
       (u == 4 && v == 7) || (u == 7 && v == 4) || (u == 5 && v == 7) || (u == 7 && v == 5))) =
      true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelEx2Fig3GraphAdj : DecidableRel ex2Fig3Graph.Adj :=
  fun u v ↦ by dsimp [ex2Fig3Graph]; infer_instance

/-- **Example 2 & Figure 3 (`arXiv:2410.18999v1`, lines 205–220)**: `ex2Seq` admits a graphic
realization (`ex2Fig3Graph`) with a connected 2-factor (`ex2Fig3Factor`). -/
theorem hasConnectedKFactor_ex2Seq : HasConnectedKFactor ex2Seq 2 := by
  have h0 : ex2Fig3Factor.Reachable 0 0 := Reachable.refl 0
  have h6 : ex2Fig3Factor.Reachable 0 6 := Adj.reachable (by decide)
  have h3 : ex2Fig3Factor.Reachable 0 3 := h6.trans (Adj.reachable (by decide))
  have h5 : ex2Fig3Factor.Reachable 0 5 := h3.trans (Adj.reachable (by decide))
  have h1 : ex2Fig3Factor.Reachable 0 1 := h5.trans (Adj.reachable (by decide))
  have h4 : ex2Fig3Factor.Reachable 0 4 := h1.trans (Adj.reachable (by decide))
  have h2 : ex2Fig3Factor.Reachable 0 2 := h4.trans (Adj.reachable (by decide))
  have h7 : ex2Fig3Factor.Reachable 0 7 := h2.trans (Adj.reachable (by decide))
  have hall : ∀ w : Fin 8, ex2Fig3Factor.Reachable 0 w := fun w ↦ by fin_cases w <;> assumption
  refine ⟨ex2Fig3Graph, ex2Fig3Factor,
    by rw [isRealization_iff_card_filter]; decide,
    by rw [isKFactor_iff_card_filter]; decide,
    { preconnected := fun u v ↦ (hall u).symm.trans (hall v) }⟩

/-- Disconnected 2-factor for `ex2Seq = (6, 6, 6, 6, 5, 5, 5, 5)` (two disjoint 4-cycles
`0-1-2-3-0` and `4-5-6-7-4`, `arXiv:2410.18999v1`, Example 2, line 208). -/
def ex2DisconnFactor : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 2 && v == 3) || (u == 3 && v == 2) || (u == 3 && v == 0) || (u == 0 && v == 3) ||
     (u == 4 && v == 5) || (u == 5 && v == 4) || (u == 5 && v == 6) || (u == 6 && v == 5) ||
     (u == 6 && v == 7) || (u == 7 && v == 6) || (u == 7 && v == 4) || (u == 4 && v == 7)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelEx2DisconnFactorAdj : DecidableRel ex2DisconnFactor.Adj :=
  fun u v ↦ by dsimp [ex2DisconnFactor]; infer_instance

/-- Realization of `ex2Seq` containing `ex2DisconnFactor`, obtained from $K_8$ by removing
$\{4, 6\}, \{5, 7\}, \{0, 4\}, \{1, 5\}, \{2, 6\}, \{3, 7\}$. -/
def ex2DisconnGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u != v &&
     !((u == 4 && v == 6) || (u == 6 && v == 4) || (u == 5 && v == 7) || (u == 7 && v == 5) ||
       (u == 0 && v == 4) || (u == 4 && v == 0) || (u == 1 && v == 5) || (u == 5 && v == 1) ||
       (u == 2 && v == 6) || (u == 6 && v == 2) || (u == 3 && v == 7) || (u == 7 && v == 3))) =
      true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelEx2DisconnGraphAdj : DecidableRel ex2DisconnGraph.Adj :=
  fun u v ↦ by dsimp [ex2DisconnGraph]; infer_instance

/-- **Example 2 Disconnected 2-Factor (`arXiv:2410.18999v1`, line 208)**: `ex2Seq` also admits a
graphic realization (`ex2DisconnGraph`) with a disconnected 2-factor (`ex2DisconnFactor`). -/
theorem exists_disconnected_twoFactor_ex2Seq :
    IsRealization ex2DisconnGraph ex2Seq ∧
      ex2DisconnGraph.IsKFactor ex2DisconnFactor 2 ∧ ¬ ex2DisconnFactor.Connected := by
  refine ⟨by rw [isRealization_iff_card_filter]; decide,
    by rw [isKFactor_iff_card_filter]; decide, ?_⟩
  have hclosed : ∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∀ y,
      ex2DisconnFactor.Adj x y → y ∈ ({0, 1, 2, 3} : Finset (Fin 8)) := by decide
  exact not_connected_of_closed_subset hclosed (u := 0) (v := 4) (by decide) (by decide)

/-- **Example 1 (`arXiv:2410.18999v1`, Section 2, lines 149–162 & Figure 2)**:
The sequence `d = (10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7, 6, 4)` of length $n = 18$
in $K(10, 3)$ produced by Algorithm 1 for $k = 3$. -/
def ex1Seq : Fin 18 → ℕ :=
  ![10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7, 6, 4]

/-- `ex1Seq` belongs to $K(10, 3)$, satisfies `zverovichLength 10 3 ≤ 18`, has even degree sum,
satisfies all Erdős–Gallai inequalities for both `ex1Seq` and `ex1Seq - 3`, and satisfies all
Rao–Rao inequalities (Equation 2). -/
theorem inClassK_and_satisfiesRaoInequalities_ex1Seq :
    InClassK 10 3 ex1Seq ∧ zverovichLength 10 3 ≤ 18 ∧
      Even (∑ i : Fin 18, ex1Seq i) ∧
      SatisfiesErdosGallai ex1Seq ∧
      SatisfiesErdosGallai (fun i : Fin 18 ↦ ex1Seq i - 3) ∧
      SatisfiesRaoInequalities ex1Seq := by
  refine ⟨⟨by decide, by decide, fun i j hij ↦ ?_, by decide⟩,
    by rw [zverovichLength_def]; norm_num, by decide, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · intro k hk1 hk2; interval_cases k <;> (rw [SimpleGraph.isErdosGallaiPrefix_iff]; decide)
  · intro k hk1 hk2; interval_cases k <;> (rw [SimpleGraph.isErdosGallaiPrefix_iff]; decide)
  · intro s hs1 hs2
    have hs_lt : s < 9 := by omega
    interval_cases s <;> (rw [raoInequalityAt_def]; decide)

/-- **Example 1 Connected 3-Factor (`arXiv:2410.18999v1`, Section 2, lines 149–162 & Fig. 2)**:
The 18-vertex sequence `ex1Seq = (10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 7, 6, 4)`
admits a graphic realization with a **connected 3-factor** (`HasConnectedKFactor ex1Seq 3`). -/
theorem hasConnectedKFactor_ex1Seq : HasConnectedKFactor ex1Seq 3 := by
  obtain ⟨hK, hzv, heven, _, hegi_sub, hrao⟩ := inClassK_and_satisfiesRaoInequalities_ex1Seq
  have hant_sub : Antitone (fun i : Fin 18 ↦ ex1Seq i - 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hsub : SimpleGraph.IsGraphical (fun i : Fin 18 ↦ ex1Seq i - 3) :=
    isGraphical_of_satisfiesErdosGallai hant_sub (by decide) hegi_sub
  exact algorithm1_soundness hK heven hzv (by decide) (fun i ↦ (hK.2.2.2 i).1) hsub hrao

end Papers.arxiv_2410_18999
