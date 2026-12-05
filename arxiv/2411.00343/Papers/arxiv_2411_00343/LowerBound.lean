module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Distel, Kevin Hendrey, Nikolai Karol,
   David R. Wood, Jung Hon Yip, "Treewidth 2 in the Planar Graph Product Structure Theorem",
   arXiv:2411.00343 (arXiv:2411.00343v3), https://arxiv.org/abs/2411.00343v3, DOI:
   https://doi.org/10.46298/dmtcs.14785. Original paper copyright (c) 2025 Marc Distel, Kevin
   Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2411_00343.PartitionDefs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Card

/-!
# Planar Lower Bounds for Strong Products with Trees

This module formalizes the lower-bound constructions and theorems of `arXiv:2411.00343v3`:

1. **Fan and double-fan partition forcing**:
   - Every fan $F$ on at least $c^2 + c + 1$ vertices with centre $v_1$, equipped with a
     tree-partition $\mathcal{P}$ and a partition $\mathcal{Q}$ whose pairwise intersections have
     size at most $c$, has a vertex $v_2 \neq v_1$ in a different part of $\mathcal{Q}$ than $v_1$.
   - Every double-fan $F$ on at least $8c^2 + 2c + 1$ vertices with centres $v_1, v_2$ in distinct
     parts of both a tree-partition $\mathcal{P}$ and a partition $\mathcal{Q}$ (with pairwise
     part intersections of size at most $c$) contains a $4$-clique $\{v_1, v_2, v_3, v_4\}$ whose
     vertices lie in four pairwise distinct parts of $\mathcal{Q}$.
2. **Planarity of distensions, double-fans, and fans**:
   - Every finite distension of a finite topologically planar graph is topologically planar, proved
     under standard Lean axioms via Wagner-planarity preservation under single-edge path
     attachments.
   - Consequently, every finite double-fan and every finite fan is topologically planar.
3. **Iterated distension lower-bound counterexample and main lower bounds**:
   - Explicit planar counterexample $G_c$ obtained as the iterated $t$-distension of the fan on
     $t + 1$ vertices (`t = max (8 * c ^ 2 + 2 * c - 1) 1`), forcing a $4$-clique with pairwise
     distinct $\mathcal{Q}$-parts for any tree-partition $\mathcal{P}$ and partition $\mathcal{Q}$
     with pairwise intersections of size at most $c$.
   - Whenever $G_c \subsetsim H \boxtimes T \boxtimes K_c$ for a tree $T$ and finite graph $H$, we
     have $K_4 \subsetsim H$ and $\mathrm{tw}(H) \geq 3$; in particular, no finite graph $H$ of
     treewidth at most $2$ and tree $T$ satisfy $G_c \subsetsim H \boxtimes T \boxtimes K_c$.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 1 (`main.tex:147-150`):
  - `\label{PlanarLowerBound}` (Theorem 3, `main.tex:147-150`): `planar_lower_bound`.
* Section 4 (`main.tex:250-313`):
  - Planarity of fans, double-fans, and distensions (`main.tex:250, 283, 291`):
    `IsDistension.isTopologicallyPlanar`, `IsDoubleFan.isTopologicallyPlanar`,
    `IsFan.isTopologicallyPlanar`.
  - `\label{FanTwoParts}` (Lemma 7, `main.tex:263-271`): `fan_exists_other_part`.
  - `\label{K4inWagner}` (Lemma 8, `main.tex:273-281`):
    `doubleFan_exists_four_clique_pairwise_ne_parts`.
  - `\label{planarLBCounterExample}` (Lemma 9, `main.tex:285-302`):
    `lowerBoundParam`, `lowerBoundCounterexample`, `isTopologicallyPlanar_lowerBoundCounterexample`,
    `lowerBoundCounterexample_exists_four_clique_pairwise_ne_parts`,
    `exists_planar_four_clique_pairwise_ne_parts`.
  - `\label{MainLowerBound}` (Theorem 11, `main.tex:306-309`): `main_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_00343

open SimpleGraph

/-! ### 1. Path-Removal Component Pigeonhole and Partition-Boundary Helpers -/

private def pathBlockIdx {m : ℕ} (s : Finset (Fin m)) (i : Fin m) : ℕ :=
  (s.filter (fun j ↦ j < i)).card

private theorem pathBlockIdx_le_card {m : ℕ} (s : Finset (Fin m)) (i : Fin m) :
    pathBlockIdx s i ≤ s.card :=
  Finset.card_filter_le s _

private theorem notMem_of_le_of_le_of_pathBlockIdx_eq {m : ℕ} {s : Finset (Fin m)}
    {i₁ i₂ j : Fin m} (hi₁ : i₁ ∉ s) (heq : pathBlockIdx s i₁ = pathBlockIdx s i₂)
    (hj₁ : i₁ ≤ j) (hj₂ : j < i₂) : j ∉ s := by
  intro hjs
  rcases eq_or_lt_of_le hj₁ with rfl | hlt
  · exact hi₁ hjs
  · have hsub : s.filter (fun x ↦ x < i₁) ⊂ s.filter (fun x ↦ x < i₂) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun hcongr ↦ ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 (lt_trans hlt hj₂)⟩
      · have hjmem : j ∈ s.filter (fun x ↦ x < i₂) := Finset.mem_filter.mpr ⟨hjs, hj₂⟩
        rw [← hcongr, Finset.mem_filter] at hjmem
        exact not_lt_of_ge (le_of_lt hlt) hjmem.2
    exact absurd heq (ne_of_lt (Finset.card_lt_card hsub))

private theorem pathGraph_induce_reachable_of_interval_subset {m : ℕ} {K : Set (Fin m)}
    {a b : K} (hab : a.1.val ≤ b.1.val)
    (hint : ∀ i : Fin m, a.1 ≤ i → i ≤ b.1 → i ∈ K) :
    ((pathGraph m).induce K).Reachable a b := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1.val = a.1.val + d := ⟨b.1.val - a.1.val, by omega⟩
  induction d generalizing b with
  | zero =>
    have heq : a = b := Subtype.ext (Fin.ext (by omega))
    exact heq ▸ Reachable.refl a
  | succ d ih =>
    have hlt_m : a.1.val + d < m := by
      have := b.1.isLt
      omega
    let c_fin : Fin m := ⟨a.1.val + d, hlt_m⟩
    have hc_val : c_fin.val = a.1.val + d := rfl
    have hcK : c_fin ∈ K :=
      hint c_fin (Fin.le_def.mpr (by rw [hc_val]; omega))
        (Fin.le_def.mpr (by rw [hc_val]; omega))
    let c : K := ⟨c_fin, hcK⟩
    have hac : ((pathGraph m).induce K).Reachable a c :=
      ih (b := c) (by change a.1.val ≤ a.1.val + d; omega)
        (fun i hia hic ↦ hint i hia (le_trans hic (Fin.le_def.mpr (by rw [hc_val]; omega))))
        rfl
    have hcb : ((pathGraph m).induce K).Adj c b := by
      change (pathGraph m).Adj c_fin b.1
      rw [pathGraph_adj]
      exact Or.inl (by rw [hc_val]; omega)
    exact hac.trans hcb.reachable

private theorem iso_connected {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (ψ : G₁ ≃g G₂) (h : G₁.Connected) : G₂.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ?_ }
  · obtain ⟨p⟩ := h.preconnected (ψ.symm u) (ψ.symm v)
    have hp : G₂.Reachable (ψ (ψ.symm u)) (ψ (ψ.symm v)) := ⟨p.map ψ.toHom⟩
    rwa [ψ.apply_symm_apply, ψ.apply_symm_apply] at hp
  · obtain ⟨x₀⟩ := h.nonempty
    exact ⟨ψ x₀⟩

private theorem exists_connected_subset_pathGraph_compl {m k d : ℕ} {S : Set (Fin m)}
    (hS : S.ncard ≤ k) (hm : k + (k + 1) * d < m) :
    ∃ K : Set (Fin m), K ⊆ Sᶜ ∧ ((pathGraph m).induce K).Connected ∧ d + 1 ≤ K.ncard := by
  classical
  let s : Finset (Fin m) := S.toFinset
  have hs_card : s.card ≤ k := by rwa [Set.ncard_eq_toFinset_card'] at hS
  let rem : Finset (Fin m) := Finset.univ \ s
  have hrem_card : (k + 1) * d < rem.card := by
    have hcard_rem : rem.card = m - s.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
    omega
  let f : Fin m → Fin (k + 1) := fun i ↦
    ⟨pathBlockIdx s i, Nat.lt_succ_of_le ((pathBlockIdx_le_card s i).trans hs_card)⟩
  have hmul : (Finset.univ : Finset (Fin (k + 1))).card * d < rem.card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hrem_card
  obtain ⟨b, _, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun _ _ ↦ Finset.mem_univ _) hmul
  let F : Finset (Fin m) := rem.filter (fun i ↦ f i = b)
  let K : Set (Fin m) := (F : Set (Fin m))
  have hK_sub : K ⊆ Sᶜ := fun i hi ↦ by
    simpa [s] using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
  have hK_card : d + 1 ≤ K.ncard := by rw [Set.ncard_coe_finset]; exact Nat.succ_le_of_lt hfib
  have hK_nonempty : Nonempty K :=
    let ⟨x, hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hfib); ⟨⟨x, hx⟩⟩
  have hK_pre : ((pathGraph m).induce K).Preconnected := by
    intro u v
    have huf : pathBlockIdx s u.1 = b.val := congrArg Fin.val (Finset.mem_filter.mp u.2).2
    have hvf : pathBlockIdx s v.1 = b.val := congrArg Fin.val (Finset.mem_filter.mp v.2).2
    have huns : u.1 ∉ s := (Finset.mem_sdiff.mp (Finset.mem_filter.mp u.2).1).2
    have hvns : v.1 ∉ s := (Finset.mem_sdiff.mp (Finset.mem_filter.mp v.2).1).2
    have hint_le : ∀ {x y : K}, x.1.val ≤ y.1.val → x.1 ∉ s → y.1 ∉ s →
        pathBlockIdx s x.1 = pathBlockIdx s y.1 → ((pathGraph m).induce K).Reachable x y := by
      intro x y hxy hxns _ hblk
      refine pathGraph_induce_reachable_of_interval_subset hxy (fun i hxi hiy ↦ ?_)
      rcases eq_or_lt_of_le hiy with rfl | hlt_iy
      · exact y.2
      · have hins : i ∉ s := notMem_of_le_of_le_of_pathBlockIdx_eq hxns hblk hxi hlt_iy
        have hblk_xi : pathBlockIdx s x.1 = pathBlockIdx s i := le_antisymm
          (Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hxi⟩)
          (Finset.card_le_card fun z hz ↦ by
            obtain ⟨hzs, hzi⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzs, by_contra fun hzx ↦
              notMem_of_le_of_le_of_pathBlockIdx_eq hxns hblk (not_lt.mp hzx)
                (lt_trans hzi hlt_iy) hzs⟩)
        have hfi : f i = b := (Fin.ext hblk_xi.symm).trans (Finset.mem_filter.mp x.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hins⟩, hfi⟩
    rcases le_total u.1.val v.1.val with huv | hvu
    · exact hint_le huv huns hvns (huf.trans hvf.symm)
    · exact (hint_le hvu hvns huns (hvf.trans huf.symm)).symm
  exact ⟨K, hK_sub, { preconnected := hK_pre, nonempty := hK_nonempty }, hK_card⟩

private noncomputable def embeddingInduceImageIso {U W : Type*} {G₁ : SimpleGraph U}
    {G₂ : SimpleGraph W} (e : G₁ ↪g G₂) (S : Set U) :
    G₁.induce S ≃g G₂.induce (e '' S) where
  toEquiv := Equiv.Set.image e S e.injective
  map_rel_iff' := e.map_adj_iff

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (B : Set V)
    (K : Set ↥B) : (G.induce B).induce K ≃g G.induce (Subtype.val '' K) :=
  embeddingInduceImageIso (Embedding.induce B) K

private theorem exists_connected_subset_isPathGraph_compl {W : Type*} {B : SimpleGraph W}
    (hB : B.IsPathGraph) {k d : ℕ} {S : Set W}
    (hS : S.ncard ≤ k) (hW : k + (k + 1) * d < Nat.card W) :
    ∃ K : Set W, K ⊆ Sᶜ ∧ (B.induce K).Connected ∧ d + 1 ≤ K.ncard := by
  obtain ⟨m, _, ⟨e⟩⟩ := isPathGraph_iff.mp hB
  have hm_eq : Nat.card W = m := by simpa using Nat.card_congr e.toEquiv
  rw [hm_eq] at hW
  have hS'_card : (e '' S).ncard ≤ k := by rwa [Set.ncard_image_of_injective S e.injective]
  obtain ⟨K', hK'_sub, hK'_conn, hK'_card⟩ :=
    exists_connected_subset_pathGraph_compl hS'_card hW
  refine ⟨e.symm '' K', ?_,
    iso_connected (embeddingInduceImageIso e.symm.toEmbedding K') hK'_conn, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ hmemS; exact hK'_sub hi ⟨e.symm i, hmemS, e.apply_symm_apply i⟩
  · rwa [Set.ncard_image_of_injective K' e.symm.injective]

private theorem exists_adj_ne_partOf_of_connected_induce {V : Type*} [Finite V]
    {G : SimpleGraph V} {K : Set V} (hconn : (G.induce K).Connected)
    {QQ : Set (Set V)} (hQQ : Setoid.IsPartition QQ) {r : ℕ}
    (hK : r + 1 ≤ K.ncard) (hinter : ∀ Q ∈ QQ, (K ∩ Q).ncard ≤ r) :
    ∃ u ∈ K, ∃ v ∈ K, G.Adj u v ∧ partOf hQQ u ≠ partOf hQQ v := by
  by_contra hno; push Not at hno
  obtain ⟨u₀⟩ := hconn.nonempty
  have hsame : ∀ x : K, partOf hQQ x.1 = partOf hQQ u₀.1 := fun x ↦ by
    obtain ⟨p⟩ := hconn.preconnected x u₀
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih => exact (hno a.1 a.2 b.1 b.2 hab).trans ih
  have hle : K.ncard ≤ (K ∩ partOf hQQ u₀.1).ncard :=
    Set.ncard_le_ncard (fun w hw ↦ ⟨hw, (partOf_eq_iff_mem hQQ).mp (hsame ⟨w, hw⟩)⟩)
      (Set.toFinite _)
  have hle_r := hinter (partOf hQQ u₀.1) (partOf_mem hQQ u₀.1)
  omega

private theorem isClique_four_of_adj {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ v₄ : V}
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h14 : G.Adj v₁ v₄)
    (h23 : G.Adj v₂ v₃) (h24 : G.Adj v₂ v₄) (h34 : G.Adj v₃ v₄) :
    G.IsClique ({v₁, v₂, v₃, v₄} : Set V) := by
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact h12
  · exact h13
  · exact h14
  · exact h12.symm
  · exact (hab rfl).elim
  · exact h23
  · exact h24
  · exact h13.symm
  · exact h23.symm
  · exact (hab rfl).elim
  · exact h34
  · exact h14.symm
  · exact h24.symm
  · exact h34.symm
  · exact (hab rfl).elim

/-! ### 2. Fan Partition Forcing -/

/-- For any `c : ℕ`, if `F` is a fan on at least `c ^ 2 + c + 1` vertices with centre `v₁`, `PP`
is a tree-partition of `F`, `QQ` is a partition of `F`, and `|P ∩ Q| ≤ c` for all `P ∈ PP` and
`Q ∈ QQ`, then there exists `v₂ ≠ v₁` in `V(F)` with `partOf hQQ v₁ ≠ partOf hQQ v₂`. -/
theorem fan_exists_other_part {V : Type*} [Finite V] {F : SimpleGraph V} {v₁ : V}
    (c : ℕ) (hF : IsFanWithCenter F v₁) (hcard : c ^ 2 + c + 1 ≤ Nat.card V)
    {PP QQ : Set (Set V)} (hPP : IsTreePartition F PP) (hQQ : Setoid.IsPartition QQ)
    (hinter : ∀ P ∈ PP, ∀ Q ∈ QQ, (P ∩ Q).ncard ≤ c) :
    ∃ v₂ : V, v₂ ≠ v₁ ∧ partOf hQQ v₁ ≠ partOf hQQ v₂ := by
  let P₁ : Set V := partOf hPP.isPartition v₁
  let Q₁ : Set V := partOf hQQ v₁
  have hv₁_PQ : v₁ ∈ P₁ ∩ Q₁ := ⟨mem_partOf hPP.isPartition v₁, mem_partOf hQQ v₁⟩
  have hPQ_le : (P₁ ∩ Q₁).ncard ≤ c :=
    hinter P₁ (partOf_mem hPP.isPartition v₁) Q₁ (partOf_mem hQQ v₁)
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have hpos : 1 ≤ (P₁ ∩ Q₁).ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hv₁_PQ) (Set.toFinite _)
    omega
  · obtain ⟨hv₁_univ, hB_path⟩ := isFanWithCenter_iff.mp hF
    let Bset : Set V := ({v₁}ᶜ : Set V)
    have hcard_B : Nat.card ↥Bset = Nat.card V - 1 := by
      have hadd := Set.ncard_add_ncard_compl ({v₁} : Set V)
      rw [Set.ncard_singleton] at hadd
      rw [Nat.card_coe_set_eq]
      change 1 + Bset.ncard = Nat.card V at hadd
      omega
    let S : Set ↥Bset := Subtype.val ⁻¹' (P₁ ∩ Q₁)
    have hS_le : S.ncard ≤ c - 1 := by
      have himg : Subtype.val '' S ⊆ (P₁ ∩ Q₁) \ {v₁} := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hx, x.2⟩
      have hdiff : ((P₁ ∩ Q₁) \ {v₁}).ncard = (P₁ ∩ Q₁).ncard - 1 := by
        have hsub_v₁ : ({v₁} : Set V) ⊆ P₁ ∩ Q₁ := Set.singleton_subset_iff.mpr hv₁_PQ
        rw [Set.ncard_sdiff hsub_v₁ (Set.toFinite _), Set.ncard_singleton]
      calc
        S.ncard = (Subtype.val '' S).ncard :=
          (Set.ncard_image_of_injective S Subtype.val_injective).symm
        _ ≤ ((P₁ ∩ Q₁) \ {v₁}).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = (P₁ ∩ Q₁).ncard - 1 := hdiff
        _ ≤ c - 1 := by omega
    have hB_gt : (c - 1) + ((c - 1) + 1) * c < Nat.card ↥Bset := by
      have hsub1 : (c - 1) + 1 = c := by omega
      rw [hsub1, hcard_B]
      have h1 : (c - 1) + c * c < c ^ 2 + c := by
        have hsq : c * c = c ^ 2 := (sq c).symm
        omega
      omega
    obtain ⟨K, hK_sub, hK_conn, hK_card⟩ :=
      exists_connected_subset_isPathGraph_compl hB_path hS_le hB_gt
    let B' : Set V := Subtype.val '' K
    have hB'_card : c + 1 ≤ B'.ncard := by
      rwa [Set.ncard_image_of_injective K Subtype.val_injective]
    have hB'_compl : ∀ w ∈ B', w ≠ v₁ := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hB'_not_PQ : ∀ w ∈ B', w ∉ P₁ ∩ Q₁ := by
      rintro _ ⟨x, hxK, rfl⟩ hwPQ
      exact hK_sub hxK hwPQ
    by_cases hmeet : (B' ∩ P₁).Nonempty
    · obtain ⟨v₂, hv₂B', hv₂P₁⟩ := hmeet
      refine ⟨v₂, hB'_compl v₂ hv₂B', fun hQeq ↦ ?_⟩
      have hv₂Q₁ : v₂ ∈ Q₁ := (partOf_eq_iff_mem hQQ).mp hQeq.symm
      exact hB'_not_PQ v₂ hv₂B' ⟨hv₂P₁, hv₂Q₁⟩
    · have hdisj : Disjoint B' P₁ := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hmeet)
      have hB'_conn : (F.induce B').Connected :=
        iso_connected (induceInduceIso F Bset K) hK_conn
      obtain ⟨u₀⟩ := hB'_conn.nonempty
      let P₂ : Set V := partOf hPP.isPartition u₀.1
      have hB'_sub_P₂ : B' ⊆ P₂ := by
        intro w hw
        have heq := hPP.partOf_eq_of_preconnected_induce_of_disjoint_of_isUniversal
          hv₁_univ hB'_conn.preconnected hdisj (u := ⟨w, hw⟩) (w := u₀)
        exact (partOf_eq_iff_mem hPP.isPartition).mp heq
      have hnot_sub_Q₁ : ¬ B' ⊆ Q₁ := by
        intro hsubQ₁
        have hle : B'.ncard ≤ (P₂ ∩ Q₁).ncard :=
          Set.ncard_le_ncard (Set.subset_inter hB'_sub_P₂ hsubQ₁) (Set.toFinite _)
        have hP₂Q₁ := hinter P₂ (partOf_mem hPP.isPartition u₀.1) Q₁ (partOf_mem hQQ v₁)
        omega
      obtain ⟨v₂, hv₂B', hv₂nQ₁⟩ := Set.not_subset.mp hnot_sub_Q₁
      exact ⟨v₂, hB'_compl v₂ hv₂B', fun hQeq ↦ hv₂nQ₁ ((partOf_eq_iff_mem hQQ).mp hQeq.symm)⟩

/-! ### 3. Double-Fan Partition Forcing -/

/-- For any `c : ℕ`, if `F` is a double-fan on at least `8 * c ^ 2 + 2 * c + 1` vertices with
centres `v₁` and `v₂`, `PP` is a tree-partition of `F`, `QQ` is a partition of `F` with
`|P ∩ Q| ≤ c` for all `P ∈ PP` and `Q ∈ QQ`, and `v₁, v₂` lie in distinct parts of both `PP` and
`QQ`, then `F` contains vertices `v₃, v₄` such that `{v₁, v₂, v₃, v₄}` is a `4`-clique in `F` and
the parts of `v₁, v₂, v₃, v₄` in `QQ` are pairwise distinct. -/
theorem doubleFan_exists_four_clique_pairwise_ne_parts
    {V : Type*} [Finite V] {F : SimpleGraph V} {v₁ v₂ : V}
    (c : ℕ) (hF : IsDoubleFanWithCenters F v₁ v₂)
    (hcard : 8 * c ^ 2 + 2 * c + 1 ≤ Nat.card V)
    {PP QQ : Set (Set V)} (hPP : IsTreePartition F PP) (hQQ : Setoid.IsPartition QQ)
    (hinter : ∀ P ∈ PP, ∀ Q ∈ QQ, (P ∩ Q).ncard ≤ c)
    (hP₁₂ : partOf hPP.isPartition v₁ ≠ partOf hPP.isPartition v₂)
    (hQ₁₂ : partOf hQQ v₁ ≠ partOf hQQ v₂) :
    ∃ v₃ v₄ : V, F.IsClique ({v₁, v₂, v₃, v₄} : Set V) ∧
      List.Pairwise (· ≠ ·) [partOf hQQ v₁, partOf hQQ v₂, partOf hQQ v₃, partOf hQQ v₄] := by
  classical
  let P₁ : Set V := partOf hPP.isPartition v₁
  let P₂ : Set V := partOf hPP.isPartition v₂
  let Q₁ : Set V := partOf hQQ v₁
  let Q₂ : Set V := partOf hQQ v₂
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have hv₁_PQ : v₁ ∈ P₁ ∩ Q₁ := ⟨mem_partOf hPP.isPartition v₁, mem_partOf hQQ v₁⟩
    have hpos : 1 ≤ (P₁ ∩ Q₁).ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hv₁_PQ) (Set.toFinite _)
    have hle := hinter P₁ (partOf_mem hPP.isPartition v₁) Q₁ (partOf_mem hQQ v₁)
    omega
  · obtain ⟨hv₁₂_ne, hv₁_univ, hv₂_univ, hB_path⟩ := isDoubleFanWithCenters_iff.mp hF
    have hcover : ∀ u : V, u ∈ P₁ ∪ P₂ := by
      intro u
      by_contra hnu
      have huP₁ : partOf hPP.isPartition u ≠ P₁ :=
        fun h ↦ hnu (Or.inl ((partOf_eq_iff_mem hPP.isPartition).mp h))
      have huP₂ : partOf hPP.isPartition u ≠ P₂ :=
        fun h ↦ hnu (Or.inr ((partOf_eq_iff_mem hPP.isPartition).mp h))
      have hq₁₂_ne : partVertex hPP.isPartition v₁ ≠ partVertex hPP.isPartition v₂ :=
        fun h ↦ hP₁₂ ((partVertex_eq_iff hPP.isPartition).mp h)
      have hq₁₃_ne : partVertex hPP.isPartition v₁ ≠ partVertex hPP.isPartition u :=
        fun h ↦ huP₁ ((partVertex_eq_iff hPP.isPartition).mp h).symm
      have hq₂₃_ne : partVertex hPP.isPartition v₂ ≠ partVertex hPP.isPartition u :=
        fun h ↦ huP₂ ((partVertex_eq_iff hPP.isPartition).mp h).symm
      have hadj₁₂ := isUniversal_partitionQuotient_partVertex hPP.isPartition hv₁_univ hq₁₂_ne
      have hadj₁₃ := isUniversal_partitionQuotient_partVertex hPP.isPartition hv₁_univ hq₁₃_ne
      have hadj₂₃ := isUniversal_partitionQuotient_partVertex hPP.isPartition hv₂_univ hq₂₃_ne
      let Tset : Finset {P : Set V // P ∈ PP ∧ P.Nonempty} :=
        {partVertex hPP.isPartition v₁, partVertex hPP.isPartition v₂,
          partVertex hPP.isPartition u}
      have hTcard : Tset.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hq₂₃_ne
        · simp [hq₁₂_ne, hq₁₃_ne]
      have hTclique : (partitionQuotient F PP).IsClique (Tset : Set _) := by
        intro a ha b hb hab
        simp only [Tset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hadj₁₂
        · exact hadj₁₃
        · exact hadj₁₂.symm
        · exact (hab rfl).elim
        · exact hadj₂₃
        · exact hadj₁₃.symm
        · exact hadj₂₃.symm
        · exact (hab rfl).elim
      exact hPP.cliqueFree_three Tset ⟨hTclique, hTcard⟩
    have hQ_le : ∀ Q ∈ QQ, Q.ncard ≤ 2 * c := by
      intro Q hQ
      have hQ_eq : Q = (P₁ ∩ Q) ∪ (P₂ ∩ Q) := by
        ext x
        exact ⟨fun hx ↦ (hcover x).imp (⟨·, hx⟩) (⟨·, hx⟩), fun hx ↦ hx.elim And.right And.right⟩
      rw [hQ_eq]
      calc ((P₁ ∩ Q) ∪ (P₂ ∩ Q)).ncard ≤ (P₁ ∩ Q).ncard + (P₂ ∩ Q).ncard := Set.ncard_union_le _ _
        _ ≤ c + c := Nat.add_le_add (hinter P₁ (partOf_mem hPP.isPartition v₁) Q hQ)
          (hinter P₂ (partOf_mem hPP.isPartition v₂) Q hQ)
        _ = 2 * c := by omega
    let Bset : Set V := ({v₁, v₂}ᶜ : Set V)
    have hcard_B : Nat.card ↥Bset = Nat.card V - 2 := by
      have hadd := Set.ncard_add_ncard_compl ({v₁, v₂} : Set V)
      rw [Set.ncard_pair hv₁₂_ne] at hadd
      rw [Nat.card_coe_set_eq]
      change 2 + Bset.ncard = Nat.card V at hadd
      omega
    let S : Set ↥Bset := Subtype.val ⁻¹' (Q₁ ∪ Q₂)
    have hS_le : S.ncard ≤ 4 * c - 2 := by
      have himg : Subtype.val '' S ⊆ (Q₁ \ {v₁}) ∪ (Q₂ \ {v₂}) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hx.imp (fun h₁ ↦ ⟨h₁, fun h ↦ x.2 (Or.inl h)⟩)
          (fun h₂ ↦ ⟨h₂, fun h ↦ x.2 (Or.inr h)⟩)
      have hQ₁_diff : (Q₁ \ {v₁}).ncard ≤ 2 * c - 1 := by
        have hsub₁ : ({v₁} : Set V) ⊆ Q₁ := Set.singleton_subset_iff.mpr (mem_partOf hQQ v₁)
        rw [Set.ncard_sdiff hsub₁ (Set.toFinite _), Set.ncard_singleton]
        exact Nat.sub_le_sub_right (hQ_le Q₁ (partOf_mem hQQ v₁)) 1
      have hQ₂_diff : (Q₂ \ {v₂}).ncard ≤ 2 * c - 1 := by
        have hsub₂ : ({v₂} : Set V) ⊆ Q₂ := Set.singleton_subset_iff.mpr (mem_partOf hQQ v₂)
        rw [Set.ncard_sdiff hsub₂ (Set.toFinite _), Set.ncard_singleton]
        exact Nat.sub_le_sub_right (hQ_le Q₂ (partOf_mem hQQ v₂)) 1
      calc S.ncard = (Subtype.val '' S).ncard :=
            (Set.ncard_image_of_injective S Subtype.val_injective).symm
        _ ≤ ((Q₁ \ {v₁}) ∪ (Q₂ \ {v₂})).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ ≤ (Q₁ \ {v₁}).ncard + (Q₂ \ {v₂}).ncard := Set.ncard_union_le _ _
        _ ≤ (2 * c - 1) + (2 * c - 1) := Nat.add_le_add hQ₁_diff hQ₂_diff
        _ = 4 * c - 2 := by omega
    have hB_gt : (4 * c - 2) + ((4 * c - 2) + 1) * (2 * c) < Nat.card ↥Bset := by
      have hsub1 : (4 * c - 2) + 1 = 4 * c - 1 := by omega
      rw [hsub1, hcard_B]
      have hprod : (4 * c) * (2 * c) = 8 * c ^ 2 := by ring
      have hmul : (4 * c - 1) * (2 * c) = 8 * c ^ 2 - 2 * c := by
        rw [Nat.sub_mul, one_mul, hprod]
      have h8ge : 2 * c ≤ 8 * c ^ 2 := by nlinarith
      omega
    obtain ⟨K, hK_sub, hK_conn, hK_card⟩ :=
      exists_connected_subset_isPathGraph_compl hB_path hS_le hB_gt
    let B' : Set V := Subtype.val '' K
    have hB'_card : 2 * c + 1 ≤ B'.ncard := by
      rwa [Set.ncard_image_of_injective K Subtype.val_injective]
    have hB'_not_pair : ∀ w ∈ B', w ≠ v₁ ∧ w ≠ v₂ := by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨fun h ↦ x.2 (Or.inl h), fun h ↦ x.2 (Or.inr h)⟩
    have hB'_not_Q₁₂ : ∀ w ∈ B', w ∉ Q₁ ∧ w ∉ Q₂ := by
      rintro _ ⟨x, hxK, rfl⟩
      exact ⟨fun h ↦ hK_sub hxK (Or.inl h), fun h ↦ hK_sub hxK (Or.inr h)⟩
    have hB'_conn : (F.induce B').Connected :=
      iso_connected (induceInduceIso F Bset K) hK_conn
    have hinter_B' : ∀ Q ∈ QQ, (B' ∩ Q).ncard ≤ 2 * c := fun Q hQ ↦
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite Q)).trans (hQ_le Q hQ)
    obtain ⟨v₃, hv₃B', v₄, hv₄B', hadj₃₄, hQ₃₄⟩ :=
      exists_adj_ne_partOf_of_connected_induce hB'_conn hQQ hB'_card hinter_B'
    have hQ₃_ne₁ : partOf hQQ v₃ ≠ Q₁ :=
      fun h ↦ (hB'_not_Q₁₂ v₃ hv₃B').1 ((partOf_eq_iff_mem hQQ).mp h)
    have hQ₃_ne₂ : partOf hQQ v₃ ≠ Q₂ :=
      fun h ↦ (hB'_not_Q₁₂ v₃ hv₃B').2 ((partOf_eq_iff_mem hQQ).mp h)
    have hQ₄_ne₁ : partOf hQQ v₄ ≠ Q₁ :=
      fun h ↦ (hB'_not_Q₁₂ v₄ hv₄B').1 ((partOf_eq_iff_mem hQQ).mp h)
    have hQ₄_ne₂ : partOf hQQ v₄ ≠ Q₂ :=
      fun h ↦ (hB'_not_Q₁₂ v₄ hv₄B').2 ((partOf_eq_iff_mem hQQ).mp h)
    refine ⟨v₃, v₄, isClique_four_of_adj (hv₁_univ hv₁₂_ne)
      (hv₁_univ (hB'_not_pair v₃ hv₃B').1.symm) (hv₁_univ (hB'_not_pair v₄ hv₄B').1.symm)
      (hv₂_univ (hB'_not_pair v₃ hv₃B').2.symm) (hv₂_univ (hB'_not_pair v₄ hv₄B').2.symm)
      hadj₃₄, ?_⟩
    simp [Q₁, Q₂, hQ₁₂, hQ₃_ne₁.symm, hQ₄_ne₁.symm, hQ₃_ne₂.symm, hQ₄_ne₂.symm, hQ₃₄]

/-! ### 4. Planarity of Distensions, Double-Fans, and Fans -/

private def attachEdgePath {V : Type*} (G : SimpleGraph V) (v w : V) (m : ℕ) :
    SimpleGraph (V ⊕ Fin m) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr i, .inr j => (pathGraph m).Adj i j
    | .inl x, .inr _ => x = v ∨ x = w
    | .inr _, .inl x => x = v ∨ x = w
  symm := ⟨by rintro (x | i) (y | j) h; exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (x | i) h; exacts [G.loopless.irrefl x h, (pathGraph m).loopless.irrefl i h]⟩

private theorem attachEdgePath_walk_has_vw_of_inl_inr {V : Type*} {G : SimpleGraph V}
    {v w : V} {m : ℕ} {S : Set (V ⊕ Fin m)} {a b : ↥S}
    (p : ((attachEdgePath G v w m).induce S).Walk a b)
    (ha : ∃ u, a.1 = .inl u) (hb : ∃ i, b.1 = .inr i) :
    Sum.inl v ∈ S ∨ Sum.inl w ∈ S := by
  induction p with
  | nil => obtain ⟨u, hu⟩ := ha; obtain ⟨i, hi⟩ := hb; cases hu.symm.trans hi
  | @cons x y _ hxy _ ih =>
    rcases hy : y.1 with u' | i'
    · exact ih ⟨u', hy⟩ hb
    · obtain ⟨u, hu⟩ := ha
      have hadj : (attachEdgePath G v w m).Adj x.1 y.1 := hxy
      rw [hu, hy] at hadj
      rcases hadj with rfl | rfl
      · exact Or.inl (hu ▸ x.2)
      · exact Or.inr (hu ▸ x.2)

private theorem attachEdgePath_induce_inl_preconnected {V : Type*} {G : SimpleGraph V}
    {v w : V} (hvw : G.Adj v w) {m : ℕ} {S : Set (V ⊕ Fin m)}
    (hconn : ((attachEdgePath G v w m).induce S).Preconnected) :
    (G.induce (Sum.inl ⁻¹' S)).Preconnected := by
  rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  obtain ⟨p⟩ := hconn ⟨.inl u₁, hu₁⟩ ⟨.inl u₂, hu₂⟩
  have hgen : ∀ {x y : ↥S} (q : ((attachEdgePath G v w m).induce S).Walk x y),
      (∀ a (hx : x.1 = .inl a) b (hy : y.1 = .inl b),
        (G.induce (Sum.inl ⁻¹' S)).Reachable
          ⟨a, by change Sum.inl a ∈ S; rw [← hx]; exact x.2⟩
          ⟨b, by change Sum.inl b ∈ S; rw [← hy]; exact y.2⟩) ∧
      (∀ i (hx : x.1 = .inr i) b (hy : y.1 = .inl b),
        ∃ c : V, (c = v ∨ c = w) ∧ ∃ hc : Sum.inl c ∈ S,
          (G.induce (Sum.inl ⁻¹' S)).Reachable ⟨c, hc⟩
            ⟨b, by change Sum.inl b ∈ S; rw [← hy]; exact y.2⟩) := by
    intro x y q
    induction q with
    | nil =>
      refine ⟨fun a hx b hy ↦ ?_, fun _ hx _ hy ↦ nomatch hx.symm.trans hy⟩
      cases Sum.inl.inj (hx.symm.trans hy); exact Reachable.refl _
    | @cons x₀ y₀ _ hxy₀ _ ih =>
      obtain ⟨ih_inl, ih_inr⟩ := ih
      refine ⟨fun a hx₀ b hz₀ ↦ ?_, fun i hx₀ b hz₀ ↦ ?_⟩
      · rcases hy₀ : y₀.1 with a' | j
        · have hadj : G.Adj a a' := by
            have h : (attachEdgePath G v w m).Adj x₀.1 y₀.1 := hxy₀; rwa [hx₀, hy₀] at h
          have hstep : (G.induce (Sum.inl ⁻¹' S)).Adj
              ⟨a, by change Sum.inl a ∈ S; rw [← hx₀]; exact x₀.2⟩
              ⟨a', by change Sum.inl a' ∈ S; rw [← hy₀]; exact y₀.2⟩ := hadj
          exact hstep.reachable.trans (ih_inl a' hy₀ b hz₀)
        · have hadj : a = v ∨ a = w := by
            have h : (attachEdgePath G v w m).Adj x₀.1 y₀.1 := hxy₀; rwa [hx₀, hy₀] at h
          obtain ⟨c, hc_vw, hcS, hreach_cb⟩ := ih_inr j hy₀ b hz₀
          have hreach_ac : (G.induce (Sum.inl ⁻¹' S)).Reachable
              ⟨a, by change Sum.inl a ∈ S; rw [← hx₀]; exact x₀.2⟩ ⟨c, hcS⟩ := by
            rcases hadj with rfl | rfl <;> rcases hc_vw with rfl | rfl
            · exact Reachable.refl _
            · exact Adj.reachable hvw
            · exact Adj.reachable hvw.symm
            · exact Reachable.refl _
          exact hreach_ac.trans hreach_cb
      · rcases hy₀ : y₀.1 with a' | j
        · have hadj : a' = v ∨ a' = w := by
            have h : (attachEdgePath G v w m).Adj x₀.1 y₀.1 := hxy₀; rwa [hx₀, hy₀] at h
          exact ⟨a', hadj, by rw [← hy₀]; exact y₀.2, ih_inl a' hy₀ b hz₀⟩
        · exact ih_inr j hy₀ b hz₀
  exact (hgen p).1 u₁ rfl u₂ rfl

private theorem pathGraph_mem_of_connected_induce_of_le {m : ℕ} {I : Set (Fin m)}
    (hconn : ((pathGraph m).induce I).Preconnected) {a b c : Fin m}
    (ha : a ∈ I) (hb : b ∈ I) (hac : a ≤ c) (hcb : c ≤ b) : c ∈ I := by
  obtain ⟨p⟩ := hconn ⟨a, ha⟩ ⟨b, hb⟩
  have hwalk : ∀ {x y : ↥I} (q : ((pathGraph m).induce I).Walk x y),
      x.1 ≤ c → c ≤ y.1 → c ∈ I := by
    intro x y q
    induction q with
    | @nil u => intro huc hcu; exact le_antisymm hcu huc ▸ u.2
    | @cons x₀ y₀ _ hxy₀ _ ih =>
      intro hxc hcz
      rcases eq_or_lt_of_le hxc with rfl | hlt
      · exact x₀.2
      · have hadj : x₀.1.val + 1 = y₀.1.val ∨ y₀.1.val + 1 = x₀.1.val := pathGraph_adj.mp hxy₀
        have : x₀.1.val < c.val := Fin.lt_def.mp hlt
        exact ih (Fin.le_def.mpr (by omega)) hcz
  exact hwalk p hac hcb

private theorem exists_low_degree_in_minor_of_attachEdgePath
    {V W : Type*} [Finite W] {G : SimpleGraph V} {v w : V} (hvw : G.Adj v w) (m : ℕ)
    {H : SimpleGraph W} (hminor : IsMinor H (attachEdgePath G v w m)) (hnot : ¬ IsMinor H G) :
    ∃ (XS Yvw : Set W) (x₁ : W),
      x₁ ∈ XS ∧ Yvw.ncard ≤ 2 ∧
      (∀ x ∈ XS, ∀ y : W, H.Adj x y → y ∈ XS ∨ y ∈ Yvw) ∧
      {y ∈ XS | H.Adj x₁ y}.ncard ≤ 1 ∧
      (∀ x ∈ XS, {y ∈ XS | H.Adj x y}.ncard ≤ 2) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let G' := attachEdgePath G v w m
  obtain ⟨B, hB⟩ := (isMinor_iff H G').mp hminor
  let XS : Set W := {x : W | B x ⊆ Set.range Sum.inr}
  have hXS_nonempty : XS.Nonempty := by
    by_contra hXS_not
    have hXS : XS = ∅ := Set.not_nonempty_iff_eq_empty.mp hXS_not
    have hmeet : ∀ x : W, ∃ u : V, Sum.inl u ∈ B x := fun x ↦ by
      obtain ⟨u | i, hzB, hzn⟩ := Set.not_subset.mp fun hsub ↦ by
        have hmem : x ∈ XS := hsub; rw [hXS] at hmem; exact hmem
      · exact ⟨u, hzB⟩
      · exact False.elim (hzn ⟨i, rfl⟩)
    let B₀ : W → Set V := fun x ↦ Sum.inl ⁻¹' B x
    have hB₀_model : IsMinorModel H G B₀ := by
      rw [isMinorModel_iff H G B₀]
      refine ⟨fun x ↦ let ⟨u, hu⟩ := hmeet x; ⟨u, hu⟩,
        fun x ↦ let ⟨u, hu⟩ := hmeet x;
          { preconnected := attachEdgePath_induce_inl_preconnected hvw
              (hB.connected x).preconnected
            nonempty := ⟨⟨u, hu⟩⟩ },
        fun x y hne ↦ Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
          Set.disjoint_left.mp (hB.disjoint hne) hu₁ hu₂,
        fun x y hadj ↦ ?_⟩
      obtain ⟨z₁, hz₁, z₂, hz₂, hadj'⟩ := hB.exists_adj hadj
      have hv_or_w : ∀ {t : W} {i : Fin m}, Sum.inr i ∈ B t → v ∈ B₀ t ∨ w ∈ B₀ t := by
        intro t i hz; obtain ⟨u, hu⟩ := hmeet t
        obtain ⟨p⟩ := (hB.connected t).preconnected ⟨.inl u, hu⟩ ⟨.inr i, hz⟩
        exact attachEdgePath_walk_has_vw_of_inl_inr p ⟨u, rfl⟩ ⟨i, rfl⟩
      have hedge_vw : ∀ {a b : V}, a ∈ B₀ x → b ∈ B₀ y → (a = v ∨ a = w) → (b = v ∨ b = w) →
          ∃ u₁ ∈ B₀ x, ∃ u₂ ∈ B₀ y, G.Adj u₁ u₂ := by
        intro a b ha hb ha_vw hb_vw
        rcases ha_vw with haeq | haeq <;> subst haeq <;>
          rcases hb_vw with hbeq | hbeq <;> subst hbeq
        · exact False.elim (Set.disjoint_left.mp (hB.disjoint (H.ne_of_adj hadj)) ha hb)
        · exact ⟨a, ha, b, hb, hvw⟩
        · exact ⟨a, ha, b, hb, hvw.symm⟩
        · exact False.elim (Set.disjoint_left.mp (hB.disjoint (H.ne_of_adj hadj)) ha hb)
      rcases z₁ with u₁ | i₁ <;> rcases z₂ with u₂ | i₂
      · exact ⟨u₁, hz₁, u₂, hz₂, hadj'⟩
      · rcases hv_or_w hz₂ with hv₂ | hw₂
        · exact hedge_vw hz₁ hv₂ hadj' (Or.inl rfl)
        · exact hedge_vw hz₁ hw₂ hadj' (Or.inr rfl)
      · rcases hv_or_w hz₁ with hv₁ | hw₁
        · exact hedge_vw hv₁ hz₂ (Or.inl rfl) hadj'
        · exact hedge_vw hw₁ hz₂ (Or.inr rfl) hadj'
      · rcases hv_or_w hz₁ with hv₁ | hw₁ <;> rcases hv_or_w hz₂ with hv₂ | hw₂
        · exact hedge_vw hv₁ hv₂ (Or.inl rfl) (Or.inl rfl)
        · exact hedge_vw hv₁ hw₂ (Or.inl rfl) (Or.inr rfl)
        · exact hedge_vw hw₁ hv₂ (Or.inr rfl) (Or.inl rfl)
        · exact hedge_vw hw₁ hw₂ (Or.inr rfl) (Or.inr rfl)
    exact hnot ((isMinor_iff H G).mpr ⟨B₀, hB₀_model⟩)
  let I : W → Finset (Fin m) := fun x ↦ (Sum.inr ⁻¹' B x).toFinset
  have hI_nonempty : ∀ x ∈ XS, (I x).Nonempty := fun x hx ↦ by
    obtain ⟨z, hz⟩ := hB.nonempty x; obtain ⟨i, rfl⟩ := hx hz; exact ⟨i, by simp [I, hz]⟩
  have hI_disj : ∀ {x y : W}, x ≠ y → Disjoint (I x) (I y) := fun hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ Set.disjoint_left.mp (hB.disjoint hne)
      (by simpa [I] using hi₁) (by simpa [I] using hi₂)
  have hI_interval : ∀ {x : W}, x ∈ XS → ∀ {a b c : Fin m},
      a ∈ I x → b ∈ I x → a ≤ c → c ≤ b → c ∈ I x := by
    intro x hx a b c ha hb hac hcb
    have hconn_inr : ((pathGraph m).induce (Sum.inr ⁻¹' B x)).Preconnected := by
      rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      obtain ⟨p⟩ := (hB.connected x).preconnected ⟨.inr i₁, hi₁⟩ ⟨.inr i₂, hi₂⟩
      have hp_map : ∀ {q₁ q₂ : ↥(B x)} (q : (G'.induce (B x)).Walk q₁ q₂),
          ∀ j₁ (hq₁ : q₁.1 = .inr j₁) j₂ (hq₂ : q₂.1 = .inr j₂),
            ((pathGraph m).induce (Sum.inr ⁻¹' B x)).Reachable
              ⟨j₁, by change Sum.inr j₁ ∈ B x; rw [← hq₁]; exact q₁.2⟩
              ⟨j₂, by change Sum.inr j₂ ∈ B x; rw [← hq₂]; exact q₂.2⟩ := by
        intro q₁ q₂ q
        induction q with
        | nil => intro j₁ hq₁ j₂ hq₂; cases Sum.inr.inj (hq₁.symm.trans hq₂); exact Reachable.refl _
        | @cons r₁ r₂ _ hr₁₂ _ ih =>
          intro j₁ hr₁ j₂ hr₃
          obtain ⟨k, hr₂⟩ := hx r₂.2
          have hadj : (pathGraph m).Adj j₁ k := by
            have h : G'.Adj r₁.1 r₂.1 := hr₁₂; rwa [hr₁, ← hr₂] at h
          have hstep : ((pathGraph m).induce (Sum.inr ⁻¹' B x)).Adj
              ⟨j₁, by change Sum.inr j₁ ∈ B x; rw [← hr₁]; exact r₁.2⟩
              ⟨k, by change Sum.inr k ∈ B x; rw [hr₂]; exact r₂.2⟩ := hadj
          exact hstep.reachable.trans (ih k hr₂.symm j₂ hr₃)
      exact hp_map p i₁ rfl i₂ rfl
    simpa [I] using pathGraph_mem_of_connected_induce_of_le hconn_inr
      (by simpa [I] using ha) (by simpa [I] using hb) hac hcb
  let Yvw_fin : Finset W := Finset.univ.filter (fun y ↦
    y ∉ XS ∧ (Sum.inl v ∈ B y ∨ Sum.inl w ∈ B y))
  have hYvw_card : (Yvw_fin : Set W).ncard ≤ 2 := by
    rw [Set.ncard_coe_finset]
    let Sv : Finset W := Finset.univ.filter (fun y ↦ Sum.inl v ∈ B y)
    let Sw : Finset W := Finset.univ.filter (fun y ↦ Sum.inl w ∈ B y)
    have hsub : Yvw_fin ⊆ Sv ∪ Sw := fun y hy ↦ (Finset.mem_filter.mp hy).2.2.elim
      (fun hv ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hv⟩))
      (fun hw ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hw⟩))
    have hle1 : ∀ u : V, (Finset.univ.filter (fun y ↦ Sum.inl u ∈ B y)).card ≤ 1 := fun u ↦
      Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hB.disjoint hne)
          (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le Sv Sw).trans (Nat.add_le_add (hle1 v) (hle1 w)))
  have hN_sub : ∀ x ∈ XS, ∀ y : W, H.Adj x y → y ∈ XS ∨ y ∈ (Yvw_fin : Set W) := by
    intro x hx y hadj
    by_cases hyXS : y ∈ XS
    · exact Or.inl hyXS
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyXS, ?_⟩)
      obtain ⟨z₁, hz₁, z₂, hz₂, hadj'⟩ := hB.exists_adj hadj
      obtain ⟨i₁, rfl⟩ := hx hz₁
      rcases z₂ with u₂ | i₂
      · rcases (hadj' : u₂ = v ∨ u₂ = w) with rfl | rfl
        · exact Or.inl hz₂
        · exact Or.inr hz₂
      · obtain ⟨u | j, hzB, hzn⟩ := Set.not_subset.mp hyXS
        · obtain ⟨p⟩ := (hB.connected y).preconnected ⟨.inl u, hzB⟩ ⟨.inr i₂, hz₂⟩
          exact attachEdgePath_walk_has_vw_of_inl_inr p ⟨u, rfl⟩ ⟨i₂, rfl⟩
        · exact False.elim (hzn ⟨j, rfl⟩)
  let minVal : ∀ x : W, x ∈ XS → Fin m := fun x hx ↦ (I x).min' (hI_nonempty x hx)
  let maxVal : ∀ x : W, x ∈ XS → Fin m := fun x hx ↦ (I x).max' (hI_nonempty x hx)
  have hadj_XS_endpoints : ∀ {x y : W} (hx : x ∈ XS) (hy : y ∈ XS), H.Adj x y →
      (maxVal x hx).val + 1 = (minVal y hy).val ∨ (maxVal y hy).val + 1 = (minVal x hx).val := by
    intro x y hx hy hadj
    have hne : x ≠ y := H.ne_of_adj hadj
    obtain ⟨z₁, hz₁, z₂, hz₂, hadj'⟩ := hB.exists_adj hadj
    obtain ⟨i₁, rfl⟩ := hx hz₁; obtain ⟨i₂, rfl⟩ := hy hz₂
    have hi₁ : i₁ ∈ I x := by simpa [I] using hz₁
    have hi₂ : i₂ ∈ I y := by simpa [I] using hz₂
    have hstep : i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val := pathGraph_adj.mp hadj'
    have hmin_x_mem : minVal x hx ∈ I x := Finset.min'_mem (I x) (hI_nonempty x hx)
    have hmax_x_mem : maxVal x hx ∈ I x := Finset.max'_mem (I x) (hI_nonempty x hx)
    have hmin_y_mem : minVal y hy ∈ I y := Finset.min'_mem (I y) (hI_nonempty y hy)
    have hmax_y_mem : maxVal y hy ∈ I y := Finset.max'_mem (I y) (hI_nonempty y hy)
    have hnot_overlap : maxVal x hx < minVal y hy ∨ maxVal y hy < minVal x hx := by
      by_contra hno; push Not at hno
      rcases le_total (minVal x hx) (minVal y hy) with hmin | hmin
      · exact Finset.disjoint_left.mp (hI_disj hne)
          (hI_interval hx hmin_x_mem hmax_x_mem hmin hno.1) hmin_y_mem
      · exact Finset.disjoint_left.mp (hI_disj hne) hmin_x_mem
          (hI_interval hy hmin_y_mem hmax_y_mem hmin hno.2)
    have hi₁_min : (minVal x hx).val ≤ i₁.val := Fin.le_def.mp (Finset.min'_le (I x) i₁ hi₁)
    have hi₁_max : i₁.val ≤ (maxVal x hx).val := Fin.le_def.mp (Finset.le_max' (I x) i₁ hi₁)
    have hi₂_min : (minVal y hy).val ≤ i₂.val := Fin.le_def.mp (Finset.min'_le (I y) i₂ hi₂)
    have hi₂_max : i₂.val ≤ (maxVal y hy).val := Fin.le_def.mp (Finset.le_max' (I y) i₂ hi₂)
    rcases hnot_overlap with hlt | hlt
    · have hlt' : (maxVal x hx).val < (minVal y hy).val := Fin.lt_def.mp hlt
      exact Or.inl (by omega)
    · have hlt' : (maxVal y hy).val < (minVal x hx).val := Fin.lt_def.mp hlt
      exact Or.inr (by omega)
  have hN_XS_le_two : ∀ x ∈ XS, {y ∈ XS | H.Adj x y}.ncard ≤ 2 := by
    intro x hx
    let Nleft := Finset.univ.filter (fun y ↦
      ∃ hy : y ∈ XS, (maxVal y hy).val + 1 = (minVal x hx).val)
    let Nright := Finset.univ.filter (fun y ↦
      ∃ hy : y ∈ XS, (maxVal x hx).val + 1 = (minVal y hy).val)
    let Nf := Finset.univ.filter (fun y ↦ y ∈ XS ∧ H.Adj x y)
    have hNf_eq : (Nf : Set W) = {y ∈ XS | H.Adj x y} := by ext y; simp [Nf]
    rw [← hNf_eq, Set.ncard_coe_finset]
    have hsub : Nf ⊆ Nleft ∪ Nright := fun y hy ↦
      let ⟨hyXS, hadj⟩ := (Finset.mem_filter.mp hy).2
      (hadj_XS_endpoints hx hyXS hadj).elim
        (fun hr ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyXS, hr⟩))
        (fun hl ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyXS, hl⟩))
    have hNleft : Nleft.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
      by_contra hne
      obtain ⟨hy₁XS, heq₁⟩ := (Finset.mem_filter.mp hy₁).2
      obtain ⟨hy₂XS, heq₂⟩ := (Finset.mem_filter.mp hy₂).2
      have hmax_eq : maxVal y₁ hy₁XS = maxVal y₂ hy₂XS := Fin.ext (by omega)
      have hm₁ : maxVal y₁ hy₁XS ∈ I y₁ := Finset.max'_mem (I y₁) (hI_nonempty y₁ hy₁XS)
      have hm₂ : maxVal y₁ hy₁XS ∈ I y₂ :=
        hmax_eq ▸ (Finset.max'_mem (I y₂) (hI_nonempty y₂ hy₂XS) : maxVal y₂ hy₂XS ∈ I y₂)
      exact Finset.disjoint_left.mp (hI_disj hne) hm₁ hm₂
    have hNright : Nright.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
      by_contra hne
      obtain ⟨hy₁XS, heq₁⟩ := (Finset.mem_filter.mp hy₁).2
      obtain ⟨hy₂XS, heq₂⟩ := (Finset.mem_filter.mp hy₂).2
      have hmin_eq : minVal y₁ hy₁XS = minVal y₂ hy₂XS := Fin.ext (by omega)
      have hm₁ : minVal y₁ hy₁XS ∈ I y₁ := Finset.min'_mem (I y₁) (hI_nonempty y₁ hy₁XS)
      have hm₂ : minVal y₁ hy₁XS ∈ I y₂ :=
        hmin_eq ▸ (Finset.min'_mem (I y₂) (hI_nonempty y₂ hy₂XS) : minVal y₂ hy₂XS ∈ I y₂)
      exact Finset.disjoint_left.mp (hI_disj hne) hm₁ hm₂
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hNleft hNright))
  let minScore : W → ℕ := fun x ↦ if hx : x ∈ XS then (minVal x hx).val else m
  obtain ⟨x₁, hx₁_fin, hx₁_min⟩ :=
    XS.toFinset.exists_min_image minScore (Set.toFinset_nonempty.mpr hXS_nonempty)
  have hx₁ : x₁ ∈ XS := Set.mem_toFinset.mp hx₁_fin
  have hN_x₁_XS_le_one : {y ∈ XS | H.Adj x₁ y}.ncard ≤ 1 := by
    let Nf₁ := Finset.univ.filter (fun y ↦ y ∈ XS ∧ H.Adj x₁ y)
    have hNf₁_eq : (Nf₁ : Set W) = {y ∈ XS | H.Adj x₁ y} := by ext y; simp [Nf₁]
    rw [← hNf₁_eq, Set.ncard_coe_finset]
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by_contra fun hne ↦ ?_
    obtain ⟨hy₁XS, hadj₁⟩ := (Finset.mem_filter.mp hy₁).2
    obtain ⟨hy₂XS, hadj₂⟩ := (Finset.mem_filter.mp hy₂).2
    have hright : ∀ {y : W} (hy : y ∈ XS), H.Adj x₁ y →
        (maxVal x₁ hx₁).val + 1 = (minVal y hy).val := by
      intro y hy hadj
      rcases hadj_XS_endpoints hx₁ hy hadj with hr | hl
      · exact hr
      · have hle_score := hx₁_min y (Set.mem_toFinset.mpr hy)
        simp only [minScore, hx₁, hy, ↓reduceDIte] at hle_score
        have hmin_le_max : (minVal y hy).val ≤ (maxVal y hy).val :=
          Fin.le_def.mp (Finset.min'_le (I y) (maxVal y hy)
            (Finset.max'_mem (I y) (hI_nonempty y hy)))
        omega
    have hr₁ := hright hy₁XS hadj₁; have hr₂ := hright hy₂XS hadj₂
    have hmin_eq : minVal y₁ hy₁XS = minVal y₂ hy₂XS := Fin.ext (by omega)
    have hm₁ : minVal y₁ hy₁XS ∈ I y₁ := Finset.min'_mem (I y₁) (hI_nonempty y₁ hy₁XS)
    have hm₂ : minVal y₁ hy₁XS ∈ I y₂ :=
      hmin_eq ▸ (Finset.min'_mem (I y₂) (hI_nonempty y₂ hy₂XS) : minVal y₂ hy₂XS ∈ I y₂)
    exact Finset.disjoint_left.mp (hI_disj hne) hm₁ hm₂
  exact ⟨XS, (Yvw_fin : Set W), x₁, hx₁, hYvw_card, hN_sub, hN_x₁_XS_le_one, hN_XS_le_two⟩

private theorem isWagnerPlanar_attachEdgePath {V : Type*} {G : SimpleGraph V}
    {v w : V} (hvw : G.Adj v w) (m : ℕ) (hG : G.IsWagnerPlanar) :
    (attachEdgePath G v w m).IsWagnerPlanar := by
  refine (isWagnerPlanar_iff _).mpr ⟨fun hK5 ↦ ?_, fun hK33 ↦ ?_⟩
  · obtain ⟨XS, Yvw, x₁, hx₁, hYvw, hN_sub, hNx₁, _⟩ :=
      exists_low_degree_in_minor_of_attachEdgePath hvw m hK5 hG.not_isMinor_completeGraph_fin5
    let N₁ : Set (Fin 5) := ({x₁}ᶜ : Set (Fin 5))
    have hN₁_card : N₁.ncard = 4 := by
      have hadd := Set.ncard_add_ncard_compl ({x₁} : Set (Fin 5))
      rw [Set.ncard_singleton, Nat.card_fin] at hadd
      change 1 + N₁.ncard = 5 at hadd; omega
    have hN₁_sub : N₁ ⊆ {y ∈ XS | (completeGraph (Fin 5)).Adj x₁ y} ∪ Yvw := fun y hy ↦
      (hN_sub x₁ hx₁ y (Ne.symm hy)).imp (⟨·, Ne.symm hy⟩) id
    have hN₁_le : N₁.ncard ≤ 3 :=
      (Set.ncard_le_ncard hN₁_sub (Set.toFinite _)).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add hNx₁ hYvw))
    omega
  · obtain ⟨XS, Yvw, x₁, hx₁, hYvw, hN_sub, hNx₁, hN_two⟩ :=
      exists_low_degree_in_minor_of_attachEdgePath hvw m hK33
        hG.not_isMinor_completeBipartiteGraph_fin3
    let N : (Fin 3 ⊕ Fin 3) → Set (Fin 3 ⊕ Fin 3) :=
      fun x ↦ {y | (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y}
    have hN_card : ∀ x : Fin 3 ⊕ Fin 3, (N x).ncard = 3 := by
      rintro (a | b)
      · have heq : N (.inl a) = Set.range Sum.inr := by
          ext (_ | _) <;> simp [N, completeBipartiteGraph]
        rw [heq, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
      · have heq : N (.inr b) = Set.range Sum.inl := by
          ext (_ | _) <;> simp [N, completeBipartiteGraph]
        rw [heq, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    have hN₁_sub : N x₁ ⊆ {y ∈ XS | (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₁ y} ∪ Yvw :=
      fun y hy ↦ (hN_sub x₁ hx₁ y hy).imp (⟨·, hy⟩) id
    have h3_le := (hN_card x₁).symm.le.trans
      ((Set.ncard_le_ncard hN₁_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _))
    have hpos : {y ∈ XS | (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₁ y}.ncard ≠ 0 := by omega
    obtain ⟨x₂, hx₂XS, hadj₁₂⟩ := Set.nonempty_of_ncard_ne_zero hpos
    have hsingle : {y ∈ XS | (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₁ y} = {x₂} := by
      ext y; refine ⟨fun hy ↦ by_contra fun hne ↦ ?_, fun hy ↦ hy ▸ ⟨hx₂XS, hadj₁₂⟩⟩
      have hpair_sub : ({y, x₂} : Set (Fin 3 ⊕ Fin 3)) ⊆
          {z ∈ XS | (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₁ z} := by
        rintro _ (rfl | rfl); exacts [hy, ⟨hx₂XS, hadj₁₂⟩]
      have h2_le := Set.ncard_le_ncard hpair_sub (Set.toFinite _)
      rw [Set.ncard_pair hne] at h2_le; omega
    have hcard_x₂Y : ({x₂} ∪ Yvw).ncard ≤ 3 :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add (by simp) hYvw)
    have hN₁_eq : N x₁ = {x₂} ∪ Yvw :=
      Set.eq_of_subset_of_ncard_le (hsingle ▸ hN₁_sub)
        (by rw [hN_card x₁]; exact hcard_x₂Y) (Set.toFinite _)
    have hN₂_sub : N x₂ ⊆ {y ∈ XS | (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₂ y} := by
      intro z hz
      rcases hN_sub x₂ hx₂XS z hz with hzXS | hzY
      · exact ⟨hzXS, hz⟩
      · have hz_N₁ : z ∈ N x₁ := by rw [hN₁_eq]; exact Or.inr hzY
        have hadj₁z : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₁ z := hz_N₁
        have hadj₂z : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₂ z := hz
        rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂ <;> rcases z with a₃ | b₃ <;>
          simp [completeBipartiteGraph] at hadj₁₂ hadj₁z hadj₂z
    have h3_le_2 := (hN_card x₂).symm.le.trans
      ((Set.ncard_le_ncard hN₂_sub (Set.toFinite _)).trans (hN_two x₂ hx₂XS))
    omega

private def partialDistension {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (A : Set G.edgeSet) : SimpleGraph (V ⊕ (Σ e : A, Fin (t e.1))) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr ⟨e, i⟩, .inr ⟨e', j⟩ => e = e' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .inl v, .inr ⟨e, _⟩ => v ∈ (e.1.1 : Sym2 V)
    | .inr ⟨e, _⟩, .inl v => v ∈ (e.1.1 : Sym2 V)
  symm := ⟨by rintro (u | ⟨e, i⟩) (v | ⟨e', j⟩) h; exacts [h.symm, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact G.loopless.irrefl u h
    · omega⟩

private def partialDistensionEmptyIso {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) :
    partialDistension G t (∅ : Set G.edgeSet) ≃g G where
  toFun | .inl v => v | .inr ⟨⟨_, he⟩, _⟩ => False.elim he
  invFun := Sum.inl
  left_inv | .inl _ => rfl | .inr ⟨⟨_, he⟩, _⟩ => False.elim he
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (u | ⟨⟨_, he⟩, _⟩) (v | ⟨⟨_, hf⟩, _⟩)
    exacts [Iff.rfl, False.elim hf, False.elim he, False.elim he]

private noncomputable def partialDistensionInsertIso {V : Type*} (G : SimpleGraph V)
    (t : G.edgeSet → ℕ) {A : Set G.edgeSet} {e₀ : G.edgeSet}
    (he₀ : e₀ ∉ A) {v w : V} (he₀_eq : (e₀ : Sym2 V) = s(v, w)) :
    attachEdgePath (partialDistension G t A) (.inl v) (.inl w) (t e₀) ≃g
      partialDistension G t (insert e₀ A) := by
  let g : (V ⊕ (Σ e : A, Fin (t e.1))) ⊕ Fin (t e₀) →
      V ⊕ (Σ e : ↥(insert e₀ A), Fin (t e.1))
    | .inl (.inl u) => .inl u
    | .inl (.inr ⟨⟨e, he⟩, i⟩) => .inr ⟨⟨e, Set.mem_insert_of_mem e₀ he⟩, i⟩
    | .inr i => .inr ⟨⟨e₀, Set.mem_insert e₀ A⟩, i⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ((u₁ | ⟨⟨e₁, he₁⟩, i₁⟩) | i₁) ((u₂ | ⟨⟨e₂, he₂⟩, i₂⟩) | i₂) h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h)
      · cases h
      · cases h
      · cases h
      · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sum.inr.inj h)
        have heq : e₁ = e₂ := congrArg Subtype.val h₁
        subst heq; cases eq_of_heq h₂; rfl
      · obtain ⟨h₁, _⟩ := Sigma.mk.inj (Sum.inr.inj h)
        have heq : e₁ = e₀ := congrArg Subtype.val h₁
        exact False.elim (he₀ (heq ▸ he₁))
      · cases h
      · obtain ⟨h₁, _⟩ := Sigma.mk.inj (Sum.inr.inj h)
        have heq : e₀ = e₂ := congrArg Subtype.val h₁
        exact False.elim (he₀ (heq.symm ▸ he₂))
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
    · rintro (u | ⟨⟨e, rfl | heA⟩, i⟩)
      · exact ⟨.inl (.inl u), rfl⟩
      · exact ⟨.inr i, rfl⟩
      · exact ⟨.inl (.inr ⟨⟨e, heA⟩, i⟩), rfl⟩
  refine { toEquiv := Equiv.ofBijective g hg_bij, map_rel_iff' := ?_ }
  intro x y
  change (partialDistension G t (insert e₀ A)).Adj (g x) (g y) ↔
    (attachEdgePath (partialDistension G t A) (.inl v) (.inl w) (t e₀)).Adj x y
  rcases x with ((u₁ | ⟨⟨e₁, he₁⟩, i₁⟩) | i₁) <;> rcases y with ((u₂ | ⟨⟨e₂, he₂⟩, i₂⟩) | i₂)
  · exact Iff.rfl
  · exact Iff.rfl
  · dsimp only [g, partialDistension, attachEdgePath]; rw [he₀_eq, Sym2.mem_iff]
    exact ⟨fun h ↦ h.imp (congrArg Sum.inl) (congrArg Sum.inl),
      fun h ↦ h.imp Sum.inl.inj Sum.inl.inj⟩
  · exact Iff.rfl
  · dsimp only [g, partialDistension, attachEdgePath]
    exact ⟨fun ⟨heq, hij⟩ ↦ by cases heq; exact ⟨rfl, hij⟩,
      fun ⟨heq, hij⟩ ↦ by cases heq; exact ⟨rfl, hij⟩⟩
  · dsimp only [g, partialDistension, attachEdgePath]
    exact ⟨fun ⟨heq, _⟩ ↦ by cases heq; exact False.elim (he₀ he₁),
      fun h ↦ by rcases h with h | h <;> cases h⟩
  · dsimp only [g, partialDistension, attachEdgePath]; rw [he₀_eq, Sym2.mem_iff]
    exact ⟨fun h ↦ h.imp (congrArg Sum.inl) (congrArg Sum.inl),
      fun h ↦ h.imp Sum.inl.inj Sum.inl.inj⟩
  · dsimp only [g, partialDistension, attachEdgePath]
    exact ⟨fun ⟨heq, _⟩ ↦ by cases heq; exact False.elim (he₀ he₂),
      fun h ↦ by rcases h with h | h <;> cases h⟩
  · dsimp only [g, partialDistension, attachEdgePath]; rw [pathGraph_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

private def partialDistensionUnivIso {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) :
    partialDistension G t Set.univ ≃g distension G t where
  toFun | .inl u => .inl u | .inr ⟨⟨e, _⟩, i⟩ => .inr ⟨e, i⟩
  invFun | .inl u => .inl u | .inr ⟨e, i⟩ => .inr ⟨⟨e, Set.mem_univ e⟩, i⟩
  left_inv | .inl _ => rfl | .inr ⟨⟨_, _⟩, _⟩ => rfl
  right_inv | .inl _ => rfl | .inr ⟨_, _⟩ => rfl
  map_rel_iff' := by
    rintro (u₁ | ⟨⟨e₁, he₁⟩, i₁⟩) (u₂ | ⟨⟨e₂, he₂⟩, i₂⟩)
    · exact distension_adj_inl_inl
    · exact distension_adj_inl_inr
    · exact distension_adj_inr_inl
    · change (distension G t).Adj (.inr ⟨e₁, i₁⟩) (.inr ⟨e₂, i₂⟩) ↔
        ((⟨e₁, he₁⟩ : ↥(Set.univ : Set G.edgeSet)) = ⟨e₂, he₂⟩ ∧ _)
      rw [distension_adj_inr_inr]
      exact ⟨fun ⟨heq, hij⟩ ↦ ⟨Subtype.ext heq, hij⟩,
        fun ⟨heq, hij⟩ ↦ ⟨congrArg Subtype.val heq, hij⟩⟩

private theorem isWagnerPlanar_distension {V : Type*} [Finite V] {G : SimpleGraph V}
    (t : G.edgeSet → ℕ) (hG : G.IsWagnerPlanar) :
    (distension G t).IsWagnerPlanar := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hfin : ∀ S : Finset G.edgeSet,
      (partialDistension G t (S : Set G.edgeSet)).IsWagnerPlanar := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.coe_empty]; exact (partialDistensionEmptyIso G t).isWagnerPlanar_iff.mpr hG
    | @insert e₀ S he₀ ih =>
      rw [Finset.coe_insert]
      obtain ⟨v, w, he₀_eq⟩ : ∃ v w : V, (e₀ : Sym2 V) = s(v, w) := by
        rcases e₀ with ⟨e_sym, _⟩; induction e_sym using Sym2.ind with | _ v w => exact ⟨v, w, rfl⟩
      have hvw_part : (partialDistension G t (S : Set G.edgeSet)).Adj (.inl v) (.inl w) :=
        G.mem_edgeSet.mp (he₀_eq ▸ e₀.2)
      exact (partialDistensionInsertIso G t (by simpa using he₀) he₀_eq).isWagnerPlanar_iff.mp
        (isWagnerPlanar_attachEdgePath hvw_part (t e₀) ih)
  have huniv := hfin Finset.univ
  rw [Finset.coe_univ] at huniv
  exact (partialDistensionUnivIso G t).isWagnerPlanar_iff.mp huniv

/-- Every finite distension of a finite topologically planar graph is topologically planar. -/
theorem IsDistension.isTopologicallyPlanar {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G_hat : SimpleGraph W}
    (hd : IsDistension G G_hat) (hG : G.IsTopologicallyPlanar) :
    G_hat.IsTopologicallyPlanar := by
  obtain ⟨t, _, ⟨φ⟩⟩ := isDistension_iff_exists_iso_distension.mp hd
  have hW_dist : (distension G t).IsWagnerPlanar :=
    isWagnerPlanar_distension t (isTopologicallyPlanar_iff_isWagnerPlanar.mp hG)
  exact isTopologicallyPlanar_iff_isWagnerPlanar.mpr (φ.isWagnerPlanar_iff.mpr hW_dist)

/-- Every finite double-fan is topologically planar. -/
theorem IsDoubleFan.isTopologicallyPlanar {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : IsDoubleFan F) : F.IsTopologicallyPlanar := by
  obtain ⟨v, w, hvwF⟩ := isDoubleFan_iff.mp hF
  obtain ⟨hne, hv, hw, hpath⟩ := isDoubleFanWithCenters_iff.mp hvwF
  obtain ⟨m, _, ⟨e⟩⟩ := isPathGraph_iff.mp hpath
  have hK2_planar : (completeGraph (Fin 2)).IsWagnerPlanar :=
    isWagnerPlanar_of_card_le_four (completeGraph (Fin 2)) (by decide)
  have h01 : (completeGraph (Fin 2)).Adj 0 1 := by decide
  have h10 : (completeGraph (Fin 2)).Adj 1 0 := by decide
  have hattach_planar := isWagnerPlanar_attachEdgePath h01 m hK2_planar
  let g : Fin 2 ⊕ Fin m → V | .inl 0 => v | .inl 1 => w | .inr i => (e.symm i).1
  have hg_bij : Function.Bijective g := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro (a | i) (b | j) heq
      · fin_cases a <;> fin_cases b
        exacts [rfl, False.elim (hne heq), False.elim (hne heq.symm), rfl]
      · fin_cases a
        · exact False.elim ((e.symm j).2 (Or.inl heq.symm))
        · exact False.elim ((e.symm j).2 (Or.inr heq.symm))
      · fin_cases b
        · exact False.elim ((e.symm i).2 (Or.inl heq))
        · exact False.elim ((e.symm i).2 (Or.inr heq))
      · exact congrArg Sum.inr (e.symm.injective (Subtype.ext heq))
    · by_cases hxv : x = v
      · exact ⟨.inl 0, hxv.symm⟩
      · by_cases hxw : x = w
        · exact ⟨.inl 1, hxw.symm⟩
        · have hx_compl : x ∈ ({v, w}ᶜ : Set V) := by rintro (rfl | rfl); exacts [hxv rfl, hxw rfl]
          exact ⟨.inr (e ⟨x, hx_compl⟩), congrArg Subtype.val (e.symm_apply_apply ⟨x, hx_compl⟩)⟩
  let iso : attachEdgePath (completeGraph (Fin 2)) 0 1 m ≃g F :=
    { toEquiv := Equiv.ofBijective g hg_bij
      map_rel_iff' := by
        rintro (a | i) (b | j)
        · fin_cases a <;> fin_cases b
          · exact ⟨fun h ↦ False.elim (F.loopless.irrefl v h),
              fun h ↦ False.elim ((completeGraph (Fin 2)).loopless.irrefl 0 h)⟩
          · exact ⟨fun _ ↦ h01, fun _ ↦ hv hne⟩
          · exact ⟨fun _ ↦ h10, fun _ ↦ hw hne.symm⟩
          · exact ⟨fun h ↦ False.elim (F.loopless.irrefl w h),
              fun h ↦ False.elim ((completeGraph (Fin 2)).loopless.irrefl 1 h)⟩
        · fin_cases a
          · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hv fun h ↦ (e.symm j).2 (Or.inl h.symm)⟩
          · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hw fun h ↦ (e.symm j).2 (Or.inr h.symm)⟩
        · fin_cases b
          · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (hv fun h ↦ (e.symm i).2 (Or.inl h.symm)).symm⟩
          · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (hw fun h ↦ (e.symm i).2 (Or.inr h.symm)).symm⟩
        · exact e.symm.map_adj_iff }
  exact isTopologicallyPlanar_iff_isWagnerPlanar.mpr (iso.isWagnerPlanar_iff.mp hattach_planar)

/-- Every finite fan is topologically planar. -/
theorem IsFan.isTopologicallyPlanar {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : IsFan F) : F.IsTopologicallyPlanar := by
  let F_cone : SimpleGraph (Option V) := coneGraph F
  have hdouble : IsDoubleFan F_cone := by
    obtain ⟨v, hv⟩ := isFan_iff.mp hF
    obtain ⟨hv_univ, hpath⟩ := isFanWithCenter_iff.mp hv
    refine isDoubleFan_iff.mpr ⟨none, some v, isDoubleFanWithCenters_iff.mpr
      ⟨(Option.some_ne_none v).symm, isUniversal_coneGraph_none F, ?_, ?_⟩⟩
    · rintro (_ | u) hne
      · exact coneGraph_adj_some_none F v
      · exact (coneGraph_adj_some_some F v u).mpr (hv_univ fun huv ↦ hne (congrArg some huv))
    · let ψ : F_cone.induce ({none, some v}ᶜ : Set (Option V)) ≃g F.induce ({v}ᶜ : Set V) :=
        { toFun := fun x ↦ match hx : x.1 with
            | some u => ⟨u, fun huv ↦ x.2 (Or.inr (hx.trans (congrArg some huv)))⟩
            | none => False.elim (x.2 (Or.inl hx))
          invFun := fun y ↦ ⟨some y.1, fun hmem ↦ by
            rcases hmem with h | h
            · cases h
            · exact y.2 (Option.some.inj h)⟩
          left_inv := fun ⟨o, ho⟩ ↦ by cases o; exacts [False.elim (ho (Or.inl rfl)), rfl]
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            rintro ⟨_ | u₁, h₁⟩ ⟨_ | u₂, h₂⟩
            exacts [False.elim (h₁ (Or.inl rfl)), False.elim (h₁ (Or.inl rfl)),
              False.elim (h₂ (Or.inl rfl)), coneGraph_adj_some_some F u₁ u₂] }
      exact ψ.isPathGraph_iff.mpr hpath
  exact (coneGraph_induce_some_iso F).isTopologicallyPlanar_iff.mp
    (hdouble.isTopologicallyPlanar.induce _)

/-! ### 5. Iterated Distension Counterexample -/

/-- Path-length parameter `t = max (8 * c ^ 2 + 2 * c - 1) 1` used in the iterated distension
planar counterexample for parameter `c`. -/
def lowerBoundParam (c : ℕ) : ℕ :=
  max (8 * c ^ 2 + 2 * c - 1) 1

/-- Definitional expansion of `lowerBoundParam`. -/
theorem lowerBoundParam_def (c : ℕ) :
    lowerBoundParam c = max (8 * c ^ 2 + 2 * c - 1) 1 := by rfl

/-- The parameter `lowerBoundParam c` is always at least `1`. -/
theorem one_le_lowerBoundParam (c : ℕ) : 1 ≤ lowerBoundParam c :=
  le_max_right _ 1

/-- For `1 ≤ c`, `lowerBoundParam c = 8 * c ^ 2 + 2 * c - 1`. -/
theorem lowerBoundParam_eq_of_one_le {c : ℕ} (hc : 1 ≤ c) :
    lowerBoundParam c = 8 * c ^ 2 + 2 * c - 1 := by
  rw [lowerBoundParam_def, max_eq_left_iff]
  have : 1 ≤ c ^ 2 := by nlinarith
  omega

/-- Vertex type of the explicit planar lower-bound counterexample graph for parameter `c`. -/
abbrev LowerBoundVertex (c : ℕ) : Type :=
  let t := lowerBoundParam c
  ((Option (Fin t) ⊕ (Σ _ : (fanGraph t).edgeSet, Fin t)) ⊕
    (Σ _ : (tDistension (fanGraph t) t).edgeSet, Fin t))

/-- Explicit planar lower-bound counterexample graph `tDistension (tDistension (fanGraph t) t) t`
where `t = lowerBoundParam c`. -/
def lowerBoundCounterexample (c : ℕ) : SimpleGraph (LowerBoundVertex c) :=
  let t := lowerBoundParam c
  tDistension (tDistension (fanGraph t) t) t

/-- Definitional expansion of `lowerBoundCounterexample`. -/
theorem lowerBoundCounterexample_def (c : ℕ) :
    lowerBoundCounterexample c =
      tDistension (tDistension (fanGraph (lowerBoundParam c)) (lowerBoundParam c))
        (lowerBoundParam c) := by rfl

/-- For every `c : ℕ`, `lowerBoundCounterexample c` is topologically planar. -/
theorem isTopologicallyPlanar_lowerBoundCounterexample (c : ℕ) :
    (lowerBoundCounterexample c).IsTopologicallyPlanar := by
  let t := lowerBoundParam c
  have ht : 1 ≤ t := one_le_lowerBoundParam c
  have hF_planar : (fanGraph t).IsTopologicallyPlanar :=
    (isFan_fanGraph ht).isTopologicallyPlanar
  have hJ_planar : (tDistension (fanGraph t) t).IsTopologicallyPlanar :=
    (isDistension_distension (fanGraph t) (fun _ ↦ t) (fun _ ↦ ht)).isTopologicallyPlanar hF_planar
  rw [lowerBoundCounterexample_def]
  exact (isDistension_distension (tDistension (fanGraph t) t) (fun _ ↦ t)
    (fun _ ↦ ht)).isTopologicallyPlanar hJ_planar

/-- Every tree-partition `PP` and partition `QQ` of `lowerBoundCounterexample c` with pairwise
part intersections of size at most `c` force a `4`-clique in `lowerBoundCounterexample c` whose
four vertices lie in pairwise distinct parts of `QQ`. -/
theorem lowerBoundCounterexample_exists_four_clique_pairwise_ne_parts (c : ℕ)
    {PP QQ : Set (Set (LowerBoundVertex c))}
    (hPP : IsTreePartition (lowerBoundCounterexample c) PP)
    (hQQ : Setoid.IsPartition QQ)
    (hinter : ∀ P ∈ PP, ∀ Q ∈ QQ, (P ∩ Q).ncard ≤ c) :
    ∃ v₁ v₂ v₃ v₄ : LowerBoundVertex c,
      (lowerBoundCounterexample c).IsClique ({v₁, v₂, v₃, v₄} : Set (LowerBoundVertex c)) ∧
      List.Pairwise (· ≠ ·) [partOf hQQ v₁, partOf hQQ v₂, partOf hQQ v₃, partOf hQQ v₄] := by
  classical
  let t := lowerBoundParam c
  have ht : 1 ≤ t := one_le_lowerBoundParam c
  let F := fanGraph t
  let J := tDistension F t
  let G := lowerBoundCounterexample c
  have hG_eq : G = tDistension J t := lowerBoundCounterexample_def c
  let embJG : J ↪g G :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_rel_iff' := by
        intro x y
        rw [show G = tDistension J t from hG_eq]
        exact distension_adj_inl_inl }
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · let u₀ : LowerBoundVertex 0 := .inl (.inl none)
    have hu₀ : u₀ ∈ partOf hPP.isPartition u₀ ∩ partOf hQQ u₀ :=
      ⟨mem_partOf hPP.isPartition u₀, mem_partOf hQQ u₀⟩
    have hpos : 1 ≤ (partOf hPP.isPartition u₀ ∩ partOf hQQ u₀).ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hu₀) (Set.toFinite _)
    have hle := hinter _ (partOf_mem hPP.isPartition u₀) _ (partOf_mem hQQ u₀)
    omega
  · have ht_val : t = 8 * c ^ 2 + 2 * c - 1 := lowerBoundParam_eq_of_one_le hc_pos
    let SF : Set (LowerBoundVertex c) := Set.range (fun x : Option (Fin t) ↦ Sum.inl (Sum.inl x))
    let isoF : F ≃g G.induce SF :=
      { toEquiv := Equiv.ofInjective (fun x : Option (Fin t) ↦ Sum.inl (Sum.inl x))
          (Sum.inl_injective.comp Sum.inl_injective)
        map_rel_iff' := by
          intro x y
          change G.Adj (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) ↔ F.Adj x y
          exact embJG.map_adj_iff.trans distension_adj_inl_inl }
    have hFan_SF : IsFanWithCenter (G.induce SF) (isoF none) :=
      (Iso.isFanWithCenter_iff isoF).mp (isFanWithCenter_fanGraph ht)
    have hcard_SF : c ^ 2 + c + 1 ≤ Nat.card ↥SF := by
      have heq_card : Nat.card ↥SF = t + 1 :=
        (Nat.card_congr isoF.toEquiv).symm.trans (natCard_fanGraph t)
      rw [heq_card, ht_val]
      have : c ^ 2 ≤ 8 * c ^ 2 := by nlinarith
      omega
    obtain ⟨w₂, hw₂_ne, hw₂_Q⟩ := fan_exists_other_part c hFan_SF hcard_SF
      (hPP.induce SF) (isPartition_inducePartition hQQ SF)
      (ncard_inter_inducePartition_le SF hinter)
    obtain ⟨x₂, hx₂_eq⟩ := w₂.2
    let v₁ : LowerBoundVertex c := Sum.inl (Sum.inl none)
    let v₂ : LowerBoundVertex c := Sum.inl (Sum.inl x₂)
    have hw₂_val : w₂.1 = v₂ := hx₂_eq.symm
    have hv₁_iso : (isoF none).1 = v₁ := rfl
    have hx₂_ne_none : x₂ ≠ none := by
      intro h; apply hw₂_ne; apply Subtype.ext
      rw [hw₂_val, hv₁_iso]; simp [v₁, v₂, h]
    have hadj_F_12 : F.Adj none x₂ :=
      (isFanWithCenter_iff.mp (isFanWithCenter_fanGraph ht)).1 hx₂_ne_none.symm
    have hQ₁₂ : partOf hQQ v₁ ≠ partOf hQQ v₂ := fun heq ↦ hw₂_Q
      ((partOf_inducePartition_eq_iff hQQ SF).mpr (by rw [hv₁_iso, hw₂_val]; exact heq))
    have lift_doubleFan : ∀ (S_G : Set (LowerBoundVertex c)) (a b : ↥S_G),
        IsDoubleFanWithCenters (G.induce S_G) a b →
        8 * c ^ 2 + 2 * c + 1 ≤ Nat.card ↥S_G →
        partOf hPP.isPartition a.1 ≠ partOf hPP.isPartition b.1 →
        partOf hQQ a.1 ≠ partOf hQQ b.1 →
        ∃ u₁ u₂ u₃ u₄ : LowerBoundVertex c,
          G.IsClique ({u₁, u₂, u₃, u₄} : Set (LowerBoundVertex c)) ∧
          List.Pairwise (· ≠ ·) [partOf hQQ u₁, partOf hQQ u₂, partOf hQQ u₃, partOf hQQ u₄] := by
      intro S_G a b hDF hcardS hPaPb hQaQb
      have hP_ind : partOf (hPP.induce S_G).isPartition a ≠
          partOf (hPP.induce S_G).isPartition b :=
        fun h ↦ hPaPb ((partOf_inducePartition_eq_iff hPP.isPartition S_G).mp h)
      have hQ_ind : partOf (isPartition_inducePartition hQQ S_G) a ≠
          partOf (isPartition_inducePartition hQQ S_G) b :=
        fun h ↦ hQaQb ((partOf_inducePartition_eq_iff hQQ S_G).mp h)
      obtain ⟨u₃, u₄, hcl, hpair⟩ := doubleFan_exists_four_clique_pairwise_ne_parts c hDF hcardS
        (hPP.induce S_G) (isPartition_inducePartition hQQ S_G)
        (ncard_inter_inducePartition_le S_G hinter) hP_ind hQ_ind
      refine ⟨a.1, b.1, u₃.1, u₄.1, ?_, ?_⟩
      · have himg : Subtype.val '' ({a, b, u₃, u₄} : Set ↥S_G) = {a.1, b.1, u₃.1, u₄.1} := by
          simp [Set.image_insert_eq]
        rw [← himg]
        rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
        exact hcl hp₁ hp₂ (fun h ↦ hne (congrArg Subtype.val h))
      · have hne_q : ∀ {x y : ↥S_G},
            partOf (isPartition_inducePartition hQQ S_G) x ≠
              partOf (isPartition_inducePartition hQQ S_G) y →
            partOf hQQ x.1 ≠ partOf hQQ y.1 :=
          fun h heq ↦ h ((partOf_inducePartition_eq_iff hQQ S_G).mpr heq)
        rcases List.pairwise_cons.mp hpair with ⟨hm₁, hp₁⟩
        rcases List.pairwise_cons.mp hp₁ with ⟨hm₂, hp₂⟩
        rcases List.pairwise_cons.mp hp₂ with ⟨hm₃, _⟩
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
          List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            at hm₁ ⊢
          exact ⟨hne_q hm₁.1, hne_q hm₁.2.1, hne_q hm₁.2.2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            at hm₂ ⊢
          exact ⟨hne_q hm₂.1, hne_q hm₂.2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hm₃ ⊢
          exact hne_q hm₃
    have hcard_t2 : 8 * c ^ 2 + 2 * c + 1 ≤ t + 2 := by
      have : 1 ≤ c ^ 2 := by nlinarith
      omega
    by_cases hP₁₂ : partOf hPP.isPartition v₁ ≠ partOf hPP.isPartition v₂
    · let SJ : Set _ := edgeDoubleFanSet F (fun _ ↦ t) hadj_F_12
      let isoJG := embeddingInduceImageIso embJG SJ
      have hDF_J := isDoubleFanWithCenters_distension_edgeDoubleFanSet F (fun _ ↦ t) hadj_F_12 ht
      have hDF_G := (Iso.isDoubleFanWithCenters_iff isoJG).mp hDF_J
      have hcard_SG : 8 * c ^ 2 + 2 * c + 1 ≤ Nat.card ↥(embJG '' SJ) := by
        rw [(Nat.card_congr isoJG.toEquiv).symm, natCard_edgeDoubleFanSet F (fun _ ↦ t) hadj_F_12]
        exact hcard_t2
      exact lift_doubleFan (embJG '' SJ) _ _ hDF_G hcard_SG hP₁₂ hQ₁₂
    · push Not at hP₁₂
      let CJ : Set _ := edgePathSet F (fun _ ↦ t) hadj_F_12
      let CG : Set (LowerBoundVertex c) := embJG '' CJ
      by_cases hex_C : ∃ v' ∈ CG, partOf hPP.isPartition v' ≠ partOf hPP.isPartition v₁
      · obtain ⟨v', ⟨x', hx'CJ, rfl⟩, hPv'⟩ := hex_C
        obtain ⟨idx', rfl⟩ := mem_edgePathSet_iff.mp hx'CJ
        let zJ := (Sum.inr ⟨⟨s(none, x₂), F.mem_edgeSet.mpr hadj_F_12⟩, idx'⟩ :
          Option (Fin t) ⊕ (Σ _ : F.edgeSet, Fin t))
        have hadj_J_1 : J.Adj (.inl none) zJ :=
          distension_adj_inl_inr.mpr (Sym2.mem_mk_left none x₂)
        have hadj_J_2 : J.Adj (.inl x₂) zJ :=
          distension_adj_inl_inr.mpr (Sym2.mem_mk_right none x₂)
        let w' : LowerBoundVertex c := embJG zJ
        have hQw'_ne : partOf hQQ w' ≠ partOf hQQ v₁ ∨ partOf hQQ w' ≠ partOf hQQ v₂ := by
          by_contra hboth; push Not at hboth; exact hQ₁₂ (hboth.1.symm.trans hboth.2)
        rcases hQw'_ne with hQw'₁ | hQw'₂
        · let SG₁ : Set (LowerBoundVertex c) := edgeDoubleFanSet J (fun _ ↦ t) hadj_J_1
          have hDF₁ : IsDoubleFanWithCenters (G.induce SG₁)
              ⟨v₁, inl_left_mem_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_1⟩
              ⟨w', inl_right_mem_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_1⟩ := by
            rw [show G = tDistension J t from hG_eq]
            exact isDoubleFanWithCenters_distension_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_1 ht
          have hcard₁ : 8 * c ^ 2 + 2 * c + 1 ≤ Nat.card ↥SG₁ := by
            rw [natCard_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_1]; exact hcard_t2
          exact lift_doubleFan SG₁ _ _ hDF₁ hcard₁ hPv'.symm hQw'₁.symm
        · let SG₂ : Set (LowerBoundVertex c) := edgeDoubleFanSet J (fun _ ↦ t) hadj_J_2
          have hDF₂ : IsDoubleFanWithCenters (G.induce SG₂)
              ⟨v₂, inl_left_mem_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_2⟩
              ⟨w', inl_right_mem_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_2⟩ := by
            rw [show G = tDistension J t from hG_eq]
            exact isDoubleFanWithCenters_distension_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_2 ht
          have hcard₂ : 8 * c ^ 2 + 2 * c + 1 ≤ Nat.card ↥SG₂ := by
            rw [natCard_edgeDoubleFanSet J (fun _ ↦ t) hadj_J_2]; exact hcard_t2
          exact lift_doubleFan SG₂ _ _ hDF₂ hcard₂ (hP₁₂ ▸ hPv'.symm) hQw'₂.symm
      · push Not at hex_C
        let P₁ : Set (LowerBoundVertex c) := partOf hPP.isPartition v₁
        let Q₁ : Set (LowerBoundVertex c) := partOf hQQ v₁
        let Q₂ : Set (LowerBoundVertex c) := partOf hQQ v₂
        have hv₁_P₁ : v₁ ∈ P₁ := mem_partOf hPP.isPartition v₁
        have hv₂_P₁ : v₂ ∈ P₁ := (partOf_eq_iff_mem hPP.isPartition).mp hP₁₂.symm
        have hCG_sub_P₁ : CG ⊆ P₁ :=
          fun w hw ↦ (partOf_eq_iff_mem hPP.isPartition).mp (hex_C w hw)
        have hv₁_not_CG : v₁ ∉ CG := by
          rintro ⟨x, hxCJ, heq⟩
          obtain ⟨i, rfl⟩ := mem_edgePathSet_iff.mp hxCJ
          cases Sum.inl.inj heq
        have hv₂_not_CG : v₂ ∉ CG := by
          rintro ⟨x, hxCJ, heq⟩
          obtain ⟨i, rfl⟩ := mem_edgePathSet_iff.mp hxCJ
          cases Sum.inl.inj heq
        let isoCG_J := embeddingInduceImageIso embJG CJ
        have hCG_path : (G.induce CG).IsPathGraph :=
          isoCG_J.isPathGraph_iff.mp
            ((distensionInduceEdgePathIso F (fun _ ↦ t) hadj_F_12).isPathGraph_iff.mpr
              (isPathGraph_pathGraph ht))
        have hcard_CG : Nat.card ↥CG = t :=
          (Nat.card_congr isoCG_J.toEquiv).symm.trans (natCard_edgePathSet F (fun _ ↦ t) hadj_F_12)
        let S : Set ↥CG := Subtype.val ⁻¹' (Q₁ ∪ Q₂)
        have hS_le : S.ncard ≤ 2 * c - 2 := by
          have himg : Subtype.val '' S ⊆ ((P₁ ∩ Q₁) \ {v₁}) ∪ ((P₁ ∩ Q₂) \ {v₂}) := by
            rintro _ ⟨x, hx, rfl⟩
            exact hx.imp (fun h₁ ↦ ⟨⟨hCG_sub_P₁ x.2, h₁⟩, fun h ↦ hv₁_not_CG (h ▸ x.2)⟩)
              (fun h₂ ↦ ⟨⟨hCG_sub_P₁ x.2, h₂⟩, fun h ↦ hv₂_not_CG (h ▸ x.2)⟩)
          have hPQ₁ : ((P₁ ∩ Q₁) \ {v₁}).ncard ≤ c - 1 := by
            have hsub₁ : ({v₁} : Set (LowerBoundVertex c)) ⊆ P₁ ∩ Q₁ :=
              Set.singleton_subset_iff.mpr ⟨hv₁_P₁, mem_partOf hQQ v₁⟩
            rw [Set.ncard_sdiff hsub₁ (Set.toFinite _), Set.ncard_singleton]
            exact Nat.sub_le_sub_right
              (hinter P₁ (partOf_mem hPP.isPartition v₁) Q₁ (partOf_mem hQQ v₁)) 1
          have hPQ₂ : ((P₁ ∩ Q₂) \ {v₂}).ncard ≤ c - 1 := by
            have hsub₂ : ({v₂} : Set (LowerBoundVertex c)) ⊆ P₁ ∩ Q₂ :=
              Set.singleton_subset_iff.mpr ⟨hv₂_P₁, mem_partOf hQQ v₂⟩
            rw [Set.ncard_sdiff hsub₂ (Set.toFinite _), Set.ncard_singleton]
            exact Nat.sub_le_sub_right
              (hinter P₁ (partOf_mem hPP.isPartition v₁) Q₂ (partOf_mem hQQ v₂)) 1
          calc S.ncard = (Subtype.val '' S).ncard :=
                (Set.ncard_image_of_injective S Subtype.val_injective).symm
            _ ≤ (((P₁ ∩ Q₁) \ {v₁}) ∪ ((P₁ ∩ Q₂) \ {v₂})).ncard :=
                Set.ncard_le_ncard himg (Set.toFinite _)
            _ ≤ ((P₁ ∩ Q₁) \ {v₁}).ncard + ((P₁ ∩ Q₂) \ {v₂}).ncard := Set.ncard_union_le _ _
            _ ≤ (c - 1) + (c - 1) := Nat.add_le_add hPQ₁ hPQ₂
            _ = 2 * c - 2 := by omega
        have hCG_gt : (2 * c - 2) + ((2 * c - 2) + 1) * c < Nat.card ↥CG := by
          have hsub1 : (2 * c - 2) + 1 = 2 * c - 1 := by omega
          rw [hsub1, hcard_CG, ht_val]
          have hprod : (2 * c) * c = 2 * c ^ 2 := by ring
          have hmul : (2 * c - 1) * c = 2 * c ^ 2 - c := by rw [Nat.sub_mul, one_mul, hprod]
          have hc_sq : c ≤ 2 * c ^ 2 ∧ 2 * c ^ 2 < 8 * c ^ 2 := ⟨by nlinarith, by nlinarith⟩
          omega
        obtain ⟨K, hK_sub, hK_conn, hK_card⟩ :=
          exists_connected_subset_isPathGraph_compl hCG_path hS_le hCG_gt
        let C' : Set (LowerBoundVertex c) := Subtype.val '' K
        have hC'_card : c + 1 ≤ C'.ncard := by
          rwa [Set.ncard_image_of_injective K Subtype.val_injective]
        have hC'_sub_CG : C' ⊆ CG := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hC'_sub_P₁ : C' ⊆ P₁ := hC'_sub_CG.trans hCG_sub_P₁
        have hC'_conn : (G.induce C').Connected :=
          iso_connected (induceInduceIso G CG K) hK_conn
        have hinter_C' : ∀ Q ∈ QQ, (C' ∩ Q).ncard ≤ c := by
          intro Q hQ
          have hsub_PQ : C' ∩ Q ⊆ P₁ ∩ Q := fun x hx ↦ ⟨hC'_sub_P₁ hx.1, hx.2⟩
          exact (Set.ncard_le_ncard hsub_PQ (Set.toFinite _)).trans
            (hinter P₁ (partOf_mem hPP.isPartition v₁) Q hQ)
        obtain ⟨v₃, hv₃C', v₄, hv₄C', hadj₃₄, hQ₃₄⟩ :=
          exists_adj_ne_partOf_of_connected_induce hC'_conn hQQ hC'_card hinter_C'
        have hC'_not_Q₁₂ : ∀ w ∈ C', w ∉ Q₁ ∧ w ∉ Q₂ := by
          rintro _ ⟨x, hxK, rfl⟩
          exact ⟨fun h ↦ hK_sub hxK (Or.inl h), fun h ↦ hK_sub hxK (Or.inr h)⟩
        have hQ₃_ne₁ : partOf hQQ v₃ ≠ Q₁ :=
          fun h ↦ (hC'_not_Q₁₂ v₃ hv₃C').1 ((partOf_eq_iff_mem hQQ).mp h)
        have hQ₃_ne₂ : partOf hQQ v₃ ≠ Q₂ :=
          fun h ↦ (hC'_not_Q₁₂ v₃ hv₃C').2 ((partOf_eq_iff_mem hQQ).mp h)
        have hQ₄_ne₁ : partOf hQQ v₄ ≠ Q₁ :=
          fun h ↦ (hC'_not_Q₁₂ v₄ hv₄C').1 ((partOf_eq_iff_mem hQQ).mp h)
        have hQ₄_ne₂ : partOf hQQ v₄ ≠ Q₂ :=
          fun h ↦ (hC'_not_Q₁₂ v₄ hv₄C').2 ((partOf_eq_iff_mem hQQ).mp h)
        have hadj_12 : G.Adj v₁ v₂ := embJG.map_adj_iff.mpr (distension_adj_inl_inl.mpr hadj_F_12)
        have hadj_1_CG : ∀ w ∈ CG, G.Adj v₁ w := by
          rintro _ ⟨z, hzCJ, rfl⟩; obtain ⟨i, rfl⟩ := mem_edgePathSet_iff.mp hzCJ
          exact embJG.map_adj_iff.mpr (distension_adj_inl_inr.mpr (Sym2.mem_mk_left none x₂))
        have hadj_2_CG : ∀ w ∈ CG, G.Adj v₂ w := by
          rintro _ ⟨z, hzCJ, rfl⟩; obtain ⟨i, rfl⟩ := mem_edgePathSet_iff.mp hzCJ
          exact embJG.map_adj_iff.mpr (distension_adj_inl_inr.mpr (Sym2.mem_mk_right none x₂))
        refine ⟨v₁, v₂, v₃, v₄, isClique_four_of_adj hadj_12 (hadj_1_CG v₃ (hC'_sub_CG hv₃C'))
          (hadj_1_CG v₄ (hC'_sub_CG hv₄C')) (hadj_2_CG v₃ (hC'_sub_CG hv₃C'))
          (hadj_2_CG v₄ (hC'_sub_CG hv₄C')) hadj₃₄, ?_⟩
        simp [Q₁, Q₂, hQ₁₂, hQ₃_ne₁.symm, hQ₄_ne₁.symm, hQ₃_ne₂.symm, hQ₄_ne₂.symm, hQ₃₄]

/-- For every `c : ℕ`, there exists a finite topologically planar graph `G` such that for any
tree-partition `PP` of `G` and any partition `QQ` of `G` with `|P ∩ Q| ≤ c` for all `P ∈ PP` and
`Q ∈ QQ`, `G` contains a `4`-clique `{v₁, v₂, v₃, v₄}` whose parts in `QQ` are pairwise
distinct. -/
theorem exists_planar_four_clique_pairwise_ne_parts (c : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTopologicallyPlanar ∧
      ∀ {PP QQ : Set (Set V)}, IsTreePartition G PP → ∀ (hQQ : Setoid.IsPartition QQ),
        (∀ P ∈ PP, ∀ Q ∈ QQ, (P ∩ Q).ncard ≤ c) →
        ∃ v₁ v₂ v₃ v₄ : V, G.IsClique ({v₁, v₂, v₃, v₄} : Set V) ∧
          List.Pairwise (· ≠ ·) [partOf hQQ v₁, partOf hQQ v₂, partOf hQQ v₃, partOf hQQ v₄] := by
  classical
  exact ⟨LowerBoundVertex c, inferInstance, lowerBoundCounterexample c,
    isTopologicallyPlanar_lowerBoundCounterexample c,
    fun hPP hQQ hinter ↦ lowerBoundCounterexample_exists_four_clique_pairwise_ne_parts c
      hPP hQQ hinter⟩

/-! ### 6. Main Planar Strong-Product Lower Bounds -/

/-- Whenever `lowerBoundCounterexample c` is contained in `H ⊠ T ⊠ completeGraph (Fin c)` for a
tree `T` and a finite graph `H`, we have `completeGraph (Fin 4) ⊑ H` and `3 ≤ H.treewidth`. -/
theorem lowerBoundCounterexample_forcing (c : ℕ) {I W : Type*} [Finite W]
    (T : SimpleGraph I) (H : SimpleGraph W) (hT : T.IsTree)
    (hcont : lowerBoundCounterexample c ⊑ H ⊠ T ⊠ completeGraph (Fin c)) :
    (completeGraph (Fin 4) ⊑ H) ∧ 3 ≤ H.treewidth := by
  let G := lowerBoundCounterexample c
  have hswap : H ⊠ T ⊠ completeGraph (Fin c) ≃g T ⊠ H ⊠ completeGraph (Fin c) :=
    Iso.strongProdCongr Iso.strongProdComm Iso.refl
  have hcont' : G ⊑ T ⊠ H ⊠ completeGraph (Fin c) := by
    obtain ⟨f⟩ := hcont
    exact ⟨Copy.comp ⟨hswap.toHom, hswap.injective⟩ f⟩
  obtain ⟨PP, QQ, hPP_part, hQQ_part, hPP_T, hQQ_H, hinter⟩ :=
    (contained_strongProd_completeGraph_iff_exists_partitions G T H c).mp hcont'
  have hPP_tree : IsTreePartition G PP :=
    isTreePartition_of_contained_isTree hPP_part hT hPP_T
  obtain ⟨v₁, v₂, v₃, v₄, hclique, hpair⟩ :=
    lowerBoundCounterexample_exists_four_clique_pairwise_ne_parts c hPP_tree hQQ_part hinter
  let vtx : Fin 4 → LowerBoundVertex c
    | 0 => v₁
    | 1 => v₂
    | 2 => v₃
    | 3 => v₄
  rcases List.pairwise_cons.mp hpair with ⟨hm₁, hp₁⟩
  rcases List.pairwise_cons.mp hp₁ with ⟨hm₂, hp₂⟩
  rcases List.pairwise_cons.mp hp₂ with ⟨hm₃, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    at hm₁ hm₂ hm₃
  have hvtx_mem : ∀ i : Fin 4, vtx i ∈ ({v₁, v₂, v₃, v₄} : Set (LowerBoundVertex c)) := by
    intro i; fin_cases i <;> simp [vtx]
  have hQ_ne : ∀ {i j : Fin 4}, i ≠ j →
      partOf hQQ_part (vtx i) ≠ partOf hQQ_part (vtx j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact hm₁.1
      | exact hm₁.2.1
      | exact hm₁.2.2
      | exact hm₁.1.symm
      | exact hm₂.1
      | exact hm₂.2
      | exact hm₁.2.1.symm
      | exact hm₂.1.symm
      | exact hm₃
      | exact hm₁.2.2.symm
      | exact hm₂.2.symm
      | exact hm₃.symm
  let fQ : Fin 4 → {Q : Set (LowerBoundVertex c) // Q ∈ QQ ∧ Q.Nonempty} :=
    fun i ↦ partVertex hQQ_part (vtx i)
  have hfQ_inj : Function.Injective fQ := fun i j heq ↦
    by_contra fun hne ↦ hQ_ne hne ((partVertex_eq_iff hQQ_part).mp heq)
  have hfQ_adj : ∀ {i j : Fin 4}, (completeGraph (Fin 4)).Adj i j →
      (partitionQuotient G QQ).Adj (fQ i) (fQ j) := by
    intro i j hij
    have hv_ne : vtx i ≠ vtx j := fun h ↦ hQ_ne hij (congrArg (partOf hQQ_part) h)
    exact partitionQuotient_adj_iff.mpr ⟨hfQ_inj.ne hij, vtx i,
      (partVertex_val hQQ_part (vtx i)).symm ▸ mem_partOf hQQ_part (vtx i), vtx j,
      (partVertex_val hQQ_part (vtx j)).symm ▸ mem_partOf hQQ_part (vtx j),
      hclique (hvtx_mem i) (hvtx_mem j) hv_ne⟩
  have hK4_quot : completeGraph (Fin 4) ⊑ partitionQuotient G QQ :=
    ⟨⟨⟨fQ, fun {i j} hij ↦ hfQ_adj hij⟩, hfQ_inj⟩⟩
  have hK4_H : completeGraph (Fin 4) ⊑ H := hK4_quot.trans hQQ_H
  have htw : 3 ≤ H.treewidth := by
    have hle := hK4_H.isMinor.treewidth_le
    rwa [treewidth_completeGraph_fin_four] at hle
  exact ⟨hK4_H, htw⟩

/-- For any `c : ℕ`, there exists a finite topologically planar graph `G` such that for any tree
`T` and finite graph `H`, if `G ⊑ H ⊠ T ⊠ completeGraph (Fin c)` then `completeGraph (Fin 4) ⊑ H`
and `3 ≤ H.treewidth`. -/
theorem main_lower_bound (c : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTopologicallyPlanar ∧
      ∀ {I W : Type*} [Finite W] (T : SimpleGraph I) (H : SimpleGraph W),
        T.IsTree → (G ⊑ H ⊠ T ⊠ completeGraph (Fin c)) →
          (completeGraph (Fin 4) ⊑ H) ∧ 3 ≤ H.treewidth := by
  classical
  exact ⟨LowerBoundVertex c, inferInstance, lowerBoundCounterexample c,
    isTopologicallyPlanar_lowerBoundCounterexample c,
    fun T H hT hcont ↦ lowerBoundCounterexample_forcing c T H hT hcont⟩

/-- For any `c : ℕ`, there exists a finite topologically planar graph `G` such that for any tree
`T` and finite graph `H` with `H.treewidth ≤ 2`, `G` is not contained in
`H ⊠ T ⊠ completeGraph (Fin c)`. -/
theorem planar_lower_bound (c : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTopologicallyPlanar ∧
      ∀ {I W : Type*} [Finite W] (T : SimpleGraph I) (H : SimpleGraph W),
        T.IsTree → H.treewidth ≤ 2 → ¬ (G ⊑ H ⊠ T ⊠ completeGraph (Fin c)) := by
  obtain ⟨V, hV, G, hG_planar, hforce⟩ := main_lower_bound c
  refine ⟨V, hV, G, hG_planar, fun T H hT htw hcont ↦ ?_⟩
  have h3 : 3 ≤ H.treewidth := (hforce T H hT hcont).2
  omega

end Papers.arxiv_2411_00343
