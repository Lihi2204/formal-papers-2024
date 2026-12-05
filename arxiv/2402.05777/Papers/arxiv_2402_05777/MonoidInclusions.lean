module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v1, https://arxiv.org/abs/2402.05777v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05777.ClassicalMonoids
public import Papers.arxiv_2402_05777.GroupInclusions

/-!
# Embeddings of Classical Monoids, $\Sigma_n^3$, and Inclusions Among $\Sigma_n^t$

This module formalizes under standard Lean axioms the embeddings of the classical transformation
monoids $O_n, OP_n, M_n, OR_n$ into $\Sigma_n^t$, the characterization
$\Sigma_n^3 = T_n(\mathbf{r} \le 2) \cup OP_n$, the counterexamples for $t = 3, 4, 5$, and the
complete inclusion and covering structure of the family $\{\Sigma_n^t \mid 2 \le t \le n\}$ from
Sections 6 and 8 of Fernandes and Vernitski, *Groups of permutations preserving orientation
(parity) of subsets of a fixed size, and related monoids* (`arXiv:2402.05777v1`).

## Main declarations

* `Papers.arxiv_2402_05777.orderPreservingMonoid_le_sigmaMonoid`,
  `Papers.arxiv_2402_05777.orientationPreservingMonoid_le_sigmaMonoid_of_odd`,
  `Papers.arxiv_2402_05777.orientationPreservingMonoid_le_sigmaMonoid_of_mod_four_eq_three`,
  `Papers.arxiv_2402_05777.monotoneMonoid_le_sigmaMonoid_of_mod_four_eq_zero`,
  `Papers.arxiv_2402_05777.orientedMonoid_le_sigmaMonoid_of_mod_four_eq_one`,
  `Papers.arxiv_2402_05777.prop_embedding_of_classical_monoids`: inclusions of $O_n$, $OP_n$,
  $M_n$, and $OR_n$ into $\Sigma_n^t$ (Proposition `prop:embedding-of-classical-monoids`).
* `Papers.arxiv_2402_05777.sigmaMonoid_three`: $\Sigma_n^3 = T_n(\mathbf{r} \le 2) \cup OP_n$
  (Proposition `t=3`).
* `Papers.arxiv_2402_05777.exists_sigmaMonoid_three_notMem_orientationPreservingMonoid`,
  `Papers.arxiv_2402_05777.orientationPreservingMonoid_lt_sigmaMonoid_three`,
  `Papers.arxiv_2402_05777.exists_sigmaMonoid_four_not_rankLe_notMem_monotoneMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_four_ne_rankLe_union_monotoneMonoid`,
  `Papers.arxiv_2402_05777.exists_sigmaMonoid_five_not_rankLe_notMem_orientedMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_five_ne_rankLe_union_orientedMonoid`: counterexamples at
  $t = 3, 4, 5$.
* `Papers.arxiv_2402_05777.le_of_sigmaMonoid_le`,
  `Papers.arxiv_2402_05777.lt_of_sigmaMonoid_lt`,
  `Papers.arxiv_2402_05777.sigmaMonoid_eq_iff`,
  `Papers.arxiv_2402_05777.le_and_mod_of_sigmaMonoid_le`: necessity of $p \le q$ and the
  modulo-`4` condition (Lemmas `winclusion` and `inclusion`).
* `Papers.arxiv_2402_05777.sigmaMonoid_rankEq_subset`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankEq_subset_orderPreservingMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankEq_subset_orientationPreservingMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankEq_subset_monotoneMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankEq_subset_orientedMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankGe_eq_orderPreservingMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankGe_eq_orientationPreservingMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankGe_eq_monotoneMonoid`,
  `Papers.arxiv_2402_05777.sigmaMonoid_rankGe_eq_orientedMonoid`: rank-slice inclusions and
  equalities (Lemma `converse`).
* `Papers.arxiv_2402_05777.sigmaMonoid_le_sigmaMonoid_iff`,
  `Papers.arxiv_2402_05777.sigmaMonoid_covBy_iff`: complete inclusion characterization and Hasse
  diagram covering relation for $\{\Sigma_n^t \mid 2 \le t \le n\}$ (Theorem `relations`).

## Source correspondence

* Section 6 (lines 296–348): Proposition `prop:embedding-of-classical-monoids`, Proposition `t=3`,
  and the separation counterexamples for $t = 3, 4, 5$.
* Section 8 (lines 424–635): Lemma `winclusion`, Lemma `inclusion`, Lemma `converse`, Theorem
  `relations`, and the accompanying Hasse diagram (lines 580–627).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-! ### Private order-embedding, inversion, and transversal helpers -/

private theorem mem_sigmaMonoid_of_mapRank_le {n t : ℕ} (ht : 1 ≤ t)
    {f : Function.End (Fin n)} (hr : mapRank f ≤ t - 1) : f ∈ sigmaMonoid n t := by
  have h : f ∈ setRankLe (sigmaMonoid n t : Set (Function.End (Fin n))) (t - 1) := by
    rw [sigmaMonoid_rankLe ht, mem_setRankLe_iff]
    exact ⟨Set.mem_univ _, hr⟩
  exact (mem_setRankLe_iff.mp h).1

private theorem card_inversions_univ_eq_filter {k : ℕ} (β : Fin k → Fin k) :
    (Finset.univ.inversions β).card =
      (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ β p.2 < β p.1).card := by
  congr 1; ext ⟨i, j⟩; simp [Finset.mem_inversions]

private theorem card_inversions_image_strictMono {n m k r : ℕ}
    {g : Fin k → Fin n} (hg : StrictMono g) {h : Fin r → Fin m} (hh : StrictMono h)
    {f : Fin n → Fin m} {β : Fin k → Fin r} (hcomp : ∀ i, f (g i) = h (β i))
    (Y : Finset (Fin k)) :
    ((Y.image g).inversions f).card = (Y.inversions β).card := by
  symm
  refine Finset.card_bij (fun p _ => (g p.1, g p.2)) (fun ⟨i, j⟩ hp => ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq =>
      Prod.ext (hg.injective (Prod.mk.inj heq).1) (hg.injective (Prod.mk.inj heq).2))
    fun ⟨x, y⟩ hp => ?_
  · obtain ⟨hi, hj, hij, hβ⟩ := Finset.mem_inversions.mp hp
    refine Finset.mem_inversions.mpr
      ⟨Finset.mem_image_of_mem g hi, Finset.mem_image_of_mem g hj, hg hij, ?_⟩
    rw [hcomp j, hcomp i]; exact hh hβ
  · obtain ⟨hx, hy, hxy, hf⟩ := Finset.mem_inversions.mp hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [hcomp j, hcomp i] at hf
    exact ⟨(i, j), Finset.mem_inversions.mpr ⟨hi, hj, hg.lt_iff_lt.mp hxy, hh.lt_iff_lt.mp hf⟩, rfl⟩

private theorem cyclicDescentCount_map_strictMono {k n : ℕ} {h : Fin k → Fin n}
    (hh : StrictMono h) (l : List (Fin k)) :
    cyclicDescentCount (l.map h) = cyclicDescentCount l := by
  rw [cyclicDescentCount_def, cyclicDescentCount_def]
  refine Finset.card_bij (fun i _ => ⟨i.1, by simpa using i.isLt⟩)
    (fun i hi => ?_) (fun _ _ _ _ hij => Fin.ext (Fin.mk.inj hij)) fun j hj => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map,
      List.getElem_map] at hi ⊢
    exact hh.lt_iff_lt.mp hi
  · refine ⟨⟨j.1, by simp [j.isLt]⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map,
      List.getElem_map] at hj ⊢
    exact hh hj

private theorem cyclicAscentCount_map_strictMono {k n : ℕ} {h : Fin k → Fin n}
    (hh : StrictMono h) (l : List (Fin k)) :
    cyclicAscentCount (l.map h) = cyclicAscentCount l := by
  rw [cyclicAscentCount_def, cyclicAscentCount_def]
  refine Finset.card_bij (fun i _ => ⟨i.1, by simpa using i.isLt⟩)
    (fun i hi => ?_) (fun _ _ _ _ hij => Fin.ext (Fin.mk.inj hij)) fun j hj => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map,
      List.getElem_map] at hi ⊢
    exact hh.lt_iff_lt.mp hi
  · refine ⟨⟨j.1, by simp [j.isLt]⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map,
      List.getElem_map] at hj ⊢
    exact hh hj

private theorem finset_sort_eq_map_finRange {k n : ℕ} {g : Fin k → Fin n} (hg : StrictMono g) :
    (Finset.univ.image g).sort = (List.finRange k).map g := by
  have hnd : ((List.finRange k).map g).Nodup := (List.nodup_finRange k).map hg.injective
  have hperm : (Finset.univ.image g).sort.Perm ((List.finRange k).map g) :=
    (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort _).nodup hnd).mpr fun x => by
      simp [Finset.mem_sort]
  have hpw : ((List.finRange k).map g).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange k)).imp fun h => (hg h).le)
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hpw

private theorem finset_sort_sublist {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) :
    List.Sublist S.sort T.sort := by
  have hfilt : S.sort = T.sort.filter (fun x => decide (x ∈ S)) := by
    have hperm : S.sort.Perm (T.sort.filter (fun x => decide (x ∈ S))) :=
      (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort S).nodup
        ((Finset.sortedLT_sort T).nodup.filter _)).mpr fun x => by
          simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun hx => ⟨hST hx, hx⟩, fun h => h.2⟩
    exact hperm.eq_of_pairwise' (Finset.pairwise_sort S _) ((Finset.pairwise_sort T _).filter _)
  rw [hfilt]; exact List.filter_sublist

private theorem exists_transversal_superset {n : ℕ} (f : Fin n → Fin n) {Q : Finset (Fin n)}
    (hQinj : Set.InjOn f (Q : Set (Fin n))) :
    ∃ X : Finset (Fin n), Q ⊆ X ∧ X.card = mapRank f ∧ Set.InjOn f (X : Set (Fin n)) := by
  classical
  let R : Finset (Fin n) := Finset.univ.image f \ Q.image f
  have hpre : ∀ v ∈ R, ∃ x : Fin n, f x = v := fun v hv =>
    let ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1; ⟨x, hx⟩
  let pick : Fin n → Fin n := fun v =>
    if hv : v ∈ R then (hpre v hv).choose else if h0 : 0 < n then ⟨0, h0⟩ else v
  have hfpick : ∀ v ∈ R, f (pick v) = v := fun v hv => by
    simp only [pick, hv, ↓reduceDIte]; exact (hpre v hv).choose_spec
  have hpick_inj : Set.InjOn pick (R : Set (Fin n)) := fun u hu v hv h => by
    rw [← hfpick u hu, ← hfpick v hv, h]
  have hdisj : Disjoint Q (R.image pick) := Finset.disjoint_left.mpr fun x hxQ hxR => by
    obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hxR
    exact (Finset.mem_sdiff.mp hvR).2 (hfpick v hvR ▸ Finset.mem_image_of_mem f hxQ)
  refine ⟨Q ∪ R.image pick, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hpick_inj,
      ← Finset.card_image_of_injOn hQinj, add_comm, mapRank_def,
      Finset.card_sdiff_add_card_eq_card (Finset.image_subset_image (Finset.subset_univ Q))]
  · intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hQinj hx hy hxy
    · obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hy
      exact absurd (hxy.trans (hfpick v hvR) ▸ Finset.mem_image_of_mem f hx)
        (Finset.mem_sdiff.mp hvR).2
    · obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hx
      exact absurd (hxy.symm.trans (hfpick u huR) ▸ Finset.mem_image_of_mem f hy)
        (Finset.mem_sdiff.mp huR).2
    · obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hy
      rw [hfpick u huR, hfpick v hvR] at hxy; rw [hxy]

private theorem exists_factor_of_mem_sigmaMonoid {n t k : ℕ} {f : Function.End (Fin n)}
    (hf : f ∈ sigmaMonoid n t) (hk : mapRank f = k) {Q : Finset (Fin n)}
    (hQinj : Set.InjOn (f : Fin n → Fin n) (Q : Set (Fin n))) :
    ∃ (X : Finset (Fin n)) (g h : Fin k → Fin n) (β : Equiv.Perm (Fin k)),
      Q ⊆ X ∧ StrictMono g ∧ StrictMono h ∧ Finset.univ.image g = X ∧
      (∀ i, f (g i) = h (β i)) ∧ β ∈ gammaGroup k t := by
  let f' : Fin n → Fin n := f
  obtain ⟨X, hQX, hXcard, hXinj⟩ := exists_transversal_superset f' hQinj
  rw [hk] at hXcard
  let eL : Fin k ≃o X := X.orderIsoOfFin hXcard
  let eR : Fin k ≃o (Finset.univ.image f') :=
    (Finset.univ.image f').orderIsoOfFin ((mapRank_def f').symm.trans hk)
  let g : Fin k → Fin n := fun i => (eL i).1
  let h : Fin k → Fin n := fun i => (eR i).1
  have hg : StrictMono g := fun _ _ hij => eL.strictMono hij
  have hh : StrictMono h := fun _ _ hij => eR.strictMono hij
  let βFun : Fin k → Fin k := fun i =>
    eR.symm ⟨f' (g i), Finset.mem_image_of_mem f' (Finset.mem_univ _)⟩
  have hβ_inj : Function.Injective βFun := fun i j hij =>
    hg.injective (hXinj (eL i).2 (eL j).2 (congrArg Subtype.val (eR.symm.injective hij)))
  let β : Equiv.Perm (Fin k) :=
    Equiv.ofBijective βFun ⟨hβ_inj, Finite.injective_iff_surjective.mp hβ_inj⟩
  have himg : Finset.univ.image g = X := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (eL i).2, fun hx => ⟨eL.symm ⟨x, hx⟩, by simp⟩⟩
  have hcomp : ∀ i, f' (g i) = h (β i) := fun i => by
    change f' (g i) = (eR (eR.symm ⟨f' (g i), _⟩)).1; simp
  have hβ : β ∈ gammaGroup k t := by
    rw [mem_gammaGroup_iff]
    intro Y hY
    have hinj : Set.InjOn f' ((Y.image g : Finset (Fin n)) : Set (Fin n)) := fun x hx y hy hxy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [hcomp i, hcomp j] at hxy; rw [β.injective (hh.injective hxy)]
    have hev := (mem_sigmaMonoid_iff.mp hf) (Y.image g)
      ((Finset.card_image_of_injective Y hg.injective).trans hY) hinj
    rwa [card_inversions_image_strictMono hg hh hcomp Y] at hev
  exact ⟨X, g, h, β, hQX, hg, hh, himg, hcomp, hβ⟩

/-! ### Section 6: Embeddings of $O_n, OP_n, M_n, OR_n$ into $\Sigma_n^t$ -/

/-- For every `n` and `t`, the order-preserving monoid $O_n$ is contained in $\Sigma_n^t$. -/
theorem orderPreservingMonoid_le_sigmaMonoid (n t : ℕ) :
    orderPreservingMonoid n ≤ sigmaMonoid n t := by
  intro f hf
  let f' : Fin n → Fin n := f
  change f ∈ sigmaMonoid n t
  rw [mem_sigmaMonoid_iff]
  have hmono : Monotone f' := mem_orderPreservingMonoid_iff.mp hf
  intro S _ _
  change Even (S.inversions f').card
  have hemp : S.inversions f' = ∅ := by
    ext ⟨u, v⟩; simp only [Finset.mem_inversions, Finset.notMem_empty, iff_false]
    rintro ⟨-, -, huv, hfv⟩; exact not_lt_of_ge (hmono huv.le) hfv
  simp [hemp]

/-- For every odd `t` with `2 ≤ t ≤ n`, the orientation-preserving monoid $OP_n$ is contained in
$\Sigma_n^t$. -/
theorem orientationPreservingMonoid_le_sigmaMonoid_of_odd {n t : ℕ}
    (ht1 : 2 ≤ t) (ht2 : t ≤ n) (hodd : Odd t) :
    orientationPreservingMonoid n ≤ sigmaMonoid n t := by
  have hZ : cyclicShiftGroup n ≤ gammaGroup n t := by
    rw [cyclicShiftGroup_eq_closure, Subgroup.closure_le, Set.singleton_subset_iff]
    exact (sigmaPerm_mem_gammaGroup_iff ht1 ht2).mpr hodd
  rw [orientationPreservingMonoid_eq_closure n, Submonoid.closure_le]
  rintro f (hf | ⟨σ, hσ, rfl⟩)
  · exact orderPreservingMonoid_le_sigmaMonoid n t hf
  · exact (perm_mem_sigmaMonoid_iff σ).mpr (hZ hσ)

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 3`, $OP_n$ is contained in $\Sigma_n^t$. -/
theorem orientationPreservingMonoid_le_sigmaMonoid_of_mod_four_eq_three {n t : ℕ}
    (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) (hmod : t % 4 = 3) :
    orientationPreservingMonoid n ≤ sigmaMonoid n t :=
  orientationPreservingMonoid_le_sigmaMonoid_of_odd ht1 (by omega) (Nat.odd_iff.mpr (by omega))

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 0`, $M_n$ is contained in $\Sigma_n^t$. -/
theorem monotoneMonoid_le_sigmaMonoid_of_mod_four_eq_zero {n t : ℕ}
    (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) (hmod : t % 4 = 0) :
    monotoneMonoid n ≤ sigmaMonoid n t := by
  rw [monotoneMonoid_eq_closure n, Submonoid.closure_le]
  rintro f (hf | hrho)
  · exact orderPreservingMonoid_le_sigmaMonoid n t hf
  · rw [Set.mem_singleton_iff.mp hrho]
    exact (perm_mem_sigmaMonoid_iff (rhoPerm n)).mpr
      ((rhoPerm_mem_gammaGroup_iff (by omega)).mpr (Or.inl hmod))

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 1`, $OR_n$ is contained in $\Sigma_n^t$. -/
theorem orientedMonoid_le_sigmaMonoid_of_mod_four_eq_one {n t : ℕ}
    (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) (hmod : t % 4 = 1) :
    orientedMonoid n ≤ sigmaMonoid n t := by
  have hD : dihedralPermGroup n ≤ gammaGroup n t := by
    rw [gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one ht1 ht2 hmod]
  rw [orientedMonoid_eq_closure n, Submonoid.closure_le]
  rintro f (hf | ⟨σ, hσ, rfl⟩)
  · exact orderPreservingMonoid_le_sigmaMonoid n t hf
  · exact (perm_mem_sigmaMonoid_iff σ).mpr (hD hσ)

/-- Embeddings of the classical monoids $O_n, OP_n, M_n, OR_n$ into $\Sigma_n^t$
(Proposition `prop:embedding-of-classical-monoids`): $O_n \le \Sigma_n^t$ for all `n, t` (in
particular all `2 ≤ t ≤ n`), and for `2 ≤ t ≤ n - 2` the modulo-`4` embeddings of $OP_n$, $M_n$,
and $OR_n$. -/
theorem prop_embedding_of_classical_monoids (n t : ℕ) :
    orderPreservingMonoid n ≤ sigmaMonoid n t ∧
    (2 ≤ t → t ≤ n - 2 →
      (t % 4 = 3 → orientationPreservingMonoid n ≤ sigmaMonoid n t) ∧
      (t % 4 = 0 → monotoneMonoid n ≤ sigmaMonoid n t) ∧
      (t % 4 = 1 → orientedMonoid n ≤ sigmaMonoid n t)) :=
  ⟨orderPreservingMonoid_le_sigmaMonoid n t, fun ht1 ht2 =>
   ⟨orientationPreservingMonoid_le_sigmaMonoid_of_mod_four_eq_three ht1 ht2,
    monotoneMonoid_le_sigmaMonoid_of_mod_four_eq_zero ht1 ht2,
    orientedMonoid_le_sigmaMonoid_of_mod_four_eq_one ht1 ht2⟩⟩

/-! ### Section 6: Characterization of $\Sigma_n^3$ and counterexamples at $t = 3, 4, 5$ -/

private theorem even_inversions_iff_isCyclicSeq_of_card_three {n : ℕ} {f : Fin n → Fin n}
    {S : Finset (Fin n)} (hS : S.card = 3) (hinj : Set.InjOn f (S : Set (Fin n))) :
    Even (S.inversions f).card ↔ IsCyclicSeq (S.sort.map f) := by
  have hlen : S.sort.length = 3 := (Finset.length_sort _).trans hS
  match hsort : S.sort with
  | [x, y, z] =>
    have hpw := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
    rw [hsort] at hpw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    obtain ⟨⟨hxy, hxz⟩, hyz, -⟩ := hpw
    have hSeq : S = {x, y, z} := by
      ext u; rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]; simp
    have hxS : x ∈ S := by rw [hSeq]; simp
    have hyS : y ∈ S := by rw [hSeq]; simp
    have hzS : z ∈ S := by rw [hSeq]; simp
    have hfx_fy : (f x).1 ≠ (f y).1 := fun h => hxy.ne (hinj hxS hyS (Fin.ext h))
    have hfy_fz : (f y).1 ≠ (f z).1 := fun h => hyz.ne (hinj hyS hzS (Fin.ext h))
    have hfx_fz : (f x).1 ≠ (f z).1 := fun h => hxz.ne (hinj hxS hzS (Fin.ext h))
    let P : Finset (Fin n × Fin n) := {(x, y), (x, z), (y, z)}
    have hinv_eq : S.inversions f = P.filter (fun p => f p.2 < f p.1) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_inversions, hSeq, Finset.mem_filter, P, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, huv, hfv⟩
        · exact absurd huv (lt_irrefl _)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hfv⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hfv⟩
        · exact absurd (hxy.trans huv) (lt_irrefl _)
        · exact absurd huv (lt_irrefl _)
        · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), hfv⟩
        · exact absurd (hxz.trans huv) (lt_irrefl _)
        · exact absurd (hyz.trans huv) (lt_irrefl _)
        · exact absurd huv (lt_irrefl _)
      · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hfv⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), hxy, hfv⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), hxz, hfv⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hyz, hfv⟩
    have hcard_inv : (S.inversions f).card =
        (if f y < f x then 1 else 0) + (if f z < f x then 1 else 0) +
          (if f z < f y then 1 else 0) := by
      rw [hinv_eq, Finset.card_filter, Finset.sum_insert (by simp [hyz.ne, hxy.ne]),
        Finset.sum_insert (by simp [hxy.ne]), Finset.sum_singleton]
      ring
    have hdesc : cyclicDescentCount [f x, f y, f z] =
        (if f y < f x then 1 else 0) + (if f z < f y then 1 else 0) +
          (if f x < f z then 1 else 0) := by
      rw [cyclicDescentCount_def, Finset.card_filter]
      exact Fin.sum_univ_three (fun i : Fin 3 =>
        if ([f x, f y, f z] : List (Fin n))[(i.1 + 1) % 3]'(Nat.mod_lt _ (by omega)) <
          ([f x, f y, f z] : List (Fin n))[i.1] then (1 : ℕ) else 0)
    rw [hsort, List.map_cons, List.map_cons, List.map_cons, List.map_nil, isCyclicSeq_def,
      hdesc, hcard_inv, Nat.even_iff]
    simp only [Fin.lt_def]
    split_ifs <;> first | decide | omega
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen

/-- The monoid $\Sigma_n^3$ is the union of all transformations of rank at most `2` and the
orientation-preserving monoid $OP_n$. -/
theorem sigmaMonoid_three (n : ℕ) :
    (sigmaMonoid n 3 : Set (Function.End (Fin n))) =
      setRankLe (Set.univ : Set (Function.End (Fin n))) 2 ∪
        (orientationPreservingMonoid n : Set (Function.End (Fin n))) := by
  ext f
  let f' : Fin n → Fin n := f
  simp only [SetLike.mem_coe, Set.mem_union, mem_setRankLe_iff, Set.mem_univ, true_and]
  constructor
  · intro hf
    by_cases hr : mapRank f ≤ 2
    · exact Or.inl hr
    · right
      refine (mem_orientationPreservingMonoid_iff_forall_inj_width_three (by omega)).mpr
        fun S hS hinj => ?_
      change IsOrientationPreservingPartial (PFun.res f' (S : Set (Fin n)))
      rw [isOrientationPreservingPartial_res_iff]
      exact (even_inversions_iff_isCyclicSeq_of_card_three hS hinj).mp
        ((mem_sigmaMonoid_iff.mp hf) S hS hinj)
  · rintro (hr | hOP)
    · exact mem_sigmaMonoid_of_mapRank_le (by decide) hr
    · by_cases hn : 3 ≤ n
      · exact orientationPreservingMonoid_le_sigmaMonoid_of_odd (by decide) hn (by decide) hOP
      · exact mem_sigmaMonoid_of_mapRank_le (by decide) ((mapRank_le_card f).trans (by omega))

/-- For `4 ≤ n`, there exists a transformation in $\Sigma_n^3$ outside $OP_n$. -/
theorem exists_sigmaMonoid_three_notMem_orientationPreservingMonoid {n : ℕ} (hn : 4 ≤ n) :
    ∃ f ∈ sigmaMonoid n 3, f ∉ orientationPreservingMonoid n := by
  let f : Function.End (Fin n) := fun x =>
    if x.1 = 0 ∨ x.1 = 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hrank : mapRank f ≤ 2 := by
    rw [mapRank_def]
    have hsub : Finset.univ.image (f : Fin n → Fin n) ⊆
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy; dsimp only [f]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hf_notOP : f ∉ orientationPreservingMonoid n := by
    intro hOP
    have hcyc : IsCyclicSeq ((Finset.univ : Finset (Fin n)).sort.map (f : Fin n → Fin n)) := by
      rw [Fin.sort_univ, ← partialImageSeq_coe]
      exact (isOrientationPreservingPartial_def _).mp (mem_orientationPreservingMonoid_iff.mp hOP)
    let g : Fin 4 → Fin n := fun i => ⟨i.1, by omega⟩
    have hg : StrictMono g := fun _ _ hij => hij
    have hsub : IsCyclicSeq (((List.finRange 4).map g).map (f : Fin n → Fin n)) := by
      rw [← finset_sort_eq_map_finRange hg]
      exact hcyc.sublist ((finset_sort_sublist (Finset.subset_univ _)).map _)
    have hval : ((List.finRange 4).map g).map (f : Fin n → Fin n) =
        ([0, 1, 0, 1] : List (Fin 4)).map g := by
      change [f (g 0), f (g 1), f (g 2), f (g 3)] = [g 0, g 1, g 0, g 1]; simp [f, g]
    rw [hval, isCyclicSeq_def, cyclicDescentCount_map_strictMono hg, cyclicDescentCount_def] at hsub
    exact absurd hsub (by decide)
  exact ⟨f, mem_sigmaMonoid_of_mapRank_le (by decide) hrank, hf_notOP⟩

/-- For `4 ≤ n`, $OP_n$ is strictly contained in $\Sigma_n^3$. -/
theorem orientationPreservingMonoid_lt_sigmaMonoid_three {n : ℕ} (hn : 4 ≤ n) :
    orientationPreservingMonoid n < sigmaMonoid n 3 := by
  refine lt_of_le_of_ne
    (orientationPreservingMonoid_le_sigmaMonoid_of_odd (by decide) (by omega) (by decide)) ?_
  intro heq
  obtain ⟨f, hfS, hfOP⟩ := exists_sigmaMonoid_three_notMem_orientationPreservingMonoid hn
  exact hfOP (heq ▸ hfS)

private def tailMap {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (β : Equiv.Perm (Fin k)) :
    Function.End (Fin n) := fun x =>
  ⟨(β ⟨if x.1 ≤ n - k then 0 else x.1 - (n - k), by have := x.isLt; split_ifs <;> omega⟩).1,
    by omega⟩

private theorem tailMap_apply_tail {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (β : Equiv.Perm (Fin k))
    (i : Fin k) :
    tailMap hk hkn β ⟨n - k + i.1, by have := i.isLt; omega⟩ = ⟨(β i).1, by omega⟩ :=
  Fin.ext <| congrArg (fun j : Fin k => (β j).1) (Fin.ext (by dsimp; split_ifs <;> omega))

private theorem tailMap_rank_and_mem {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (β : Equiv.Perm (Fin k))
    (hβ : Even (Finset.univ.inversions (⇑β : Fin k → Fin k)).card) :
    mapRank (tailMap hk hkn β) = k ∧ tailMap hk hkn β ∈ sigmaMonoid n k := by
  let f' : Fin n → Fin n := tailMap hk hkn β
  let emb : Fin k → Fin n := fun i => ⟨i.1, by omega⟩
  have hemb : StrictMono emb := fun _ _ hij => hij
  have himg_sub : Finset.univ.image f' ⊆ Finset.univ.image emb := fun y hy => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have himg_eq : Finset.univ.image f' = Finset.univ.image emb := by
    refine Finset.Subset.antisymm himg_sub fun y hy => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨⟨n - k + (β.symm j).1, by have := (β.symm j).isLt; omega⟩,
      Finset.mem_univ _, ?_⟩
    simpa [f', emb] using tailMap_apply_tail hk hkn β (β.symm j)
  refine ⟨by change mapRank f' = k; rw [mapRank_def, himg_eq,
    Finset.card_image_of_injective _ hemb.injective, Finset.card_fin], ?_⟩
  rw [mem_sigmaMonoid_iff]
  intro S hS hinj
  change Even (S.inversions f').card
  have hSimg : S.image f' = Finset.univ.image emb :=
    Finset.eq_of_subset_of_card_le
      ((Finset.image_subset_image (Finset.subset_univ S)).trans himg_sub)
      (by rw [Finset.card_image_of_injOn hinj, hS,
        Finset.card_image_of_injective _ hemb.injective, Finset.card_fin])
  have hpre : ∀ i : Fin k, ∃ x ∈ S, f' x = emb (β i) := fun i =>
    Finset.mem_image.mp (hSimg ▸ Finset.mem_image_of_mem emb (Finset.mem_univ (β i)))
  have huniq : ∀ (i : Fin k) (x : Fin n), f' x = emb (β i) →
      (if x.1 ≤ n - k then 0 else x.1 - (n - k)) = i.1 := fun i x hfx => by
    have hval : (β ⟨if x.1 ≤ n - k then 0 else x.1 - (n - k),
        by have := x.isLt; split_ifs <;> omega⟩ : Fin k) = β i :=
      Fin.ext (by simpa [f', tailMap, emb] using congrArg Fin.val hfx)
    exact congrArg Fin.val (β.injective hval)
  obtain ⟨x0, hx0S, hfx0⟩ := hpre ⟨0, hk⟩
  have hx0_le : x0.1 ≤ n - k := by
    have h0 := huniq ⟨0, hk⟩ x0 hfx0; dsimp at h0; split_ifs at h0 <;> omega
  let g : Fin k → Fin n := fun i => if i.1 = 0 then x0 else ⟨n - k + i.1, by have := i.isLt; omega⟩
  have hg : StrictMono g := fun i j hij => by
    have hij' : i.1 < j.1 := hij
    change (g i).1 < (g j).1; dsimp only [g]
    split_ifs
    · omega
    · dsimp; omega
    · omega
    · dsimp; omega
  have hSeq : Finset.univ.image g = S :=
    Finset.eq_of_subset_of_card_le
      (fun u hu => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        dsimp only [g]
        split_ifs with hi0
        · exact hx0S
        · obtain ⟨x, hxS, hfx⟩ := hpre i
          have hx_eq : x = ⟨n - k + i.1, by have := i.isLt; omega⟩ := Fin.ext <| by
            have hu := huniq i x hfx; dsimp; split_ifs at hu <;> omega
          exact hx_eq ▸ hxS)
      (by rw [hS, Finset.card_image_of_injective _ hg.injective, Finset.card_fin])
  have hcomp : ∀ i : Fin k, f' (g i) = emb (β i) := fun i => by
    dsimp only [g]
    split_ifs with hi0
    · have hi : i = ⟨0, hk⟩ := Fin.ext hi0; exact hi ▸ hfx0
    · exact tailMap_apply_tail hk hkn β i
  rwa [← hSeq, card_inversions_image_strictMono hg hemb hcomp Finset.univ]

/-- For `4 ≤ n`, there exists a transformation in $\Sigma_n^4$ of rank `4` outside $M_n$. -/
theorem exists_sigmaMonoid_four_not_rankLe_notMem_monotoneMonoid {n : ℕ} (hn : 4 ≤ n) :
    ∃ f ∈ sigmaMonoid n 4, ¬ mapRank f ≤ 3 ∧ f ∉ monotoneMonoid n := by
  let β : Equiv.Perm (Fin 4) :=
    { toFun := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
      invFun := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
      left_inv := by decide
      right_inv := by decide }
  have hβ : Even (Finset.univ.inversions (⇑β : Fin 4 → Fin 4)).card := by
    rw [card_inversions_univ_eq_filter]; decide
  obtain ⟨hrank, hf_mem⟩ := tailMap_rank_and_mem (by decide) hn β hβ
  refine ⟨tailMap (by decide) hn β, hf_mem, by omega, ?_⟩
  rw [mem_monotoneMonoid_iff]
  have hv4 := tailMap_apply_tail (by decide) hn β 0
  have hv3 := tailMap_apply_tail (by decide) hn β 1
  have hv2 := tailMap_apply_tail (by decide) hn β 2
  rintro (hmono | hanti)
  · have hle := hmono (show (⟨n - 4 + (1 : Fin 4).1, by omega⟩ : Fin n) ≤
        ⟨n - 4 + (2 : Fin 4).1, by omega⟩ by simp [Fin.le_def])
    rw [hv3, hv2, Fin.le_def] at hle; dsimp [β] at hle; omega
  · have hle := hanti (show (⟨n - 4 + (0 : Fin 4).1, by omega⟩ : Fin n) ≤
        ⟨n - 4 + (1 : Fin 4).1, by omega⟩ by simp [Fin.le_def])
    rw [hv4, hv3, Fin.le_def] at hle; dsimp [β] at hle; omega

/-- For `4 ≤ n`, $\Sigma_n^4$ is strictly larger than $T_n(\mathbf{r} \le 3) \cup M_n$. -/
theorem sigmaMonoid_four_ne_rankLe_union_monotoneMonoid {n : ℕ} (hn : 4 ≤ n) :
    (sigmaMonoid n 4 : Set (Function.End (Fin n))) ≠
      setRankLe (Set.univ : Set (Function.End (Fin n))) 3 ∪
        (monotoneMonoid n : Set (Function.End (Fin n))) := by
  intro heq
  obtain ⟨f, hfS, hrank, hfM⟩ := exists_sigmaMonoid_four_not_rankLe_notMem_monotoneMonoid hn
  have hmem : f ∈ setRankLe (Set.univ : Set (Function.End (Fin n))) 3 ∪
      (monotoneMonoid n : Set (Function.End (Fin n))) := heq ▸ hfS
  rcases hmem with hle | hM
  · exact hrank (mem_setRankLe_iff.mp hle).2
  · exact hfM hM

/-- For `5 ≤ n`, there exists a transformation in $\Sigma_n^5$ of rank `5` outside $OR_n$. -/
theorem exists_sigmaMonoid_five_not_rankLe_notMem_orientedMonoid {n : ℕ} (hn : 5 ≤ n) :
    ∃ f ∈ sigmaMonoid n 5, ¬ mapRank f ≤ 4 ∧ f ∉ orientedMonoid n := by
  let β : Equiv.Perm (Fin 5) :=
    { toFun := fun i => match i with | 0 => 3 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 0
      invFun := fun i => match i with | 0 => 4 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 1
      left_inv := by decide
      right_inv := by decide }
  have hβ : Even (Finset.univ.inversions (⇑β : Fin 5 → Fin 5)).card := by
    rw [card_inversions_univ_eq_filter]; decide
  obtain ⟨hrank, hf_mem⟩ := tailMap_rank_and_mem (by decide) hn β hβ
  refine ⟨tailMap (by decide) hn β, hf_mem, by omega, fun hOR => ?_⟩
  let f' : Fin n → Fin n := tailMap (by decide) hn β
  have hor : IsOrientedSeq ((Finset.univ : Finset (Fin n)).sort.map f') := by
    rw [Fin.sort_univ, ← partialImageSeq_coe]
    exact (isOrientedPartial_def _).mp (mem_orientedMonoid_iff.mp hOR)
  let emb : Fin 5 → Fin n := fun i => ⟨i.1, by omega⟩
  have hemb : StrictMono emb := fun _ _ hij => hij
  let g : Fin 4 → Fin n := fun i => ⟨n - 5 + (i.1 + 1), by have := i.isLt; omega⟩
  have hg : StrictMono g := fun i j hij => by
    change n - 5 + (i.1 + 1) < n - 5 + (j.1 + 1); have : i.1 < j.1 := hij; omega
  have hsub : IsOrientedSeq (((List.finRange 4).map g).map f') := by
    rw [← finset_sort_eq_map_finRange hg]
    exact hor.sublist ((finset_sort_sublist (Finset.subset_univ _)).map _)
  have hval : ((List.finRange 4).map g).map f' = ([4, 1, 2, 0] : List (Fin 5)).map emb := by
    change [f' (g 0), f' (g 1), f' (g 2), f' (g 3)] = [emb 4, emb 1, emb 2, emb 0]
    have h1 := tailMap_apply_tail (by decide) hn β 1
    have h2 := tailMap_apply_tail (by decide) hn β 2
    have h3 := tailMap_apply_tail (by decide) hn β 3
    have h4 := tailMap_apply_tail (by decide) hn β 4
    simpa [f', g, emb, β] using And.intro h1 (And.intro h2 (And.intro h3 h4))
  rw [hval, isOrientedSeq_def, isCyclicSeq_def, isAntiCyclicSeq_def,
    cyclicDescentCount_map_strictMono hemb, cyclicAscentCount_map_strictMono hemb,
    cyclicDescentCount_def, cyclicAscentCount_def] at hsub
  exact absurd hsub (by decide)

/-- For `5 ≤ n`, $\Sigma_n^5$ is strictly larger than $T_n(\mathbf{r} \le 4) \cup OR_n$. -/
theorem sigmaMonoid_five_ne_rankLe_union_orientedMonoid {n : ℕ} (hn : 5 ≤ n) :
    (sigmaMonoid n 5 : Set (Function.End (Fin n))) ≠
      setRankLe (Set.univ : Set (Function.End (Fin n))) 4 ∪
        (orientedMonoid n : Set (Function.End (Fin n))) := by
  intro heq
  obtain ⟨f, hfS, hrank, hfOR⟩ := exists_sigmaMonoid_five_not_rankLe_notMem_orientedMonoid hn
  have hmem : f ∈ setRankLe (Set.univ : Set (Function.End (Fin n))) 4 ∪
      (orientedMonoid n : Set (Function.End (Fin n))) := heq ▸ hfS
  rcases hmem with hle | hOR
  · exact hrank (mem_setRankLe_iff.mp hle).2
  · exact hfOR hOR

/-! ### Section 8: Necessary conditions for $\Sigma_n^p \le \Sigma_n^q$ -/

/-- For `p, q ∈ {2, ..., n}`, if `sigmaMonoid n p ≤ sigmaMonoid n q` then `p ≤ q`. -/
theorem le_of_sigmaMonoid_le {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n)
    (h : sigmaMonoid n p ≤ sigmaMonoid n q) : p ≤ q := by
  by_contra hlt
  have hqp : q < p := Nat.lt_of_not_ge hlt
  let f' : Fin n → Fin n := fun x =>
    if x.1 = 0 then ⟨1, by omega⟩
    else if x.1 = 1 then ⟨0, by omega⟩
    else if x.1 ≤ p - 2 then x
    else ⟨p - 2, by omega⟩
  let f : Function.End (Fin n) := f'
  have hrank : mapRank f ≤ p - 1 := by
    rw [mapRank_def]
    let T : Finset (Fin n) := Finset.univ.filter fun y : Fin n => y.1 < p - 1
    have hsub : Finset.univ.image f' ⊆ T := fun y hy => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, f']
      split_ifs <;> (try dsimp only) <;> omega
    have hcardT : T.card = p - 1 := by simp only [T, Fin.card_filter_val_lt]; omega
    exact (Finset.card_le_card hsub).trans_eq hcardT
  have hf_mem_q : f ∈ sigmaMonoid n q := h (mem_sigmaMonoid_of_mapRank_le (by omega) hrank)
  let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.1 < q
  have hScard : S.card = q := by simp only [S, Fin.card_filter_val_lt]; exact Nat.min_eq_right hq2
  have hfx_on_S : ∀ x ∈ S, f' x =
      if x.1 = 0 then ⟨1, by omega⟩ else if x.1 = 1 then ⟨0, by omega⟩ else x := fun x hx => by
    have hxlt : x.1 < q := (Finset.mem_filter.mp hx).2
    dsimp only [f']; split_ifs <;> first | rfl | omega
  have hSinj : Set.InjOn f' (S : Set (Fin n)) := fun x hx y hy hxy => by
    rw [hfx_on_S x hx, hfx_on_S y hy] at hxy
    have hxlt : x.1 < q := (Finset.mem_filter.mp hx).2
    have hylt : y.1 < q := (Finset.mem_filter.mp hy).2
    have hv := congrArg Fin.val hxy
    split_ifs at hv <;> (try dsimp at hv) <;> exact Fin.ext (by omega)
  have hinv : S.inversions f' = {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_inversions, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, huv, hfv⟩
      rw [hfx_on_S u hu, hfx_on_S v hv] at hfv
      have huv' : u.1 < v.1 := huv
      have hfv' : _ < _ := Fin.lt_def.mp hfv
      split_ifs at hfv' <;> (try dsimp at hfv') <;>
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl⟩
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ S := by simp [S]; omega
      have h1 : (⟨1, by omega⟩ : Fin n) ∈ S := by simp [S]; omega
      refine ⟨h0, h1, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rw [hfx_on_S _ h0, hfx_on_S _ h1]
      exact Fin.lt_def.mpr (by simp)
  have hev := (mem_sigmaMonoid_iff.mp hf_mem_q) S hScard hSinj
  change Even (S.inversions f').card at hev
  rw [hinv, Finset.card_singleton] at hev
  exact absurd hev (by decide)

/-- For `p, q ∈ {2, ..., n}`, strict containment `sigmaMonoid n p < sigmaMonoid n q` implies
`p < q`. -/
theorem lt_of_sigmaMonoid_lt {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n)
    (h : sigmaMonoid n p < sigmaMonoid n q) : p < q :=
  lt_of_le_of_ne (le_of_sigmaMonoid_le hp1 hp2 hq1 hq2 h.le) fun heq => h.ne (heq ▸ rfl)

/-- For `p, q ∈ {2, ..., n}`, the monoids `sigmaMonoid n p` and `sigmaMonoid n q` are equal if and
only if `p = q`. -/
theorem sigmaMonoid_eq_iff {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n) :
    sigmaMonoid n p = sigmaMonoid n q ↔ p = q :=
  ⟨fun h => le_antisymm (le_of_sigmaMonoid_le hp1 hp2 hq1 hq2 h.le)
      (le_of_sigmaMonoid_le hq1 hq2 hp1 hp2 h.ge),
   fun h => h ▸ rfl⟩

/-- For `p, q ∈ {2, ..., n}`, if `sigmaMonoid n p ≤ sigmaMonoid n q` then `p ≤ q` and
`p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4`. -/
theorem le_and_mod_of_sigmaMonoid_le {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n)
    (h : sigmaMonoid n p ≤ sigmaMonoid n q) :
    p ≤ q ∧ (p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4) := by
  have hpq : p ≤ q := le_of_sigmaMonoid_le hp1 hp2 hq1 hq2 h
  have hΓ : gammaGroup n p ≤ gammaGroup n q := fun σ hσ =>
    (perm_mem_sigmaMonoid_iff σ).mp (h ((perm_mem_sigmaMonoid_iff σ).mpr hσ))
  exact ⟨hpq, (gammaGroup_le_gammaGroup_iff_of_le hp1 hpq hq2).mp hΓ⟩

/-! ### Section 8: Rank-slice inclusions and equalities -/

/-- For `2 ≤ p ≤ q ≤ k`, if `p % 4 = 2`, `q % 4 = 1`, or `p % 4 = q % 4`, then
$\Sigma_n^p(\mathbf{r} = k) \subseteq \Sigma_n^q(\mathbf{r} = k)$. -/
theorem sigmaMonoid_rankEq_subset {n p q k : ℕ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hqk : q ≤ k)
    (hmod : p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4) :
    setRankEq (sigmaMonoid n p : Set (Function.End (Fin n))) k ⊆
      setRankEq (sigmaMonoid n q : Set (Function.End (Fin n))) k := by
  intro f hf_eq
  obtain ⟨hf, hk⟩ := mem_setRankEq_iff.mp hf_eq
  refine mem_setRankEq_iff.mpr ⟨?_, hk⟩
  rw [SetLike.mem_coe, mem_sigmaMonoid_iff]
  intro Q hQ hQinj
  obtain ⟨X, g, h, β, hQX, hg, hh, himg, hcomp, hβp⟩ :=
    exists_factor_of_mem_sigmaMonoid hf hk hQinj
  have hβq : β ∈ gammaGroup k q := (gammaGroup_le_gammaGroup_iff_of_le hp hpq hqk).mpr hmod hβp
  let Y : Finset (Fin k) := Finset.univ.filter fun i => g i ∈ Q
  have hYimg : Y.image g = Q := by
    ext x; simp only [Y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hgi⟩ => hgi ▸ hi, fun hxQ => ?_⟩
    obtain ⟨i, -, hgi⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hxQ)
    exact ⟨i, hgi.symm ▸ hxQ, hgi⟩
  have hYcard : Y.card = q := by
    rw [← Finset.card_image_of_injective Y hg.injective, hYimg, hQ]
  have hev := (mem_gammaGroup_iff.mp hβq) Y hYcard
  rwa [← card_inversions_image_strictMono hg hh hcomp Y, hYimg] at hev

/-- For `2 ≤ t`, `t + 2 ≤ k`, and `t % 4 = 2`, every element of $\Sigma_n^t(\mathbf{r} = k)$
belongs to $O_n$. -/
theorem sigmaMonoid_rankEq_subset_orderPreservingMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hmod : t % 4 = 2) :
    setRankEq (sigmaMonoid n t : Set (Function.End (Fin n))) k ⊆
      (orderPreservingMonoid n : Set (Function.End (Fin n))) := by
  intro f hf_eq
  let f' : Fin n → Fin n := f
  obtain ⟨hf, hk⟩ := mem_setRankEq_iff.mp hf_eq
  rw [SetLike.mem_coe, mem_orderPreservingMonoid_iff_forall_inj_width_two]
  intro Q _ hQinj
  obtain ⟨X, g, h, β, hQX, hg, hh, himg, hcomp, hβ⟩ :=
    exists_factor_of_mem_sigmaMonoid hf hk hQinj
  rw [gammaGroup_eq_bot_of_mod_four_eq_two ht (by omega) hmod, Subgroup.mem_bot] at hβ
  change IsOrderPreservingPartial (PFun.res f' (Q : Set (Fin n)))
  rw [isOrderPreservingPartial_res_iff]
  intro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hx)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hy)
  change f (g i) ≤ f (g j); rw [hcomp i, hcomp j, hβ]
  exact hh.monotone (hg.le_iff_le.mp hxy)

/-- For `2 ≤ t`, `t + 2 ≤ k`, and `t % 4 = 3`, every element of $\Sigma_n^t(\mathbf{r} = k)$
belongs to $OP_n$. -/
theorem sigmaMonoid_rankEq_subset_orientationPreservingMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hmod : t % 4 = 3) :
    setRankEq (sigmaMonoid n t : Set (Function.End (Fin n))) k ⊆
      (orientationPreservingMonoid n : Set (Function.End (Fin n))) := by
  intro f hf_eq
  let f' : Fin n → Fin n := f
  obtain ⟨hf, hk⟩ := mem_setRankEq_iff.mp hf_eq
  rw [SetLike.mem_coe, mem_orientationPreservingMonoid_iff_forall_inj_width_three (by omega)]
  intro Q _ hQinj
  obtain ⟨X, g, h, β, hQX, hg, hh, himg, hcomp, hβ⟩ :=
    exists_factor_of_mem_sigmaMonoid hf hk hQinj
  rw [gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three ht (by omega) hmod] at hβ
  have hβOP : IsCyclicSeq ((List.finRange k).map ⇑β) := by
    have hmem := (perm_mem_orientationPreservingMonoid_iff β).mpr hβ
    simpa [partialImageSeq_coe] using
      (isOrientationPreservingPartial_def _).mp (mem_orientationPreservingMonoid_iff.mp hmem)
  have hXcyc : IsCyclicSeq (X.sort.map f') := by
    rw [← himg, finset_sort_eq_map_finRange hg, List.map_map]
    have heq : f' ∘ g = h ∘ ⇑β := funext hcomp
    rw [heq, ← List.map_map, isCyclicSeq_def, cyclicDescentCount_map_strictMono hh]
    exact (isCyclicSeq_def _).mp hβOP
  change IsOrientationPreservingPartial (PFun.res f' (Q : Set (Fin n)))
  rw [isOrientationPreservingPartial_res_iff]
  exact hXcyc.sublist ((finset_sort_sublist hQX).map _)

/-- For `2 ≤ t`, `t + 2 ≤ k`, and `t % 4 = 0`, every element of $\Sigma_n^t(\mathbf{r} = k)$
belongs to $M_n$. -/
theorem sigmaMonoid_rankEq_subset_monotoneMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hmod : t % 4 = 0) :
    setRankEq (sigmaMonoid n t : Set (Function.End (Fin n))) k ⊆
      (monotoneMonoid n : Set (Function.End (Fin n))) := by
  intro f hf_eq
  let f' : Fin n → Fin n := f
  obtain ⟨hf, hk⟩ := mem_setRankEq_iff.mp hf_eq
  rw [SetLike.mem_coe, mem_monotoneMonoid_iff_forall_inj_width_four (by omega)]
  intro Q _ hQinj
  obtain ⟨X, g, h, β, hQX, hg, hh, himg, hcomp, hβ⟩ :=
    exists_factor_of_mem_sigmaMonoid hf hk hQinj
  rw [gammaGroup_eq_rhoGroup_of_mod_four_eq_zero ht (by omega) hmod, mem_rhoGroup_iff] at hβ
  change IsMonotonePartial (PFun.res f' (Q : Set (Fin n)))
  rw [isMonotonePartial_res_iff]
  rcases hβ with rfl | rfl
  · left
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hy)
    change f (g i) ≤ f (g j); rw [hcomp i, hcomp j]
    exact hh.monotone (hg.le_iff_le.mp hxy)
  · right
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hQX hy)
    change f (g j) ≤ f (g i); rw [hcomp i, hcomp j]
    exact hh.monotone ((rhoPerm_strictAnti k).antitone (hg.le_iff_le.mp hxy))

/-- For `2 ≤ t`, `t + 2 ≤ k`, and `t % 4 = 1`, every element of $\Sigma_n^t(\mathbf{r} = k)$
belongs to $OR_n$. -/
theorem sigmaMonoid_rankEq_subset_orientedMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hmod : t % 4 = 1) :
    setRankEq (sigmaMonoid n t : Set (Function.End (Fin n))) k ⊆
      (orientedMonoid n : Set (Function.End (Fin n))) := by
  intro f hf_eq
  let f' : Fin n → Fin n := f
  obtain ⟨hf, hk⟩ := mem_setRankEq_iff.mp hf_eq
  rw [SetLike.mem_coe, mem_orientedMonoid_iff_forall_inj_width_four (by omega)]
  intro Q _ hQinj
  obtain ⟨X, g, h, β, hQX, hg, hh, himg, hcomp, hβ⟩ :=
    exists_factor_of_mem_sigmaMonoid hf hk hQinj
  rw [gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one ht (by omega) hmod] at hβ
  have hβOR : IsOrientedSeq ((List.finRange k).map ⇑β) := by
    have hmem : (⇑β : Function.End (Fin k)) ∈ orientedMonoid k := by
      rw [orientedMonoid_eq_closure k]
      exact Submonoid.subset_closure (Set.mem_union_right _ ⟨β, hβ, rfl⟩)
    simpa [partialImageSeq_coe] using
      (isOrientedPartial_def _).mp (mem_orientedMonoid_iff.mp hmem)
  have hXor : IsOrientedSeq (X.sort.map f') := by
    rw [← himg, finset_sort_eq_map_finRange hg, List.map_map]
    have heq : f' ∘ g = h ∘ ⇑β := funext hcomp
    rw [heq, ← List.map_map, isOrientedSeq_def, isCyclicSeq_def, isAntiCyclicSeq_def,
      cyclicDescentCount_map_strictMono hh, cyclicAscentCount_map_strictMono hh,
      ← isCyclicSeq_def, ← isAntiCyclicSeq_def, ← isOrientedSeq_def]
    exact hβOR
  change IsOrientedPartial (PFun.res f' (Q : Set (Fin n)))
  rw [isOrientedPartial_res_iff]
  exact hXor.sublist ((finset_sort_sublist hQX).map _)

/-- For `2 ≤ t`, `t + 2 ≤ k`, and `t % 4 = 2`,
$\Sigma_n^t(\mathbf{r} \ge k) = O_n(\mathbf{r} \ge k)$. -/
theorem sigmaMonoid_rankGe_eq_orderPreservingMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hmod : t % 4 = 2) :
    setRankGe (sigmaMonoid n t : Set (Function.End (Fin n))) k =
      setRankGe (orderPreservingMonoid n : Set (Function.End (Fin n))) k := by
  ext f
  simp only [mem_setRankGe_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hf, hr⟩ => ⟨sigmaMonoid_rankEq_subset_orderPreservingMonoid ht (by omega)
      hmod (mem_setRankEq_iff.mpr ⟨hf, rfl⟩), hr⟩,
    fun ⟨hf, hr⟩ => ⟨orderPreservingMonoid_le_sigmaMonoid n t hf, hr⟩⟩

/-- For `2 ≤ t`, `t + 2 ≤ k ≤ n`, and `t % 4 = 3`,
$\Sigma_n^t(\mathbf{r} \ge k) = OP_n(\mathbf{r} \ge k)$. -/
theorem sigmaMonoid_rankGe_eq_orientationPreservingMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hkn : k ≤ n) (hmod : t % 4 = 3) :
    setRankGe (sigmaMonoid n t : Set (Function.End (Fin n))) k =
      setRankGe (orientationPreservingMonoid n : Set (Function.End (Fin n))) k := by
  ext f
  simp only [mem_setRankGe_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hf, hr⟩ => ⟨sigmaMonoid_rankEq_subset_orientationPreservingMonoid ht (by omega)
      hmod (mem_setRankEq_iff.mpr ⟨hf, rfl⟩), hr⟩,
    fun ⟨hf, hr⟩ => ⟨orientationPreservingMonoid_le_sigmaMonoid_of_mod_four_eq_three ht
      (by omega) hmod hf, hr⟩⟩

/-- For `2 ≤ t`, `t + 2 ≤ k ≤ n`, and `t % 4 = 0`,
$\Sigma_n^t(\mathbf{r} \ge k) = M_n(\mathbf{r} \ge k)$. -/
theorem sigmaMonoid_rankGe_eq_monotoneMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hkn : k ≤ n) (hmod : t % 4 = 0) :
    setRankGe (sigmaMonoid n t : Set (Function.End (Fin n))) k =
      setRankGe (monotoneMonoid n : Set (Function.End (Fin n))) k := by
  ext f
  simp only [mem_setRankGe_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hf, hr⟩ => ⟨sigmaMonoid_rankEq_subset_monotoneMonoid ht (by omega)
      hmod (mem_setRankEq_iff.mpr ⟨hf, rfl⟩), hr⟩,
    fun ⟨hf, hr⟩ => ⟨monotoneMonoid_le_sigmaMonoid_of_mod_four_eq_zero ht
      (by omega) hmod hf, hr⟩⟩

/-- For `2 ≤ t`, `t + 2 ≤ k ≤ n`, and `t % 4 = 1`,
$\Sigma_n^t(\mathbf{r} \ge k) = OR_n(\mathbf{r} \ge k)$. -/
theorem sigmaMonoid_rankGe_eq_orientedMonoid {n t k : ℕ}
    (ht : 2 ≤ t) (htk : t + 2 ≤ k) (hkn : k ≤ n) (hmod : t % 4 = 1) :
    setRankGe (sigmaMonoid n t : Set (Function.End (Fin n))) k =
      setRankGe (orientedMonoid n : Set (Function.End (Fin n))) k := by
  ext f
  simp only [mem_setRankGe_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hf, hr⟩ => ⟨sigmaMonoid_rankEq_subset_orientedMonoid ht (by omega)
      hmod (mem_setRankEq_iff.mpr ⟨hf, rfl⟩), hr⟩,
    fun ⟨hf, hr⟩ => ⟨orientedMonoid_le_sigmaMonoid_of_mod_four_eq_one ht
      (by omega) hmod hf, hr⟩⟩

/-! ### Section 8: Complete inclusion characterization and Hasse covering relation -/

/-- For `p, q ∈ {2, ..., n}`, `sigmaMonoid n p ≤ sigmaMonoid n q` holds if and only if `p ≤ q` and
`p % 4 = 2`, `q % 4 = 1`, or `p % 4 = q % 4`. -/
theorem sigmaMonoid_le_sigmaMonoid_iff {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n) :
    sigmaMonoid n p ≤ sigmaMonoid n q ↔ p ≤ q ∧ (p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4) := by
  refine ⟨le_and_mod_of_sigmaMonoid_le hp1 hp2 hq1 hq2, ?_⟩
  rintro ⟨hpq, hmod⟩ f hf
  by_cases hle : mapRank f ≤ q - 1
  · exact mem_sigmaMonoid_of_mapRank_le (by omega) hle
  · exact (mem_setRankEq_iff.mp (sigmaMonoid_rankEq_subset hp1 hpq (by omega)
      hmod (mem_setRankEq_iff.mpr ⟨hf, rfl⟩))).1

/-- Covering relation of the poset $\{\Sigma_n^t \mid 2 \le t \le n\}$ under inclusion,
corresponding to the edges of the Hasse diagram. -/
theorem sigmaMonoid_covBy_iff {n p q : ℕ}
    (hp1 : 2 ≤ p) (hp2 : p ≤ n) (hq1 : 2 ≤ q) (hq2 : q ≤ n) :
    (sigmaMonoid n p < sigmaMonoid n q ∧
      ∀ r, 2 ≤ r → r ≤ n → sigmaMonoid n p ≤ sigmaMonoid n r →
        sigmaMonoid n r ≤ sigmaMonoid n q → r = p ∨ r = q) ↔
      (p % 4 = 2 ∧ (q = p + 1 ∨ q = p + 2 ∨ q = p + 4)) ∨
      (p % 4 = 3 ∧ (q = p + 2 ∨ q = p + 4)) ∨
      (p % 4 = 0 ∧ (q = p + 1 ∨ q = p + 4)) ∨
      (p % 4 = 1 ∧ q = p + 4) := by
  have hlt_iff : sigmaMonoid n p < sigmaMonoid n q ↔
      p < q ∧ (p % 4 = 2 ∨ q % 4 = 1 ∨ p % 4 = q % 4) := by
    rw [lt_iff_le_and_ne, sigmaMonoid_le_sigmaMonoid_iff hp1 hp2 hq1 hq2,
      ne_eq, sigmaMonoid_eq_iff hp1 hp2 hq1 hq2]
    omega
  constructor
  · rintro ⟨hlt, hcov⟩
    obtain ⟨hpq, hmod⟩ := hlt_iff.mp hlt
    have hno : ∀ r, p < r → r < q →
        (p % 4 = 2 ∨ r % 4 = 1 ∨ p % 4 = r % 4) →
        (r % 4 = 2 ∨ q % 4 = 1 ∨ r % 4 = q % 4) → False := fun r hpr hrq h1 h2 => by
      have hpr' := (sigmaMonoid_le_sigmaMonoid_iff hp1 hp2 (by omega) (by omega)).mpr ⟨hpr.le, h1⟩
      have hrq' := (sigmaMonoid_le_sigmaMonoid_iff (by omega) (by omega) hq1 hq2).mpr ⟨hrq.le, h2⟩
      have := hcov r (by omega) (by omega) hpr' hrq'
      omega
    rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h0 | h1 | h2 | h3
    · refine Or.inr (Or.inr (Or.inl ⟨h0, ?_⟩))
      by_contra hne
      rcases (by omega : q % 4 = 1 ∨ q % 4 = 0) with hq1' | hq0'
      · exact hno (p + 1) (by omega) (by omega) (by omega) (by omega)
      · exact hno (p + 4) (by omega) (by omega) (by omega) (by omega)
    · refine Or.inr (Or.inr (Or.inr ⟨h1, ?_⟩))
      by_contra hne
      exact hno (p + 4) (by omega) (by omega) (by omega) (by omega)
    · refine Or.inl ⟨h2, ?_⟩
      by_contra hne
      rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3) with
        hq0' | hq1' | hq2' | hq3'
      · exact hno (p + 2) (by omega) (by omega) (by omega) (by omega)
      · exact hno (p + 1) (by omega) (by omega) (by omega) (by omega)
      · exact hno (p + 4) (by omega) (by omega) (by omega) (by omega)
      · exact hno (p + 1) (by omega) (by omega) (by omega) (by omega)
    · refine Or.inr (Or.inl ⟨h3, ?_⟩)
      by_contra hne
      rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with hq1' | hq3'
      · exact hno (p + 2) (by omega) (by omega) (by omega) (by omega)
      · exact hno (p + 4) (by omega) (by omega) (by omega) (by omega)
  · intro hcases
    refine ⟨hlt_iff.mpr (by omega), fun r hr1 hr2 hpr hrq => ?_⟩
    obtain ⟨hpr_le, hpr_mod⟩ := (sigmaMonoid_le_sigmaMonoid_iff hp1 hp2 hr1 hr2).mp hpr
    obtain ⟨hrq_le, hrq_mod⟩ := (sigmaMonoid_le_sigmaMonoid_iff hr1 hr2 hq1 hq2).mp hrq
    omega

end Papers.arxiv_2402_05777
