module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs

/-!
# Generalized Hamming Cube Bootstrap Percolation: Minimum Percolating Sets (Upper Bounds)

This module proves the exact values and upper/lower bounds for the minimum $r$-neighbor
percolating set size $m(Q_{n,k}, r)$ (`SimpleGraph.neighborPercolationNum (qnkGraph n k) r`)
established in Theorem `\label{thm:max-set}` and Section 5 of
`arXiv:2412.20982v4`.

## Main declarations

* `Papers.arxiv_2412_20982.neighborPercolationNum_eq_of_le_two_mul`:
  for $k \ge 2$ and $2 \le r \le \min(n, 2k)$, $m(Q_{n,k}, r) = r$.
* `Papers.arxiv_2412_20982.neighborPercolationNum_qnk_two_eq_of_le_six`:
  for $k = 2$, $n \ge 3$, and $2 \le r \le 6$, $m(Q_{n,2}, r) = r$.
* `Papers.arxiv_2412_20982.neighborPercolationNum_qnk_two_le_choose`:
  for $k = 2$ and $10 \le r \le n$, $m(Q_{n,2}, r) \le \binom{r}{\lfloor \sqrt{2r} \rfloor}$.
* `Papers.arxiv_2412_20982.neighborPercolationNum_qnk_two_le_choose_succ`:
  for $k = 2$ and $n \le r \le n^2 / 8$, $m(Q_{n,2}, r) \le \binom{n+1}{\lfloor \sqrt{2r} \rfloor}$.
* `Papers.arxiv_2412_20982.neighborPercolationNum_le_sum_choose_of_le` and
  `Papers.arxiv_2412_20982.neighborPercolationNum_le_sum_choose_of_mul`:
  for $k \ge 3$, $r \le n$ (and specialization $r = cn$ with $0 < c < 1$), and
  $r \ge 2^{k^2/(k-1)}$,
  $m(Q_{n,k}, r) \le \sum_{j=0}^{k-1} \binom{r-1}{\lfloor k r^{1/k} \rfloor + j}$.
* `Papers.arxiv_2412_20982.neighborPercolationNum_le_sum_choose_of_le_div`:
  for $k \ge 3$ and $n \le r \le n^k / (2k)^k$,
  $m(Q_{n,k}, r) \le \sum_{j=0}^{k-1} \binom{n}{\lfloor k r^{1/k} \rfloor + j}$.
* `Papers.arxiv_2412_20982.lt_neighborPercolationNum_qnk_two`:
  for $k = 2$ and $7 \le r < 2^n$, $m(Q_{n,2}, r) > r$.
* `Papers.arxiv_2412_20982.neighborPercolationNum_eq_of_three_le_of_le` and
  `Papers.arxiv_2412_20982.eventually_neighborPercolationNum_eq_of_three_le`:
  for $k \ge 3$ and $r \le n$ (respectively $r = o(n)$), $m(Q_{n,k}, r) = r$.
* `Papers.arxiv_2412_20982.thm_max_set`:
  combined statement of Theorem `\label{thm:max-set}`.

## Source correspondence

Corresponds to `\label{thm:max-set}` (`main.tex` L241–252) and Section 5 (`\label{sec:MPS}`,
`main.tex`, L1199–1293), covering `\label{eq:2-6}` through
`\label{eq:>3}` and `\label{lemma3}`. For `\label{eq:8-n}` at e.g. $r = 11$ ($m_r = 4$) and
`\label{eq:>n}`, the upward step to weight $m_r + 1$ counts both distance-$1$ and distance-$2$
neighbors from $V_{m_r - 1} \cup V_{m_r}$ (giving $\binom{m_r + 2}{2} \ge r$); for
`\label{eq:>15}`, shifting an initial step-$1$ activation vertex to $0^n$ reduces the barrier to
vertices of weight $\ge 3$ (giving $m(Q_{n,2}, r) > r$ for all $r \ge 7$ with $r < 2^n$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20982

open Finset Filter SimpleGraph

/-! ### Prefix subcube embedding and bit-flipping combinatorics -/

private def padZero (m n : ℕ) (v : Fin m → Bool) : Fin n → Bool :=
  fun i ↦ if h : i.1 < m then v ⟨i.1, h⟩ else false

private lemma padZero_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (padZero m n) := by
  intro u v huv
  ext j
  simpa [padZero, j.2] using congrFun huv ⟨j.1, j.2.trans_le hmn⟩

private lemma hammingDist_padZero {m n : ℕ} (hmn : m ≤ n) (u v : Fin m → Bool) :
    hammingDist (padZero m n u) (padZero m n v) = hammingDist u v := by
  refine Finset.card_bij (fun i hi ↦ ⟨i.1, by
    rw [mem_filter] at hi
    by_contra hge
    simp [padZero, hge] at hi⟩) ?_ (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h)) ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_cases hlt : i.1 < m
    · simpa [padZero, hlt] using hi
    · simp [padZero, hlt] at hi
  · intro j hj
    rw [mem_filter] at hj
    refine ⟨⟨j.1, j.2.trans_le hmn⟩, ?_, by ext; rfl⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simpa [padZero, j.2] using hj.2

private lemma padZero_mem_neighborBootstrapSet {m n k r : ℕ} (hmn : m ≤ n)
    (B : Finset (Fin m → Bool)) (t : ℕ) {u : Fin m → Bool}
    (hu : u ∈ (qnkGraph m k).neighborBootstrapSet r B t) :
    padZero m n u ∈ (qnkGraph n k).neighborBootstrapSet r
      (B.map ⟨padZero m n, padZero_injective hmn⟩) t := by
  induction t generalizing u with
  | zero =>
    rw [SimpleGraph.neighborBootstrapSet_zero] at hu ⊢
    exact mem_map.mpr ⟨u, hu, rfl⟩
  | succ t ih =>
    rw [SimpleGraph.neighborBootstrapSet_succ, mem_neighborBootstrapStep_qnk] at hu
    rcases hu with hu_t | hr
    · rw [SimpleGraph.neighborBootstrapSet_succ]
      exact SimpleGraph.subset_neighborBootstrapStep _ _ (ih hu_t)
    · refine mem_neighborBootstrapSet_succ_of_le (hr.trans ?_)
      refine Finset.card_le_card_of_injOn (padZero m n) ?_
        (fun _ _ _ _ h ↦ padZero_injective hmn h)
      intro w hw
      simp only [Finset.mem_coe, mem_filter] at hw ⊢
      exact ⟨ih hw.1, fun h ↦ hw.2.1 (padZero_injective hmn h),
        by rw [hammingDist_padZero hmn]; exact hw.2.2⟩

private lemma isNeighborPercolating_map_padZero {m n k r : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hrm : r - 1 ≤ m) (hmn : m ≤ n) {B : Finset (Fin m → Bool)}
    (hB : (qnkGraph m k).IsNeighborPercolating r B) :
    (qnkGraph n k).IsNeighborPercolating r (B.map ⟨padZero m n, padZero_injective hmn⟩) := by
  obtain ⟨t, ht⟩ := hB
  refine isNeighborPercolating_of_subset_neighborBootstrapSet (t := t) Subset.rfl ?_
  refine percolate_of_subcube hr hk (prefixSubcube n m)
    (by rw [dim_prefixSubcube hmn]; exact hrm) fun v hv ↦ ?_
  have hv_pad : v = padZero m n (fun j : Fin m ↦ v ⟨j.1, j.2.trans_le hmn⟩) := by
    ext i
    by_cases hi : i.1 < m
    · simp [padZero, hi]
    · simp [padZero, hi, mem_verts_prefixSubcube.mp hv i (by omega)]
  rw [hv_pad]
  exact padZero_mem_neighborBootstrapSet hmn B t (ht ▸ mem_univ _)

private lemma neighborPercolationNum_le_of_prefix {m n k r : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hrm : r - 1 ≤ m) (hmn : m ≤ n) :
    (qnkGraph n k).neighborPercolationNum r ≤ (qnkGraph m k).neighborPercolationNum r := by
  classical
  obtain ⟨B, hcard, hB⟩ := SimpleGraph.exists_eq_neighborPercolationNum (G := qnkGraph m k) r
  simpa [Finset.card_map, hcard] using
    SimpleGraph.neighborPercolationNum_le_of_isNeighborPercolating
      (isNeighborPercolating_map_padZero hr hk hrm hmn hB)

private def ones {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i = true

private def zeros {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i = false

private lemma card_ones {n : ℕ} (v : Fin n → Bool) : (ones v).card = boolWeight v := by
  rw [ones, boolWeight_def]

private lemma card_zeros {n : ℕ} (v : Fin n → Bool) : (zeros v).card = n - boolWeight v := by
  have hdisj : Disjoint (ones v) (zeros v) := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
    simp only [ones, zeros, mem_filter] at h₁ h₂; exact Bool.false_ne_true (h₂.2.symm.trans h₁.2)
  have hunion : ones v ∪ zeros v = Finset.univ := by
    ext i; simp only [mem_union, ones, zeros, mem_filter, mem_univ, true_and]
    cases v i <;> simp
  have hsum : (ones v).card + (zeros v).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_ones] at hsum; omega

private lemma boolWeight_le {n : ℕ} (v : Fin n → Bool) : boolWeight v ≤ n := by
  rw [← card_ones]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma eq_zeroVec_of_boolWeight_eq_zero {n : ℕ} {v : Fin n → Bool}
    (hv : boolWeight v = 0) : v = zeroVec n := by
  ext i
  by_contra hne
  have hi : i ∈ ones v := by
    rw [ones, mem_filter]; exact ⟨mem_univ i, by cases hvi : v i <;> simp_all [zeroVec_apply]⟩
  have hpos := Finset.card_pos.mpr ⟨i, hi⟩
  rw [card_ones] at hpos; omega

private lemma eq_allOnes_of_boolWeight_eq {n : ℕ} {v : Fin n → Bool}
    (hv : boolWeight v = n) : v = fun _ ↦ true := by
  ext i
  by_contra hne
  have hlt : (ones v).card < n := by
    calc (ones v).card < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h ↦ hne (by
            have := (mem_filter.mp (h ▸ mem_univ i)).2; simp [this])⟩)
      _ = n := Fintype.card_fin n
  rw [card_ones] at hlt; omega

private def weightLayer (n w : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun v ↦ boolWeight v = w

private lemma mem_weightLayer {n w : ℕ} {v : Fin n → Bool} :
    v ∈ weightLayer n w ↔ boolWeight v = w := by simp [weightLayer]

private lemma card_weightLayer (n w : ℕ) : (weightLayer n w).card = Nat.choose n w := by
  classical
  have hcard : (weightLayer n w).card =
      ((Finset.univ : Finset (Fin n)).powersetCard w).card := by
    refine Finset.card_bij (fun v _ ↦ ones v) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [card_ones, mem_weightLayer.mp hv]⟩
    · intro u _ v _ huv; ext i
      have hi : i ∈ ones u ↔ i ∈ ones v := by rw [huv]
      simp only [ones, mem_filter, mem_univ, true_and] at hi
      cases hu : u i <;> cases hv : v i <;> simp_all
    · intro S hS
      let v : Fin n → Bool := fun i ↦ decide (i ∈ S)
      have hv_ones : ones v = S := by ext i; simp [ones, v]
      exact ⟨v, by rw [mem_weightLayer, ← card_ones, hv_ones, (Finset.mem_powersetCard.mp hS).2],
        hv_ones⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def flipSet {n : ℕ} (v : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ if i ∈ S then !v i else v i

private lemma flipSet_injective {n : ℕ} (v : Fin n → Bool) : Function.Injective (flipSet v) := by
  intro S₁ S₂ h; ext i
  have hi := congrFun h i
  by_cases h₁ : i ∈ S₁ <;> by_cases h₂ : i ∈ S₂ <;> simp [flipSet, h₁, h₂] at hi ⊢

private lemma hammingDist_flipSet {n : ℕ} (v : Fin n → Bool) (S : Finset (Fin n)) :
    hammingDist (flipSet v S) v = S.card := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ flipSet v S i ≠ v i) = S := by
    ext i; by_cases hi : i ∈ S <;> simp [flipSet, hi]
  rw [hammingDist, hfilt]

private lemma ones_flipSet_union {n : ℕ} {v : Fin n → Bool} {A B : Finset (Fin n)}
    (hA : A ⊆ ones v) (hB : B ⊆ zeros v) :
    ones (flipSet v (A ∪ B)) = (ones v \ A) ∪ B := by
  ext i
  simp only [ones, mem_filter, mem_univ, true_and, mem_union, flipSet]
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
  · exact False.elim (Bool.false_ne_true
      ((mem_filter.mp (hB hiB)).2.symm.trans (mem_filter.mp (hA hiA)).2))
  · simp [hiA, hiB, (mem_filter.mp (hA hiA)).2]
  · simp [hiA, hiB, (mem_filter.mp (hB hiB)).2]
  · simp [hiA, hiB]

private lemma boolWeight_flipSet_union {n : ℕ} {v : Fin n → Bool} {A B : Finset (Fin n)}
    (hA : A ⊆ ones v) (hB : B ⊆ zeros v) :
    boolWeight (flipSet v (A ∪ B)) = boolWeight v - A.card + B.card := by
  have hdisj : Disjoint (ones v \ A) B := Finset.disjoint_left.mpr fun i h₁ h₂ ↦
    Bool.false_ne_true
      ((mem_filter.mp (hB h₂)).2.symm.trans (mem_filter.mp (Finset.mem_sdiff.mp h₁).1).2)
  rw [← card_ones, ones_flipSet_union hA hB, Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset hA, card_ones]

private lemma hammingDist_flipSet_union {n : ℕ} {v : Fin n → Bool} {A B : Finset (Fin n)}
    (hA : A ⊆ ones v) (hB : B ⊆ zeros v) :
    hammingDist (flipSet v (A ∪ B)) v = A.card + B.card := by
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦
    Bool.false_ne_true ((mem_filter.mp (hB hiB)).2.symm.trans (mem_filter.mp (hA hiA)).2)
  rw [hammingDist_flipSet, Finset.card_union_of_disjoint hdisj]

private lemma flipSet_union_inj {n : ℕ} {v : Fin n → Bool} {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hA₁ : A₁ ⊆ ones v) (hB₁ : B₁ ⊆ zeros v) (hA₂ : A₂ ⊆ ones v) (hB₂ : B₂ ⊆ zeros v)
    (heq : flipSet v (A₁ ∪ B₁) = flipSet v (A₂ ∪ B₂)) : A₁ = A₂ ∧ B₁ = B₂ := by
  have hun : A₁ ∪ B₁ = A₂ ∪ B₂ := flipSet_injective v heq
  have hd : ∀ {X Y : Finset (Fin n)} {b : Bool},
      (∀ i ∈ X, v i = b) → (∀ i ∈ Y, v i = !b) → X ∩ Y = ∅ := fun {X Y b} hX hY ↦
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun i hiX hiY ↦ by
      have h1 := hX i hiX; have h2 := hY i hiY; cases b <;> simp_all)
  have hA_disj₁ : B₁ ∩ ones v = ∅ :=
    hd (fun i h ↦ (mem_filter.mp (hB₁ h)).2) (fun i h ↦ (mem_filter.mp h).2)
  have hA_disj₂ : B₂ ∩ ones v = ∅ :=
    hd (fun i h ↦ (mem_filter.mp (hB₂ h)).2) (fun i h ↦ (mem_filter.mp h).2)
  have hB_disj₁ : A₁ ∩ zeros v = ∅ :=
    hd (fun i h ↦ (mem_filter.mp (hA₁ h)).2) (fun i h ↦ (mem_filter.mp h).2)
  have hB_disj₂ : A₂ ∩ zeros v = ∅ :=
    hd (fun i h ↦ (mem_filter.mp (hA₂ h)).2) (fun i h ↦ (mem_filter.mp h).2)
  have h1 := congrArg (· ∩ ones v) hun
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr hA₁, Finset.inter_eq_left.mpr hA₂,
    hA_disj₁, hA_disj₂, Finset.union_empty, Finset.union_empty] at h1
  have h2 := congrArg (· ∩ zeros v) hun
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr hB₁, Finset.inter_eq_left.mpr hB₂,
    hB_disj₁, hB_disj₂, Finset.empty_union, Finset.empty_union] at h2
  exact ⟨h1, h2⟩

private noncomputable def flipPairFinset {n : ℕ} (v : Fin n → Bool) (a b : ℕ) :
    Finset (Fin n → Bool) :=
  (((ones v).powersetCard a) ×ˢ ((zeros v).powersetCard b)).image fun p ↦ flipSet v (p.1 ∪ p.2)

private lemma mem_flipPairFinset {n : ℕ} {v : Fin n → Bool} {a b : ℕ} {u : Fin n → Bool} :
    u ∈ flipPairFinset v a b ↔
      ∃ A ⊆ ones v, A.card = a ∧ ∃ B ⊆ zeros v, B.card = b ∧ u = flipSet v (A ∪ B) := by
  classical
  simp only [flipPairFinset, mem_image, mem_product, Finset.mem_powersetCard, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨⟨hA, ha⟩, ⟨hB, hb⟩⟩, h⟩ ↦ ⟨A, hA, ha, B, hB, hb, h.symm⟩,
    fun ⟨A, hA, ha, B, hB, hb, h⟩ ↦ ⟨A, B, ⟨⟨hA, ha⟩, ⟨hB, hb⟩⟩, h.symm⟩⟩

private lemma card_flipPairFinset {n : ℕ} (v : Fin n → Bool) (a b : ℕ) :
    (flipPairFinset v a b).card =
      Nat.choose (boolWeight v) a * Nat.choose (n - boolWeight v) b := by
  classical
  rw [flipPairFinset, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      card_ones, card_zeros]
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      Finset.mem_powersetCard] at h₁ h₂
    obtain ⟨hA, hB⟩ := flipSet_union_inj h₁.1.1 h₁.2.1 h₂.1.1 h₂.2.1 heq
    ext <;> simp [hA, hB]

private lemma disjoint_flipPairFinset {n : ℕ} (v : Fin n → Bool) {a₁ b₁ a₂ b₂ : ℕ}
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (flipPairFinset v a₁ b₁) (flipPairFinset v a₂ b₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨A₁, hA₁, ha₁, B₁, hB₁, hb₁, rfl⟩ := mem_flipPairFinset.mp h₁
    obtain ⟨A₂, hA₂, ha₂, B₂, hB₂, hb₂, heq⟩ := mem_flipPairFinset.mp h₂
    obtain ⟨hA, hB⟩ := flipSet_union_inj hA₁ hB₁ hA₂ hB₂ heq
    apply hne; ext <;> simp [← ha₁, ← ha₂, ← hb₁, ← hb₂, hA, hB]

private lemma flipPairFinset_props {n k : ℕ} {v : Fin n → Bool} {a b : ℕ}
    (hab_pos : 1 ≤ a + b) (hab_k : a + b ≤ k) {u : Fin n → Bool} (hu : u ∈ flipPairFinset v a b) :
    u ≠ v ∧ hammingDist u v ≤ k ∧ boolWeight u = boolWeight v - a + b := by
  obtain ⟨A, hA, ha, B, hB, hb, rfl⟩ := mem_flipPairFinset.mp hu
  have hdist : hammingDist (flipSet v (A ∪ B)) v = a + b := by
    rw [hammingDist_flipSet_union hA hB, ha, hb]
  refine ⟨fun heq ↦ ?_, by omega, by rw [boolWeight_flipSet_union hA hB, ha, hb]⟩
  have : hammingDist (flipSet v (A ∪ B)) v = 0 := by rw [heq, hammingDist_self]
  omega

private lemma flipPairFinset_subset_filter {n k : ℕ} {S : Finset (Fin n → Bool)}
    {v : Fin n → Bool} {a b : ℕ} (hab_pos : 1 ≤ a + b) (hab_k : a + b ≤ k)
    (hwt : weightLayer n (boolWeight v - a + b) ⊆ S) :
    flipPairFinset v a b ⊆ S.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
  intro w hw
  obtain ⟨hne, hdist, hbw⟩ := flipPairFinset_props hab_pos hab_k hw
  exact mem_filter.mpr ⟨hwt (mem_weightLayer.mpr hbw), hne, hdist⟩

private lemma flipSet_decomp {n : ℕ} (w u : Fin n → Bool) :
    let A := Finset.univ.filter fun i ↦ w i = true ∧ u i = false
    let B := Finset.univ.filter fun i ↦ w i = false ∧ u i = true
    A ⊆ ones w ∧ B ⊆ zeros w ∧ u = flipSet w (A ∪ B) ∧
      boolWeight w + B.card = boolWeight u + A.card ∧
      hammingDist u w = A.card + B.card := by
  intro A B
  have hA : A ⊆ ones w := fun i hi ↦ by
    simp only [A, ones, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
  have hB : B ⊆ zeros w := fun i hi ↦ by
    simp only [B, zeros, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
  have hu : u = flipSet w (A ∪ B) := by
    ext i; simp only [flipSet, mem_union, A, B, mem_filter, mem_univ, true_and]
    cases hw : w i <;> cases hu' : u i <;> simp
  have hdist : hammingDist u w = A.card + B.card := by rw [hu, hammingDist_flipSet_union hA hB]
  have hwt : boolWeight u = boolWeight w - A.card + B.card := by
    rw [hu, boolWeight_flipSet_union hA hB]
  have hAle : A.card ≤ boolWeight w := by rw [← card_ones]; exact Finset.card_le_card hA
  exact ⟨hA, hB, hu, by omega, hdist⟩

/-! ### Elementary binomial and power inequalities -/

private lemma le_choose_of_le {a b : ℕ} (hb1 : 1 ≤ b) (hba : b + 1 ≤ a) : a ≤ a.choose b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    rcases eq_or_lt_of_le hb1 with rfl | hb2
    · simp
    · rcases eq_or_lt_of_le hba with hba' | hba'
      · rw [show b = a by omega, ← Nat.choose_symm (by omega : a ≤ a + 1),
          show a + 1 - a = 1 by omega, Nat.choose_one_right]
      · rw [show b = (b - 1).succ by omega, Nat.choose_succ_succ]
        have h1 : a ≤ a.choose (b - 1) := ih (b := b - 1) (by omega) (by omega)
        have h2 : 0 < a.choose (b - 1).succ := Nat.choose_pos (by omega)
        omega

private lemma add_one_le_choose_of_two_le {a b : ℕ} (ha4 : 4 ≤ a) (hb2 : 2 ≤ b)
    (hba : b + 2 ≤ a) : a + 1 ≤ a.choose b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    rcases Nat.lt_trichotomy a 4 with ha_lt | rfl | ha_gt
    · have ha3 : a = 3 := by omega
      subst ha3
      have hb_eq : b = 2 := by omega
      subst hb_eq; decide
    · have hb_cases : b = 2 ∨ b = 3 := by omega
      rcases hb_cases with rfl | rfl <;> decide
    · have ha4' : 4 ≤ a := by omega
      rcases eq_or_lt_of_le hb2 with rfl | hb3
      · rw [show (2 : ℕ) = Nat.succ 1 by rfl, Nat.choose_succ_succ, Nat.choose_one_right]
        have h2 : a ≤ a.choose 2 := le_choose_of_le (by omega) (by omega)
        change a + 1 + 1 ≤ a + a.choose 2; omega
      · rcases eq_or_lt_of_le hba with hba' | hba'
        · have hb_eq : b = a - 1 := by omega
          subst hb_eq
          have hsym := (Nat.choose_symm (by omega : 2 ≤ a + 1)).symm
          rw [show a + 1 - 2 = a - 1 by omega] at hsym
          rw [← hsym, show (2 : ℕ) = Nat.succ 1 by rfl, Nat.choose_succ_succ,
            Nat.choose_one_right]
          have h2 : a ≤ a.choose 2 := le_choose_of_le (by omega) (by omega)
          change a + 1 + 1 ≤ a + a.choose 2; omega
        · rw [show b = (b - 1).succ by omega, Nat.choose_succ_succ]
          have h1 : a + 1 ≤ a.choose (b - 1) := ih (b := b - 1) ha4' (by omega) (by omega)
          have h2 : 0 < a.choose (b - 1).succ := Nat.choose_pos (by omega)
          omega

private lemma pow_le_pow_mul_choose {a k : ℕ} (hk : k ≤ a) : a ^ k ≤ k ^ k * a.choose k := by
  have hprod : ∏ i ∈ Finset.range k, (k - i) * a ≤ ∏ i ∈ Finset.range k, k * (a - i) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    zify [hik.le, hik.le.trans hk]; nlinarith
  have hL : ∏ i ∈ Finset.range k, (k - i) * a = k.factorial * a ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hR : ∏ i ∈ Finset.range k, k * (a - i) = k.factorial * (k ^ k * a.choose k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hL, hR] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos k)

private lemma two_mul_le_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => have hpow : 2 ≤ 2 ^ k := le_trans (by omega) ih; rw [pow_succ']; omega

/-! ### Finite-cube percolation certificate checker -/

private def hdistNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, a, b => (if a % 2 != b % 2 then 1 else 0) + hdistNat m (a / 2) (b / 2)

private def natToVec (m x : ℕ) : Fin m → Bool := fun i ↦ (x / 2 ^ i.1) % 2 == 1

private def vecToNat : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, v => (if v 0 then 1 else 0) + 2 * vecToNat (fun i : Fin m ↦ v i.succ)

private lemma vecToNat_lt : ∀ {m : ℕ} (v : Fin m → Bool), vecToNat v < 2 ^ m
  | 0, _ => by simp [vecToNat]
  | m + 1, v => by
    have ih := vecToNat_lt (fun i : Fin m ↦ v i.succ)
    cases hv0 : v 0 <;> simp [vecToNat, hv0, pow_succ'] <;> omega

private lemma natToVec_vecToNat : ∀ {m : ℕ} (v : Fin m → Bool), natToVec m (vecToNat v) = v
  | 0, v => Subsingleton.elim _ _
  | m + 1, v => by
    ext ⟨i, hi⟩
    cases i with
    | zero => cases hv0 : v 0 <;> simp [natToVec, vecToNat, hv0, Nat.add_mul_mod_self_left]
    | succ j =>
      have hdiv : vecToNat v / 2 ^ (j + 1) = vecToNat (fun l : Fin m ↦ v l.succ) / 2 ^ j := by
        have h0 : (if v 0 then 1 else 0) < 2 := by cases v 0 <;> simp
        rw [vecToNat, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.div_eq_of_lt h0, Nat.zero_add]
      simpa [natToVec, hdiv] using
        congrFun (natToVec_vecToNat (fun l : Fin m ↦ v l.succ)) ⟨j, Nat.lt_of_succ_lt_succ hi⟩

private lemma vecToNat_natToVec : ∀ {m x : ℕ}, x < 2 ^ m → vecToNat (natToVec m x) = x
  | 0, x, hx => by simp at hx; simp [vecToNat, hx]
  | m + 1, x, hx => by
    have hx' : x / 2 < 2 ^ m := by rw [pow_succ'] at hx; omega
    have hshift : (fun i : Fin m ↦ natToVec (m + 1) x i.succ) = natToVec m (x / 2) := by
      ext j; simp [natToVec, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [vecToNat, hshift, vecToNat_natToVec hx', show natToVec (m + 1) x 0 = (x % 2 == 1) by
      simp [natToVec]]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

private lemma natToVec_injOn (m : ℕ) : Set.InjOn (natToVec m) {x | x < 2 ^ m} :=
  fun x hx y hy heq ↦ by rw [← vecToNat_natToVec hx, ← vecToNat_natToVec hy, heq]

private lemma hdistNat_eq : ∀ (m a b : ℕ),
    hdistNat m a b = hammingDist (natToVec m a) (natToVec m b)
  | 0, a, b => by
    have : (Finset.univ.filter fun i : Fin 0 ↦ natToVec 0 a i ≠ natToVec 0 b i) = ∅ := by
      ext i; exact Fin.elim0 i
    rw [hdistNat, hammingDist, this, Finset.card_empty]
  | m + 1, a, b => by
    have ha_sh : (fun j : Fin m ↦ natToVec (m + 1) a j.succ) = natToVec m (a / 2) := by
      ext j; simp [natToVec, pow_succ', ← Nat.div_div_eq_div_mul]
    have hb_sh : (fun j : Fin m ↦ natToVec (m + 1) b j.succ) = natToVec m (b / 2) := by
      ext j; simp [natToVec, pow_succ', ← Nat.div_div_eq_div_mul]
    have h0 : (natToVec (m + 1) a 0 ≠ natToVec (m + 1) b 0) ↔ (a % 2 != b % 2) = true := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [natToVec, ha, hb]
    have hcard : hammingDist (natToVec (m + 1) a) (natToVec (m + 1) b) =
        (if a % 2 != b % 2 then 1 else 0) +
          hammingDist (natToVec m (a / 2)) (natToVec m (b / 2)) := by
      rw [hammingDist, Fin.card_filter_univ_succ]
      have hsub : #{x : Fin m | natToVec (m + 1) a x.succ ≠ natToVec (m + 1) b x.succ} =
          hammingDist (natToVec m (a / 2)) (natToVec m (b / 2)) := by
        rw [← ha_sh, ← hb_sh, hammingDist]
      rw [hsub]
      by_cases h1 : natToVec (m + 1) a 0 ≠ natToVec (m + 1) b 0
      · have h2 : (a % 2 != b % 2) = true := h0.mp h1
        simp [h1, h2, Nat.add_comm]
      · have h2 : (a % 2 != b % 2) = false := Bool.eq_false_iff.mpr fun ht ↦ h1 (h0.mpr ht)
        simp [h1, h2]
    rw [hdistNat, hdistNat_eq m (a / 2) (b / 2), hcard]

private def checkOrderStep (m k r : ℕ) (cur : List ℕ) : List ℕ → Bool
  | [] => (List.range (2 ^ m)).all (fun v ↦ v ∈ cur)
  | v :: vs => v < 2 ^ m && !(v ∈ cur) &&
      decide (r ≤ (cur.countP fun u ↦ hdistNat m u v ≤ k)) && checkOrderStep m k r (v :: cur) vs

private def checkPercolates (m k r : ℕ) (init order : List ℕ) : Bool :=
  init.Nodup && init.all (· < 2 ^ m) && checkOrderStep m k r init order

private noncomputable def listFinset (m : ℕ) (xs : List ℕ) : Finset (Fin m → Bool) := by
  classical exact (xs.map (natToVec m)).toFinset

private lemma card_listFinset_le (m : ℕ) (xs : List ℕ) :
    (listFinset m xs).card ≤ xs.length := by
  classical simpa [listFinset, List.length_map] using List.toFinset_card_le (xs.map (natToVec m))

private lemma checkOrderStep_sound (m k r : ℕ) : ∀ (order cur : List ℕ),
    cur.Nodup → (∀ u ∈ cur, u < 2 ^ m) → checkOrderStep m k r cur order = true →
    Finset.univ ⊆ (qnkGraph m k).neighborBootstrapSet r (listFinset m cur) order.length
  | [], cur, _, _, hcheck => by
    simp only [checkOrderStep, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcheck
    intro v _
    rw [List.length_nil, SimpleGraph.neighborBootstrapSet_zero, ← natToVec_vecToNat v]
    classical
    simpa [listFinset] using List.mem_map_of_mem (f := natToVec m)
      (hcheck (vecToNat v) (vecToNat_lt v))
  | v :: vs, cur, hnodup, hlt, hcheck => by
    classical
    simp only [checkOrderStep, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hv_lt, hv_not⟩, hr_le⟩, hrest⟩
    have hv_mem : natToVec m v ∈ (qnkGraph m k).neighborBootstrapStep r (listFinset m cur) := by
      rw [mem_neighborBootstrapStep_qnk]; right
      let sub := cur.filter fun u ↦ hdistNat m u v ≤ k
      have hsub_nodup : (sub.map (natToVec m)).Nodup := (hnodup.filter _).map_on fun a ha b hb h ↦
        natToVec_injOn m (hlt a (List.mem_of_mem_filter ha)) (hlt b (List.mem_of_mem_filter hb)) h
      have hsub_card : r ≤ (sub.map (natToVec m)).toFinset.card := by
        rw [List.toFinset_card_of_nodup hsub_nodup, List.length_map]
        dsimp only [sub]
        rw [← List.countP_eq_length_filter]
        exact hr_le
      refine hsub_card.trans (Finset.card_le_card fun w hw ↦ ?_)
      rw [List.mem_toFinset, List.mem_map] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have hu_cur : u ∈ cur := List.mem_of_mem_filter hu
      refine mem_filter.mpr ⟨by simpa [listFinset] using List.mem_map_of_mem hu_cur, ?_, ?_⟩
      · exact fun heq ↦ hv_not (natToVec_injOn m (hlt u hu_cur) hv_lt heq ▸ hu_cur)
      · rw [← hdistNat_eq]; simpa [sub] using (List.mem_filter.mp hu).2
    have hstep_sub : listFinset m (v :: cur) ⊆
        (qnkGraph m k).neighborBootstrapStep r (listFinset m cur) := by
      intro w hw
      simp only [listFinset, List.map_cons, List.toFinset_cons, mem_insert] at hw
      rcases hw with rfl | hw_cur
      · exact hv_mem
      · exact SimpleGraph.subset_neighborBootstrapStep r _ hw_cur
    have hnodup' : (v :: cur).Nodup := List.nodup_cons.mpr ⟨hv_not, hnodup⟩
    have hlt' : ∀ u ∈ v :: cur, u < 2 ^ m := fun u hu ↦
      (List.mem_cons.mp hu).elim (· ▸ hv_lt) (hlt u)
    have ih := checkOrderStep_sound m k r vs (v :: cur) hnodup' hlt' hrest
    rw [List.length_cons, Nat.add_comm, neighborBootstrapSet_add,
      SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.neighborBootstrapSet_zero]
    exact ih.trans (SimpleGraph.neighborBootstrapSet_mono_set r hstep_sub vs.length)

private lemma neighborPercolationNum_le_of_checkPercolates {m k r : ℕ} (init order : List ℕ)
    (h : checkPercolates m k r init order = true) :
    (qnkGraph m k).neighborPercolationNum r ≤ init.length := by
  simp only [checkPercolates, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hnodup, hlt⟩, hstep⟩
  have hperc : (qnkGraph m k).IsNeighborPercolating r (listFinset m init) :=
    ⟨order.length, Finset.Subset.antisymm (subset_univ _)
      (checkOrderStep_sound m k r order init hnodup hlt hstep)⟩
  exact (SimpleGraph.neighborPercolationNum_le_of_isNeighborPercolating hperc).trans
    (card_listFinset_le m init)

/-! ### Small thresholds (`\label{lemma3}` and `\label{eq:2-6}`) -/

private lemma neighborPercolationNum_le_of_le_two_mul_base {m k : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hmk : m + 1 ≤ 2 * k) (hne : ¬ (m = 3 ∧ k = 2)) :
    (qnkGraph m k).neighborPercolationNum (m + 1) ≤ m + 1 := by
  classical
  let oneV : Fin m → Bool := fun _ ↦ true
  let flipJ : Fin m → (Fin m → Bool) := fun j ↦ Function.update oneV j false
  let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ 1 ≤ j.1
  let A₀ : Finset (Fin m → Bool) := insert (zeroVec m) (insert oneV (J.image flipJ))
  have honeV_wt : boolWeight oneV = m := by
    rw [← card_ones, show ones oneV = Finset.univ by ext i; simp [ones, oneV],
      Finset.card_univ, Fintype.card_fin]
  have hzero_wt : boolWeight (zeroVec m) = 0 := by
    simpa using (hammingDist_zeroVec (zeroVec m)).symm
  have hflipJ_wt : ∀ j : Fin m, boolWeight (flipJ j) = m - 1 := fun j ↦ by
    have hones : ones (flipJ j) = Finset.univ \ {j} := by
      ext i; by_cases hij : i = j <;> simp [ones, flipJ, oneV, hij]
    rw [← card_ones, hones, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  have hflipJ_inj : Function.Injective flipJ := fun j₁ j₂ heq ↦ by
    by_contra hne'; have hval := congrFun heq j₁; simp [flipJ, oneV, hne'] at hval
  have hJ_card : J.card = m - 1 := by
    have heq : J = (Finset.Ico 1 m).attachFin (fun j hj ↦ (Finset.mem_Ico.mp hj).2) := by
      ext ⟨i, hi⟩; simp [J, Finset.mem_Ico, hi]
    rw [heq, Finset.card_attachFin, Nat.card_Ico]
  have hone_not : oneV ∉ J.image flipJ := by
    simp only [mem_image, not_exists, not_and]
    intro j _ heq; have hwt := congrArg boolWeight heq; rw [hflipJ_wt, honeV_wt] at hwt; omega
  have hzero_not : zeroVec m ∉ insert oneV (J.image flipJ) := by
    simp only [mem_insert, mem_image, not_or, not_exists, not_and]
    refine ⟨fun heq ↦ by simpa [zeroVec_apply, oneV] using congrFun heq ⟨0, hm⟩, fun j hj heq ↦ ?_⟩
    have hwt := congrArg boolWeight heq; rw [hzero_wt, hflipJ_wt] at hwt
    simp only [J, mem_filter] at hj
    have hm2 : 2 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt hj.2 (Fin.isLt j))
    omega
  have hA₀_card : A₀.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hzero_not, Finset.card_insert_of_notMem hone_not,
      Finset.card_image_of_injective _ hflipJ_inj, hJ_card]; omega
  refine (SimpleGraph.neighborPercolationNum_le_of_isNeighborPercolating ?_).trans hA₀_card.le
  by_cases hmk' : m ≤ k
  · refine ⟨1, Finset.Subset.antisymm (subset_univ _) fun v _ ↦ ?_⟩
    rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.neighborBootstrapSet_zero,
      mem_neighborBootstrapStep_qnk]
    by_cases hv : v ∈ A₀
    · exact Or.inl hv
    · right
      have hsub : A₀ ⊆ A₀.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := fun w hw ↦
        mem_filter.mpr ⟨hw, fun h ↦ hv (h ▸ hw),
          (hammingDist_le_card_fintype (x := w) (y := v)).trans
            (by rw [Fintype.card_fin]; exact hmk')⟩
      simpa [hA₀_card] using Finset.card_le_card hsub
  · have hkm : k + 1 ≤ m := by omega
    have hk3 : 3 ≤ k := by omega
    have hdist_oneV : ∀ v : Fin m → Bool, hammingDist oneV v = m - boolWeight v := fun v ↦ by
      have hdiff : (Finset.univ.filter fun i : Fin m ↦ oneV i ≠ v i) = zeros v := by
        ext i; simp [oneV, zeros]
      rw [hammingDist, hdiff, card_zeros]
    have hVk : ∀ v : Fin m → Bool, boolWeight v = k →
        v ∈ (qnkGraph m k).neighborBootstrapSet (m + 1) A₀ 1 := by
      intro v hv_wt
      rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.neighborBootstrapSet_zero,
        mem_neighborBootstrapStep_qnk]
      by_cases hv : v ∈ A₀
      · exact Or.inl hv
      · right
        have hsub : A₀ ⊆ A₀.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
          intro w hw; refine mem_filter.mpr ⟨hw, fun h ↦ hv (h ▸ hw), ?_⟩
          simp only [A₀, mem_insert, mem_image] at hw
          rcases hw with rfl | rfl | ⟨j, _, rfl⟩
          · rw [hammingDist_zeroVec, hv_wt]
          · rw [hdist_oneV, hv_wt]; omega
          · have h1 : hammingDist (flipJ j) oneV ≤ 1 := by
              have hd : (Finset.univ.filter fun i : Fin m ↦ flipJ j i ≠ oneV i) ⊆ {j} :=
                fun i hi ↦ by
                  rw [mem_filter] at hi; by_contra hij
                  exact hi.2 (by simp [flipJ, show i ≠ j by simpa using hij])
              exact (Finset.card_le_card hd).trans (by simp)
            have h2 := hdist_oneV v; rw [hv_wt] at h2
            have htri := hammingDist_triangle (flipJ j) oneV v; omega
        simpa [hA₀_card] using Finset.card_le_card hsub
    let A₁ := (qnkGraph m k).neighborBootstrapSet (m + 1) A₀ 1
    have hVk_sub : weightLayer m k ⊆ A₁ := fun u hu ↦ hVk u (mem_weightLayer.mp hu)
    have hzero_A₁ : zeroVec m ∈ A₁ :=
      SimpleGraph.subset_neighborBootstrapSet _ _ 1 (mem_insert_self _ _)
    have hone_A₁ : oneV ∈ A₁ :=
      SimpleGraph.subset_neighborBootstrapSet _ _ 1 (mem_insert_of_mem (mem_insert_self _ _))
    refine ⟨2, Finset.Subset.antisymm (subset_univ _) fun v _ ↦ ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, SimpleGraph.neighborBootstrapSet_succ,
      mem_neighborBootstrapStep_qnk]
    by_cases hv₁ : v ∈ A₁
    · exact Or.inl hv₁
    · right
      have hw_le : boolWeight v ≤ m := boolWeight_le v
      have hw_ne0 : boolWeight v ≠ 0 := fun hw0 ↦
        hv₁ (eq_zeroVec_of_boolWeight_eq_zero hw0 ▸ hzero_A₁)
      have hw_nem : boolWeight v ≠ m := fun hwm ↦
        hv₁ (eq_allOnes_of_boolWeight_eq hwm ▸ hone_A₁)
      have hw_nek : boolWeight v ≠ k := fun hwk ↦ hv₁ (hVk v hwk)
      have hzero_fil : ∀ h : boolWeight v ≤ k,
          zeroVec m ∈ A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k := fun h ↦
        mem_filter.mpr ⟨hzero_A₁, fun heq ↦ hw_ne0 (by rw [← heq, hzero_wt]),
          by rwa [hammingDist_zeroVec]⟩
      have hone_fil : ∀ h : m - boolWeight v ≤ k,
          oneV ∈ A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k := fun h ↦
        mem_filter.mpr ⟨hone_A₁, fun heq ↦ hw_nem (by rw [← heq, honeV_wt]),
          by rwa [hdist_oneV]⟩
      rcases lt_or_gt_of_ne hw_nek with hw_lt | hw_gt
      · rcases eq_or_lt_of_le (by omega : 1 ≤ boolWeight v) with hw1' | hw2
        · have hw1 : boolWeight v = 1 := hw1'.symm
          have hB_sub : flipPairFinset v 0 (k - 1) ⊆
              A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k :=
            flipPairFinset_subset_filter (by omega) (by omega)
              (by rw [show boolWeight v - 0 + (k - 1) = k by omega]; exact hVk_sub)
          have hB_wt : ∀ u ∈ flipPairFinset v 0 (k - 1), boolWeight u = k := fun u hu ↦
            (flipPairFinset_props (k := k) (by omega) (by omega) hu).2.2.trans (by omega)
          by_cases hm_eq : m = k + 1
          · let S := insert (zeroVec m) (insert oneV (flipPairFinset v 0 (k - 1)))
            have hS_sub : S ⊆ A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k :=
              insert_subset_iff.mpr ⟨hzero_fil (by omega),
                insert_subset_iff.mpr ⟨hone_fil (by omega), hB_sub⟩⟩
            have hone_notB : oneV ∉ flipPairFinset v 0 (k - 1) := fun h ↦ by
              have := hB_wt oneV h; rw [honeV_wt] at this; omega
            have hzero_notB : zeroVec m ∉ insert oneV (flipPairFinset v 0 (k - 1)) := fun h ↦ by
              rcases mem_insert.mp h with h1 | hB
              · simpa [zeroVec_apply, oneV] using congrFun h1 ⟨0, hm⟩
              · have := hB_wt (zeroVec m) hB; rw [hzero_wt] at this; omega
            have hB_card : (flipPairFinset v 0 (k - 1)).card = k := by
              rw [card_flipPairFinset, hw1, Nat.choose_zero_right, one_mul, hm_eq,
                show k + 1 - 1 = k by omega, Nat.choose_symm (by omega : 1 ≤ k),
                Nat.choose_one_right]
            have hS_card : m + 1 ≤ S.card := by
              rw [Finset.card_insert_of_notMem hzero_notB,
                Finset.card_insert_of_notMem hone_notB, hB_card]; omega
            exact hS_card.trans (Finset.card_le_card hS_sub)
          · have hm_ge : k + 2 ≤ m := by omega
            let S := insert (zeroVec m) (flipPairFinset v 0 (k - 1))
            have hS_sub : S ⊆ A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k :=
              insert_subset_iff.mpr ⟨hzero_fil (by omega), hB_sub⟩
            have hzero_notB : zeroVec m ∉ flipPairFinset v 0 (k - 1) := fun hB ↦ by
              have := hB_wt (zeroVec m) hB; rw [hzero_wt] at this; omega
            have hB_card : m ≤ (flipPairFinset v 0 (k - 1)).card := by
              rw [card_flipPairFinset, hw1, Nat.choose_zero_right, one_mul]
              have hch := add_one_le_choose_of_two_le (a := m - 1) (b := k - 1)
                (by omega) (by omega) (by omega)
              omega
            have hS_card : m + 1 ≤ S.card := by
              rw [Finset.card_insert_of_notMem hzero_notB]; omega
            exact hS_card.trans (Finset.card_le_card hS_sub)
        · let B₁ := flipPairFinset v 0 (k - boolWeight v)
          let B₂ := flipPairFinset v 1 (k - boolWeight v + 1)
          let S := insert (zeroVec m) (B₁ ∪ B₂)
          have hS_sub : S ⊆ A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k :=
            insert_subset_iff.mpr ⟨hzero_fil (by omega), union_subset
              (flipPairFinset_subset_filter (by omega) (by omega)
                (by rw [show boolWeight v - 0 + (k - boolWeight v) = k by omega]; exact hVk_sub))
              (flipPairFinset_subset_filter (by omega) (by omega)
                (by
                  rw [show boolWeight v - 1 + (k - boolWeight v + 1) = k by omega]
                  exact hVk_sub))⟩
          have hzero_not : zeroVec m ∉ B₁ ∪ B₂ := fun h ↦ by
            rcases mem_union.mp h with h1 | h2
            · have := (flipPairFinset_props (k := k) (by omega) (by omega) h1).2.2
              rw [hzero_wt] at this; omega
            · have := (flipPairFinset_props (k := k) (by omega) (by omega) h2).2.2
              rw [hzero_wt] at this; omega
          have hB₁_card : m - boolWeight v ≤ B₁.card := by
            rw [card_flipPairFinset, Nat.choose_zero_right, one_mul]
            exact le_choose_of_le (by omega) (by omega)
          have hB₂_card : boolWeight v ≤ B₂.card := by
            rw [card_flipPairFinset, Nat.choose_one_right]
            exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
          have hS_card : m + 1 ≤ S.card := by
            have hdisj : Disjoint B₁ B₂ := disjoint_flipPairFinset v (by simp)
            rw [Finset.card_insert_of_notMem hzero_not, Finset.card_union_of_disjoint hdisj]
            omega
          exact hS_card.trans (Finset.card_le_card hS_sub)
      · let B₁ := flipPairFinset v (boolWeight v - k) 0
        let B₂ := flipPairFinset v (boolWeight v - k + 1) 1
        let S := insert oneV (B₁ ∪ B₂)
        have hS_sub : S ⊆ A₁.filter fun u ↦ u ≠ v ∧ hammingDist u v ≤ k :=
          insert_subset_iff.mpr ⟨hone_fil (by omega), union_subset
            (flipPairFinset_subset_filter (by omega) (by omega)
              (by rw [show boolWeight v - (boolWeight v - k) + 0 = k by omega]; exact hVk_sub))
            (flipPairFinset_subset_filter (by omega) (by omega)
              (by rw [show boolWeight v - (boolWeight v - k + 1) + 1 = k by omega]; exact hVk_sub))⟩
        have hone_not : oneV ∉ B₁ ∪ B₂ := fun h ↦ by
          rcases mem_union.mp h with h1' | h2'
          · have := (flipPairFinset_props (k := k) (by omega) (by omega) h1').2.2
            rw [honeV_wt] at this; omega
          · have := (flipPairFinset_props (k := k) (by omega) (by omega) h2').2.2
            rw [honeV_wt] at this; omega
        have hB₁_card : boolWeight v ≤ B₁.card := by
          rw [card_flipPairFinset, Nat.choose_zero_right, mul_one]
          exact le_choose_of_le (by omega) (by omega)
        have hB₂_card : m - boolWeight v ≤ B₂.card := by
          rw [card_flipPairFinset, Nat.choose_one_right]
          exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
        have hS_card : m + 1 ≤ S.card := by
          have hdisj : Disjoint B₁ B₂ := disjoint_flipPairFinset v (by simp)
          rw [Finset.card_insert_of_notMem hone_not, Finset.card_union_of_disjoint hdisj]
          omega
        exact hS_card.trans (Finset.card_le_card hS_sub)

/-- Exact minimum $r$-neighbor percolating set size on $Q_{n,k}$ for $k \ge 2$ and
$2 \le r \le \min(n, 2k)$: $m(Q_{n,k}, r) = r$. -/
theorem neighborPercolationNum_eq_of_le_two_mul {n k r : ℕ}
    (hk : 2 ≤ k) (hrn : r ≤ n) (hr2 : 2 ≤ r) (hrk : r ≤ 2 * k) :
    (qnkGraph n k).neighborPercolationNum r = r := by
  refine le_antisymm ?_
    (le_neighborPercolationNum_qnk (hrn.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le))
  have hpre := neighborPercolationNum_le_of_prefix (m := r - 1) (n := n) (k := k) (r := r)
    hr2 hk le_rfl (by omega)
  have hbase : (qnkGraph (r - 1) k).neighborPercolationNum r ≤ r := by
    by_cases hkr : r - 1 = 3 ∧ k = 2
    · obtain ⟨hr4, rfl⟩ := hkr
      have hr_eq : r = 4 := by omega
      subst hr_eq
      exact neighborPercolationNum_le_of_checkPercolates [0, 7, 3, 5] [1, 2, 4, 6] (by decide)
    · have hbase' := neighborPercolationNum_le_of_le_two_mul_base (m := r - 1) (k := k)
        hk (by omega) (by omega) hkr
      rwa [show (r - 1) + 1 = r by omega] at hbase'
  exact hpre.trans hbase

/-- Exact minimum $r$-neighbor percolating set size on $Q_{n,2}$ for $n \ge 3$ and $2 \le r \le 6$:
$m(Q_{n,2}, r) = r$. -/
theorem neighborPercolationNum_qnk_two_eq_of_le_six {n r : ℕ}
    (hn : 3 ≤ n) (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    (qnkGraph n 2).neighborPercolationNum r = r := by
  have hpow : r ≤ 2 ^ n := by
    have h8 : 8 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    omega
  refine le_antisymm ?_ (le_neighborPercolationNum_qnk hpow)
  interval_cases r
  · exact (neighborPercolationNum_eq_of_le_two_mul (by omega) (by omega)
      (by omega) (by omega)).le
  · exact (neighborPercolationNum_eq_of_le_two_mul (by omega) (by omega)
      (by omega) (by omega)).le
  · have h3 : (qnkGraph 3 2).neighborPercolationNum 4 ≤ 4 :=
      neighborPercolationNum_le_of_checkPercolates [0, 7, 3, 5] [1, 2, 4, 6] (by decide)
    exact (neighborPercolationNum_le_of_prefix (by omega) (by omega) (by omega) hn).trans h3
  · rcases eq_or_lt_of_le hn with rfl | hn4
    · exact neighborPercolationNum_le_of_checkPercolates [0, 4, 2, 5, 3] [1, 6, 7] (by decide)
    · have h4 : (qnkGraph 4 2).neighborPercolationNum 5 ≤ 5 :=
        neighborPercolationNum_le_of_checkPercolates [0, 1, 3, 7, 15]
          [5, 6, 9, 10, 11, 12, 13, 14, 2, 4, 8] (by decide)
      exact (neighborPercolationNum_le_of_prefix (by omega) (by omega)
        (by omega) (by omega : 4 ≤ n)).trans h4
  · rcases Nat.lt_trichotomy n 4 with hn_lt | rfl | hn_gt
    · have hn3 : n = 3 := by omega
      subst hn3
      exact neighborPercolationNum_le_of_checkPercolates [0, 4, 2, 5, 3, 7] [1, 6] (by decide)
    · exact neighborPercolationNum_le_of_checkPercolates [0, 8, 4, 10, 5, 15]
        [12, 6, 9, 13, 14, 1, 2, 3, 7, 11] (by decide)
    · rcases eq_or_lt_of_le (by omega : 5 ≤ n) with rfl | hn6
      · exact neighborPercolationNum_le_of_checkPercolates [16, 8, 24, 4, 18, 5]
          [0, 20, 12, 17, 28, 29, 30, 1, 2, 3, 6, 7, 9, 10, 11, 13, 14, 15,
            19, 21, 22, 23, 25, 26, 27, 31] (by decide)
      · have h6 : (qnkGraph 6 2).neighborPercolationNum 6 ≤ 6 :=
          neighborPercolationNum_le_of_checkPercolates [0, 6, 28, 15, 30, 60]
            [12, 20, 24, 29, 5, 9, 10, 13, 14, 17, 18, 21, 22, 23, 25, 26, 27, 31,
              36, 40, 44, 45, 46, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63,
              1, 2, 3, 4, 7, 8, 11, 16, 19, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43,
              49, 50, 51] (by decide)
        exact (neighborPercolationNum_le_of_prefix (by omega) (by omega)
          (by omega) (by omega : 6 ≤ n)).trans h6

/-! ### Binomial upper bounds for `k = 2` (`\label{eq:8-n}` and `\label{eq:>n}`) -/

private lemma neighborPercolationNum_qnk_two_le_choose_succ_general {N r : ℕ}
    (hr1 : 1 ≤ r) (hN : 2 * Nat.sqrt (2 * r) ≤ N) :
    (qnkGraph N 2).neighborPercolationNum r ≤ Nat.choose (N + 1) (Nat.sqrt (2 * r)) := by
  classical
  let m := Nat.sqrt (2 * r)
  have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ 2 * r)
  have hm_sq_gt : 2 * r < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (2 * r)
  have hr_up : r ≤ (m + 2).choose 2 := by
    rw [Nat.choose_two_right]; have : 2 * r + 2 ≤ (m + 2) * (m + 1) := by nlinarith
    simp only [Nat.add_one_sub_one]; omega
  have hr_down : r ≤ (m + 3).choose 2 := hr_up.trans (Nat.choose_le_choose 2 (by omega))
  let A₀ := weightLayer N (m - 1) ∪ weightLayer N m
  have hA₀_disj : Disjoint (weightLayer N (m - 1)) (weightLayer N m) :=
    Finset.disjoint_left.mpr fun v h₁ h₂ ↦ by rw [mem_weightLayer] at h₁ h₂; omega
  have hA₀_card : A₀.card = Nat.choose (N + 1) m := by
    have hm_eq : m = (m - 1).succ := by omega
    rw [Finset.card_union_of_disjoint hA₀_disj, card_weightLayer, card_weightLayer]
    conv_lhs => rhs; rw [hm_eq]
    rw [← Nat.choose_succ_succ, ← hm_eq]
  have hup : ∀ j : ℕ, weightLayer N (m + j) ⊆ (qnkGraph N 2).neighborBootstrapSet r A₀ j ∧
      weightLayer N (m + j - 1) ⊆ (qnkGraph N 2).neighborBootstrapSet r A₀ j := by
    intro j
    induction j with
    | zero =>
      exact ⟨fun _ hv ↦ SimpleGraph.subset_neighborBootstrapSet _ _ 0 (mem_union_right _ hv),
        fun _ hv ↦ SimpleGraph.subset_neighborBootstrapSet _ _ 0 (mem_union_left _ hv)⟩
    | succ j ih =>
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [mem_weightLayer] at hv
        rw [SimpleGraph.neighborBootstrapSet_succ]
        refine mem_neighborBootstrapSet_succ_of_le ?_
        let S := flipPairFinset v 1 0 ∪ flipPairFinset v 2 0
        have hS_sub : S ⊆ ((qnkGraph N 2).neighborBootstrapSet r A₀ j).filter
            fun w ↦ w ≠ v ∧ hammingDist w v ≤ 2 := union_subset
          (flipPairFinset_subset_filter (by omega) (by omega)
            (by rw [show boolWeight v - 1 + 0 = m + j by omega]; exact ih.1))
          (flipPairFinset_subset_filter (by omega) (by omega)
            (by rw [show boolWeight v - 2 + 0 = m + j - 1 by omega]; exact ih.2))
        have hS_card : r ≤ S.card := by
          rw [Finset.card_union_of_disjoint (disjoint_flipPairFinset v (by simp)),
            card_flipPairFinset, card_flipPairFinset, Nat.choose_zero_right, mul_one, mul_one,
            hv, show m + (j + 1) = (m + j + 1) by omega, show (2 : ℕ) = Nat.succ 1 by rfl,
            ← Nat.choose_succ_succ (m + j + 1) 1]
          exact hr_up.trans (Nat.choose_le_choose 2 (by omega))
        exact hS_card.trans (Finset.card_le_card hS_sub)
      · rw [show m + (j + 1) - 1 = m + j by omega] at hv
        exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ j) (ih.1 hv)
  have hdown : ∀ j : ℕ, weightLayer N (m - 1 - j) ⊆ (qnkGraph N 2).neighborBootstrapSet r A₀ j ∧
      weightLayer N (m - j) ⊆ (qnkGraph N 2).neighborBootstrapSet r A₀ j := by
    intro j
    induction j with
    | zero =>
      exact ⟨fun _ hv ↦ SimpleGraph.subset_neighborBootstrapSet _ _ 0 (mem_union_left _ hv),
        fun _ hv ↦ SimpleGraph.subset_neighborBootstrapSet _ _ 0 (mem_union_right _ hv)⟩
    | succ j ih =>
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [mem_weightLayer] at hv
        by_cases hjm : m - 1 < j + 1
        · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ j)
            (ih.1 (mem_weightLayer.mpr (by omega)))
        · rw [SimpleGraph.neighborBootstrapSet_succ]
          refine mem_neighborBootstrapSet_succ_of_le ?_
          let S := flipPairFinset v 0 1 ∪ flipPairFinset v 0 2
          have hS_sub : S ⊆ ((qnkGraph N 2).neighborBootstrapSet r A₀ j).filter
              fun w ↦ w ≠ v ∧ hammingDist w v ≤ 2 := union_subset
            (flipPairFinset_subset_filter (by omega) (by omega)
              (by rw [show boolWeight v - 0 + 1 = m - 1 - j by omega]; exact ih.1))
            (flipPairFinset_subset_filter (by omega) (by omega)
              (by rw [show boolWeight v - 0 + 2 = m - j by omega]; exact ih.2))
          have hS_card : r ≤ S.card := by
            rw [Finset.card_union_of_disjoint (disjoint_flipPairFinset v (by simp)),
              card_flipPairFinset, card_flipPairFinset, Nat.choose_zero_right, one_mul, one_mul,
              show (2 : ℕ) = Nat.succ 1 by rfl, ← Nat.choose_succ_succ (N - boolWeight v) 1]
            exact hr_down.trans (Nat.choose_le_choose 2 (by omega))
          exact hS_card.trans (Finset.card_le_card hS_sub)
      · by_cases hjm : m < j + 1
        · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ j)
            (ih.2 (mem_weightLayer.mpr (by rw [mem_weightLayer.mp hv]; omega)))
        · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ j)
            (ih.1 (mem_weightLayer.mpr (by rw [mem_weightLayer.mp hv]; omega)))
  have hperc : (qnkGraph N 2).IsNeighborPercolating r A₀ := by
    refine ⟨N, Finset.Subset.antisymm (subset_univ _) fun v _ ↦ ?_⟩
    have hv_le : boolWeight v ≤ N := boolWeight_le v
    rcases le_or_gt m (boolWeight v) with hm_le | hm_gt
    · have hv_mem : v ∈ weightLayer N (m + (boolWeight v - m)) := mem_weightLayer.mpr (by omega)
      exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (by omega : boolWeight v - m ≤ N)
        ((hup (boolWeight v - m)).1 hv_mem)
    · have hv_mem : v ∈ weightLayer N (m - 1 - (m - 1 - boolWeight v)) :=
        mem_weightLayer.mpr (by omega)
      exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (by omega : m - 1 - boolWeight v ≤ N)
        ((hdown (m - 1 - boolWeight v)).1 hv_mem)
  exact (SimpleGraph.neighborPercolationNum_le_of_isNeighborPercolating hperc).trans hA₀_card.le

/-- Upper bound on minimum $r$-neighbor percolating set size on $Q_{n,2}$ for $10 \le r \le n$:
$m(Q_{n,2}, r) \le \binom{r}{\lfloor \sqrt{2r} \rfloor}$. -/
theorem neighborPercolationNum_qnk_two_le_choose {n r : ℕ}
    (hr10 : 10 ≤ r) (hrn : r ≤ n) :
    (qnkGraph n 2).neighborPercolationNum r ≤ Nat.choose r (Nat.sqrt (2 * r)) := by
  have hpre := neighborPercolationNum_le_of_prefix (m := r - 1) (n := n) (k := 2) (r := r)
    (by omega) (by omega) le_rfl (by omega)
  have hsq : 2 * Nat.sqrt (2 * r) ≤ r - 1 := by
    have h1 : (Nat.sqrt (2 * r) : ℤ) * Nat.sqrt (2 * r) ≤ 2 * r := by
      exact_mod_cast Nat.sqrt_le (2 * r)
    have h2 : (2 * Nat.sqrt (2 * r)) ^ 2 ≤ (r - 1) ^ 2 := by
      zify [show 1 ≤ r by omega]; nlinarith
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp h2
  have hgen := neighborPercolationNum_qnk_two_le_choose_succ_general (N := r - 1) (r := r)
    (by omega) hsq
  rw [show r - 1 + 1 = r by omega] at hgen
  exact hpre.trans hgen

/-- Upper bound on minimum $r$-neighbor percolating set size on $Q_{n,2}$ for
$n \le r \le n^2 / 8$: $m(Q_{n,2}, r) \le \binom{n+1}{\lfloor \sqrt{2r} \rfloor}$. -/
theorem neighborPercolationNum_qnk_two_le_choose_succ {n r : ℕ}
    (hnr : n ≤ r) (hr : 8 * r ≤ n ^ 2) :
    (qnkGraph n 2).neighborPercolationNum r ≤ Nat.choose (n + 1) (Nat.sqrt (2 * r)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · have hsq : 2 * Nat.sqrt (2 * r) ≤ n := by
      have h1 := Nat.sqrt_le (2 * r)
      exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp (by nlinarith)
    exact neighborPercolationNum_qnk_two_le_choose_succ_general hrpos hsq

/-! ### Binomial upper bounds for `k ≥ 3` (`\label{eq: r=cn}` and `\label{eq: r less}`) -/

private lemma neighborPercolationNum_le_sum_choose_general {N k r : ℕ}
    (hk : 3 ≤ k) (hr1 : 1 ≤ r)
    (hN : (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ)) ≤ (N : ℝ) + 1) :
    (qnkGraph N k).neighborPercolationNum r ≤
      ∑ j ∈ Finset.range k,
        Nat.choose N (Nat.floor ((k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))) + j) := by
  classical
  let x : ℝ := (r : ℝ) ^ (1 / (k : ℝ))
  let m : ℕ := Nat.floor ((k : ℝ) * x)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hx1 : (1 : ℝ) ≤ x := Real.one_le_rpow (by exact_mod_cast hr1) (by positivity)
  have hxk : x ^ k = (r : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  have hm_le_real : (m : ℝ) ≤ (k : ℝ) * x := Nat.floor_le (by positivity)
  have hm_gt_real : (k : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt_pow : k ^ k * r < (m + 1) ^ k := by
    have hreal : ((k ^ k * r : ℕ) : ℝ) < (((m + 1) ^ k : ℕ) : ℝ) := by
      push_cast
      have hpow : ((k : ℝ) * x) ^ k < ((m : ℝ) + 1) ^ k :=
        pow_lt_pow_left₀ hm_gt_real (by positivity) (by omega)
      rwa [mul_pow, hxk] at hpow
    exact_mod_cast hreal
  have hNm_real : (k : ℝ) * x ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have hmN : m ≤ N + 1 := by
      have : (m : ℝ) ≤ (N : ℝ) + 1 :=
        hm_le_real.trans ((le_mul_of_one_le_left (by positivity)
          (by norm_num : (1 : ℝ) ≤ 2)).trans (by simpa [mul_assoc, x] using hN))
      exact_mod_cast this
    rw [Nat.cast_sub hmN]; push_cast; linarith
  have hNm_ge_k : k ≤ N + 1 - m := by
    exact_mod_cast (le_mul_of_one_le_right hk_pos.le hx1).trans hNm_real
  have hle_pow_down : k ^ k * r ≤ (N + 1 - m) ^ k := by
    have hreal : ((k ^ k * r : ℕ) : ℝ) ≤ (((N + 1 - m) ^ k : ℕ) : ℝ) := by
      push_cast
      have hpow : ((k : ℝ) * x) ^ k ≤ ((N + 1 - m : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) hNm_real k
      rwa [mul_pow, hxk] at hpow
    exact_mod_cast hreal
  let A₀ : Finset (Fin N → Bool) := (Finset.range k).biUnion fun j ↦ weightLayer N (m + j)
  have hA₀_card : A₀.card ≤ ∑ j ∈ Finset.range k, Nat.choose N (m + j) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ by rw [card_weightLayer])
  have hA₀_mem : ∀ j ∈ Finset.range k, weightLayer N (m + j) ⊆ A₀ := fun j hj ↦
    Finset.subset_biUnion_of_mem (u := fun j ↦ weightLayer N (m + j)) hj
  have hup : ∀ t i : ℕ, i ≤ (k - 1) + t →
      weightLayer N (m + i) ⊆ (qnkGraph N k).neighborBootstrapSet r A₀ t := by
    intro t
    induction t with
    | zero =>
      intro i hi v hv
      exact SimpleGraph.subset_neighborBootstrapSet _ _ 0
        (hA₀_mem i (Finset.mem_range.mpr (by omega)) hv)
    | succ t ih =>
      intro i hi v hv
      by_cases hit : i ≤ (k - 1) + t
      · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ t) (ih i hit hv)
      · have hi_eq : i = (k - 1) + t + 1 := by omega
        subst hi_eq
        rw [mem_weightLayer] at hv
        have hprev : weightLayer N (m + t) ⊆ (qnkGraph N k).neighborBootstrapSet r A₀ t :=
          ih t (by omega)
        rw [SimpleGraph.neighborBootstrapSet_succ]
        refine mem_neighborBootstrapSet_succ_of_le ?_
        have hS_sub := flipPairFinset_subset_filter
          (S := (qnkGraph N k).neighborBootstrapSet r A₀ t)
          (v := v) (a := k) (b := 0) (by omega) le_rfl
          (by rw [show boolWeight v - k + 0 = m + t by omega]; exact hprev)
        have hS_card : r ≤ (flipPairFinset v k 0).card := by
          rw [card_flipPairFinset, Nat.choose_zero_right, mul_one, hv]
          have hmul : k ^ k * r < k ^ k * (m + ((k - 1) + t + 1)).choose k :=
            (hlt_pow.trans_le (Nat.pow_le_pow_left
              (by omega : m + 1 ≤ m + ((k - 1) + t + 1)) k)).trans_le
              (pow_le_pow_mul_choose (by omega))
          exact (Nat.lt_of_mul_lt_mul_left hmul).le
        exact hS_card.trans (Finset.card_le_card hS_sub)
  have hdown : ∀ t i : ℕ, i ≤ t →
      weightLayer N (m - i) ⊆ (qnkGraph N k).neighborBootstrapSet r A₀ t := by
    intro t
    induction t with
    | zero =>
      intro i hi v hv
      have hi0 : i = 0 := by omega
      subst hi0
      rw [Nat.sub_zero] at hv
      exact SimpleGraph.subset_neighborBootstrapSet _ _ 0
        (hA₀_mem 0 (Finset.mem_range.mpr (by omega)) (by simpa using hv))
    | succ t ih =>
      intro i hi v hv
      by_cases hit : i ≤ t
      · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ t) (ih i hit hv)
      · have hi_eq : i = t + 1 := by omega
        subst hi_eq
        rw [mem_weightLayer] at hv
        by_cases hm_lt : m < t + 1
        · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ t)
            (ih t le_rfl (mem_weightLayer.mpr (by omega)))
        · have hprev : weightLayer N (boolWeight v + k) ⊆
              (qnkGraph N k).neighborBootstrapSet r A₀ t := by
            by_cases hj : t + 1 < k
            · intro w hw
              have hwt : boolWeight w = m + (k - (t + 1)) := by
                rw [mem_weightLayer.mp hw, hv]; omega
              exact SimpleGraph.subset_neighborBootstrapSet _ _ t
                (hA₀_mem (k - (t + 1)) (Finset.mem_range.mpr (by omega))
                  (mem_weightLayer.mpr hwt))
            · intro w hw
              have hwt : boolWeight w = m - (t + 1 - k) := by
                rw [mem_weightLayer.mp hw, hv]; omega
              exact ih (t + 1 - k) (by omega) (mem_weightLayer.mpr hwt)
          rw [SimpleGraph.neighborBootstrapSet_succ]
          refine mem_neighborBootstrapSet_succ_of_le ?_
          have hS_sub := flipPairFinset_subset_filter
            (S := (qnkGraph N k).neighborBootstrapSet r A₀ t) (v := v) (a := 0) (b := k)
            (by omega) le_rfl (by simpa [Nat.sub_zero] using hprev)
          simp only [Nat.zero_add] at hS_sub
          have hS_card : r ≤ (flipPairFinset v 0 k).card := by
            rw [card_flipPairFinset, Nat.choose_zero_right, one_mul]
            have hmul : k ^ k * r ≤ k ^ k * (N - boolWeight v).choose k :=
              (hle_pow_down.trans (Nat.pow_le_pow_left
                (by omega : N + 1 - m ≤ N - boolWeight v) k)).trans
                (pow_le_pow_mul_choose (hNm_ge_k.trans (by omega)))
            exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) k)
          exact hS_card.trans (Finset.card_le_card hS_sub)
  have hperc : (qnkGraph N k).IsNeighborPercolating r A₀ := by
    refine ⟨N + 1, Finset.Subset.antisymm (subset_univ _) fun v _ ↦ ?_⟩
    have hv_le : boolWeight v ≤ N := boolWeight_le v
    rcases le_or_gt (boolWeight v) m with hm_le | hm_gt
    · have hmN : m ≤ N + 1 := by omega
      have hv_mem : v ∈ weightLayer N (m - (m - boolWeight v)) := mem_weightLayer.mpr (by omega)
      exact hdown (N + 1) (m - boolWeight v) (by omega) hv_mem
    · have hv_mem : v ∈ weightLayer N (m + (boolWeight v - m)) := mem_weightLayer.mpr (by omega)
      exact hup (N + 1) (boolWeight v - m) (by omega) hv_mem
  exact (SimpleGraph.neighborPercolationNum_le_of_isNeighborPercolating hperc).trans hA₀_card

private lemma two_mul_rpow_le_of_rpow_le {k r : ℕ} (hk : 3 ≤ k)
    (hr : (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) ≤ (r : ℝ)) :
    (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ)) ≤ (r : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k : (2 * k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    have hnat : (2 * k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast two_mul_le_two_pow hk
    simpa [Real.rpow_natCast] using hnat
  have hpow1 : (2 * k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) ≤ (r : ℝ) := by
    calc (2 * k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))
        ≤ ((2 : ℝ) ^ (k : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) h2k (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (r : ℝ) := hr
  have hpow2 : (2 * k : ℝ) ≤ (r : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    have hlhs : ((2 * k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) =
        (2 * k : ℝ) := by
      rw [← Real.rpow_mul (by positivity),
        show ((k : ℝ) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / (k : ℝ)) = 1 by
          field_simp [hk0.ne', hk1.ne'], Real.rpow_one]
    calc (2 * k : ℝ) =
          ((2 * k : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) := hlhs.symm
      _ ≤ (r : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow1 (by positivity)
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le (Real.one_le_rpow (by norm_num) (by positivity) |>.trans_lt'
      (by norm_num : (0 : ℝ) < 1)) hr
  calc (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))
      ≤ (r : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ) ^ (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow2 (by positivity)
    _ = (r : ℝ) ^ ((((k : ℝ) - 1) / (k : ℝ)) + (1 / (k : ℝ))) :=
        (Real.rpow_add hr_pos _ _).symm
    _ = (r : ℝ) := by rw [show (((k : ℝ) - 1) / (k : ℝ)) + (1 / (k : ℝ)) = 1 by
        field_simp [hk0.ne']; ring, Real.rpow_one]

/-- General binomial-sum upper bound on $m(Q_{n,k}, r)$ for $k \ge 3$, $r \le n$, and
$r \ge 2^{k^2/(k-1)}$:
$m(Q_{n,k}, r) \le \sum_{j=0}^{k-1} \binom{r-1}{\lfloor k r^{1/k} \rfloor + j}$. -/
theorem neighborPercolationNum_le_sum_choose_of_le {n k r : ℕ}
    (hk : 3 ≤ k) (hrn : r ≤ n)
    (hr : (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) ≤ (r : ℝ)) :
    (qnkGraph n k).neighborPercolationNum r ≤
      ∑ j ∈ Finset.range k,
        Nat.choose (r - 1) (Nat.floor ((k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))) + j) := by
  have hr2 : 2 ≤ r := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) := by
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 / ((k : ℝ) - 1) := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [le_div_iff₀ (by linarith)]; nlinarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
    exact_mod_cast h1.trans hr
  have hpre := neighborPercolationNum_le_of_prefix (m := r - 1) (n := n) (k := k) (r := r)
    hr2 (by omega) le_rfl (by omega)
  have hbound : (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ)) ≤ ((r - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    simpa [sub_add_cancel] using two_mul_rpow_le_of_rpow_le hk hr
  exact hpre.trans (neighborPercolationNum_le_sum_choose_general hk (by omega) hbound)

/-- Upper bound on minimum $r$-neighbor percolating set size on $Q_{n,k}$ for $k \ge 3$,
$r = c n$ with $0 < c < 1$, and $r \ge 2^{k^2/(k-1)}$:
$m(Q_{n,k}, r) \le \sum_{j=0}^{k-1} \binom{r-1}{\lfloor k r^{1/k} \rfloor + j}$. -/
theorem neighborPercolationNum_le_sum_choose_of_mul {n k r : ℕ} {c : ℝ}
    (hk : 3 ≤ k) (hc0 : 0 < c) (hc1 : c < 1) (hrc : (r : ℝ) = c * n)
    (hr : (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) ≤ (r : ℝ)) :
    (qnkGraph n k).neighborPercolationNum r ≤
      ∑ j ∈ Finset.range k,
        Nat.choose (r - 1) (Nat.floor ((k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))) + j) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hr
  have hrn : r ≤ n := by
    have : (r : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this.le
  exact neighborPercolationNum_le_sum_choose_of_le hk hrn hr

/-- Upper bound on minimum $r$-neighbor percolating set size on $Q_{n,k}$ for $k \ge 3$ and
$n \le r \le n^k / (2k)^k$:
$m(Q_{n,k}, r) \le \sum_{j=0}^{k-1} \binom{n}{\lfloor k r^{1/k} \rfloor + j}$. -/
theorem neighborPercolationNum_le_sum_choose_of_le_div {n k r : ℕ}
    (hk : 3 ≤ k) (hnr : n ≤ r)
    (hr : (r : ℝ) ≤ (n : ℝ) ^ k / (2 * k : ℝ) ^ k) :
    (qnkGraph n k).neighborPercolationNum r ≤
      ∑ j ∈ Finset.range k,
        Nat.choose n (Nat.floor ((k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))) + j) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hr_div : (r : ℝ) ≤ ((n : ℝ) / (2 * k : ℝ)) ^ k := by simpa [div_pow] using hr
    have hpow : (r : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) / (2 * k : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hr_div (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      have h2 : (((n : ℝ) / (2 * k : ℝ)) ^ k) ^ (1 / (k : ℝ)) = (n : ℝ) / (2 * k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      exact h1.trans_eq h2
    have hbound : (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) + 1 := by
      have hmul : (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) := by
        calc (2 * k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))
            ≤ (2 * k : ℝ) * ((n : ℝ) / (2 * k : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (n : ℝ) := by field_simp [(by positivity : (2 * k : ℝ) ≠ 0)]
      linarith
    exact neighborPercolationNum_le_sum_choose_general hk hrpos hbound

/-! ### Lower bound $m(Q_{n,2}, r) > r$ for $r \ge 7$ -/

private lemma lt_neighborPercolationNum_qnk_two_of_six_lt {n r : ℕ}
    (hr6 : 6 < r) (hrn : r < 2 ^ n) :
    r < (qnkGraph n 2).neighborPercolationNum r := by
  classical
  have hge := le_neighborPercolationNum_qnk (k := 2) hrn.le
  by_contra hle
  push Not at hle
  have hcard : (qnkGraph n 2).neighborPercolationNum r = r := le_antisymm hle hge
  obtain ⟨A₀, hA₀_card, hA₀_perc⟩ :=
    SimpleGraph.exists_eq_neighborPercolationNum (G := qnkGraph n 2) r
  rw [hcard] at hA₀_card
  have hne_univ : A₀ ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, Fintype.card_pi] at hA₀_card
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin] at hA₀_card; omega
  have hstep_ne : (qnkGraph n 2).neighborBootstrapStep r A₀ ≠ A₀ := fun hfix ↦ by
    have hconst : ∀ t : ℕ, (qnkGraph n 2).neighborBootstrapSet r A₀ t = A₀ := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [SimpleGraph.neighborBootstrapSet_succ, ih, hfix]
    obtain ⟨t, ht⟩ := hA₀_perc
    exact hne_univ (ht ▸ hconst t).symm
  have hex_v : ∃ v : Fin n → Bool,
      v ∉ A₀ ∧ v ∈ (qnkGraph n 2).neighborBootstrapStep r A₀ := by
    by_contra hall; push Not at hall; apply hstep_ne
    refine Finset.Subset.antisymm (fun v hv ↦ by by_contra hvA; exact hall v hvA hv)
      (SimpleGraph.subset_neighborBootstrapStep r A₀)
  obtain ⟨v, hv_not, hv_step⟩ := hex_v
  rw [mem_neighborBootstrapStep_qnk] at hv_step
  rcases hv_step with hv_mem | hv_nbrs
  · exact hv_not hv_mem
  · let Nv := A₀.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ 2
    have hNv_eq : Nv = A₀ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (le_antisymm (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)).ge
    let φ := hypercubeShiftIso (n := n) (k := 2) v
    let A₀' := A₀.map φ.toEquiv.toEmbedding
    have hA₀'_perc : (qnkGraph n 2).IsNeighborPercolating r A₀' :=
      φ.isNeighborPercolating_iff.mpr hA₀_perc
    have hA₀'_wt : ∀ u ∈ A₀', 1 ≤ boolWeight u ∧ boolWeight u ≤ 2 := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hu
      obtain ⟨hne, hdist⟩ := (mem_filter.mp (hNv_eq ▸ hw)).2
      have hwt : boolWeight (φ.toEquiv.toEmbedding w) = hammingDist w v := by
        change boolWeight (φ w) = hammingDist w v
        rw [← hammingDist_zeroVec, ← hypercubeShiftIso_self (k := 2) v]
        simp only [φ, hypercubeShiftIso_apply, hammingDist_hypercubeShiftEquiv, hammingDist_comm]
      have hne0 : hammingDist w v ≠ 0 := fun h0 ↦ hne (hammingDist_eq_zero.mp h0)
      omega
    let B : Finset (Fin n → Bool) := Finset.univ.filter fun w ↦ 3 ≤ boolWeight w
    have hn3 : 3 ≤ n := by
      have : 8 ≤ 2 ^ n := by omega
      by_contra hlt3
      have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hB_ne : B.Nonempty := ⟨intervalVec n 0 3, mem_filter.mpr ⟨mem_univ _, by
      rw [boolWeight_intervalVec hn3]⟩⟩
    have hdisj : Disjoint A₀' B := Finset.disjoint_left.mpr fun u huA huB ↦ by
      have := (hA₀'_wt u huA).2; have := (mem_filter.mp huB).2; omega
    refine not_isNeighborPercolating_qnk_of_closed_compl hB_ne hdisj (fun w hwB ↦ ?_) hA₀'_perc
    have hw3 : 3 ≤ boolWeight w := (mem_filter.mp hwB).2
    let nbrs := (Finset.univ \ B).filter fun u ↦ u ≠ w ∧ hammingDist u w ≤ 2
    change nbrs.card < r
    have hnbrs_sub : nbrs ⊆ flipPairFinset w 1 0 ∪ flipPairFinset w 2 0 := by
      intro u hu
      simp only [nbrs, mem_filter, Finset.mem_sdiff, mem_univ, true_and, B] at hu
      rcases hu with ⟨hu_wt, hne, hdist⟩
      have hu_le2 : boolWeight u ≤ 2 := by omega
      obtain ⟨hA, _, heq, hsum, hd⟩ := flipSet_decomp w u
      let A := Finset.univ.filter fun i ↦ w i = true ∧ u i = false
      let B' := Finset.univ.filter fun i ↦ w i = false ∧ u i = true
      have hB0 : B'.card = 0 := by
        change boolWeight w + B'.card = boolWeight u + A.card at hsum
        change hammingDist u w = A.card + B'.card at hd
        omega
      have hB_empty : B' = ∅ := Finset.card_eq_zero.mp hB0
      have hA_pos : 1 ≤ A.card := by
        by_contra hA0; push Not at hA0
        have : hammingDist u w = 0 := by
          change hammingDist u w = A.card + B'.card at hd; omega
        exact hne (hammingDist_eq_zero.mp this)
      have hA_le2 : A.card ≤ 2 := by
        change hammingDist u w = A.card + B'.card at hd; omega
      change u = flipSet w (A ∪ B') at heq
      rw [hB_empty, Finset.union_empty] at heq
      have hmem_flip : ∀ a, A.card = a → u ∈ flipPairFinset w a 0 := fun a ha ↦
        mem_flipPairFinset.mpr ⟨A, hA, ha, ∅, Finset.empty_subset _, rfl, by simpa using heq⟩
      rcases eq_or_lt_of_le hA_pos with h1 | h2
      · exact mem_union_left _ (hmem_flip 1 h1.symm)
      · exact mem_union_right _ (hmem_flip 2 (by omega))
    have hcard_le : nbrs.card ≤ 6 := by
      by_cases hw4 : boolWeight w = 4
      · have h1 : nbrs ⊆ flipPairFinset w 2 0 := fun u hu ↦ by
          rcases mem_union.mp (hnbrs_sub hu) with hu1 | hu2
          · obtain ⟨_, _, hwt⟩ := flipPairFinset_props (k := 2) (by omega) (by omega) hu1
            simp only [nbrs, mem_filter, Finset.mem_sdiff, mem_univ, true_and, B] at hu; omega
          · exact hu2
        have hcard2 : (flipPairFinset w 2 0).card = 6 := by
          rw [card_flipPairFinset, Nat.choose_zero_right, mul_one, hw4]; decide
        exact (Finset.card_le_card h1).trans hcard2.le
      · by_cases hw3' : boolWeight w = 3
        · refine (Finset.card_le_card hnbrs_sub).trans ((Finset.card_union_le _ _).trans ?_)
          simp only [card_flipPairFinset, Nat.choose_zero_right, Nat.choose_one_right,
            mul_one, hw3']
          decide
        · have hw5 : 5 ≤ boolWeight w := by omega
          have h0 : nbrs = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            have hu' := hu
            simp only [nbrs, mem_filter, Finset.mem_sdiff, mem_univ, true_and, B] at hu'
            rcases mem_union.mp (hnbrs_sub hu) with hu1 | hu2
            · obtain ⟨_, _, hwt⟩ := flipPairFinset_props (k := 2) (by omega) (by omega) hu1; omega
            · obtain ⟨_, _, hwt⟩ := flipPairFinset_props (k := 2) (by omega) (by omega) hu2; omega
          rw [h0, Finset.card_empty]; omega
    exact hcard_le.trans_lt hr6

/-- Strict lower bound $m(Q_{n,2}, r) > r$ for $7 \le r < 2^n$. -/
theorem lt_neighborPercolationNum_qnk_two {n r : ℕ}
    (hr7 : 7 ≤ r) (hrn : r < 2 ^ n) :
    r < (qnkGraph n 2).neighborPercolationNum r :=
  lt_neighborPercolationNum_qnk_two_of_six_lt (by omega) hrn

/-! ### Thresholds `k ≥ 3` and `r ≤ n` / `r = o(n)` -/

/-- Exact minimum $r$-neighbor percolating set size on $Q_{n,k}$ for $k \ge 3$ and $r \le n$:
$m(Q_{n,k}, r) = r$. -/
theorem neighborPercolationNum_eq_of_three_le_of_le {n k r : ℕ}
    (hk : 3 ≤ k) (hrn : r ≤ n) :
    (qnkGraph n k).neighborPercolationNum r = r := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · refine le_antisymm ?_
      (le_neighborPercolationNum_qnk (hrn.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le))
    let e : ℕ → (Fin n → Bool) := fun j ↦ intervalVec n j (j + 1)
    let A₀ : Finset (Fin n → Bool) := (Finset.range r).image e
    have he_inj : Set.InjOn e (Finset.range r) := fun i hi j hj heq ↦ by
      rw [mem_coe, Finset.mem_range] at hi hj
      by_contra hij
      have hval := congrFun heq ⟨i, hi.trans_le hrn⟩
      simp only [e, intervalVec_apply, le_refl, Nat.lt_succ_self, and_self, decide_true] at hval
      have hfalse : decide (j ≤ i ∧ i < j + 1) = false := decide_eq_false (by omega)
      rw [hfalse] at hval
      exact Bool.false_ne_true hval.symm
    have hA₀_card : A₀.card = r := by
      rw [Finset.card_image_of_injOn he_inj, Finset.card_range]
    have hstep1 : weightLayer n 0 ∪ weightLayer n 1 ⊆
        (qnkGraph n k).neighborBootstrapSet r A₀ 1 := by
      intro v hv
      rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.neighborBootstrapSet_zero,
        mem_neighborBootstrapStep_qnk]
      by_cases hvA₀ : v ∈ A₀
      · exact Or.inl hvA₀
      · right
        have hsub : A₀ ⊆ A₀.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
          intro w hw
          refine mem_filter.mpr ⟨hw, fun h ↦ hvA₀ (h ▸ hw), ?_⟩
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
          have hw1 : boolWeight (e j) = 1 := by
            have := Finset.mem_range.mp hj
            dsimp only [e]
            rw [boolWeight_intervalVec (by omega)]; omega
          rcases mem_union.mp hv with hv0 | hv1
          · rw [eq_zeroVec_of_boolWeight_eq_zero (mem_weightLayer.mp hv0),
              hammingDist_right_zeroVec, hw1]; omega
          · have htri := hammingDist_triangle (e j) (zeroVec n) v
            rw [hammingDist_right_zeroVec, hammingDist_zeroVec, hw1,
              mem_weightLayer.mp hv1] at htri
            omega
        simpa [hA₀_card] using Finset.card_le_card hsub
    have hind : ∀ i : ℕ, 1 ≤ i →
        weightLayer n i ⊆ (qnkGraph n k).neighborBootstrapSet r A₀ i ∧
        weightLayer n (i - 1) ⊆ (qnkGraph n k).neighborBootstrapSet r A₀ i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        exact ⟨fun _ hv ↦ hstep1 (mem_union_right _ hv),
          fun _ hv ↦ hstep1 (mem_union_left _ hv)⟩
      | succ i hi1 ih =>
        refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
        · rw [mem_weightLayer] at hv
          rw [SimpleGraph.neighborBootstrapSet_succ]
          refine mem_neighborBootstrapSet_succ_of_le ?_
          let S₁ := flipPairFinset v 1 0
          let S₂ := flipPairFinset v 2 0
          let S₃ := flipPairFinset v 2 1
          let S := S₁ ∪ (S₂ ∪ S₃)
          have hS_sub : S ⊆ ((qnkGraph n k).neighborBootstrapSet r A₀ i).filter
              fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := union_subset
            (flipPairFinset_subset_filter (by omega) (by omega)
              (by rw [show boolWeight v - 1 + 0 = i by omega]; exact ih.1))
            (union_subset
              (flipPairFinset_subset_filter (by omega) (by omega)
                (by rw [show boolWeight v - 2 + 0 = i - 1 by omega]; exact ih.2))
              (flipPairFinset_subset_filter (by omega) (by omega)
                (by rw [show boolWeight v - 2 + 1 = i by omega]; exact ih.1)))
          have hd123 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_union_right.mpr
            ⟨disjoint_flipPairFinset v (by simp), disjoint_flipPairFinset v (by simp)⟩
          have hS_card : r ≤ S.card := by
            rw [Finset.card_union_of_disjoint hd123,
              Finset.card_union_of_disjoint (disjoint_flipPairFinset v (by simp))]
            simp only [S₁, card_flipPairFinset, Nat.choose_zero_right,
              Nat.choose_one_right, mul_one, hv]
            have hch : 1 ≤ (i + 1).choose 2 := Nat.choose_pos (by omega)
            have hv_le : i + 1 ≤ n := hv ▸ boolWeight_le v
            have hmul : n - (i + 1) ≤ (i + 1).choose 2 * (n - (i + 1)) :=
              Nat.le_mul_of_pos_left _ hch
            omega
          exact hS_card.trans (Finset.card_le_card hS_sub)
        · rw [show i + 1 - 1 = i by omega] at hv
          exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (Nat.le_succ i) (ih.1 hv)
    have hperc : (qnkGraph n k).IsNeighborPercolating r A₀ := by
      refine ⟨n + 1, Finset.Subset.antisymm (subset_univ _) fun v _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos (boolWeight v) with hw0 | hwpos
      · exact SimpleGraph.neighborBootstrapSet_mono_time _ _ (by omega : 1 ≤ n + 1)
          (hstep1 (mem_union_left _ (mem_weightLayer.mpr hw0)))
      · exact SimpleGraph.neighborBootstrapSet_mono_time _ _
          ((boolWeight_le v).trans (Nat.le_succ n))
          ((hind (boolWeight v) hwpos).1 (mem_weightLayer.mpr rfl))
    exact (SimpleGraph.neighborPercolationNum_le_of_isNeighborPercolating hperc).trans hA₀_card.le

/-- Asymptotic exact minimum $r$-neighbor percolating set size on $Q_{n,k}$ for $k \ge 3$ and
$r(n) = o(n)$: $m(Q_{n,k}, r(n)) = r(n)$ for all sufficiently large $n$. -/
theorem eventually_neighborPercolationNum_eq_of_three_le {k : ℕ} {r : ℕ → ℕ}
    (hk : 3 ≤ k)
    (hr : Filter.Tendsto (fun n ↦ (r n : ℝ) / n) Filter.atTop (nhds 0)) :
    ∀ᶠ n in Filter.atTop, (qnkGraph n k).neighborPercolationNum (r n) = r n := by
  have hlt : ∀ᶠ n in Filter.atTop, (r n : ℝ) / n < 1 :=
    hr.eventually (gt_mem_nhds zero_lt_one)
  have hpos : ∀ᶠ n in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [hlt, hpos] with n hn_lt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrn : r n ≤ n := by
    have : (r n : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp hn_lt
    exact_mod_cast this.le
  exact neighborPercolationNum_eq_of_three_le_of_le hk hrn

/-! ### Combined minimum percolating set theorem -/

/-- Summary of exact values and upper/lower bounds for the minimum $r$-neighbor percolating set
size $m(Q_{n,k}, r)$ across all seven regimes of $k$ and $r$. -/
theorem thm_max_set :
    (∀ {n r : ℕ}, 3 ≤ n → 2 ≤ r → r ≤ 6 →
      (qnkGraph n 2).neighborPercolationNum r = r) ∧
    (∀ {n r : ℕ}, 10 ≤ r → r ≤ n →
      (qnkGraph n 2).neighborPercolationNum r ≤ Nat.choose r (Nat.sqrt (2 * r))) ∧
    (∀ {n r : ℕ}, n ≤ r → 8 * r ≤ n ^ 2 →
      (qnkGraph n 2).neighborPercolationNum r ≤ Nat.choose (n + 1) (Nat.sqrt (2 * r))) ∧
    (∀ {n k r : ℕ} {c : ℝ}, 3 ≤ k → 0 < c → c < 1 → (r : ℝ) = c * n →
      (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) ≤ (r : ℝ) →
      (qnkGraph n k).neighborPercolationNum r ≤
        ∑ j ∈ Finset.range k,
          Nat.choose (r - 1) (Nat.floor ((k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))) + j)) ∧
    (∀ {n k r : ℕ}, 3 ≤ k → n ≤ r → (r : ℝ) ≤ (n : ℝ) ^ k / (2 * k : ℝ) ^ k →
      (qnkGraph n k).neighborPercolationNum r ≤
        ∑ j ∈ Finset.range k,
          Nat.choose n (Nat.floor ((k : ℝ) * (r : ℝ) ^ (1 / (k : ℝ))) + j)) ∧
    (∀ {n r : ℕ}, 7 ≤ r → r < 2 ^ n →
      r < (qnkGraph n 2).neighborPercolationNum r) ∧
    (∀ {k : ℕ} {rSeq : ℕ → ℕ}, 3 ≤ k →
      Filter.Tendsto (fun n ↦ (rSeq n : ℝ) / n) Filter.atTop (nhds 0) →
      ∀ᶠ n in Filter.atTop, (qnkGraph n k).neighborPercolationNum (rSeq n) = rSeq n) :=
  ⟨fun hn hr2 hr6 ↦ neighborPercolationNum_qnk_two_eq_of_le_six hn hr2 hr6,
   fun hr10 hrn ↦ neighborPercolationNum_qnk_two_le_choose hr10 hrn,
   fun hnr hr ↦ neighborPercolationNum_qnk_two_le_choose_succ hnr hr,
   fun hk hc0 hc1 hrc hr ↦ neighborPercolationNum_le_sum_choose_of_mul hk hc0 hc1 hrc hr,
   fun hk hnr hr ↦ neighborPercolationNum_le_sum_choose_of_le_div hk hnr hr,
   fun hr7 hrn ↦ lt_neighborPercolationNum_qnk_two hr7 hrn,
   fun hk hr ↦ eventually_neighborPercolationNum_eq_of_three_le hk hr⟩

end Papers.arxiv_2412_20982
