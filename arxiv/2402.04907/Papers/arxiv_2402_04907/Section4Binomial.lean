module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brigt Håvardstun, Jan Kratochvíl, Joakim
   Sunde, Jan Arne Telle, "On a Combinatorial Problem Arising in Machine Teaching",
   arXiv:2402.04907, https://arxiv.org/abs/2402.04907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04907.Basic

/-!
# Binomial Recurrences and Monotonicity for Canonical Projection Sums

This module formalizes the first half of Section 4 of *On a Combinatorial Problem Arising in
Machine Teaching* (`arXiv:2402.04907`): the single-row and multi-row increment/decrement identities
for the canonical projection sums $h_q(n, k)$ in terms of integer-indexed binomial coefficients
$\binom{n - |i|}{q - |i|}$, the reverse triangle inequality for binary Hamming weight, and
diagonal monotonicity of binomial coefficients along Pascal's triangle.

## Main declarations

* `Papers.arxiv_2402_04907.canonicalProjSum_succ_rows`,
  `Papers.arxiv_2402_04907.canonicalProjSum_pred_rows`:
  single-row increment and decrement identities for $h_q(n, x)$ and $h_{q-1}(n-1, x)$.
* `Papers.arxiv_2402_04907.canonicalProjSum_add_rows`,
  `Papers.arxiv_2402_04907.canonicalProjSum_sub_rows`,
  `Papers.arxiv_2402_04907.canonicalProjSum_sub_sub_one_rows`:
  telescoped multi-row sum identities for $h_q(n, x + j)$, $h_{q-1}(n - 1, x - j)$, and
  $h_{q-1}(n - 1, x - j - 1)$.
* `Papers.arxiv_2402_04907.popcount_le_popcount_sub_add`,
  `Papers.arxiv_2402_04907.popcount_sub_ge_sub`:
  reverse triangle inequality $|x - t| \ge |x| - |t|$ for binary Hamming weights.
* `Papers.arxiv_2402_04907.choose_sub_le_choose`, `Papers.arxiv_2402_04907.intChoose_sub_le`,
  `Papers.arxiv_2402_04907.intChoose_sub_one_le_of_sub_one_le`:
  diagonal monotonicity of binomial coefficients $\binom{n - j}{k - j} \le \binom{n}{k}$ and its
  unconditional integer-indexed generalization.

## Source correspondence

* `main.tex`:
  * `\label{one_bigger}`: `canonicalProjSum_succ_rows`, `canonicalProjSum_succ_rows_choose`,
    `canonicalProjSum_pred_rows_add`, `canonicalProjSum_pred_rows`.
  * `\label{plus_more}`: `canonicalProjSum_add_rows`, `canonicalProjSum_add_rows_Icc`,
    `canonicalProjSum_sub_rows_add`, `canonicalProjSum_sub_rows_Icc_add`,
    `canonicalProjSum_sub_rows`, `canonicalProjSum_sub_sub_one_rows_add`,
    `canonicalProjSum_sub_sub_one_rows`.
  * `\label{reverse_triangle}`: `popcount_le_popcount_sub_add`, `popcount_sub_ge_sub`.
  * `\label{PascalTriangle}`: `choose_sub_le_choose`, `intChoose_sub_le`,
    `intChoose_sub_one_le_of_sub_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_04907

open PaperLib

section Helpers

/-- If every `1`-bit of `x` is also a `1`-bit of `y`, then `x ≤ y`. -/
theorem le_of_testBit_imp {x y : ℕ} (h : ∀ b : ℕ, x.testBit b = true → y.testBit b = true) :
    x ≤ y := by
  let m : ℕ := max x y
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hx : x < 2 ^ m := lt_of_le_of_lt (le_max_left x y) hm
  have hy : y < 2 ^ m := lt_of_le_of_lt (le_max_right x y) hm
  rw [← Nat.ofBoolVec_binVec hx, ← Nat.ofBoolVec_binVec hy]
  exact Nat.ofBoolVec_mono fun r hr ↦ h r.1 hr

/-- For `x < 2 ^ n`, the binary Hamming weight `x.popcount` is at most `n`. -/
theorem popcount_le_of_lt_two_pow {n x : ℕ} (hx : x < 2 ^ n) : x.popcount ≤ n := by
  rw [← Nat.card_filter_binVec_eq_popcount hx]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- When `q ≤ n` and `w ≤ n`, the integer-indexed binomial coefficient `intChoose (n - w) (q - w)`
equals the natural-number binomial coefficient `(n - w).choose (n - q)`. -/
theorem intChoose_sub_eq_choose_sub {n q w : ℕ} (hq : q ≤ n) (hw : w ≤ n) :
    intChoose ((n : ℤ) - (w : ℤ)) ((q : ℤ) - (w : ℤ)) = (n - w).choose (n - q) := by
  by_cases hwq : w ≤ q
  · have hn : (n : ℤ) - (w : ℤ) = ((n - w : ℕ) : ℤ) := by omega
    have hq' : (q : ℤ) - (w : ℤ) = ((q - w : ℕ) : ℤ) := by omega
    rw [hn, hq', intChoose_ofNat, ← Nat.choose_symm (by omega : q - w ≤ n - w)]
    congr 1
    omega
  · have hneg : (q : ℤ) - (w : ℤ) < 0 := by omega
    rw [intChoose_eq_zero_of_lt_zero_right hneg, Nat.choose_eq_zero_of_lt (by omega)]

private lemma card_filter_bigBinVec_eq_popcount {n x : ℕ} (hx : x < 2 ^ n) :
    (Finset.univ.filter (fun j : Fin n ↦ bigBinVec n x j = true)).card = x.popcount := by
  rw [← Nat.card_filter_binVec_eq_popcount hx]
  refine Finset.card_bij (fun j _ ↦ j.rev) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [← bigBinVec_eq_binVec_rev]
  · intro j₁ _ j₂ _ h
    exact Fin.rev_injective h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev r⟩
    rwa [bigBinVec_eq_binVec_rev, Fin.rev_rev]

private lemma card_powersetCard_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (q : ℕ) :
    (((Finset.univ : Finset α).powersetCard q).filter (fun Q ↦ S ⊆ Q)).card =
      if S.card ≤ q then (Fintype.card α - S.card).choose (q - S.card) else 0 := by
  split_ifs with hq
  · rw [← Finset.card_compl, ← Finset.card_powersetCard]
    refine Finset.card_nbij' (fun Q ↦ Q \ S) (fun R ↦ S ∪ R) ?_ ?_ ?_ ?_
    · intro Q hQ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hQ
      have hcard : (Q \ S).card + (Q ∩ S).card = Q.card := Finset.card_sdiff_add_card_inter Q S
      have hinter : Q ∩ S = S := Finset.inter_eq_right.mpr hQ.2
      rw [hinter, hQ.1.2] at hcard
      refine Finset.mem_powersetCard.mpr ⟨?_, by dsimp only; omega⟩
      intro a ha
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
      have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun a haS haR ↦
        (Finset.mem_compl.mp (hR.1 haR)) haS
      have hcard : (S ∪ R).card = q := by
        rw [Finset.card_union_of_disjoint hdisj, hR.2]
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        Finset.subset_union_left⟩
    · intro Q hQ
      simp only [Finset.mem_coe, Finset.mem_filter] at hQ
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ha ↦ ha.elim (fun h ↦ hQ.2 h) (fun h ↦ h.1),
        fun ha ↦ by by_cases haS : a ∈ S <;> simp [ha, haS]⟩
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hR
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨ha, haS⟩ ↦ ha.elim (fun h ↦ absurd h haS) id,
        fun ha ↦ ⟨Or.inr ha, Finset.mem_compl.mp (hR.1 ha)⟩⟩
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Q hQ hSQ
    rw [Finset.mem_powersetCard] at hQ
    have hle : S.card ≤ Q.card := Finset.card_le_card hSQ
    omega

private lemma uniqueRowCount_colSubmatrix_canonicalMatrix {n k : ℕ} (hk : k ≤ 2 ^ n)
    (Q : Finset (Fin n)) :
    uniqueRowCount (colSubmatrix (canonicalMatrix n k) Q) =
      ((Finset.range k).image (fun y : ℕ ↦ fun j : Q ↦ bigBinVec n y j.1)).card := by
  classical
  rw [uniqueRowCount_eq_card_image]
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  have hrange := range_canonicalMatrix_eq_image_bigBinVec k n hk
  constructor
  · rintro ⟨i, rfl⟩
    have hi : canonicalMatrix n k i ∈ bigBinVec n '' {y : ℕ | y < k} := by
      rw [← hrange]
      exact ⟨i, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hi
    refine ⟨y, hy, funext fun j ↦ ?_⟩
    simpa [colSubmatrix_apply] using congr_fun hy_eq j.1
  · rintro ⟨y, hy, rfl⟩
    have hy' : bigBinVec n y ∈ Set.range (fun i : Fin k ↦ canonicalMatrix n k i) := by
      rw [hrange]
      exact ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hy'
    refine ⟨i, funext fun j ↦ ?_⟩
    simpa [colSubmatrix_apply] using congr_fun hi j.1

end Helpers

section RowStepIdentities

/-- Single-row increment formula for canonical projection sums: whenever `x + 1 ≤ 2 ^ n`, adding
row `x` increases $h_q(n, x)$ by
`intChoose ((n : ℤ) - x.popcount) ((q : ℤ) - x.popcount)`. -/
theorem canonicalProjSum_succ_rows {q n x : ℕ} (hx : x + 1 ≤ 2 ^ n) :
    canonicalProjSum q n (x + 1) =
      canonicalProjSum q n x +
        intChoose ((n : ℤ) - (x.popcount : ℤ)) ((q : ℤ) - (x.popcount : ℤ)) := by
  classical
  have hx_lt : x < 2 ^ n := by omega
  have hx_le : x ≤ 2 ^ n := hx_lt.le
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ bigBinVec n x j = true)
  have hScard : S.card = x.popcount := card_filter_bigBinVec_eq_popcount hx_lt
  have hSle : S.card ≤ n := by
    rw [hScard]
    exact popcount_le_of_lt_two_pow hx_lt
  have hrow_diff : ∀ Q : Finset (Fin n),
      uniqueRowCount (colSubmatrix (canonicalMatrix n (x + 1)) Q) =
        uniqueRowCount (colSubmatrix (canonicalMatrix n x) Q) +
          if S ⊆ Q then 1 else 0 := by
    intro Q
    let projQ : ℕ → (Q → Bool) := fun y j ↦ bigBinVec n y j.1
    rw [uniqueRowCount_colSubmatrix_canonicalMatrix hx Q,
      uniqueRowCount_colSubmatrix_canonicalMatrix hx_le Q,
      Finset.range_add_one, Finset.image_insert]
    split_ifs with hSQ
    · refine Finset.card_insert_of_notMem ?_
      simp only [Finset.mem_image, Finset.mem_range]
      rintro ⟨y, hy, hy_eq⟩
      have hbits : ∀ b : ℕ, x.testBit b = true → y.testBit b = true := by
        intro b hb
        have hb_lt : b < n := by
          by_contra hge
          have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
          have hge_x : 2 ^ b ≤ x := Nat.ge_two_pow_of_testBit hb
          omega
        let j : Fin n := ⟨n - 1 - b, by omega⟩
        have hjS : j ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [bigBinVec_apply]
          have hsub : n - 1 - (n - 1 - b) = b := by omega
          simpa [j, hsub] using hb
        have hjQ : j ∈ Q := hSQ hjS
        have hcol := congr_fun hy_eq ⟨j, hjQ⟩
        have hsub : n - 1 - (n - 1 - b) = b := by omega
        simpa [projQ, bigBinVec_apply, j, hsub, hb] using hcol
      have hle : x ≤ y := le_of_testBit_imp hbits
      omega
    · rw [Finset.insert_eq_of_mem, add_zero]
      simp only [Finset.mem_image, Finset.mem_range]
      let yVec : Fin n → Bool := fun r ↦
        if r.rev ∈ Q then Nat.binVec n x r else false
      let y : ℕ := Nat.ofBoolVec yVec
      have hy_vec : ∀ j : Fin n,
          bigBinVec n y j = if j ∈ Q then bigBinVec n x j else false := by
        intro j
        rw [bigBinVec_eq_binVec_rev]
        change Nat.binVec n (Nat.ofBoolVec yVec) j.rev = _
        rw [Nat.binVec_ofBoolVec yVec]
        simp only [yVec, Fin.rev_rev, bigBinVec_eq_binVec_rev]
      have hy_le : y ≤ x := by
        have hy_lt : y < 2 ^ n := Nat.ofBoolVec_lt_two_pow yVec
        rw [← Nat.ofBoolVec_binVec hy_lt, ← Nat.ofBoolVec_binVec hx_lt]
        refine Nat.ofBoolVec_mono fun r hr ↦ ?_
        have hj : bigBinVec n y r.rev = true := by
          rwa [bigBinVec_eq_binVec_rev, Fin.rev_rev]
        rw [hy_vec] at hj
        split_ifs at hj with hmem
        · rwa [bigBinVec_eq_binVec_rev, Fin.rev_rev] at hj
      have hy_ne : y ≠ x := by
        intro hyx
        apply hSQ
        intro j hjS
        have hjx : bigBinVec n x j = true := (Finset.mem_filter.mp hjS).2
        have hjy : bigBinVec n y j = true := hyx ▸ hjx
        rw [hy_vec] at hjy
        by_contra hjQ
        simp [hjQ] at hjy
      refine ⟨y, lt_of_le_of_ne hy_le hy_ne, funext fun j ↦ ?_⟩
      rw [hy_vec j.1, ite_eq_left_iff]
      intro h
      exact absurd j.2 h
  rw [canonicalProjSum_def, canonicalProjSum_def, projUniqueRowSum_def, projUniqueRowSum_def]
  calc
    ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
        uniqueRowCount (colSubmatrix (canonicalMatrix n (x + 1)) Q)
      = ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
          (uniqueRowCount (colSubmatrix (canonicalMatrix n x) Q) +
            if S ⊆ Q then 1 else 0) :=
        Finset.sum_congr rfl fun Q _ ↦ hrow_diff Q
    _ = (∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
          uniqueRowCount (colSubmatrix (canonicalMatrix n x) Q)) +
          ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard q,
            if S ⊆ Q then 1 else 0 :=
        Finset.sum_add_distrib
    _ = canonicalProjSum q n x +
          (((Finset.univ : Finset (Fin n)).powersetCard q).filter (fun Q ↦ S ⊆ Q)).card := by
        rw [← projUniqueRowSum_def, ← canonicalProjSum_def, Finset.sum_boole, Nat.cast_id]
    _ = canonicalProjSum q n x +
          (if S.card ≤ q then (n - S.card).choose (q - S.card) else 0) := by
        rw [card_powersetCard_filter_subset, Fintype.card_fin]
    _ = canonicalProjSum q n x +
          intChoose ((n : ℤ) - (x.popcount : ℤ)) ((q : ℤ) - (x.popcount : ℤ)) := by
        congr 1
        rw [hScard] at hSle ⊢
        split_ifs with hle
        · have hn : (n : ℤ) - (x.popcount : ℤ) = ((n - x.popcount : ℕ) : ℤ) := by omega
          have hq' : (q : ℤ) - (x.popcount : ℤ) = ((q - x.popcount : ℕ) : ℤ) := by omega
          rw [hn, hq', intChoose_ofNat]
        · rw [intChoose_eq_zero_of_lt_zero_right (by omega)]

/-- Binomial-symmetry form of `canonicalProjSum_succ_rows`: for `q ≤ n` and `x + 1 ≤ 2 ^ n`,
$h_q(n, x + 1) = h_q(n, x) + \binom{n - |x|}{n - q}$. -/
theorem canonicalProjSum_succ_rows_choose {q n x : ℕ} (hq : q ≤ n) (hx : x + 1 ≤ 2 ^ n) :
    canonicalProjSum q n (x + 1) =
      canonicalProjSum q n x + (n - x.popcount).choose (n - q) := by
  rw [canonicalProjSum_succ_rows hx,
    intChoose_sub_eq_choose_sub hq (popcount_le_of_lt_two_pow (by omega))]

/-- Additive form of the single-row decrement identity: for `1 ≤ q ≤ n` and `1 ≤ x ≤ 2 ^ (n - 1)`,
$h_{q-1}(n - 1, x) = h_{q-1}(n - 1, x - 1) + \binom{n - 1 - |x - 1|}{q - 1 - |x - 1|}$. -/
theorem canonicalProjSum_pred_rows_add {q n x : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) x =
      canonicalProjSum (q - 1) (n - 1) (x - 1) +
        intChoose ((n : ℤ) - 1 - ((x - 1).popcount : ℤ))
          ((q : ℤ) - 1 - ((x - 1).popcount : ℤ)) := by
  have hsucc := canonicalProjSum_succ_rows (q := q - 1) (n := n - 1) (x := x - 1) (by omega)
  have hn_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hq_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hx_eq : x - 1 + 1 = x := by omega
  rwa [hx_eq, hn_cast, hq_cast] at hsucc

/-- Non-truncation bound for `canonicalProjSum_pred_rows`: for `1 ≤ q ≤ n` and
`1 ≤ x ≤ 2 ^ (n - 1)`, the subtracted binomial term never exceeds $h_{q-1}(n - 1, x)$. -/
theorem intChoose_pred_le_canonicalProjSum {q n x : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ 2 ^ (n - 1)) :
    intChoose ((n : ℤ) - 1 - ((x - 1).popcount : ℤ))
      ((q : ℤ) - 1 - ((x - 1).popcount : ℤ)) ≤ canonicalProjSum (q - 1) (n - 1) x := by
  rw [canonicalProjSum_pred_rows_add hq1 hqn hx1 hxn]
  exact Nat.le_add_left _ _

/-- Single-row decrement identity for canonical projection sums: for `1 ≤ q ≤ n` and
`1 ≤ x ≤ 2 ^ (n - 1)`,
$h_{q-1}(n - 1, x - 1) = h_{q-1}(n - 1, x) - \binom{n - 1 - |x - 1|}{q - 1 - |x - 1|}$. -/
theorem canonicalProjSum_pred_rows {q n x : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) (x - 1) =
      canonicalProjSum (q - 1) (n - 1) x -
        intChoose ((n : ℤ) - 1 - ((x - 1).popcount : ℤ))
          ((q : ℤ) - 1 - ((x - 1).popcount : ℤ)) := by
  have h := canonicalProjSum_pred_rows_add hq1 hqn hx1 hxn
  omega

end RowStepIdentities

section MultiStepIdentities

/-- Telescoped forward-sum identity for canonical projection sums over `Finset.Ico x (x + j)`:
whenever `x + j ≤ 2 ^ n`,
$h_q(n, x + j) = h_q(n, x) + \sum_{i = x}^{x + j - 1} \binom{n - |i|}{q - |i|}$. -/
theorem canonicalProjSum_add_rows {q n x j : ℕ} (hxj : x + j ≤ 2 ^ n) :
    canonicalProjSum q n (x + j) =
      canonicalProjSum q n x +
        ∑ i ∈ Finset.Ico x (x + j),
          intChoose ((n : ℤ) - (i.popcount : ℤ)) ((q : ℤ) - (i.popcount : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsucc : x + (j + 1) = (x + j) + 1 := by omega
    rw [hsucc, canonicalProjSum_succ_rows (by omega), ih (by omega),
      Finset.sum_Ico_succ_top (Nat.le_add_right x j)]
    ring

/-- Closed-interval form of `canonicalProjSum_add_rows`: for `1 ≤ j` and `x + j ≤ 2 ^ n`,
$h_q(n, x + j) = h_q(n, x) + \sum_{i = x}^{x + j - 1} \binom{n - |i|}{q - |i|}$. -/
theorem canonicalProjSum_add_rows_Icc {q n x j : ℕ} (hj : 1 ≤ j) (hxj : x + j ≤ 2 ^ n) :
    canonicalProjSum q n (x + j) =
      canonicalProjSum q n x +
        ∑ i ∈ Finset.Icc x (x + j - 1),
          intChoose ((n : ℤ) - (i.popcount : ℤ)) ((q : ℤ) - (i.popcount : ℤ)) := by
  rw [canonicalProjSum_add_rows hxj, Nat.Ico_add_eq_Icc_sub_one (by omega)]

/-- Additive backward-sum identity over `Finset.Ico (x - j) x`: for `1 ≤ q ≤ n`, `j ≤ x`, and
`x ≤ 2 ^ (n - 1)`,
$h_{q-1}(n - 1, x) = h_{q-1}(n - 1, x - j) +
  \sum_{i \in [x - j, x)} \binom{n - 1 - |i|}{q - 1 - |i|}$. -/
theorem canonicalProjSum_sub_rows_add {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hjx : j ≤ x) (hx : x ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) x =
      canonicalProjSum (q - 1) (n - 1) (x - j) +
        ∑ i ∈ Finset.Ico (x - j) x,
          intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) := by
  have hadd := canonicalProjSum_add_rows (q := q - 1) (n := n - 1) (x := x - j) (j := j)
    (by omega)
  have hx_eq : x - j + j = x := Nat.sub_add_cancel hjx
  have hn_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hq_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  rwa [hx_eq, hn_cast, hq_cast] at hadd

/-- Additive closed-interval backward-sum identity for `1 ≤ q ≤ n` and
`1 ≤ j ≤ x ≤ 2 ^ (n - 1)`. -/
theorem canonicalProjSum_sub_rows_Icc_add {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hj1 : 1 ≤ j) (hjx : j ≤ x) (hx : x ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) x =
      canonicalProjSum (q - 1) (n - 1) (x - j) +
        ∑ i ∈ Finset.Icc (x - j) (x - 1),
          intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) := by
  have hIco : Finset.Ico (x - j) x = Finset.Icc (x - j) (x - 1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [← hIco]
  exact canonicalProjSum_sub_rows_add hq1 hqn hjx hx

/-- Non-truncation bound for `canonicalProjSum_sub_rows`: the subtracted binomial sum never
exceeds $h_{q-1}(n - 1, x)$. -/
theorem sum_intChoose_sub_le_canonicalProjSum {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hj1 : 1 ≤ j) (hjx : j ≤ x) (hx : x ≤ 2 ^ (n - 1)) :
    (∑ i ∈ Finset.Icc (x - j) (x - 1),
      intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ))) ≤
      canonicalProjSum (q - 1) (n - 1) x := by
  rw [canonicalProjSum_sub_rows_Icc_add hq1 hqn hj1 hjx hx]
  exact Nat.le_add_left _ _

/-- Backward-sum identity for canonical projection sums: for `1 ≤ q ≤ n` and
`1 ≤ j ≤ x ≤ 2 ^ (n - 1)`,
$h_{q-1}(n - 1, x - j) = h_{q-1}(n - 1, x) -
  \sum_{i = x - j}^{x - 1} \binom{n - 1 - |i|}{q - 1 - |i|}$. -/
theorem canonicalProjSum_sub_rows {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hj1 : 1 ≤ j) (hjx : j ≤ x) (hx : x ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) (x - j) =
      canonicalProjSum (q - 1) (n - 1) x -
        ∑ i ∈ Finset.Icc (x - j) (x - 1),
          intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) := by
  have h := canonicalProjSum_sub_rows_Icc_add hq1 hqn hj1 hjx hx
  omega

/-- Additive shifted backward-sum identity for `1 ≤ q ≤ n` and
`1 ≤ j ≤ x - 1 ≤ 2 ^ (n - 1)`. -/
theorem canonicalProjSum_sub_sub_one_rows_add {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hj1 : 1 ≤ j) (hjx : j ≤ x - 1) (hx : x - 1 ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) (x - 1) =
      canonicalProjSum (q - 1) (n - 1) (x - j - 1) +
        ∑ i ∈ Finset.Icc (x - j - 1) (x - 2),
          intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) := by
  have h := canonicalProjSum_sub_rows_Icc_add hq1 hqn hj1 hjx hx
  have hx1 : (x - 1) - j = x - j - 1 := by omega
  have hx2 : (x - 1) - 1 = x - 2 := by omega
  rwa [hx1, hx2] at h

/-- Non-truncation bound for `canonicalProjSum_sub_sub_one_rows`: the subtracted binomial sum
never exceeds $h_{q-1}(n - 1, x - 1)$. -/
theorem sum_intChoose_sub_sub_one_le_canonicalProjSum {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hj1 : 1 ≤ j) (hjx : j ≤ x - 1) (hx : x - 1 ≤ 2 ^ (n - 1)) :
    (∑ i ∈ Finset.Icc (x - j - 1) (x - 2),
      intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ))) ≤
      canonicalProjSum (q - 1) (n - 1) (x - 1) := by
  rw [canonicalProjSum_sub_sub_one_rows_add hq1 hqn hj1 hjx hx]
  exact Nat.le_add_left _ _

/-- Shifted backward-sum identity for canonical projection sums: for `1 ≤ q ≤ n` and
`1 ≤ j ≤ x - 1 ≤ 2 ^ (n - 1)`,
$h_{q-1}(n - 1, x - j - 1) = h_{q-1}(n - 1, x - 1) -
  \sum_{i = x - j - 1}^{x - 2} \binom{n - 1 - |i|}{q - 1 - |i|}$. -/
theorem canonicalProjSum_sub_sub_one_rows {q n x j : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hj1 : 1 ≤ j) (hjx : j ≤ x - 1) (hx : x - 1 ≤ 2 ^ (n - 1)) :
    canonicalProjSum (q - 1) (n - 1) (x - j - 1) =
      canonicalProjSum (q - 1) (n - 1) (x - 1) -
        ∑ i ∈ Finset.Icc (x - j - 1) (x - 2),
          intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) := by
  have h := canonicalProjSum_sub_sub_one_rows_add hq1 hqn hj1 hjx hx
  omega

end MultiStepIdentities

section PopcountReverseTriangle

/-- Reverse triangle inequality for binary Hamming weight in non-truncating additive form:
for `t ≤ x`, `x.popcount ≤ (x - t).popcount + t.popcount`. -/
theorem popcount_le_popcount_sub_add {x t : ℕ} (htx : t ≤ x) :
    x.popcount ≤ (x - t).popcount + t.popcount := by
  have h := Nat.popcount_add_le (x - t) t
  rwa [Nat.sub_add_cancel htx] at h

/-- Reverse triangle inequality for binary Hamming weight in `ℤ`: for `t ≤ x`,
`(x.popcount : ℤ) - (t.popcount : ℤ) ≤ ((x - t).popcount : ℤ)`. -/
theorem popcount_sub_ge_sub {x t : ℕ} (htx : t ≤ x) :
    (x.popcount : ℤ) - (t.popcount : ℤ) ≤ ((x - t).popcount : ℤ) := by
  have h := popcount_le_popcount_sub_add htx
  omega

/-- Reverse triangle inequality for binary Hamming weight in `ℕ`: for `t ≤ x`,
`x.popcount - t.popcount ≤ (x - t).popcount`. -/
theorem popcount_sub_le_popcount_sub {x t : ℕ} (htx : t ≤ x) :
    x.popcount - t.popcount ≤ (x - t).popcount := by
  have h := popcount_le_popcount_sub_add htx
  omega

end PopcountReverseTriangle

section PascalDiagonalMonotonicity

/-- Single-step diagonal monotonicity in Pascal's triangle: for `1 ≤ k ≤ n`,
`(n - 1).choose (k - 1) ≤ n.choose k`. -/
theorem choose_pred_le_choose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n - 1).choose (k - 1) ≤ n.choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hk1 hkn)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

/-- Diagonal monotonicity in Pascal's triangle: for `j ≤ k` and `k ≤ n`,
`(n - j).choose (k - j) ≤ n.choose k`. -/
theorem choose_sub_le_choose {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    (n - j).choose (k - j) ≤ n.choose k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hk1 : 1 ≤ k - j := by omega
    have hkn' : k - j ≤ n - j := by omega
    have hstep : (n - (j + 1)).choose (k - (j + 1)) ≤ (n - j).choose (k - j) := by
      have hn' : n - (j + 1) = (n - j) - 1 := by omega
      have hk' : k - (j + 1) = (k - j) - 1 := by omega
      rw [hn', hk']
      exact choose_pred_le_choose hk1 hkn'
    exact hstep.trans (ih (by omega))

/-- Unconditional diagonal monotonicity of `intChoose`: for any `a b : ℤ` and `0 ≤ d`,
`intChoose (a - d) (b - d) ≤ intChoose a b`. -/
theorem intChoose_sub_le {a b d : ℤ} (hd : 0 ≤ d) :
    intChoose (a - d) (b - d) ≤ intChoose a b := by
  by_cases ha : a - d < 0
  · rw [intChoose_eq_zero_of_lt_zero_left ha]
    exact Nat.zero_le _
  · by_cases hb : b - d < 0
    · rw [intChoose_eq_zero_of_lt_zero_right hb]
      exact Nat.zero_le _
    · by_cases hab : a - d < b - d
      · rw [intChoose_eq_zero_of_lt hab]
        exact Nat.zero_le _
      · have hle_jk : d.toNat ≤ b.toNat := by omega
        have hle_kn : b.toNat ≤ a.toNat := by omega
        have had : (a - d).toNat = a.toNat - d.toNat := by omega
        have hbd : (b - d).toNat = b.toNat - d.toNat := by omega
        rw [intChoose_def, intChoose_def]
        simp only [show 0 ≤ a - d by omega, show 0 ≤ b - d by omega,
          show 0 ≤ a by omega, show 0 ≤ b by omega, and_self, ↓reduceIte, had, hbd]
        exact choose_sub_le_choose hle_jk hle_kn

/-- Shifted diagonal monotonicity of `intChoose`: whenever `u ≤ v`,
`intChoose (a - v) (b - v) ≤ intChoose (a - u) (b - u)`. -/
theorem intChoose_sub_le_of_le {a b u v : ℤ} (huv : u ≤ v) :
    intChoose (a - v) (b - v) ≤ intChoose (a - u) (b - u) := by
  have h := intChoose_sub_le (a := a - u) (b := b - u) (d := v - u) (by omega)
  have ha : (a - u) - (v - u) = a - v := by ring
  have hb : (b - u) - (v - u) = b - v := by ring
  rwa [ha, hb] at h

/-- Weight-comparison inequality for integer-indexed binomial sums: whenever
`(w₁ : ℤ) - 1 ≤ (w₂ : ℤ)`,
`intChoose ((n : ℤ) - 1 - w₂) ((q : ℤ) - 1 - w₂) ≤ intChoose ((n : ℤ) - w₁) ((q : ℤ) - w₁)`. -/
theorem intChoose_sub_one_le_of_sub_one_le {n q w₁ w₂ : ℕ}
    (hw : (w₁ : ℤ) - 1 ≤ (w₂ : ℤ)) :
    intChoose ((n : ℤ) - 1 - (w₂ : ℤ)) ((q : ℤ) - 1 - (w₂ : ℤ)) ≤
      intChoose ((n : ℤ) - (w₁ : ℤ)) ((q : ℤ) - (w₁ : ℤ)) := by
  have h := intChoose_sub_le_of_le (a := (n : ℤ)) (b := (q : ℤ))
    (u := (w₁ : ℤ)) (v := (w₂ : ℤ) + 1) (by omega)
  have hn : (n : ℤ) - ((w₂ : ℤ) + 1) = (n : ℤ) - 1 - (w₂ : ℤ) := by ring
  have hq : (q : ℤ) - ((w₂ : ℤ) + 1) = (q : ℤ) - 1 - (w₂ : ℤ) := by ring
  rwa [hn, hq] at h

/-- Natural-number form of `intChoose_sub_one_le_of_sub_one_le`: whenever `w₁ ≤ w₂ + 1`,
`intChoose ((n : ℤ) - 1 - w₂) ((q : ℤ) - 1 - w₂) ≤ intChoose ((n : ℤ) - w₁) ((q : ℤ) - w₁)`. -/
theorem intChoose_sub_one_le_of_le_succ {n q w₁ w₂ : ℕ} (hw : w₁ ≤ w₂ + 1) :
    intChoose ((n : ℤ) - 1 - (w₂ : ℤ)) ((q : ℤ) - 1 - (w₂ : ℤ)) ≤
      intChoose ((n : ℤ) - (w₁ : ℤ)) ((q : ℤ) - (w₁ : ℤ)) :=
  intChoose_sub_one_le_of_sub_one_le (by omega)

end PascalDiagonalMonotonicity

section SanityChecks

/-- Concrete check of `canonicalProjSum_succ_rows` at `(q, n, x) = (2, 3, 4)`:
`h_2(3, 5) = h_2(3, 4) + \binom{3 - |4|}{2 - |4|} = h_2(3, 4) + 2`. -/
theorem canonicalProjSum_two_three_five_eq :
    canonicalProjSum 2 3 5 = canonicalProjSum 2 3 4 + 2 := by
  rw [canonicalProjSum_succ_rows (q := 2) (n := 3) (x := 4) (by norm_num)]
  have hpop : (4 : ℕ).popcount = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.popcount_two_pow]
  rw [hpop]
  congr 1

end SanityChecks

end Papers.arxiv_2402_04907
