module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Deterministic one-choice and two-choice subtractive chains and leaves

Deterministic graph reachability sets (`T_n`, `T_n^Z`, `S_n`), leaf sets (`Lset_n`),
extremal leaves (`L_n`, `R_n`), and leaf counts (`Lambda_n`) for the one-choice and
two-choice subtractive random forest models.

## Main declarations

* `zChain`, `sChain`: single-choice chain `T_n^z` and shortest-edge chain `S_n`.
* `reachSet`, `leafSet`, `leftmostLeaf`, `rightmostLeaf`, `numLeaves`: two-choice
  reachability set `T_n`, leaf set `Lset_n`, extremal leaves `L_n`, `R_n`, and `Lambda_n`.

## Source correspondence

* Section 1.1 (`Surf2arXiv.tex:302-352`): definitions of `T_n`, `Lset_n`, `L_n`, `R_n`,
  `Lambda_n`, `T_n^Z`, `T_n^W`, and `S_n`.
* Section 1.3 (`Surf2arXiv.tex:469`): leaf-count bound `Lambda_n ≤ |L_n| + 1`
  (`numLeaves_le_natAbs_leftmostLeaf_add_one`).
-/

public section

namespace Papers.arxiv_2405_10455

/-! ### Deterministic one-choice and two-choice subtractive chains -/

/-- Step size guarded to be at least `1` so recursive traversals always terminate cleanly. -/
def stepPos (s : ℕ → ℕ) (n : ℤ) : ℕ :=
  max 1 (s n.toNat)

lemma stepPos_pos (s : ℕ → ℕ) (n : ℤ) : 1 ≤ stepPos s n :=
  le_max_left 1 _

lemma stepPos_def (s : ℕ → ℕ) (n : ℤ) : stepPos s n = max 1 (s n.toNat) := by
  unfold stepPos
  rfl

private lemma cast_max_one (a : ℕ) : ((max 1 a : ℕ) : ℤ) = max (1 : ℤ) (a : ℤ) := by
  omega

/-- Vertices reachable from `n` along the single-choice chain `T_n^z`.
For `n ≤ 0`, `zChain z n = {n}`; for `n ≥ 1`, it adds `n` to `zChain z (n - z n)`. -/
def zChain (z : ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  if h : n ≤ 0 then {n}
  else
    have hlt : (n - (stepPos z n : ℤ)).toNat < n.toNat := by
      have h1 := stepPos_pos z n
      omega
    insert n (zChain z (n - (stepPos z n : ℤ)))
termination_by n.toNat

lemma zChain_def (z : ℕ → ℕ) (n : ℤ) :
    zChain z n =
      if n ≤ 0 then {n} else insert n (zChain z (n - max (1 : ℤ) (z n.toNat : ℤ))) := by
  rw [zChain]
  split_ifs with h
  · rfl
  · simp [stepPos_def, cast_max_one]

@[simp]
lemma zChain_le_zero (z : ℕ → ℕ) {n : ℤ} (hn : n ≤ 0) : zChain z n = {n} := by
  rw [zChain_def]
  simp [hn]

lemma zChain_pos (z : ℕ → ℕ) {n : ℤ} (hn : 1 ≤ n) :
    zChain z n = insert n (zChain z (n - max (1 : ℤ) (z n.toNat : ℤ))) := by
  rw [zChain_def]
  have h : ¬n ≤ 0 := by omega
  simp [h]

lemma zChain_pos_of_pos {z : ℕ → ℕ} {n : ℤ} (hn : 1 ≤ n) (hz : 0 < z n.toNat) :
    zChain z n = insert n (zChain z (n - (z n.toNat : ℤ))) := by
  rw [zChain_pos z hn]
  have hmax : max (1 : ℤ) (z n.toNat : ℤ) = (z n.toNat : ℤ) := by omega
  rw [hmax]

@[simp]
lemma self_mem_zChain (z : ℕ → ℕ) (n : ℤ) : n ∈ zChain z n := by
  by_cases hn : n ≤ 0
  · simp [hn]
  · rw [zChain_pos z (by omega)]
    exact Finset.mem_insert_self _ _

lemma le_of_mem_zChain {z : ℕ → ℕ} {n m : ℤ} (hm : m ∈ zChain z n) : m ≤ n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n m with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [zChain_le_zero z hle, Finset.mem_singleton] at hm
      omega
    · rw [zChain_pos z (by omega), Finset.mem_insert] at hm
      rcases hm with rfl | hm'
      · exact le_rfl
      · have hstep : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
        have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < k := by omega
        have h1 := ih _ hlt hm' rfl
        omega

lemma zChain_nonempty (z : ℕ → ℕ) (n : ℤ) : (zChain z n).Nonempty :=
  ⟨n, self_mem_zChain z n⟩

lemma zChain_congr {z₁ z₂ : ℕ → ℕ} {n : ℤ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n.toNat → z₁ k = z₂ k) :
    zChain z₁ n = zChain z₂ n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [zChain_pos z₁ (by omega), zChain_pos z₂ (by omega)]
      have hzn : z₁ n.toNat = z₂ n.toNat := h n.toNat (by omega) (by omega)
      rw [hzn]
      congr 1
      have hstep : (1 : ℤ) ≤ max 1 (z₂ n.toNat : ℤ) := le_max_left 1 _
      have hlt : (n - max 1 (z₂ n.toNat : ℤ)).toNat < k := by omega
      exact ih _ hlt (fun j hj1 hj2 => h j hj1 (by omega)) rfl

lemma zChain_subset_of_mem {z : ℕ → ℕ} {n m : ℤ} (hm : m ∈ zChain z n) :
    zChain z m ⊆ zChain z n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [zChain_le_zero z hle, Finset.mem_singleton] at hm
      subst hm
      exact Finset.Subset.refl _
    · rw [zChain_pos z (by omega), Finset.mem_insert] at hm
      rcases hm with rfl | hm'
      · exact Finset.Subset.refl _
      · have hstep : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
        have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < k := by omega
        rw [zChain_pos z (n := n) (by omega)]
        exact (ih _ hlt hm' rfl).trans (Finset.subset_insert n _)

lemma mem_zChain_iff_of_mem_of_le {z : ℕ → ℕ} {n m k : ℤ}
    (hm : m ∈ zChain z n) (hkm : k ≤ m) :
    k ∈ zChain z n ↔ k ∈ zChain z m := by
  constructor
  · intro hk
    induction hn : n.toNat using Nat.strong_induction_on generalizing n with
    | ind d ih =>
      by_cases hle : n ≤ 0
      · rw [zChain_le_zero z hle, Finset.mem_singleton] at hm
        subst hm
        exact hk
      · rw [zChain_pos z (by omega), Finset.mem_insert] at hm
        rcases hm with rfl | hm'
        · exact hk
        · have hm_lt : m < n := by
            have h1 := le_of_mem_zChain hm'
            have hstep : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
            omega
          rw [zChain_pos z (by omega), Finset.mem_insert] at hk
          rcases hk with rfl | hk'
          · omega
          · have hstep : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
            have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < d := by omega
            exact ih _ hlt hm' hk' rfl
  · exact fun hk => zChain_subset_of_mem hm hk

lemma nat_mem_zChain_iff_zero_mem_shift {z : ℕ → ℕ} {k n : ℕ} (hkn : k ≤ n) :
    (k : ℤ) ∈ zChain z n ↔ (0 : ℤ) ∈ zChain (fun j => z (k + j)) ((n - k : ℕ) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · simp
    · have hn1 : (1 : ℤ) ≤ n := by omega
      have hdn1 : (1 : ℤ) ≤ ((n - k : ℕ) : ℤ) := by omega
      rw [zChain_pos z hn1, zChain_pos (fun j => z (k + j)) hdn1]
      have hneq : (k : ℤ) ≠ (n : ℤ) := by omega
      have h0eq : (0 : ℤ) ≠ ((n - k : ℕ) : ℤ) := by omega
      simp only [Finset.mem_insert, hneq, h0eq, false_or]
      have hidx : ((n - k : ℕ) : ℤ).toNat + k = (n : ℤ).toNat := by omega
      have hstep_eq : z (k + ((n - k : ℕ) : ℤ).toNat) = z (n : ℤ).toNat := by
        rw [Nat.add_comm k, hidx]
      rw [hstep_eq]
      set step := max 1 (z (n : ℤ).toNat)
      have hcast : max (1 : ℤ) (z (n : ℤ).toNat : ℤ) = (step : ℤ) := (cast_max_one _).symm
      rw [hcast]
      by_cases hreach : n - k < step
      · have hl1 : ((n : ℤ) - step) < k := by omega
        have hl2 : (((n - k : ℕ) : ℤ) - step) < 0 := by omega
        have hnot1 : (k : ℤ) ∉ zChain z ((n : ℤ) - step) := fun h =>
          by have := le_of_mem_zChain h; omega
        have hnot2 : (0 : ℤ) ∉ zChain (fun j => z (k + j)) (((n - k : ℕ) : ℤ) - step) :=
          fun h => by have := le_of_mem_zChain h; omega
        simp [hnot1, hnot2]
      · have hs : 1 ≤ step := le_max_left 1 _
        have hle : k ≤ n - step := by omega
        have hsub1 : ((n : ℤ) - step) = ((n - step : ℕ) : ℤ) := by omega
        have hsub2 : (((n - k : ℕ) : ℤ) - step) = (((n - step - k : ℕ) : ℤ)) := by omega
        have hlt : n - step < n := by omega
        rw [hsub1, hsub2]
        exact ih (n - step) hlt hle

lemma neg_mem_zChain_iff {z : ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (-(k : ℤ)) ∈ zChain z n ↔
      ∃! i : ℕ, i ∈ Finset.Icc 1 n ∧ (i : ℤ) ∈ zChain z n ∧ max 1 (z i) = i + k := by
  constructor
  · intro hmem
    have hex : ∃ i ∈ Finset.Icc 1 n, (i : ℤ) ∈ zChain z n ∧ max 1 (z i) = i + k := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rw [zChain_pos z (by omega), Finset.mem_insert] at hmem
        rcases hmem with h0 | hmem'
        · omega
        · set step := max 1 (z (n : ℤ).toNat)
          have hstep_n : z (n : ℤ).toNat = z n := by simp
          have hcast : max (1 : ℤ) (z (n : ℤ).toNat : ℤ) = (step : ℤ) :=
            (cast_max_one _).symm
          rw [hcast] at hmem'
          have hstep_eq : step = max 1 (z n) := by simp [step]
          by_cases hjump : (n : ℤ) - step ≤ 0
          · rw [zChain_le_zero z hjump, Finset.mem_singleton] at hmem'
            refine ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, self_mem_zChain z n, ?_⟩
            omega
          · have hpos_next : 1 ≤ n - step := by omega
            have hnext : ((n : ℤ) - step) = ((n - step : ℕ) : ℤ) := by omega
            rw [hnext] at hmem'
            have hs : 1 ≤ step := le_max_left 1 _
            have hlt : n - step < n := by omega
            obtain ⟨i, hi1, hi2, hi3⟩ := ih (n - step) hlt hpos_next hmem'
            refine ⟨i, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi1).1, by
              have := (Finset.mem_Icc.1 hi1).2; omega⟩, ?_, hi3⟩
            rw [zChain_pos z (by omega)]
            refine Finset.mem_insert_of_mem ?_
            rw [hcast, hnext]
            exact hi2
    obtain ⟨i, hi_mem, hi_chain, hi_step⟩ := hex
    refine ⟨i, ⟨hi_mem, hi_chain, hi_step⟩, ?_⟩
    intro j ⟨hj_mem, hj_chain, hj_step⟩
    by_contra hij
    wlog hlt : j < i generalizing i j
    · exact this j hj_mem hj_chain hj_step i hi_mem hi_chain hi_step (Ne.symm hij) (by omega)
    have hsub := mem_zChain_iff_of_mem_of_le hi_chain (by omega : (j : ℤ) ≤ i)
    have hj_in_i : (j : ℤ) ∈ zChain z i := hsub.mp hj_chain
    have hi1 : (1 : ℤ) ≤ i := by
      have := (Finset.mem_Icc.1 hi_mem).1
      omega
    rw [zChain_pos z hi1, Finset.mem_insert] at hj_in_i
    rcases hj_in_i with hj_eq | hj_tail
    · omega
    · have hzn : (i : ℤ).toNat = i := Int.toNat_natCast i
      rw [hzn, ← cast_max_one, hi_step] at hj_tail
      have hneg : (i : ℤ) - ((i + k : ℕ) : ℤ) ≤ 0 := by omega
      rw [zChain_le_zero z hneg, Finset.mem_singleton] at hj_tail
      have := (Finset.mem_Icc.1 hj_mem).1
      omega
  · rintro ⟨i, ⟨hi_mem, hi_chain, hi_step⟩, -⟩
    refine zChain_subset_of_mem hi_chain ?_
    have hi1 : (1 : ℤ) ≤ i := by
      have := (Finset.mem_Icc.1 hi_mem).1
      omega
    rw [zChain_pos z hi1, Finset.mem_insert]
    right
    have hzn : (i : ℤ).toNat = i := Int.toNat_natCast i
    rw [hzn, ← cast_max_one, hi_step]
    have hneg : (i : ℤ) - ((i + k : ℕ) : ℤ) ≤ 0 := by omega
    rw [zChain_le_zero z hneg, Finset.mem_singleton]
    omega

/-- Shortest-edge chain `S_n` for two choices `z` and `w`. -/
def sChain (z w : ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  zChain (fun k => min (z k) (w k)) n

lemma sChain_def (z w : ℕ → ℕ) (n : ℤ) :
    sChain z w n = zChain (fun k => min (z k) (w k)) n := by
  unfold sChain
  rfl

@[simp]
lemma sChain_le_zero (z w : ℕ → ℕ) {n : ℤ} (hn : n ≤ 0) : sChain z w n = {n} := by
  rw [sChain_def, zChain_le_zero _ hn]

@[simp]
lemma self_mem_sChain (z w : ℕ → ℕ) (n : ℤ) : n ∈ sChain z w n := by
  rw [sChain_def]
  exact self_mem_zChain _ n

/-- Vertices reached from `n` in the two-choice subtractive graph (`T_n`). -/
def reachSet (z w : ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  if h : n ≤ 0 then {n}
  else
    have hlt1 : (n - (stepPos z n : ℤ)).toNat < n.toNat := by
      have := stepPos_pos z n
      omega
    have hlt2 : (n - (stepPos w n : ℤ)).toNat < n.toNat := by
      have := stepPos_pos w n
      omega
    insert n (reachSet z w (n - (stepPos z n : ℤ)) ∪ reachSet z w (n - (stepPos w n : ℤ)))
termination_by n.toNat

lemma reachSet_def (z w : ℕ → ℕ) (n : ℤ) :
    reachSet z w n =
      if n ≤ 0 then {n}
      else
        insert n
          (reachSet z w (n - max (1 : ℤ) (z n.toNat : ℤ)) ∪
            reachSet z w (n - max (1 : ℤ) (w n.toNat : ℤ))) := by
  rw [reachSet]
  split_ifs with h
  · rfl
  · simp [stepPos_def, cast_max_one]

@[simp]
lemma reachSet_le_zero (z w : ℕ → ℕ) {n : ℤ} (hn : n ≤ 0) : reachSet z w n = {n} := by
  rw [reachSet_def]
  simp [hn]

lemma reachSet_pos (z w : ℕ → ℕ) {n : ℤ} (hn : 1 ≤ n) :
    reachSet z w n =
      insert n
        (reachSet z w (n - max (1 : ℤ) (z n.toNat : ℤ)) ∪
          reachSet z w (n - max (1 : ℤ) (w n.toNat : ℤ))) := by
  rw [reachSet_def]
  have h : ¬n ≤ 0 := by omega
  simp [h]

@[simp]
lemma self_mem_reachSet (z w : ℕ → ℕ) (n : ℤ) : n ∈ reachSet z w n := by
  by_cases hn : n ≤ 0
  · simp [hn]
  · rw [reachSet_pos z w (by omega)]
    exact Finset.mem_insert_self _ _

lemma le_of_mem_reachSet {z w : ℕ → ℕ} {n m : ℤ} (hm : m ∈ reachSet z w n) : m ≤ n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n m with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [reachSet_le_zero z w hle, Finset.mem_singleton] at hm
      omega
    · rw [reachSet_pos z w (by omega), Finset.mem_insert] at hm
      rcases hm with rfl | hm'
      · exact le_rfl
      · rw [Finset.mem_union] at hm'
        rcases hm' with hm1 | hm2
        · have h1 : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
          have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < k := by omega
          have := ih _ hlt hm1 rfl
          omega
        · have h1 : (1 : ℤ) ≤ max 1 (w n.toNat : ℤ) := le_max_left 1 _
          have hlt : (n - max 1 (w n.toNat : ℤ)).toNat < k := by omega
          have := ih _ hlt hm2 rfl
          omega

lemma reachSet_subset_of_mem {z w : ℕ → ℕ} {n m : ℤ} (hm : m ∈ reachSet z w n) :
    reachSet z w m ⊆ reachSet z w n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · rw [reachSet_le_zero z w hle, Finset.mem_singleton] at hm
      subst hm
      exact Finset.Subset.refl _
    · rw [reachSet_pos z w (by omega), Finset.mem_insert] at hm
      rcases hm with rfl | hm'
      · exact Finset.Subset.refl _
      · rw [Finset.mem_union] at hm'
        rcases hm' with hm1 | hm2
        · have h1 : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
          have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < k := by omega
          rw [reachSet_pos z w (n := n) (by omega)]
          exact (ih _ hlt hm1 rfl).trans
            (Finset.subset_union_left.trans (Finset.subset_insert n _))
        · have h1 : (1 : ℤ) ≤ max 1 (w n.toNat : ℤ) := le_max_left 1 _
          have hlt : (n - max 1 (w n.toNat : ℤ)).toNat < k := by omega
          rw [reachSet_pos z w (n := n) (by omega)]
          exact (ih _ hlt hm2 rfl).trans
            (Finset.subset_union_right.trans (Finset.subset_insert n _))

lemma zChain_subset_reachSet_left (z w : ℕ → ℕ) (n : ℤ) : zChain z n ⊆ reachSet z w n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [zChain_pos z (by omega), reachSet_pos z w (by omega)]
      have h1 : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
      have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < k := by omega
      exact Finset.insert_subset_insert _
        ((ih _ hlt (n - max 1 (z n.toNat : ℤ)) rfl).trans Finset.subset_union_left)

lemma zChain_subset_reachSet_right (z w : ℕ → ℕ) (n : ℤ) : zChain w n ⊆ reachSet z w n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [zChain_pos w (by omega), reachSet_pos z w (by omega)]
      have h1 : (1 : ℤ) ≤ max 1 (w n.toNat : ℤ) := le_max_left 1 _
      have hlt : (n - max 1 (w n.toNat : ℤ)).toNat < k := by omega
      exact Finset.insert_subset_insert _
        ((ih _ hlt (n - max 1 (w n.toNat : ℤ)) rfl).trans Finset.subset_union_right)

lemma sChain_subset_reachSet (z w : ℕ → ℕ) (n : ℤ) : sChain z w n ⊆ reachSet z w n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [sChain_def, zChain_pos _ (by omega), reachSet_pos z w (by omega)]
      have h1 : (1 : ℤ) ≤ max (1 : ℤ) ((min (z n.toNat) (w n.toNat) : ℕ) : ℤ) := le_max_left 1 _
      have hlt : (n - max (1 : ℤ) ((min (z n.toNat) (w n.toNat) : ℕ) : ℤ)).toNat < k := by omega
      have hsub := ih _ hlt (n - max (1 : ℤ) ((min (z n.toNat) (w n.toNat) : ℕ) : ℤ)) rfl
      refine Finset.insert_subset_insert _ ?_
      by_cases hmin : z n.toNat ≤ w n.toNat
      · have hmeq : min (z n.toNat) (w n.toNat) = z n.toNat := min_eq_left hmin
        rw [hmeq]
        rw [sChain_def, hmeq] at hsub
        exact hsub.trans Finset.subset_union_left
      · have hmeq : min (z n.toNat) (w n.toNat) = w n.toNat := min_eq_right (le_of_not_ge hmin)
        rw [hmeq]
        rw [sChain_def, hmeq] at hsub
        exact hsub.trans Finset.subset_union_right

lemma reachSet_congr {z₁ z₂ w₁ w₂ : ℕ → ℕ} {n : ℤ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n.toNat → z₁ k = z₂ k ∧ w₁ k = w₂ k) :
    reachSet z₁ w₁ n = reachSet z₂ w₂ n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [reachSet_pos z₁ w₁ (by omega), reachSet_pos z₂ w₂ (by omega)]
      have hzn := h n.toNat (by omega) (by omega)
      rw [hzn.1, hzn.2]
      congr 1
      have h1z : (1 : ℤ) ≤ max 1 (z₂ n.toNat : ℤ) := le_max_left 1 _
      have h1w : (1 : ℤ) ≤ max 1 (w₂ n.toNat : ℤ) := le_max_left 1 _
      have hsub1 : (n - max 1 (z₂ n.toNat : ℤ)).toNat < k := by omega
      have hsub2 : (n - max 1 (w₂ n.toNat : ℤ)).toNat < k := by omega
      congr 1
      · exact ih _ hsub1 (fun j hj1 hj2 => h j hj1 (by omega)) rfl
      · exact ih _ hsub2 (fun j hj1 hj2 => h j hj1 (by omega)) rfl

lemma exists_mem_zChain_of_barrier {s : ℕ → ℕ} {M K : ℕ} (hK : 1 ≤ K)
    (hbar : ∀ k : ℕ, K ≤ k → s (M + k) ≤ k) :
    ∀ n : ℕ, M + K ≤ n → ∃ j ∈ Finset.Ico M (M + K), (j : ℤ) ∈ zChain s n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn1 : (1 : ℤ) ≤ n := by omega
    set k := n - M
    have hk_ge : K ≤ k := by omega
    have hstep_le : max 1 (s n) ≤ k := by
      have hk_eq : M + k = n := by omega
      have hsk := hbar k hk_ge
      rw [hk_eq] at hsk
      omega
    set n' := n - max 1 (s n)
    have hn'_lt : n' < n := by
      have := le_max_left 1 (s n)
      omega
    have hn'_ge : M ≤ n' := by omega
    have hsub_eq : (n : ℤ) - max (1 : ℤ) (s (n : ℤ).toNat : ℤ) = (n' : ℤ) := by
      have : (n : ℤ).toNat = n := Int.toNat_natCast n
      rw [this, ← cast_max_one]
      omega
    by_cases hwin : n' < M + K
    · refine ⟨n', Finset.mem_Ico.2 ⟨hn'_ge, hwin⟩, ?_⟩
      rw [zChain_pos s hn1, hsub_eq]
      exact Finset.mem_insert_of_mem (self_mem_zChain s n')
    · have hn'_geK : M + K ≤ n' := by omega
      obtain ⟨j, hj_mem, hj_chain⟩ := ih n' hn'_lt hn'_geK
      refine ⟨j, hj_mem, ?_⟩
      rw [zChain_pos s hn1, hsub_eq]
      exact Finset.mem_insert_of_mem hj_chain

/-- Leaves (`Lset_n`) reached from `n` in the two-choice model. -/
def leafSet (z w : ℕ → ℕ) (n : ℤ) : Finset ℤ :=
  (reachSet z w n).filter (· ≤ 0)

lemma leafSet_def (z w : ℕ → ℕ) (n : ℤ) :
    leafSet z w n = (reachSet z w n).filter (· ≤ 0) := by
  unfold leafSet
  rfl

@[simp]
lemma mem_leafSet_iff {z w : ℕ → ℕ} {n i : ℤ} :
    i ∈ leafSet z w n ↔ i ∈ reachSet z w n ∧ i ≤ 0 := by
  simp [leafSet_def]

lemma leafSet_nonempty (z w : ℕ → ℕ) (n : ℤ) : (leafSet z w n).Nonempty := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hle : n ≤ 0
    · exact ⟨n, mem_leafSet_iff.2 ⟨self_mem_reachSet z w n, hle⟩⟩
    · have h1 : (1 : ℤ) ≤ max 1 (z n.toNat : ℤ) := le_max_left 1 _
      have hlt : (n - max 1 (z n.toNat : ℤ)).toNat < k := by omega
      obtain ⟨x, hx⟩ := ih _ hlt (n - max 1 (z n.toNat : ℤ)) rfl
      rw [mem_leafSet_iff] at hx
      refine ⟨x, mem_leafSet_iff.2 ⟨?_, hx.2⟩⟩
      rw [reachSet_pos z w (by omega)]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx.1)

lemma leafSet_subset_of_mem {z w : ℕ → ℕ} {n m : ℤ} (hm : m ∈ reachSet z w n) :
    leafSet z w m ⊆ leafSet z w n := by
  simp only [leafSet_def]
  exact Finset.filter_subset_filter _ (reachSet_subset_of_mem hm)

/-- Leftmost leaf `L_n` reached from `n`. -/
def leftmostLeaf (z w : ℕ → ℕ) (n : ℤ) : ℤ :=
  (leafSet z w n).min' (leafSet_nonempty z w n)

lemma leftmostLeaf_def (z w : ℕ → ℕ) (n : ℤ) :
    leftmostLeaf z w n = (leafSet z w n).min' (leafSet_nonempty z w n) := by
  unfold leftmostLeaf
  rfl

/-- Rightmost leaf `R_n` reached from `n`. -/
def rightmostLeaf (z w : ℕ → ℕ) (n : ℤ) : ℤ :=
  (leafSet z w n).max' (leafSet_nonempty z w n)

lemma rightmostLeaf_def (z w : ℕ → ℕ) (n : ℤ) :
    rightmostLeaf z w n = (leafSet z w n).max' (leafSet_nonempty z w n) := by
  unfold rightmostLeaf
  rfl

/-- Number of distinct leaves `Λ_n` reached from `n`. -/
def numLeaves (z w : ℕ → ℕ) (n : ℤ) : ℕ :=
  (leafSet z w n).card

lemma numLeaves_def (z w : ℕ → ℕ) (n : ℤ) :
    numLeaves z w n = (leafSet z w n).card := by
  unfold numLeaves
  rfl

lemma leftmostLeaf_mem (z w : ℕ → ℕ) (n : ℤ) : leftmostLeaf z w n ∈ leafSet z w n := by
  unfold leftmostLeaf
  exact Finset.min'_mem _ _

lemma rightmostLeaf_mem (z w : ℕ → ℕ) (n : ℤ) : rightmostLeaf z w n ∈ leafSet z w n := by
  unfold rightmostLeaf
  exact Finset.max'_mem _ _

lemma leftmostLeaf_le_of_mem {z w : ℕ → ℕ} {n i : ℤ} (hi : i ∈ leafSet z w n) :
    leftmostLeaf z w n ≤ i := by
  unfold leftmostLeaf
  exact Finset.min'_le _ i hi

lemma le_rightmostLeaf_of_mem {z w : ℕ → ℕ} {n i : ℤ} (hi : i ∈ leafSet z w n) :
    i ≤ rightmostLeaf z w n := by
  unfold rightmostLeaf
  exact Finset.le_max' _ i hi

lemma leftmostLeaf_le_zero (z w : ℕ → ℕ) (n : ℤ) : leftmostLeaf z w n ≤ 0 :=
  (mem_leafSet_iff.1 (leftmostLeaf_mem z w n)).2

lemma rightmostLeaf_le_zero (z w : ℕ → ℕ) (n : ℤ) : rightmostLeaf z w n ≤ 0 :=
  (mem_leafSet_iff.1 (rightmostLeaf_mem z w n)).2

lemma leftmostLeaf_le_rightmostLeaf (z w : ℕ → ℕ) (n : ℤ) :
    leftmostLeaf z w n ≤ rightmostLeaf z w n :=
  leftmostLeaf_le_of_mem (rightmostLeaf_mem z w n)

lemma one_le_numLeaves (z w : ℕ → ℕ) (n : ℤ) : 1 ≤ numLeaves z w n := by
  unfold numLeaves
  exact (leafSet_nonempty z w n).card_pos

lemma numLeaves_le_natAbs_leftmostLeaf_add_one (z w : ℕ → ℕ) (n : ℤ) :
    numLeaves z w n ≤ (leftmostLeaf z w n).natAbs + 1 := by
  unfold numLeaves
  have hsub : leafSet z w n ⊆ Finset.Icc (leftmostLeaf z w n) 0 := by
    intro i hi
    refine Finset.mem_Icc.2 ⟨leftmostLeaf_le_of_mem hi, (mem_leafSet_iff.1 hi).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hL := leftmostLeaf_le_zero z w n
  omega

lemma natAbs_rightmostLeaf_le_natAbs_leftmostLeaf (z w : ℕ → ℕ) (n : ℤ) :
    (rightmostLeaf z w n).natAbs ≤ (leftmostLeaf z w n).natAbs := by
  have h1 := leftmostLeaf_le_rightmostLeaf z w n
  have h2 := rightmostLeaf_le_zero z w n
  omega

lemma leftmostLeaf_mono_of_mem {z w : ℕ → ℕ} {n m : ℤ} (hm : m ∈ reachSet z w n) :
    leftmostLeaf z w n ≤ leftmostLeaf z w m :=
  leftmostLeaf_le_of_mem (leafSet_subset_of_mem hm (leftmostLeaf_mem z w m))

lemma rightmostLeaf_mono_of_mem {z w : ℕ → ℕ} {n m : ℤ} (hm : m ∈ reachSet z w n) :
    rightmostLeaf z w m ≤ rightmostLeaf z w n :=
  le_rightmostLeaf_of_mem (leafSet_subset_of_mem hm (rightmostLeaf_mem z w m))

lemma numLeaves_mono_of_mem {z w : ℕ → ℕ} {n m : ℤ} (hm : m ∈ reachSet z w n) :
    numLeaves z w m ≤ numLeaves z w n := by
  unfold numLeaves
  exact Finset.card_le_card (leafSet_subset_of_mem hm)

lemma leftmostLeaf_le_of_mem_zChain {z w : ℕ → ℕ} {n i : ℤ}
    (hi : i ∈ zChain z n) (hi0 : i ≤ 0) :
    leftmostLeaf z w n ≤ i :=
  leftmostLeaf_le_of_mem (mem_leafSet_iff.2 ⟨zChain_subset_reachSet_left z w n hi, hi0⟩)

lemma numLeaves_le_two_of_min_ge {z w : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hge : n ≤ min (z n) (w n)) :
    numLeaves z w n ≤ 2 := by
  unfold numLeaves
  have hz1 : (n : ℤ) - max (1 : ℤ) (z (n : ℤ).toNat : ℤ) ≤ 0 := by
    have : (n : ℤ).toNat = n := Int.toNat_natCast n
    rw [this]
    omega
  have hw1 : (n : ℤ) - max (1 : ℤ) (w (n : ℤ).toNat : ℤ) ≤ 0 := by
    have : (n : ℤ).toNat = n := Int.toNat_natCast n
    rw [this]
    omega
  have hsub : leafSet z w n ⊆
      {(n : ℤ) - max (1 : ℤ) (z n : ℤ), (n : ℤ) - max (1 : ℤ) (w n : ℤ)} := by
    intro i hi
    rw [mem_leafSet_iff, reachSet_pos z w (by omega), Finset.mem_insert] at hi
    rcases hi.1 with rfl | hi'
    · omega
    · rw [Finset.mem_union, reachSet_le_zero z w hz1, reachSet_le_zero z w hw1,
        Finset.mem_singleton, Finset.mem_singleton] at hi'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      simpa [Int.toNat_natCast] using hi'
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma rightmostLeaf_le_of_min_ge {z w : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hge : 2 * n ≤ min (z n) (w n)) :
    rightmostLeaf z w n ≤ -(n : ℤ) := by
  have hz1 : (n : ℤ) - max (1 : ℤ) (z (n : ℤ).toNat : ℤ) ≤ -(n : ℤ) := by
    have : (n : ℤ).toNat = n := Int.toNat_natCast n
    rw [this]
    omega
  have hw1 : (n : ℤ) - max (1 : ℤ) (w (n : ℤ).toNat : ℤ) ≤ -(n : ℤ) := by
    have : (n : ℤ).toNat = n := Int.toNat_natCast n
    rw [this]
    omega
  have hmem := rightmostLeaf_mem z w n
  rw [mem_leafSet_iff, reachSet_pos z w (by omega), Finset.mem_insert] at hmem
  rcases hmem.1 with h0 | h1
  · exfalso
    have := hmem.2
    omega
  · rw [Finset.mem_union, reachSet_le_zero z w (by omega), reachSet_le_zero z w (by omega),
      Finset.mem_singleton, Finset.mem_singleton] at h1
    rcases h1 with h | h <;> omega

lemma leftmostLeaf_gt_of_forall_sub_gt {z w : ℕ → ℕ} {x n : ℕ} (hx : 1 ≤ x)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (-(x : ℤ) < (m : ℤ) - (max 1 (z m) : ℤ)) ∧ (-(x : ℤ) < (m : ℤ) - (max 1 (w m) : ℤ))) :
    -(x : ℤ) < leftmostLeaf z w n := by
  have hmem : ∀ m0 : ℤ, m0 ≤ n → -(x : ℤ) < m0 →
      ∀ i ∈ reachSet z w m0, -(x : ℤ) < i := by
    intro m0 hm0_le hm0_gt
    induction hd : m0.toNat using Nat.strong_induction_on generalizing m0 with
    | ind d ih =>
      intro i hi
      by_cases hle : m0 ≤ 0
      · rw [reachSet_le_zero z w hle, Finset.mem_singleton] at hi
        omega
      · rw [reachSet_pos z w (by omega), Finset.mem_insert] at hi
        rcases hi with rfl | hi'
        · exact hm0_gt
        · have hm0_bounds := h m0.toNat (by omega) (by omega)
          have hm0_cast : (m0.toNat : ℤ) = m0 := Int.toNat_of_nonneg (by omega)
          rw [Finset.mem_union] at hi'
          rcases hi' with hi1 | hi2
          · have h1 : (1 : ℤ) ≤ max 1 (z m0.toNat : ℤ) := le_max_left 1 _
            have hlt : (m0 - max 1 (z m0.toNat : ℤ)).toNat < d := by omega
            have hgt : -(x : ℤ) < m0 - max 1 (z m0.toNat : ℤ) := by
              have hb := hm0_bounds.1
              omega
            exact ih _ hlt (m0 - max 1 (z m0.toNat : ℤ)) (by omega) hgt rfl i hi1
          · have h1 : (1 : ℤ) ≤ max 1 (w m0.toNat : ℤ) := le_max_left 1 _
            have hlt : (m0 - max 1 (w m0.toNat : ℤ)).toNat < d := by omega
            have hgt : -(x : ℤ) < m0 - max 1 (w m0.toNat : ℤ) := by
              have hb := hm0_bounds.2
              omega
            exact ih _ hlt (m0 - max 1 (w m0.toNat : ℤ)) (by omega) hgt rfl i hi2
  exact hmem n le_rfl (by omega) _ (mem_leafSet_iff.1 (leftmostLeaf_mem z w n)).1

end Papers.arxiv_2405_10455
