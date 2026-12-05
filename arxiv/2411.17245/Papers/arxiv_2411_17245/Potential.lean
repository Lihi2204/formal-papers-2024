module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Ashkan Safari, Tjark
   Vredeveld, "Smoothed Analysis of the k-Swap Neighborhood for Makespan Scheduling",
   arXiv:2411.17245, https://arxiv.org/abs/2411.17245. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17245/README.md.
-/

public import Papers.arxiv_2411_17245.TypeOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Function Analysis and Deterministic Iteration Bounds

Formalization of Observation 3.4 (`obs:phiUpperBound`), Lemma 3.5 (`lem:graterThanZeroInequality`),
Observation 3.6 (`obs:deltaMinDecrease`), Lemma 3.7 (`lem:PhiLowerBound`), Corollary 3.8
(`cor:type3`), and Corollary 3.9 (`cor:totalkSwap`) of Lars Rohwedder, Ashkan Safari, and Tjark
Vredeveld, *"Smoothed Analysis of the k-Swap Neighborhood for Makespan Scheduling"*
(`arXiv:2411.17245`, Section 3).

## Main definitions

* `type2Steps`: the finset of iteration indices in an improving `k`-swap sequence at which a
  type-2 improving `k`-swap occurs.

## Main results

* `potential_le_two_mul_m_mul_n` (`obs:phiUpperBound`): `Φ(σ) ≤ 2 * m * n` for processing times
  in `[0, 1]`.
* `abs_sub_add_abs_add_le` (`lem:graterThanZeroInequality`): for `0 < c < a - b`,
  `|a - c| + |b + c| ≤ |a| + |b|`.
* `type2_gap_ge_deltaMin` (`obs:deltaMinDecrease`): `(L_i - L_{i'}) - (p(A) - p(B)) ≥ δ_min`
  for every type-2 improving `k`-swap.
* `potential_sub_nonneg_of_improving`: every improving `k`-swap (type-1 or type-2) is
  non-increasing on `Φ`.
* `potential_decrease_of_type2` (`lem:PhiLowerBound`): every type-2 improving `k`-swap decreases
  `Φ` by at least `4 * δ_min`.
* `type2_count_le` (`cor:type3`): the number of type-2 improving `k`-swaps in any improving
  sequence is at most `m * n / (2 * δ_min)`.
* `improving_seq_length_le`, `maxKSwapSteps_le_div_deltaMin` (`cor:totalkSwap`): the total
  number of iterations in any improving `k`-swap sequence is at most
  `2 ^ (k + 1) * m ^ 2 * n ^ (k + 1) / δ_min`.
-/

public section

namespace Papers.arxiv_2411_17245

open Finset
open Cslib.Algorithms.Lean.Scheduling

variable {n m : ℕ}

/-- **Observation 3.4 (`obs:phiUpperBound`, `main.tex:1186–1189`)**: For processing times
`p_j ∈ [0, 1]`, the potential `Φ(σ) = ∑ i, ∑ i', |L_i - L_{i'}|` satisfies `Φ(σ) ≤ 2 * m * n`. -/
theorem potential_le_two_mul_m_mul_n {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (σ : Fin n → Fin m) : potential p σ ≤ 2 * (m : ℝ) * (n : ℝ) := by
  rw [potential_eq_sum]
  have hterm : ∀ i i' : Fin m, |load p σ i - load p σ i'| ≤ load p σ i + load p σ i' := by
    intro i i'
    have h1 := load_nonneg hp0 σ i
    have h2 := load_nonneg hp0 σ i'
    rw [abs_le]
    constructor <;> linarith
  have hsum_le :
      ∑ i : Fin m, ∑ i' : Fin m, |load p σ i - load p σ i'| ≤
        ∑ i : Fin m, ∑ i' : Fin m, (load p σ i + load p σ i') :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hterm i i'
  have hsum_eq :
      ∑ i : Fin m, ∑ i' : Fin m, (load p σ i + load p σ i') = 2 * (m : ℝ) * ∑ j : Fin n, p j := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_load]
    ring
  have hp_sum : ∑ j : Fin n, p j ≤ (n : ℝ) := by
    calc ∑ j : Fin n, p j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hp1 j
      _ = (n : ℝ) := by simp
  have hm_nonneg : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
  calc ∑ i : Fin m, ∑ i' : Fin m, |load p σ i - load p σ i'|
      ≤ ∑ i : Fin m, ∑ i' : Fin m, (load p σ i + load p σ i') := hsum_le
    _ = 2 * (m : ℝ) * ∑ j : Fin n, p j := hsum_eq
    _ ≤ 2 * (m : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hp_sum hm_nonneg

/-- **Lemma 3.5 (`lem:graterThanZeroInequality`, `main.tex:1193–1196`)**: For real numbers
`a, b, c` with `0 < c < a - b`, we have `|a - c| + |b + c| ≤ |a| + |b|`. -/
theorem abs_sub_add_abs_add_le {a b c : ℝ} (hc0 : 0 < c) (hc : c < a - b) :
    |a - c| + |b + c| ≤ |a| + |b| := by
  have hab : 0 < a - b := lt_trans hc0 hc
  have hne : a - b ≠ 0 := ne_of_gt hab
  let lam : ℝ := c / (a - b)
  have hlam0 : 0 ≤ lam := le_of_lt (div_pos hc0 hab)
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam < 1 := (div_lt_one hab).mpr hc
    linarith
  have h1 : a - c = (1 - lam) * a + lam * b := by
    dsimp [lam]
    field_simp
    ring
  have h2 : b + c = (1 - lam) * b + lam * a := by
    dsimp [lam]
    field_simp
    ring
  have habs1 : |a - c| ≤ (1 - lam) * |a| + lam * |b| := by
    rw [h1]
    calc |(1 - lam) * a + lam * b| ≤ |(1 - lam) * a| + |lam * b| := abs_add_le _ _
      _ = |1 - lam| * |a| + |lam| * |b| := by rw [abs_mul, abs_mul]
      _ = (1 - lam) * |a| + lam * |b| := by rw [abs_of_nonneg hlam1, abs_of_nonneg hlam0]
  have habs2 : |b + c| ≤ (1 - lam) * |b| + lam * |a| := by
    rw [h2]
    calc |(1 - lam) * b + lam * a| ≤ |(1 - lam) * b| + |lam * a| := abs_add_le _ _
      _ = |1 - lam| * |b| + |lam| * |a| := by rw [abs_mul, abs_mul]
      _ = (1 - lam) * |b| + lam * |a| := by rw [abs_of_nonneg hlam1, abs_of_nonneg hlam0]
  linarith

/-- **Observation 3.6 (`obs:deltaMinDecrease`, `main.tex:1209–1212`)**: For an improving `k`-swap
of type-2 swapping `A` on critical machine `i` with `B` on machine `i'`, we have
`(L_i - L_{i'}) - (p(A) - p(B)) ≥ δ_min`. -/
theorem type2_gap_ge_deltaMin [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsType2ImprovingKSwap k p σ i i' A B) :
    deltaMin k p ≤ (load p σ i - load p σ i') - (subsetLoad p A - subsetLoad p B) := by
  have hγ : load p (swapSchedule σ i i' A B) i' ≤
      makespan p (swapSchedule σ i i' A B) - deltaMin k p :=
    mem_gammaS.mp h.mem_gammaS
  have hload := load_swapSchedule_snd (p := p) h.isImproving.isKSwap
  have hms := makespan_swapSchedule_le h.isImproving
  linarith [h.isImproving.isCritical.load_eq]

/-- Pairwise reduction of the potential drop `Φ(σ) - Φ(σ')` under any improving `k`-swap:
all cross terms involving a third machine `r ∉ {i, i'}` are nonnegative by Lemma 3.5. -/
theorem potential_sub_ge_pair [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    2 * |load p σ i - load p σ i'| -
      2 * |load p σ i - load p σ i' - 2 * (subsetLoad p A - subsetLoad p B)| ≤
      potential p σ - potential p (swapSchedule σ i i' A B) := by
  let σ' := swapSchedule σ i i' A B
  let c := subsetLoad p A - subsetLoad p B
  let d : Fin m → Fin m → ℝ := fun r s ↦ |load p σ r - load p σ s| - |load p σ' r - load p σ' s|
  have hΦ : potential p σ - potential p σ' = ∑ r : Fin m, ∑ s : Fin m, d r s := by
    rw [potential_eq_sum, potential_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_sub_distrib _ _).symm
  have hli : load p σ' i = load p σ i - c := load_swapSchedule_fst h.isKSwap
  have hli' : load p σ' i' = load p σ i' + c := load_swapSchedule_snd h.isKSwap
  have hd_diag : ∀ r : Fin m, d r r = 0 := fun r ↦ by simp [d]
  have hd_symm : ∀ r s : Fin m, d r s = d s r := fun r s ↦ by
    simp only [d]
    rw [abs_sub_comm (load p σ r), abs_sub_comm (load p σ' r)]
  have hd_other : ∀ r s : Fin m, r ≠ i → r ≠ i' → s ≠ i → s ≠ i' → d r s = 0 := by
    intro r s hri hri' hsi hsi'
    simp only [d, σ', load_swapSchedule_other h.isKSwap hri hri',
      load_swapSchedule_other h.isKSwap hsi hsi', sub_self]
  have hd_pair : d i i' = |load p σ i - load p σ i'| - |load p σ i - load p σ i' - 2 * c| := by
    simp only [d, hli, hli']
    congr 2
    ring
  have hd_cross : ∀ r : Fin m, r ≠ i → r ≠ i' → 0 ≤ d i r + d i' r := by
    intro r hri hri'
    have hlr : load p σ' r = load p σ r := load_swapSchedule_other h.isKSwap hri hri'
    have hineq := abs_sub_add_abs_add_le
      (a := load p σ i - load p σ r) (b := load p σ i' - load p σ r) (c := c)
      h.sub_pos (by linarith [h.sub_lt_load_sub])
    simp only [d, hli, hli', hlr]
    have hEq1 : load p σ i - c - load p σ r = (load p σ i - load p σ r) - c := by ring
    have hEq2 : load p σ i' + c - load p σ r = (load p σ i' - load p σ r) + c := by ring
    rw [hEq1, hEq2]
    linarith
  let rest : Finset (Fin m) := (univ.erase i).erase i'
  have hne : i ≠ i' := h.isKSwap.ne
  have hi'_mem_erase : i' ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  have hsum_split : ∀ f : Fin m → ℝ,
      ∑ r : Fin m, f r = f i + f i' + ∑ r ∈ rest, f r := by
    intro f
    rw [← Finset.add_sum_erase univ f (mem_univ i)]
    rw [← Finset.add_sum_erase (univ.erase i) f hi'_mem_erase]
    ring
  have hrow_other : ∀ r ∈ rest, ∑ s : Fin m, d r s = d i r + d i' r := by
    intro r hr
    have hri' : r ≠ i' := (mem_erase.mp hr).1
    have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
    rw [hsum_split (d r), hd_symm r i, hd_symm r i']
    have hrest0 : ∑ s ∈ rest, d r s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsi' : s ≠ i' := (mem_erase.mp hs).1
      have hsi : s ≠ i := (mem_erase.mp (mem_erase.mp hs).2).1
      exact hd_other r s hri hri' hsi hsi'
    linarith
  have htotal :
      ∑ r : Fin m, ∑ s : Fin m, d r s =
        2 * d i i' + 2 * ∑ r ∈ rest, (d i r + d i' r) := by
    rw [hsum_split (fun r ↦ ∑ s : Fin m, d r s)]
    rw [hsum_split (d i), hsum_split (d i')]
    rw [hd_diag i, hd_diag i', hd_symm i' i]
    rw [Finset.sum_congr rfl hrow_other, Finset.sum_add_distrib]
    ring
  have hcross_nonneg : 0 ≤ ∑ r ∈ rest, (d i r + d i' r) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hri' : r ≠ i' := (mem_erase.mp hr).1
    have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
    exact hd_cross r hri hri'
  rw [hΦ, htotal, hd_pair]
  linarith

/-- Every improving `k`-swap (whether type-1 or type-2) is non-increasing on the potential `Φ`. -/
theorem potential_sub_nonneg_of_improving [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsImprovingKSwap k p σ i i' A B) :
    0 ≤ potential p σ - potential p (swapSchedule σ i i' A B) := by
  have hpair := potential_sub_ge_pair h
  have hd_pos : 0 < load p σ i - load p σ i' := lt_trans h.sub_pos h.sub_lt_load_sub
  have habs_le :
      |load p σ i - load p σ i' - 2 * (subsetLoad p A - subsetLoad p B)| ≤
        load p σ i - load p σ i' := by
    rw [abs_le]
    constructor <;> linarith [h.sub_pos, h.sub_lt_load_sub]
  rw [abs_of_pos hd_pos] at hpair
  linarith

/-- **Lemma 3.7 (`lem:PhiLowerBound`, `main.tex:1228–1232`)**: Under an improving `k`-swap of
type-2 in iteration `t`, the potential decreases by at least `4 * δ_min`:
`Φ(t) - Φ(t+1) ≥ 4 * δ_min`. -/
theorem potential_decrease_of_type2 [NeZero m] {k : ℕ} {p : Fin n → ℝ} {σ : Fin n → Fin m}
    {i i' : Fin m} {A B : Finset (Fin n)} (h : IsType2ImprovingKSwap k p σ i i' A B) :
    4 * deltaMin k p ≤ potential p σ - potential p (swapSchedule σ i i' A B) := by
  have hpair := potential_sub_ge_pair h.isImproving
  have hc_pos : 0 < subsetLoad p A - subsetLoad p B := h.isImproving.sub_pos
  have hc_lt : subsetLoad p A - subsetLoad p B < load p σ i - load p σ i' :=
    h.isImproving.sub_lt_load_sub
  have hd_pos : 0 < load p σ i - load p σ i' := lt_trans hc_pos hc_lt
  rw [abs_of_pos hd_pos] at hpair
  by_cases hhalf : subsetLoad p A - subsetLoad p B ≤ (load p σ i - load p σ i') / 2
  · have hnonneg : 0 ≤ load p σ i - load p σ i' - 2 * (subsetLoad p A - subsetLoad p B) := by
      linarith
    rw [abs_of_nonneg hnonneg] at hpair
    have hδ := deltaMin_le_of_isImprovingKSwap h.isImproving
    linarith
  · have hneg : load p σ i - load p σ i' - 2 * (subsetLoad p A - subsetLoad p B) < 0 := by
      linarith
    rw [abs_of_neg hneg] at hpair
    have hδ := type2_gap_ge_deltaMin h
    linarith

/-- The set of iteration indices at which a type-2 improving `k`-swap occurs in sequence `σ`. -/
noncomputable def type2Steps [NeZero m] (k : ℕ) (p : Fin n → ℝ) {T : ℕ}
    (σ : Fin (T + 1) → Fin n → Fin m) : Finset (Fin T) := by
  classical
  exact univ.filter fun t : Fin T ↦ IsType2ImprovingKSwapStep k p (σ t.castSucc) (σ t.succ)

/-- Membership characterization for `type2Steps`. -/
theorem mem_type2Steps [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    {σ : Fin (T + 1) → Fin n → Fin m} {t : Fin T} :
    t ∈ type2Steps k p σ ↔ IsType2ImprovingKSwapStep k p (σ t.castSucc) (σ t.succ) := by
  classical
  simp [type2Steps]

/-- Telescoping sum of potential differences along any schedule sequence. -/
private theorem sum_potential_sub {T : ℕ} (p : Fin n → ℝ) (σ : Fin (T + 1) → Fin n → Fin m) :
    ∑ t : Fin T, (potential p (σ t.castSucc) - potential p (σ t.succ)) =
      potential p (σ 0) - potential p (σ (Fin.last T)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun s ↦ σ s.castSucc)
    have hsum_eq :
        ∑ t : Fin T, (potential p (σ t.castSucc.castSucc) - potential p (σ t.castSucc.succ)) =
          ∑ t : Fin T, (potential p (σ t.castSucc.castSucc) - potential p (σ t.succ.castSucc)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fin.succ_castSucc]
    rw [hsum_eq, hprev, Fin.castSucc_zero, Fin.succ_last]
    ring

/-- **Corollary 3.8 (`cor:type3`, `main.tex:1260–1263`)**: In any improving `k`-swap sequence with
processing times `p_j ∈ [0, 1]` and `δ_min > 0`, the number of type-2 improving `k`-swaps is at
most `m * n / (2 * δ_min)`. -/
theorem type2_count_le [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hδ : 0 < deltaMin k p)
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) :
    ((type2Steps k p σ).card : ℝ) ≤ (m : ℝ) * (n : ℝ) / (2 * deltaMin k p) := by
  have hstep_nonneg : ∀ t : Fin T,
      0 ≤ potential p (σ t.castSucc) - potential p (σ t.succ) := by
    intro t
    obtain ⟨i, i', A, B, himp, hEq⟩ := isImprovingKSwapStep_iff.mp (hseq.step t)
    rw [hEq]
    exact potential_sub_nonneg_of_improving himp
  have hstep_t2 : ∀ t ∈ type2Steps k p σ,
      4 * deltaMin k p ≤ potential p (σ t.castSucc) - potential p (σ t.succ) := by
    intro t ht
    obtain ⟨i, i', A, B, ht2, hEq⟩ :=
      isType2ImprovingKSwapStep_iff.mp (mem_type2Steps.mp ht)
    rw [hEq]
    exact potential_decrease_of_type2 ht2
  have hsum_ge :
      ((type2Steps k p σ).card : ℝ) * (4 * deltaMin k p) ≤
        ∑ t : Fin T, (potential p (σ t.castSucc) - potential p (σ t.succ)) := by
    calc ((type2Steps k p σ).card : ℝ) * (4 * deltaMin k p)
        = ∑ _t ∈ type2Steps k p σ, (4 * deltaMin k p) := by simp
      _ ≤ ∑ t ∈ type2Steps k p σ, (potential p (σ t.castSucc) - potential p (σ t.succ)) :=
          Finset.sum_le_sum hstep_t2
      _ ≤ ∑ t : Fin T, (potential p (σ t.castSucc) - potential p (σ t.succ)) :=
          Finset.sum_le_univ_sum_of_nonneg hstep_nonneg
  rw [sum_potential_sub] at hsum_ge
  have hΦ0 : potential p (σ 0) ≤ 2 * (m : ℝ) * (n : ℝ) := potential_le_two_mul_m_mul_n hp0 hp1 _
  have hΦT : 0 ≤ potential p (σ (Fin.last T)) := potential_nonneg p _
  have hbound : ((type2Steps k p σ).card : ℝ) * (4 * deltaMin k p) ≤ 2 * (m : ℝ) * (n : ℝ) := by
    linarith
  have hden : 0 < 2 * deltaMin k p := by positivity
  rw [le_div_iff₀ hden]
  linarith

/-- Combinatorial run-partition bound: if every consecutive run of non-type-2 steps has length at
most `R`, then the total sequence length `T` is at most `(type2Steps k p σ).card * (R + 1) + R`. -/
private theorem seq_length_le_of_type1_run_bound [NeZero m] {k : ℕ} {p : Fin n → ℝ} :
    ∀ {T : ℕ} (σ : Fin (T + 1) → Fin n → Fin m),
      IsImprovingKSwapSeq k p σ →
      T ≤ (type2Steps k p σ).card * (m * (2 * n) ^ k + 1) + m * (2 * n) ^ k := by
  intro T
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    intro σ hseq
    set R := m * (2 * n) ^ k
    by_cases hTR : T ≤ R
    · exact hTR.trans (Nat.le_add_left R _)
    · push Not at hTR
      have hex_t2 : ∃ t : Fin T, t.val ≤ R ∧ t ∈ type2Steps k p σ := by
        by_contra hno
        push Not at hno
        let σ_pref : Fin ((R + 1) + 1) → Fin n → Fin m :=
          fun s ↦ σ ⟨s.val, by omega⟩
        have hpref_t1 : ∀ t : Fin (R + 1),
            IsType1ImprovingKSwapStep k p (σ_pref t.castSucc) (σ_pref t.succ) := by
          intro t
          let t' : Fin T := ⟨t.val, by omega⟩
          have hstep := isImprovingKSwapStep_iff_type1_or_type2.mp (hseq.step t')
          rcases hstep with ht1 | ht2
          · exact ht1
          · exact absurd (mem_type2Steps.mpr ht2) (hno t' (Nat.le_of_lt_succ t.isLt))
        have hlen := type1_run_length_le hpref_t1
        omega
      obtain ⟨t₀, ht₀_le, ht₀_mem⟩ := hex_t2
      let T' := T - (t₀.val + 1)
      have hT'_lt : T' < T := by omega
      let σ_suf : Fin (T' + 1) → Fin n → Fin m :=
        fun s ↦ σ ⟨t₀.val + 1 + s.val, by omega⟩
      have hsuf_seq : IsImprovingKSwapSeq k p σ_suf := by
        rw [isImprovingKSwapSeq_iff]
        intro s
        exact hseq.step ⟨t₀.val + 1 + s.val, by omega⟩
      have hsuf_le := ih T' hT'_lt σ_suf hsuf_seq
      have hcard_suf : (type2Steps k p σ_suf).card + 1 ≤ (type2Steps k p σ).card := by
        let f : Fin T' → Fin T := fun s ↦ ⟨t₀.val + 1 + s.val, by omega⟩
        have hf_inj : Function.Injective f := by
          intro a b hab
          have := congrArg Fin.val hab
          exact Fin.ext (by dsimp [f] at this; omega)
        have hsub :
            insert t₀ ((type2Steps k p σ_suf).map ⟨f, hf_inj⟩) ⊆ type2Steps k p σ := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx_map
          · exact ht₀_mem
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx_map
            have hs' : IsType2ImprovingKSwapStep k p (σ_suf s.castSucc) (σ_suf s.succ) :=
              mem_type2Steps.mp hs
            exact mem_type2Steps.mpr hs'
        have ht₀_not : t₀ ∉ (type2Steps k p σ_suf).map ⟨f, hf_inj⟩ := by
          intro hm
          obtain ⟨s, _, hsEq⟩ := Finset.mem_map.mp hm
          have := congrArg Fin.val hsEq
          dsimp [f] at this
          omega
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem ht₀_not, Finset.card_map] at h1
        exact h1
      have hmul :
          (type2Steps k p σ_suf).card * (R + 1) + (R + 1) ≤
            (type2Steps k p σ).card * (R + 1) := by
        calc (type2Steps k p σ_suf).card * (R + 1) + (R + 1)
            = ((type2Steps k p σ_suf).card + 1) * (R + 1) := by ring
          _ ≤ (type2Steps k p σ).card * (R + 1) := Nat.mul_le_mul_right _ hcard_suf
      omega

/-- **Corollary 3.9 (`cor:totalkSwap`, `main.tex:1267–1270`)**: For processing times `p_j ∈ [0, 1]`
and `δ_min > 0` (with `1 ≤ n` and `1 ≤ k`), the length `T` of any improving `k`-swap sequence is
at most `2 ^ (k + 1) * m ^ 2 * n ^ (k + 1) / δ_min`. -/
theorem improving_seq_length_le [NeZero m] {k T : ℕ} {p : Fin n → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hδ : 0 < deltaMin k p)
    {σ : Fin (T + 1) → Fin n → Fin m} (hseq : IsImprovingKSwapSeq k p σ) :
    (T : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) / deltaMin k p := by
  have hT_nat := seq_length_le_of_type1_run_bound σ hseq
  have hN2 := type2_count_le hp0 hp1 hδ hseq
  have hδ1 : deltaMin k p ≤ 1 := deltaMin_le_one hn hk hp0 hp1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := NeZero.pos m
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2k_pos : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hnk_pos : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn1
  have hT_real :
      (T : ℝ) ≤ ((type2Steps k p σ).card : ℝ) * ((m : ℝ) * (2 * (n : ℝ)) ^ k + 1) +
        (m : ℝ) * (2 * (n : ℝ)) ^ k := by
    exact_mod_cast hT_nat
  have hR_nonneg : (0 : ℝ) ≤ (m : ℝ) * (2 * (n : ℝ)) ^ k + 1 := by positivity
  have hstep1 :
      (T : ℝ) ≤ ((m : ℝ) * (n : ℝ) / (2 * deltaMin k p)) *
          ((m : ℝ) * (2 * (n : ℝ)) ^ k + 1) +
        (m : ℝ) * (2 * (n : ℝ)) ^ k := by
    nlinarith [mul_le_mul_of_nonneg_right hN2 hR_nonneg]
  rw [le_div_iff₀ hδ]
  have hmul_δ :
      (T : ℝ) * deltaMin k p ≤
        (m : ℝ) * (n : ℝ) / 2 * ((m : ℝ) * (2 * (n : ℝ)) ^ k + 1) +
          (m : ℝ) * (2 * (n : ℝ)) ^ k * deltaMin k p := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hδ)
    have hsimp :
        ((m : ℝ) * (n : ℝ) / (2 * deltaMin k p) * ((m : ℝ) * (2 * (n : ℝ)) ^ k + 1) +
          (m : ℝ) * (2 * (n : ℝ)) ^ k) * deltaMin k p =
        (m : ℝ) * (n : ℝ) / 2 * ((m : ℝ) * (2 * (n : ℝ)) ^ k + 1) +
          (m : ℝ) * (2 * (n : ℝ)) ^ k * deltaMin k p := by
      field_simp
    linarith
  have hterm1 : (m : ℝ) * (2 * (n : ℝ)) ^ k * deltaMin k p ≤ (m : ℝ) * (2 * (n : ℝ)) ^ k := by
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (2 * (n : ℝ)) ^ k by positivity]
  have hterm2 : (m : ℝ) * (2 * (n : ℝ)) ^ k ≤ (2 : ℝ) ^ k * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by
    calc (m : ℝ) * (2 * (n : ℝ)) ^ k
        = (2 : ℝ) ^ k * (m : ℝ) * (n : ℝ) ^ k * 1 := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ k * (m : ℝ) * (n : ℝ) ^ k * ((m : ℝ) * (n : ℝ)) := by
          gcongr
          nlinarith
      _ = (2 : ℝ) ^ k * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hterm3 : (m : ℝ) * (n : ℝ) / 2 ≤ (2 : ℝ) ^ k / 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ k * (m : ℝ) * (n : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k * (m : ℝ) := by nlinarith
      nlinarith
    calc (m : ℝ) * (n : ℝ) / 2
        = ((m : ℝ) * (n : ℝ) / 2) * 1 := by ring
      _ ≤ ((m : ℝ) * (n : ℝ) / 2) * ((2 : ℝ) ^ k * (m : ℝ) * (n : ℝ) ^ k) := by gcongr
      _ = (2 : ℝ) ^ k / 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hterm4 :
      (m : ℝ) * (n : ℝ) / 2 * ((m : ℝ) * (2 * (n : ℝ)) ^ k) =
        (2 : ℝ) ^ k / 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by
    rw [mul_pow, pow_succ (n : ℝ) k]
    ring
  calc (T : ℝ) * deltaMin k p
      ≤ (m : ℝ) * (n : ℝ) / 2 * ((m : ℝ) * (2 * (n : ℝ)) ^ k + 1) +
          (m : ℝ) * (2 * (n : ℝ)) ^ k * deltaMin k p := hmul_δ
    _ = (m : ℝ) * (n : ℝ) / 2 * ((m : ℝ) * (2 * (n : ℝ)) ^ k) +
          (m : ℝ) * (n : ℝ) / 2 + (m : ℝ) * (2 * (n : ℝ)) ^ k * deltaMin k p := by ring
    _ ≤ (2 : ℝ) ^ k / 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) +
          (2 : ℝ) ^ k / 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) +
          (2 : ℝ) ^ k * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by
        linarith [hterm1, hterm2, hterm3, hterm4]
    _ = (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) := by rw [pow_succ (2 : ℝ) k]; ring

/-- Corollary 3.9 stated directly for the worst-case maximum iteration count `maxKSwapSteps`. -/
theorem maxKSwapSteps_le_div_deltaMin [NeZero m] {k : ℕ} {p : Fin n → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hδ : 0 < deltaMin k p) :
    (maxKSwapSteps (m := m) k p : ℝ) ≤
      (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ 2 * (n : ℝ) ^ (k + 1) / deltaMin k p := by
  obtain ⟨σ, hseq⟩ := exists_isImprovingKSwapSeq_maxKSwapSteps (m := m) k p
  exact improving_seq_length_le hn hk hp0 hp1 hδ hseq

end Papers.arxiv_2411_17245
