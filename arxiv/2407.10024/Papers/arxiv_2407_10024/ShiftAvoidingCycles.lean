module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import Papers.arxiv_2407_10024.CycleProductFormulas

/-!
# Derangement Cycle Products and Shift-Avoiding Maximal Cycles

This module formalizes the derangement specialization $A = \{2, 3, \dots\}$ of
`Papers.arxiv_2407_10024.cycleProdProb` from Section 1.2 and Appendix 2 of Miklós Bóna and Boris
Pittel, *Counting pairs of cycles whose product is a permutation with restricted cycle lengths*
(`arXiv:2407.10024v1`): the double factorial sum `(N - 1)! q_N({2, 3, ...})`, the direct
algebraic proof via Zhu Shijie's hockey-stick identity equating it to the inclusion-exclusion sum
for shift-avoiding maximal cycles $C_N$, the combinatorial bijection with `shiftAvoidingCycles N`,
and small-degree benchmarks.

## Main declarations

* `Papers.arxiv_2407_10024.factorial_pred_mul_cycleProdProb_derangementSet`: double factorial
  sum for $(N - 1)! \, q_N(\{2, 3, \dots\})$.
* `Papers.arxiv_2407_10024.derangement_double_sum_eq_inclusion_exclusion`: direct algebraic
  identity equating the double factorial sum to the inclusion-exclusion formula for $C_N$.
* `Papers.arxiv_2407_10024.finRotate_mul_mem_derangements_iff`,
  `Papers.arxiv_2407_10024.finRotate_mul_mem_derangements_iff_sub_one`: shift-avoiding
  characterization $p(i) \ne i - 1 \pmod{N}$ for $(1\, 2\, \dots\, N) p$ being a derangement.
* `Papers.arxiv_2407_10024.shiftAvoidingCycles`,
  `Papers.arxiv_2407_10024.shiftAvoidingCycleCount`,
  `Papers.arxiv_2407_10024.shiftAvoidingCycleCount_eq_inclusion_exclusion`: inclusion-exclusion
  count $C_N$ of shift-avoiding maximal cycles (via
  `factorial_pred_mul_cycleProdProb_derangementSet_eq_shiftAvoidingCycleCount`).
* `Papers.arxiv_2407_10024.small_degree_cycleProdProb_benchmarks`: sanity benchmarks at
  $N = 1, 2, 3, 4, 5$.

## Source correspondence

* `main.tex` (Section 1.2 and Appendix 2):
  - `\label{new10*}` and Appendix 2:
    `Papers.arxiv_2407_10024.factorial_pred_mul_cycleProdProb_derangementSet`.
  - `\label{new11*}`: `Papers.arxiv_2407_10024.shiftAvoidingCycles`,
    `Papers.arxiv_2407_10024.shiftAvoidingCycleCount`,
    `Papers.arxiv_2407_10024.shiftAvoidingCycleCount_eq_inclusion_exclusion`,
    `Papers.arxiv_2407_10024.derangement_double_sum_eq_inclusion_exclusion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10024

open Finset
open scoped BigOperators

/-! ### 1. Derangement products, shift-avoiding maximal cycles $C_N$, and hockey-stick proof -/

private lemma sum_range_sum_range_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℕ → ℕ → α) :
    (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), F j k) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico j (n + 1), F j k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1⟩) ?_ ?_
    (fun ⟨_, _⟩ _ ↦ rfl) (fun ⟨_, _⟩ _ ↦ rfl) (fun ⟨_, _⟩ _ ↦ rfl)
  · rintro ⟨k, j⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
  · rintro ⟨j, k⟩ hy; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢; omega

private lemma sum_range_sum_Ico_shift {α : Type*} [AddCommMonoid α] (N : ℕ) (H : ℕ → ℕ → α) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico j N, H j k) =
      ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (N - m), H j (j + m) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2 - x.1, x.1⟩) (fun y ↦ ⟨y.2, y.2 + y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢; omega
  · rintro ⟨m, j⟩ hy; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢; omega
  · rintro ⟨j, k⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
    dsimp only; rw [Sigma.mk.inj_iff, heq_eq_eq]; omega
  · rintro ⟨m, j⟩ _; dsimp only; rw [Sigma.mk.inj_iff, heq_eq_eq]; omega
  · rintro ⟨j, k⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
    dsimp; rw [show j + (k - j) = k by omega]

private lemma neg_one_pow_eq_of_even {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  have h1 : (-1 : ℚ) ^ a * (-1 : ℚ) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have hsq : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul b).neg_one_pow]
  calc (-1 : ℚ) ^ a = (-1 : ℚ) ^ a * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ b) * (-1 : ℚ) ^ b := by ring
    _ = (-1 : ℚ) ^ b := by rw [h1, one_mul]

private lemma neg_one_pow_div_factorial_mul_self (m : ℕ) :
    ((-1 : ℚ) ^ m / (m.factorial : ℚ)) * ((-1 : ℚ) ^ m * (m.factorial : ℚ)) = 1 := by
  have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [div_mul_eq_mul_div, ← mul_assoc, ← pow_add, ← two_mul,
    (even_two_mul m).neg_one_pow, one_mul, div_self hne]

/-- Alternating factorial double-sum formula for $(N - 1)! \cdot q_N(\{2, 3, \dots\})$ ($1 \le N$):
$$(N - 1)! \, q_N(\{2, 3, \dots\}) =
  (-1)^{N - 1} \sum_{j = 0}^{N - 2} \frac{(-1)^j}{j!} \sum_{k = j}^{N - 1} (-1)^k k!.$$ -/
theorem factorial_pred_mul_cycleProdProb_derangementSet {N : ℕ} (hN : 1 ≤ N) :
    ((N - 1).factorial : ℚ) * cycleProdProb N derangementSet = (-1 : ℚ) ^ (N - 1) *
      ∑ j ∈ Finset.range (N - 1), ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ∑ k ∈ Finset.Ico j N, (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
  have hfac_pred : ((N - 1).factorial : ℚ) * (N : ℚ) = (N.factorial : ℚ) := by
    exact_mod_cast (mul_comm (N - 1).factorial N).trans
      (Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hN))
  have hN1_ne : (N + 1 : ℚ) ≠ 0 := by positivity
  rw [cycleProdProb_eq_alternating_sum hN derangementSet, ← mul_assoc,
    mul_div_assoc', hfac_pred, div_eq_mul_inv (N.factorial : ℚ), mul_right_comm, Finset.mul_sum]
  let g : ℕ → ℚ := fun k ↦ (-1 : ℚ) ^ k * (k.factorial : ℚ)
  have hterm_k : ∀ k ∈ Finset.range (N + 1), (N.factorial : ℚ) *
        ((-1 : ℚ) ^ (N - k) * ((N.choose (N - k) : ℚ))⁻¹ * permProb k derangementSet *
          (permProb (N - k) (posCompl derangementSet) -
            permProbShift (N - k) (posCompl derangementSet))) =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ((-1 : ℚ) ^ (N - 1) * ((N + 1 : ℚ) * g k + (g (k + 1) - g k))) := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch_ne : (N.choose (N - k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le N k)).ne'
    have hfac_ne : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hNk_ne : ((N - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero
    have hchoose_fac : ((N.choose (N - k) : ℚ))⁻¹ =
        ((k.factorial : ℚ) * ((N - k).factorial : ℚ)) / (N.factorial : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ)
        (Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N k))
      rw [Nat.sub_sub_self hkN] at h; push_cast at h
      rw [inv_eq_one_div, div_eq_div_iff hch_ne hfac_ne]; linear_combination h.symm
    have hp_diff : permProb (N - k) (posCompl derangementSet) -
        permProbShift (N - k) (posCompl derangementSet) =
        (1 - ((N - k : ℕ) : ℚ)) / ((N - k).factorial : ℚ) := by
      rw [eq_div_iff hNk_ne]
      rcases eq_or_ne (N - k) 0 with h0 | hne0
      · rw [h0]; simp [permProb_zero, permProbShift_zero]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        rw [hm, permProbShift_succ, permProb_posCompl_derangementSet,
          permProb_posCompl_derangementSet, Nat.factorial_succ]
        have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast; field_simp [hm_ne, hm1_ne]
    have hsign : (-1 : ℚ) ^ (N - k) = -((-1 : ℚ) ^ (N - 1) * (-1 : ℚ) ^ k) := by
      have heq := neg_one_pow_eq_of_even (a := N - k) (b := (N - 1) + k + 1) ⟨N, by omega⟩
      rw [pow_succ, pow_add] at heq; linear_combination heq
    have htelescope : (-1 : ℚ) ^ (N - k) * (k.factorial : ℚ) * (1 - ((N - k : ℕ) : ℚ)) =
        (-1 : ℚ) ^ (N - 1) * ((N + 1 : ℚ) * g k + (g (k + 1) - g k)) := by
      dsimp only [g]; rw [hsign, Nat.cast_sub hkN, Nat.factorial_succ, pow_succ]; push_cast; ring
    have hcancel : (N.factorial : ℚ) * ((-1 : ℚ) ^ (N - k) *
        (((k.factorial : ℚ) * ((N - k).factorial : ℚ)) / (N.factorial : ℚ)) *
        permProb k derangementSet * ((1 - ((N - k : ℕ) : ℚ)) / ((N - k).factorial : ℚ))) =
        permProb k derangementSet *
          ((-1 : ℚ) ^ (N - k) * (k.factorial : ℚ) * (1 - ((N - k : ℕ) : ℚ))) := by
      field_simp [hfac_ne, hNk_ne]
    rw [hchoose_fac, hp_diff, hcancel, htelescope, permProb_derangementSet, Finset.sum_mul]
  rw [Finset.sum_congr rfl hterm_k, sum_range_sum_range_succ]
  have hinner_j : ∀ j ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.Ico j (N + 1), ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ((-1 : ℚ) ^ (N - 1) * ((N + 1 : ℚ) * g k + (g (k + 1) - g k)))) =
      (-1 : ℚ) ^ (N - 1) * (N + 1 : ℚ) *
        (((-1 : ℚ) ^ j / (j.factorial : ℚ)) * (∑ k ∈ Finset.Ico j N, g k) -
          1 / (N + 1 : ℚ)) := fun j hj ↦ by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_Ico_sub g (by omega : j ≤ N + 1)]
    have hsplit_g : ∑ k ∈ Finset.Ico j (N + 1), g k = (∑ k ∈ Finset.Ico j N, g k) + g N := by
      rcases eq_or_lt_of_le hjN with rfl | hjlt
      · simp
      · exact Finset.sum_Ico_succ_top hjlt.le g
    have hgN1 : g (N + 1) = -(N + 1 : ℚ) * g N := by
      dsimp only [g]; rw [pow_succ, Nat.factorial_succ]; push_cast; ring
    rw [hsplit_g, hgN1, show ((-1 : ℚ) ^ j / (j.factorial : ℚ)) * ((-1 : ℚ) ^ (N - 1) *
          ((N + 1 : ℚ) * ((∑ k ∈ Finset.Ico j N, g k) + g N) + (-(N + 1 : ℚ) * g N - g j))) =
        (-1 : ℚ) ^ (N - 1) * ((N + 1 : ℚ) *
          (((-1 : ℚ) ^ j / (j.factorial : ℚ)) * ∑ k ∈ Finset.Ico j N, g k) -
          ((-1 : ℚ) ^ j / (j.factorial : ℚ)) * g j) by ring,
      neg_one_pow_div_factorial_mul_self j]; field_simp [hN1_ne]
  rw [Finset.sum_congr rfl hinner_j, ← Finset.mul_sum, mul_right_comm,
    mul_inv_cancel_right₀ hN1_ne]; congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const (1 / (N + 1 : ℚ)), Finset.card_range,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one_div_cancel hN1_ne, Finset.sum_range_succ,
    Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, show N = (N - 1) + 1 by omega,
    Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.add_sub_cancel,
    neg_one_pow_div_factorial_mul_self (N - 1), add_sub_cancel_right]

/-- Direct algebraic proof via Zhu Shijie's hockey-stick identity that the alternating factorial
double sum for $(N - 1)! q_N(\{2, 3, \dots\})$ equals the inclusion-exclusion sum for $C_N$
($1 \le N$). -/
theorem derangement_double_sum_eq_inclusion_exclusion {N : ℕ} (hN : 1 ≤ N) :
    (-1 : ℚ) ^ (N - 1) * ∑ j ∈ Finset.range (N - 1), ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ∑ k ∈ Finset.Ico j N, (-1 : ℚ) ^ k * (k.factorial : ℚ) =
      (N.factorial : ℚ) *
        (∑ μ ∈ Finset.range N, (-1 : ℚ) ^ μ / (((N - μ : ℕ) : ℚ) * (μ.factorial : ℚ))) +
        (-1 : ℚ) ^ N := by
  have hfull : (-1 : ℚ) ^ (N - 1) * ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ∑ k ∈ Finset.Ico j N, (-1 : ℚ) ^ k * (k.factorial : ℚ) =
      (N.factorial : ℚ) *
        ∑ μ ∈ Finset.range N, (-1 : ℚ) ^ μ / (((N - μ : ℕ) : ℚ) * (μ.factorial : ℚ)) := by
    simp_rw [Finset.mul_sum]; rw [sum_range_sum_Ico_shift]
    have hinner : ∀ m ∈ Finset.range N,
        (∑ j ∈ Finset.range (N - m), (-1 : ℚ) ^ (N - 1) *
          (((-1 : ℚ) ^ j / (j.factorial : ℚ)) * ((-1 : ℚ) ^ (j + m) * ((j + m).factorial : ℚ)))) =
        (-1 : ℚ) ^ (N - 1) * (-1 : ℚ) ^ m * (m.factorial : ℚ) * (N.choose (m + 1) : ℚ) := by
      intro m hm; have hmN : m < N := Finset.mem_range.mp hm
      have hterm : ∀ j : ℕ, (-1 : ℚ) ^ (N - 1) *
          (((-1 : ℚ) ^ j / (j.factorial : ℚ)) * ((-1 : ℚ) ^ (j + m) * ((j + m).factorial : ℚ))) =
          (-1 : ℚ) ^ (N - 1) * (-1 : ℚ) ^ m * (m.factorial : ℚ) * ((j + m).choose m : ℚ) := by
        intro j
        have hj_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hfac : ((j + m).factorial : ℚ) / (j.factorial : ℚ) =
            (m.factorial : ℚ) * ((j + m).choose m : ℚ) := by
          rw [div_eq_iff hj_ne]
          have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_choose_mul_factorial_mul_factorial j m)
          push_cast at h; linear_combination h.symm
        have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (j + m) = (-1 : ℚ) ^ m := by
          rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul j).neg_one_pow, one_mul]
        rw [show (-1 : ℚ) ^ (N - 1) * (((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
              ((-1 : ℚ) ^ (j + m) * ((j + m).factorial : ℚ))) =
            (-1 : ℚ) ^ (N - 1) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (j + m)) *
              (((j + m).factorial : ℚ) / (j.factorial : ℚ)) by ring, hsign, hfac]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum,
        show N - m = (N - 1 - m) + 1 by omega, Nat.sum_range_add_choose,
        show N - 1 - m + m + 1 = N by omega]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_range_reflect _ N]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμN : μ < N := Finset.mem_range.mp hμ
    set m := N - 1 - μ
    have hm1 : m + 1 = N - μ := by omega
    have hsign_μ : (-1 : ℚ) ^ (N - 1) * (-1 : ℚ) ^ m = (-1 : ℚ) ^ μ := by
      rw [← pow_add]; exact neg_one_pow_eq_of_even ⟨N - 1, by omega⟩
    have hμ_fac_ne : (μ.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr μ.factorial_ne_zero
    have hNμ_ne : ((N - μ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose_id : (m.factorial : ℚ) * (N.choose (N - μ) : ℚ) =
        (N.factorial : ℚ) / (((N - μ : ℕ) : ℚ) * (μ.factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hNμ_ne hμ_fac_ne)]
      have h := congrArg (Nat.cast : ℕ → ℚ)
        (Nat.choose_mul_factorial_mul_factorial (Nat.sub_le N μ))
      rw [Nat.sub_sub_self hμN.le, ← hm1, Nat.factorial_succ] at h; push_cast at h
      rw [← hm1]; push_cast; linear_combination h
    rw [hm1, hsign_μ, mul_assoc ((-1 : ℚ) ^ μ), hchoose_id]; ring
  have htop : (-1 : ℚ) ^ (N - 1) * ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ∑ k ∈ Finset.Ico j N, (-1 : ℚ) ^ k * (k.factorial : ℚ) =
      (-1 : ℚ) ^ (N - 1) * ∑ j ∈ Finset.range (N - 1), ((-1 : ℚ) ^ j / (j.factorial : ℚ)) *
        ∑ k ∈ Finset.Ico j N, (-1 : ℚ) ^ k * (k.factorial : ℚ) - (-1 : ℚ) ^ N := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
    rw [show (N - 1) + 1 = N by omega, show Finset.Ico (N - 1) N = {N - 1} by
        rw [← Nat.Ico_succ_singleton, show N - 1 + 1 = N by omega], Finset.sum_singleton,
      neg_one_pow_div_factorial_mul_self (N - 1)]
    have hpowN : (-1 : ℚ) ^ N = -((-1 : ℚ) ^ (N - 1)) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
      ring
    rw [mul_add, mul_one, hpowN]; ring
  rw [htop] at hfull; linarith

/-- For any permutation $p \in \mathfrak{S}_N$, `finRotate N * p` is a derangement if and only if
$p(i) \ne (\mathrm{finRotate}\, N)^{-1}(i)$ for every $i \in \mathrm{Fin}\, N$. -/
theorem finRotate_mul_mem_derangements_iff {N : ℕ} {p : Equiv.Perm (Fin N)} :
    finRotate N * p ∈ derangements (Fin N) ↔ ∀ i : Fin N, p i ≠ (finRotate N)⁻¹ i := by
  change (∀ i : Fin N, (finRotate N * p) i ≠ i) ↔ _
  exact forall_congr' fun i ↦ not_congr (by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← Equiv.eq_symm_apply])

/-- For $N \ge 1$ (`[NeZero N]`), `finRotate N * p` is a derangement if and only if
$p(i) \ne i - 1$ in `Fin N` (modulo $N$) for every $i \in \mathrm{Fin}\, N$. -/
theorem finRotate_mul_mem_derangements_iff_sub_one {N : ℕ} [NeZero N] {p : Equiv.Perm (Fin N)} :
    finRotate N * p ∈ derangements (Fin N) ↔ ∀ i : Fin N, p i ≠ i - 1 := by
  rw [finRotate_mul_mem_derangements_iff]
  exact forall_congr' fun i ↦ by rw [Equiv.Perm.inv_def, finRotate_symm_apply]

/-- The finite set of shift-avoiding maximal cycles $p \in \mathcal{C}_N$ whose product
`finRotate N * p` with $(1\, 2\, \dots\, N)$ is a derangement. -/
noncomputable def shiftAvoidingCycles (N : ℕ) : Finset (Equiv.Perm (Fin N)) := by
  classical exact (fullCycles N).filter fun p ↦ finRotate N * p ∈ derangements (Fin N)

/-- Definitional unfolding of `Papers.arxiv_2407_10024.shiftAvoidingCycles`. -/
theorem shiftAvoidingCycles_def (N : ℕ) :
    shiftAvoidingCycles N =
      @Finset.filter _ (fun p ↦ finRotate N * p ∈ derangements (Fin N)) (Classical.decPred _)
        (fullCycles N) := (rfl)

/-- Membership characterization of `Papers.arxiv_2407_10024.shiftAvoidingCycles`. -/
@[simp, grind =]
theorem mem_shiftAvoidingCycles_iff {N : ℕ} {p : Equiv.Perm (Fin N)} :
    p ∈ shiftAvoidingCycles N ↔ p ∈ fullCycles N ∧ finRotate N * p ∈ derangements (Fin N) := by
  simp [shiftAvoidingCycles_def]

/-- Characterization of `shiftAvoidingCycles N` by $p(i) \ne (\mathrm{finRotate}\, N)^{-1}(i)$. -/
theorem mem_shiftAvoidingCycles_iff_ne_inv_finRotate {N : ℕ} {p : Equiv.Perm (Fin N)} :
    p ∈ shiftAvoidingCycles N ↔ p ∈ fullCycles N ∧ ∀ i : Fin N, p i ≠ (finRotate N)⁻¹ i := by
  rw [mem_shiftAvoidingCycles_iff, finRotate_mul_mem_derangements_iff]

/-- Modular characterization of `shiftAvoidingCycles N` ($N \ge 1$): $p \in \mathcal{C}_N$ and
$p(i) \ne i - 1 \pmod{N}$ for every $i \in \mathrm{Fin}\, N$. -/
theorem mem_shiftAvoidingCycles_iff_ne_sub_one {N : ℕ} [NeZero N] {p : Equiv.Perm (Fin N)} :
    p ∈ shiftAvoidingCycles N ↔ p ∈ fullCycles N ∧ ∀ i : Fin N, p i ≠ i - 1 := by
  rw [mem_shiftAvoidingCycles_iff, finRotate_mul_mem_derangements_iff_sub_one]

/-- The count $C_N = |\text{`shiftAvoidingCycles N`}|$ of maximal $N$-cycles $p$ such that
$(1\, 2\, \dots\, N) p$ is a derangement. -/
noncomputable def shiftAvoidingCycleCount (N : ℕ) : ℕ := (shiftAvoidingCycles N).card

/-- Definitional unfolding of `Papers.arxiv_2407_10024.shiftAvoidingCycleCount`. -/
theorem shiftAvoidingCycleCount_def (N : ℕ) :
    shiftAvoidingCycleCount N = (shiftAvoidingCycles N).card := (rfl)

/-- Combinatorial identity $(N - 1)! \, q_N(\{2, 3, \dots\}) = C_N$ ($1 \le N$). -/
theorem factorial_pred_mul_cycleProdProb_derangementSet_eq_shiftAvoidingCycleCount {N : ℕ}
    (hN : 1 ≤ N) :
    ((N - 1).factorial : ℚ) * cycleProdProb N derangementSet =
      (shiftAvoidingCycleCount N : ℚ) := by
  rw [factorial_pred_mul_cycleProdProb_eq_card_finRotate hN derangementSet,
    shiftAvoidingCycleCount_def]
  congr 2; ext p
  rw [Finset.mem_filter, mem_shiftAvoidingCycles_iff, mem_aPermFinset_iff,
    isAPerm_derangementSet_iff]

/-- Inclusion-exclusion formula for the number $C_N$ of shift-avoiding maximal cycles ($1 \le N$):
$$C_N = N! \sum_{\mu = 0}^{N - 1} \frac{(-1)^\mu}{(N - \mu) \, \mu!} + (-1)^N.$$ -/
theorem shiftAvoidingCycleCount_eq_inclusion_exclusion {N : ℕ} (hN : 1 ≤ N) :
    (shiftAvoidingCycleCount N : ℚ) = (N.factorial : ℚ) *
      (∑ μ ∈ Finset.range N, (-1 : ℚ) ^ μ / (((N - μ : ℕ) : ℚ) * (μ.factorial : ℚ))) +
      (-1 : ℚ) ^ N := by
  rw [← factorial_pred_mul_cycleProdProb_derangementSet_eq_shiftAvoidingCycleCount hN,
    factorial_pred_mul_cycleProdProb_derangementSet hN,
    derangement_double_sum_eq_inclusion_exclusion hN]

/-! ### 2. Small-degree benchmarks ($N = 1, 2, 3, 4, 5$) -/

/-- Sanity benchmarks at $N = 1, 2, 3, 4, 5$ for `cycleProdProb` on `evenPos`, `oddPos`, `divPos`,
and `derangementSet`, and for `shiftAvoidingCycleCount`. -/
theorem small_degree_cycleProdProb_benchmarks :
    cycleProdProb 2 evenPos = 0 ∧ cycleProdProb 3 evenPos = 0 ∧ cycleProdProb 4 evenPos = 1 / 6 ∧
    cycleProdProb 3 (divPos 2) = 0 ∧ cycleProdProb 3 (divPos 3) = 1 / 2 ∧
    cycleProdProb 2 oddPos = 1 ∧ cycleProdProb 3 oddPos = 1 ∧ cycleProdProb 4 oddPos = 5 / 6 ∧
    cycleProdProb 2 derangementSet = 0 ∧ cycleProdProb 3 derangementSet = 1 / 2 ∧
    cycleProdProb 4 derangementSet = 1 / 6 ∧ shiftAvoidingCycleCount 1 = 0 ∧
    shiftAvoidingCycleCount 2 = 0 ∧ shiftAvoidingCycleCount 3 = 1 ∧
    shiftAvoidingCycleCount 4 = 1 ∧ shiftAvoidingCycleCount 5 = 8 := by
  have he3 : cycleProdProb 3 evenPos = 0 := cycleProdProb_evenPos_of_odd (by decide)
  have hC {N c : ℕ} (hN : 1 ≤ N)
      (h : (N.factorial : ℚ) *
          (∑ μ ∈ Finset.range N, (-1 : ℚ) ^ μ / (((N - μ : ℕ) : ℚ) * (μ.factorial : ℚ))) +
        (-1 : ℚ) ^ N = c) : shiftAvoidingCycleCount N = c := by
    exact_mod_cast (shiftAvoidingCycleCount_eq_inclusion_exclusion hN).trans h
  have hD (N : ℕ) (hN : 1 ≤ N) :=
    factorial_pred_mul_cycleProdProb_derangementSet_eq_shiftAvoidingCycleCount hN
  have hc1 : shiftAvoidingCycleCount 1 = 0 :=
    hC (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc2 : shiftAvoidingCycleCount 2 = 0 :=
    hC (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc3 : shiftAvoidingCycleCount 3 = 1 :=
    hC (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc4 : shiftAvoidingCycleCount 4 = 1 :=
    hC (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hc5 : shiftAvoidingCycleCount 5 = 8 :=
    hC (by decide) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  refine ⟨?_, he3, ?_, by rw [divPos_two, he3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc1, hc2, hc3, hc4, hc5⟩
  · rw [cycleProdProb_evenPos_of_even_antidiagonal (by decide) even_two,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, Nat.choose]
  · rw [cycleProdProb_evenPos_of_even_antidiagonal (by decide) (by decide),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, Nat.choose]
  · rw [cycleProdProb_divPos_of_dvd (by decide) (by decide) (dvd_refl 3),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, Finset.Ico_self, Nat.factorial, Nat.choose]
  · rw [cycleProdProb_oddPos_of_even (by decide) even_two]
    simp only [Nat.reduceDiv, Nat.sub_self, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, Nat.choose]
  · rw [cycleProdProb_oddPos_of_odd (by decide)]
    simp only [Nat.reduceSub, Nat.reduceDiv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, Nat.choose]
  · rw [cycleProdProb_oddPos_of_even (by decide) (by decide)]
    simp only [Nat.reduceSub, Nat.reduceDiv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, Nat.choose]
  · have h := hD 2 (by decide); rw [hc2] at h; norm_num [Nat.factorial] at h; exact h
  · have h := hD 3 (by decide); rw [hc3] at h; norm_num [Nat.factorial] at h; linarith
  · have h := hD 4 (by decide); rw [hc4] at h; norm_num [Nat.factorial] at h; linarith

end Papers.arxiv_2407_10024

end
