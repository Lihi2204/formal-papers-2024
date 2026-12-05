module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "High order congruences for
   $M$-ary partitions", arXiv:2403.04495, https://arxiv.org/abs/2403.04495. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04495.Partitions
public import Papers.arxiv_2403_04495.BinomialOperators
public import Papers.arxiv_2403_04495.AuxiliarySeries

/-!
# Generating-Series Factorization and Main High-Order Congruences for $M$-ary Partitions

This module formalizes Section 3 and the main congruence theorem of Błażej Żmija,
*High order congruences for $M$-ary partitions* (`arXiv:2403.04495v1`), in namespace
`Papers.arxiv_2403_04495` under standard Lean axioms.

## Main declarations

- `maryStepSeries_eq_auxHSeries_mul_maryGenSeries`: the generating-series factorization
  $$\sum_{n=1}^\infty p_M(m_1 \cdots m_r n - 1) X^n = H_{(m_2, \dots, m_r)}(X) F_r(X)$$
  for $r \ge 1$ (and in particular $r \ge 2$), together with its $L$-truncated analogue
  `finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries` for $1 \le r \le L$.
- `prod_lcmGcdQuot_dvd_maryPartitionCount`, `maryPartitionCount_modEq_zero`: the main theorem
  (infinite admissible sequences $M$), showing
  $$p_M(m_1 m_2 \cdots m_r n - 1) \equiv 0
    \pmod{\prod_{t=2}^r \mathcal{M}(m_t, t - 1)}$$
  for all positive integers $n$ and $r$.
- `prod_lcmGcdQuot_dvd_finiteMaryPartitionCount`, `finiteMaryPartitionCount_modEq_zero`: the
  finite-sequence version of the main theorem for $L$-truncated admissible sequences $M$ and
  $1 \le r \le L$.
- `pow_div_c_dvd_mAryPartitionCount`, `mAryPartitionCount_modEq_zero_of_const`: specialization to
  ordinary $m$-ary partitions $b_m(m^{r+1} n - m) \equiv 0 \pmod{m^r / c_r}$ at $\sigma = 0$,
  where $c_r = 1$ for odd $m$ and $c_r = 2^{r-1}$ for even $m$.
- `mainCongruence_nonvacuity_witness`: explicit non-vacuity and numerical verification of the main
  congruence on concrete admissible sequences.

## Source correspondence

- Equation (2) (`HCongEquHF`, Section 3, lines 620–639):
  `maryStepSeries_eq_auxHSeries_mul_maryGenSeries`,
  `finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries`.
- `HCongMainThm` (Section 1, lines 244–249; proved in Section 3, lines 618–640):
  `prod_lcmGcdQuot_dvd_maryPartitionCount`, `maryPartitionCount_modEq_zero`,
  `prod_lcmGcdQuot_dvd_finiteMaryPartitionCount`, `finiteMaryPartitionCount_modEq_zero`.
- Equation `\eqref{eqbm}` ($\sigma = 0$ specialization, Section 1, lines 135, 178–188):
  `pow_div_c_dvd_mAryPartitionCount`, `mAryPartitionCount_modEq_zero_of_const`.

## Formalization Notes

None for the results formalized in this module. (See `Papers.arxiv_2403_04495.Corollaries`
and `README.md#formalization-notes` for statement discrepancies in the corollaries of
Section 1.)
-/

public section

namespace Papers.arxiv_2403_04495

open Finset PowerSeries

/-! ### 1. Generating-series factorization (Equation (2)) -/

private lemma maryPart_one_of_zero_eq_one {M : ℕ → ℕ} (h0 : M 0 = 1) :
    maryPart M 1 = M 1 := by
  rw [maryPart_succ, maryPart_zero, h0, one_mul]

private lemma list_Ico_map_append_succ (M : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (List.Ico 2 (r + 1)).map M ++ [M (r + 1)] = (List.Ico 2 (r + 2)).map M := by
  have h2 : 2 ≤ r + 1 := Nat.succ_le_succ hr
  rw [show r + 2 = (r + 1) + 1 by ring, List.Ico.succ_top h2, List.map_append, List.map_singleton]

private lemma atkinU_mk_step_eq (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (P : ℕ) :
    atkinU ℤ m (PowerSeries.mk fun n ↦ if n = 0 then 0 else (f (P * n - 1) : ℤ)) =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (f (P * m * n - 1) : ℤ) := by
  have hm0 : m ≠ 0 := by omega
  ext (_ | n)
  · simp
  · have hmn : m * (n + 1) ≠ 0 := Nat.mul_ne_zero hm0 (Nat.succ_ne_zero n)
    simp [coeff_atkinU, hmn, mul_assoc]

private lemma one_sub_X_mul_invOneSubPow_one :
    (PowerSeries.invOneSubPow ℤ 1).val * (1 - PowerSeries.X : ℤ⟦X⟧) = 1 := by
  have h := (PowerSeries.invOneSubPow ℤ 1).val_inv
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h

private lemma finiteMaryGenSeries_mk_sub_one_eq {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) (hL : 1 ≤ L) :
    PowerSeries.mk (fun n ↦
        if n = 0 then 0 else (finiteMaryPartitionCount M L (M 1 * n - 1) : ℤ)) =
      auxHSeries ℤ [] * finiteMaryGenSeries (maryShift M 1) (L - 1) := by
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  subst hL'
  have hS :
      (1 - PowerSeries.X) *
          PowerSeries.mk (fun n ↦
            if n = 0 then 0
            else (finiteMaryPartitionCount M (L' + 1) (M 1 * (n - 1)) : ℤ)) =
        PowerSeries.X * finiteMaryGenSeries (maryShift M 1) L' := by
    ext (_ | _ | n)
    · simp
    · simp [sub_mul, finiteMaryPartitionCount_zero]
    · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_finiteMaryGenSeries]
      simpa using natCast_finiteMaryPartitionCount_succ_mul_sub hM (Nat.le_add_left 1 n)
  have hmk :
      PowerSeries.mk (fun n ↦
          if n = 0 then 0 else (finiteMaryPartitionCount M (L' + 1) (M 1 * n - 1) : ℤ)) =
        PowerSeries.mk (fun n ↦
          if n = 0 then 0
          else (finiteMaryPartitionCount M (L' + 1) (M 1 * (n - 1)) : ℤ)) := by
    ext (_ | n)
    · simp
    · simp [finiteMaryPartitionCount_succ_mul_sub_one hM (Nat.le_add_left 1 n)]
  have hmul := congrArg ((PowerSeries.invOneSubPow ℤ 1).val * ·) hS
  rw [← mul_assoc, one_sub_X_mul_invOneSubPow_one, one_mul] at hmul
  rw [hmk, hmul, Nat.add_sub_cancel, auxHSeries_nil, binomialPoleSeries_def]
  ring

private lemma maryStepSeries_eq_auxHSeries_mul_maryGenSeries_aux {M : ℕ → ℕ} (hM : IsMarySeq M) :
    ∀ r' : ℕ,
      PowerSeries.mk (fun n ↦
          if n = 0 then 0
          else (maryPartitionCount M (maryPart M (r' + 1) * n - 1) : ℤ)) =
        auxHSeries ℤ ((List.Ico 2 ((r' + 1) + 1)).map M) * maryGenSeries (maryShift M (r' + 1))
  | 0 => by
    rw [zero_add, show List.Ico 2 (1 + 1) = [] by rfl, List.map_nil, auxHSeries_nil,
      binomialPoleSeries_def, maryPart_one_of_zero_eq_one hM.zero_eq_one,
      mk_maryPartitionCount_mul_sub_one_eq hM]
  | r' + 1 => by
    have ih := maryStepSeries_eq_auxHSeries_mul_maryGenSeries_aux hM r'
    have hm_pos : 1 ≤ M (r' + 2) := by
      have := hM.two_le (by omega : 1 ≤ r' + 2)
      omega
    have hm_ne : M (r' + 2) ≠ 0 := hM.ne_zero (r' + 2)
    have hU := congrArg (atkinU ℤ (M (r' + 2))) ih
    rw [atkinU_mk_step_eq _ hm_pos, ← maryPart_succ M (r' + 1)] at hU
    rw [hU]
    have hgen := maryGenSeries_eq_invOneSubPow_mul_expand (hM.maryShift (r' + 1))
    have hm_shift : maryShift M (r' + 1) 1 = M (r' + 2) := by
      simp [Nat.add_assoc]
    have hshift2 : maryShift (maryShift M (r' + 1)) 1 = maryShift M (r' + 2) := by
      rw [maryShift_maryShift]
    rw [hgen]
    have hexp_eq :
        auxHSeries ℤ ((List.Ico 2 (r' + 2)).map M) *
            ((PowerSeries.invOneSubPow ℤ 1).val *
              PowerSeries.expand (maryShift M (r' + 1) 1)
                ((hM.maryShift (r' + 1)).ne_zero 1)
                (maryGenSeries (maryShift (maryShift M (r' + 1)) 1))) =
          ((PowerSeries.invOneSubPow ℤ 1).val *
              auxHSeries ℤ ((List.Ico 2 (r' + 2)).map M)) *
            PowerSeries.expand (M (r' + 2)) hm_ne (maryGenSeries (maryShift M (r' + 2))) := by
      simp only [hm_shift, hshift2]
      ring
    rw [hexp_eq, atkinU_mul_expand hm_ne, ← auxHSeries_concat,
      list_Ico_map_append_succ M (Nat.add_one_pos r')]

/-- Infinite generating-series factorization (Equation (2)): for an admissible $M$-sequence $M$
and every $r \ge 1$ (in particular $r \ge 2$),
$$\sum_{n=1}^\infty p_M(m_1 \cdots m_r n - 1) X^n =
  H_{(m_2, \dots, m_r)}(X) F_{(1, m_{r+1}, m_{r+2}, \dots)}(X).$$ -/
theorem maryStepSeries_eq_auxHSeries_mul_maryGenSeries {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.mk (fun n ↦
        if n = 0 then 0
        else (maryPartitionCount M ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) : ℤ)) =
      auxHSeries ℤ ((List.Ico 2 (r + 1)).map M) * maryGenSeries (maryShift M r) := by
  have hpart : ∏ t ∈ Finset.Icc 1 r, M t = maryPart M r :=
    (maryPart_eq_prod_Icc_of_zero_eq_one hM.zero_eq_one r).symm
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [hpart]
  exact maryStepSeries_eq_auxHSeries_mul_maryGenSeries_aux hM r'

private lemma finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries_aux
    {L : ℕ} {M : ℕ → ℕ} (hM : IsFiniteMarySeq L M) :
    ∀ r' : ℕ, r' + 1 ≤ L →
      PowerSeries.mk (fun n ↦
          if n = 0 then 0
          else (finiteMaryPartitionCount M L (maryPart M (r' + 1) * n - 1) : ℤ)) =
        auxHSeries ℤ ((List.Ico 2 ((r' + 1) + 1)).map M) *
          finiteMaryGenSeries (maryShift M (r' + 1)) (L - (r' + 1))
  | 0, hL => by
    rw [zero_add, show List.Ico 2 (1 + 1) = [] by rfl, List.map_nil,
      maryPart_one_of_zero_eq_one hM.zero_eq_one]
    exact finiteMaryGenSeries_mk_sub_one_eq hM hL
  | r' + 1, hL => by
    have ih := finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries_aux hM r' (by omega)
    have hr2L : r' + 2 ≤ L := hL
    have hm_pos : 1 ≤ M (r' + 2) := by
      have := hM.two_le (by omega : 1 ≤ r' + 2) hr2L
      omega
    have hm_ne : M (r' + 2) ≠ 0 := hM.ne_zero hr2L
    have hU := congrArg (atkinU ℤ (M (r' + 2))) ih
    rw [atkinU_mk_step_eq _ hm_pos, ← maryPart_succ M (r' + 1)] at hU
    rw [hU]
    have hL_split : L - (r' + 1) = (L - (r' + 2)) + 1 := by omega
    have hadd_eq : (r' + 1) + ((L - (r' + 2)) + 1) = L := by omega
    have hM_shift : IsFiniteMarySeq ((L - (r' + 2)) + 1) (maryShift M (r' + 1)) :=
      (hM.mono (le_of_eq hadd_eq)).maryShift
    have hgen := finiteMaryGenSeries_succ hM_shift
    have hm_shift : maryShift M (r' + 1) 1 = M (r' + 2) := by
      simp [Nat.add_assoc]
    have hshift2 : maryShift (maryShift M (r' + 1)) 1 = maryShift M (r' + 2) := by
      rw [maryShift_maryShift]
    rw [hL_split, hgen]
    have hexp_eq :
        auxHSeries ℤ ((List.Ico 2 (r' + 2)).map M) *
            ((PowerSeries.invOneSubPow ℤ 1).val *
              PowerSeries.expand (maryShift M (r' + 1) 1)
                (hM_shift.ne_zero (Nat.le_add_left 1 (L - (r' + 2))))
                (finiteMaryGenSeries (maryShift (maryShift M (r' + 1)) 1) (L - (r' + 2)))) =
          ((PowerSeries.invOneSubPow ℤ 1).val *
              auxHSeries ℤ ((List.Ico 2 (r' + 2)).map M)) *
            PowerSeries.expand (M (r' + 2)) hm_ne
              (finiteMaryGenSeries (maryShift M (r' + 2)) (L - (r' + 2))) := by
      simp only [hm_shift, hshift2]
      ring
    rw [hexp_eq, atkinU_mul_expand hm_ne, ← auxHSeries_concat,
      list_Ico_map_append_succ M (Nat.add_one_pos r')]

/-- Finite ($L$-truncated) generating-series factorization (Equation (2)): for an $L$-truncated
admissible $M$-sequence $M$ and $1 \le r \le L$,
$$\sum_{n=1}^\infty p_{M, L}(m_1 \cdots m_r n - 1) X^n =
  H_{(m_2, \dots, m_r)}(X) F_{M_r, L - r}(X).$$ -/
theorem finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) {r : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) :
    PowerSeries.mk (fun n ↦
        if n = 0 then 0
        else (finiteMaryPartitionCount M L ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) : ℤ)) =
      auxHSeries ℤ ((List.Ico 2 (r + 1)).map M) *
        finiteMaryGenSeries (maryShift M r) (L - r) := by
  have hpart : ∏ t ∈ Finset.Icc 1 r, M t = maryPart M r :=
    (maryPart_eq_prod_Icc_of_zero_eq_one hM.zero_eq_one r).symm
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [hpart]
  exact finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries_aux hM r' hrL

/-! ### 2. Main congruence theorem (Theorem 1.3) -/

private lemma prod_lcmGcdQuot_Ico_two_eq {M : ℕ → ℕ} (r : ℕ) :
    ∏ t ∈ Finset.Icc 2 r, (lcmGcdQuot (M t) (t - 1) : ℤ) =
      ∏ t ∈ Finset.Icc 2 r, (lcmGcdQuot (M t) (t + 1 - 2) : ℤ) := by
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
  rw [show t + 1 - 2 = t - 1 by omega]

/-- Main high-order congruence for infinite admissible $M$-sequences: for every $r \ge 1$ and
$n \ge 1$,
$$\prod_{t=2}^r \mathcal{M}(m_t, t - 1) \;\middle|\; p_M(m_1 m_2 \cdots m_r n - 1).$$ -/
theorem prod_lcmGcdQuot_dvd_maryPartitionCount {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (∏ t ∈ Finset.Icc 2 r, lcmGcdQuot (M t) (t - 1)) ∣
      maryPartitionCount M ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp
  · have hfac := congrArg (PowerSeries.coeff n)
      (maryStepSeries_eq_auxHSeries_mul_maryGenSeries hM hr)
    have hn0 : n ≠ 0 := by omega
    rw [PowerSeries.coeff_mk, ite_eq_right hn0, PowerSeries.coeff_mul] at hfac
    have hm_pos : ∀ j ∈ Finset.Icc 2 r, 1 ≤ M j := fun j hj ↦ by
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have := hM.two_le hj1
      omega
    have hdvd_z :
        (∏ t ∈ Finset.Icc 2 r, (lcmGcdQuot (M t) (t - 1) : ℤ)) ∣
          (maryPartitionCount M ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) : ℤ) := by
      rw [hfac, prod_lcmGcdQuot_Ico_two_eq]
      refine Finset.dvd_sum fun p _ ↦ dvd_mul_of_dvd_left ?_ _
      exact prod_lcmGcdQuot_dvd_coeff_auxHSeries_Ico hm_pos p.1
    rw [← Nat.cast_prod] at hdvd_z
    exact Int.ofNat_dvd.mp hdvd_z

/-- Congruence form of `prod_lcmGcdQuot_dvd_maryPartitionCount`:
$$p_M(m_1 m_2 \cdots m_r n - 1) \equiv 0
  \pmod{\prod_{t=2}^r \mathcal{M}(m_t, t - 1)}.$$ -/
theorem maryPartitionCount_modEq_zero {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    maryPartitionCount M ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) ≡ 0
      [MOD ∏ t ∈ Finset.Icc 2 r, lcmGcdQuot (M t) (t - 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (prod_lcmGcdQuot_dvd_maryPartitionCount hM hr hn)

/-- Prefix-product formulation of the main congruence for infinite admissible $M$-sequences:
for all $r \ge 1$ and $n \ge 1$,
$p_M(M_r n - 1) \equiv 0 \pmod{\prod_{t=2}^r \mathcal{M}(m_t, t - 1)}$. -/
theorem maryPartitionCount_maryPart_modEq_zero {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    maryPartitionCount M (maryPart M r * n - 1) ≡ 0
      [MOD ∏ t ∈ Finset.Icc 2 r, lcmGcdQuot (M t) (t - 1)] := by
  rw [maryPart_eq_prod_Icc_of_zero_eq_one hM.zero_eq_one r]
  exact maryPartitionCount_modEq_zero hM hr hn

/-- Main high-order congruence for finite ($L$-truncated) admissible $M$-sequences: for every
$1 \le r \le L$ and $n \ge 1$,
$$\prod_{t=2}^r \mathcal{M}(m_t, t - 1) \;\middle|\;
  p_{M, L}(m_1 m_2 \cdots m_r n - 1).$$ -/
theorem prod_lcmGcdQuot_dvd_finiteMaryPartitionCount {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) {r n : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (hn : 1 ≤ n) :
    (∏ t ∈ Finset.Icc 2 r, lcmGcdQuot (M t) (t - 1)) ∣
      finiteMaryPartitionCount M L ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp
  · have hfac := congrArg (PowerSeries.coeff n)
      (finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries hM hr hrL)
    have hn0 : n ≠ 0 := by omega
    rw [PowerSeries.coeff_mk, ite_eq_right hn0, PowerSeries.coeff_mul] at hfac
    have hm_pos : ∀ j ∈ Finset.Icc 2 r, 1 ≤ M j := fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      have := hM.two_le (by omega) (hj'.2.trans hrL)
      omega
    have hdvd_z :
        (∏ t ∈ Finset.Icc 2 r, (lcmGcdQuot (M t) (t - 1) : ℤ)) ∣
          (finiteMaryPartitionCount M L ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) : ℤ) := by
      rw [hfac, prod_lcmGcdQuot_Ico_two_eq]
      refine Finset.dvd_sum fun p _ ↦ dvd_mul_of_dvd_left ?_ _
      exact prod_lcmGcdQuot_dvd_coeff_auxHSeries_Ico hm_pos p.1
    rw [← Nat.cast_prod] at hdvd_z
    exact Int.ofNat_dvd.mp hdvd_z

/-- Congruence form of `prod_lcmGcdQuot_dvd_finiteMaryPartitionCount`: for $1 \le r \le L$ and
$n \ge 1$,
$$p_{M, L}(m_1 m_2 \cdots m_r n - 1) \equiv 0
  \pmod{\prod_{t=2}^r \mathcal{M}(m_t, t - 1)}.$$ -/
theorem finiteMaryPartitionCount_modEq_zero {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) {r n : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (hn : 1 ≤ n) :
    finiteMaryPartitionCount M L ((∏ t ∈ Finset.Icc 1 r, M t) * n - 1) ≡ 0
      [MOD ∏ t ∈ Finset.Icc 2 r, lcmGcdQuot (M t) (t - 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (prod_lcmGcdQuot_dvd_finiteMaryPartitionCount hM hr hrL hn)

/-! ### 3. Andrews–Gupta–Rødseth–Sellers specialization at $\sigma = 0$ -/

private lemma gcd_two_eq_ite_odd (m : ℕ) : Nat.gcd m 2 = if Odd m then 1 else 2 := by
  split_ifs with hodd
  · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd_nat).symm.gcd_eq_one
  · exact Nat.gcd_eq_right (Nat.not_odd_iff_even.mp hodd).two_dvd

private lemma list_Ico_map_constMarySeq (m r : ℕ) :
    (List.Ico 2 (r + 2)).map (constMarySeq m) = List.replicate r m := by
  refine List.ext_getElem (by simp [List.Ico.length]) fun k hk1 hk2 ↦ ?_
  have hkr : k < r := by simpa using hk2
  have hIco : List.Ico 2 (r + 2) = (List.Ico 0 r).map (2 + ·) := by
    rw [List.Ico.map_add, zero_add]
  have hk_len : k < (List.Ico 2 (r + 2)).length := by simpa [List.Ico.length] using hkr
  rw [List.getElem_map, List.getElem_replicate]
  have hget : (List.Ico 2 (r + 2))[k]'hk_len = 2 + k := by
    simp only [hIco, List.getElem_map, List.Ico.zero_bot, List.getElem_range]
  rw [hget, show 2 + k = (k + 1) + 1 by ring, constMarySeq_succ]

/-- Specialization of the main generating-series factorization to ordinary $m$-ary partitions
($M = (1, m, m, \dots)$), proving the Andrews–Gupta–Rødseth–Sellers divisibility at $\sigma = 0$:
$m^r / c_r \mid b_m(m^{r+1} n - m)$ where $c_r = 1$ for odd $m$ and $c_r = 2^{r-1}$ for even $m$. -/
theorem pow_div_c_dvd_mAryPartitionCount {m : ℕ} (hm : 2 ≤ m) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    m ^ r / (if Odd m then 1 else 2 ^ (r - 1)) ∣ mAryPartitionCount m (m ^ (r + 1) * n - m) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  · have hM := isMarySeq_constMarySeq hm
    have hfac := congrArg (PowerSeries.coeff n)
      (maryStepSeries_eq_auxHSeries_mul_maryGenSeries hM (r := r + 1) (by omega))
    have hn0 : n ≠ 0 := by omega
    have hprod : ∏ t ∈ Finset.Icc 1 (r + 1), constMarySeq m t = m ^ (r + 1) := by
      rw [← maryPart_eq_prod_Icc_of_zero_eq_one hM.zero_eq_one, maryPart_constMarySeq]
    rw [PowerSeries.coeff_mk, ite_eq_right hn0, hprod, list_Ico_map_constMarySeq,
      PowerSeries.coeff_mul] at hfac
    have hc_eq : (Nat.gcd m 2) ^ (r - 1) = if Odd m then 1 else 2 ^ (r - 1) := by
      rw [gcd_two_eq_ite_odd]
      split_ifs <;> simp
    have hdvd_z :
        ((m ^ r / (if Odd m then 1 else 2 ^ (r - 1)) : ℕ) : ℤ) ∣
          (maryPartitionCount (constMarySeq m) (m ^ (r + 1) * n - 1) : ℤ) := by
      rw [hfac, ← hc_eq]
      refine Finset.dvd_sum fun p _ ↦ dvd_mul_of_dvd_left ?_ _
      exact pow_div_gcd_two_pow_dvd_coeff_auxHSeries_replicate hr (by omega) p.1
    have hdvd_nat := Int.ofNat_dvd.mp hdvd_z
    have hk : 1 ≤ m ^ r * n := Nat.mul_pos (pow_pos (by omega) r) hn
    have hshift :
        maryPartitionCount (constMarySeq m) (m ^ (r + 1) * n - 1) =
          mAryPartitionCount m (m ^ (r + 1) * n - m) := by
      have hm1 : m ^ (r + 1) * n = m * (m ^ r * n) := by rw [pow_succ']; ring
      have hmm : m ^ (r + 1) * n - m = m * (m ^ r * n - 1) := by
        rw [hm1, Nat.mul_sub_left_distrib, mul_one]
      rw [mAryPartitionCount_def, hmm, hm1]
      simpa [constMarySeq_succ] using maryPartitionCount_mul_sub_one hM hk
    rwa [hshift] at hdvd_nat

/-- Congruence form of the Andrews–Gupta–Rødseth–Sellers specialization at $\sigma = 0$:
$$b_m(m^{r+1} n - m) \equiv 0 \pmod{m^r / c_r},$$
where $c_r = 1$ for odd $m$ and $c_r = 2^{r-1}$ for even $m$. -/
theorem mAryPartitionCount_modEq_zero_of_const {m : ℕ} (hm : 2 ≤ m) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    mAryPartitionCount m (m ^ (r + 1) * n - m) ≡ 0
      [MOD m ^ r / (if Odd m then 1 else 2 ^ (r - 1))] :=
  Nat.modEq_zero_iff_dvd.mpr (pow_div_c_dvd_mAryPartitionCount hm r hn)

/-! ### 4. Joint non-vacuity and concrete verification -/

/-- Joint non-vacuity witness: `factorialMarySeq` and `constMarySeq 5` satisfy `IsMarySeq` and
`IsFiniteMarySeq`, and the main congruence yields concrete nontrivial divisibilities
$30 \mid p_{(1,2,3,4,5,\dots)}(119)$ ($r = 4, n = 1$) and $5 \mid b_5(20)$ ($r = 1, n = 1$). -/
theorem mainCongruence_nonvacuity_witness :
    IsMarySeq factorialMarySeq ∧
      IsFiniteMarySeq 4 factorialMarySeq ∧
      (∏ t ∈ Finset.Icc 2 4, lcmGcdQuot (factorialMarySeq t) (t - 1)) = 30 ∧
      30 ∣ maryPartitionCount factorialMarySeq
        ((∏ t ∈ Finset.Icc 1 4, factorialMarySeq t) * 1 - 1) ∧
      IsMarySeq (constMarySeq 5) ∧
      5 ∣ mAryPartitionCount 5 (5 ^ (1 + 1) * 1 - 5) := by
  have hmod : (∏ t ∈ Finset.Icc 2 4, lcmGcdQuot (factorialMarySeq t) (t - 1)) = 30 := by
    have hIcc : (Finset.Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide : 3 ≠ 4)]
    simp [factorialMarySeq_apply, lcmGcdQuot_two_right, lcmGcdQuot_three_right]
  have hdvd30 :
      30 ∣ maryPartitionCount factorialMarySeq
          ((∏ t ∈ Finset.Icc 1 4, factorialMarySeq t) * 1 - 1) := by
    rw [← hmod]
    exact prod_lcmGcdQuot_dvd_maryPartitionCount isMarySeq_factorialMarySeq
      (by decide : 1 ≤ 4) (by decide : 1 ≤ 1)
  have hdvd5 : 5 ∣ mAryPartitionCount 5 (5 ^ (1 + 1) * 1 - 5) := by
    have h := pow_div_c_dvd_mAryPartitionCount (m := 5) (by decide) 1 (by decide : 1 ≤ 1)
    simpa using h
  exact ⟨isMarySeq_factorialMarySeq, isMarySeq_factorialMarySeq.isFiniteMarySeq 4,
    hmod, hdvd30, isMarySeq_constMarySeq (by decide), hdvd5⟩

end Papers.arxiv_2403_04495
