module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.EntropyFullCoupling

/-!
# Full-Chain Mixing Time and Finite-Sample Error of `entEstMachine` (`lem:sample_comp`)

Establishes the full-chain mixing-time bound for the composite entropy estimation machine
`entEstMachine` (`alg:ent_est`) via a 5-region Lyapunov potential `entBlockPotential` for the
coalescent Markovian coupling `entFullCoupling` (`EntropyFullCoupling`):

- `expectedCoalescence (entFullCoupling ...) s₁ s₂ ≤ 20 * n^c * S_b * log₂ S_b`
  (`expectedCoalescence_entFullCoupling_le`);
- `(entEstMachine ...).mixingTime (entStationary ...) (1 / 4) ≤ 80 * n^c * S_b * log₂ S_b`
  (`entEstMachine_mixingTime_quarter_le`);
- `(entEstMachine ...).mixingTime (entStationary ...) δ ≤ ⌈log₂(1/δ)⌉ * ⌊80 n^c S_b log₂ S_b⌋`
  (`entEstMachine_mixingTime_le`);
- Finite-sample error guarantee: for every `t ≥ mixingTime ... δ`,
  `(entEstEstimator ...).errProb p ε t ≤ 2 * δ`
  (`entEstEstimator_errProb_le_two_mul_of_mixingTime`).

## Main declarations

- **Clock and clean-exit potentials**: `clkStayRemaining`, `entCleanExitVec`, `entCleanExitProb`,
  `entCleanExitProb_u0_eq`, `entSameUPotential`, `entBlockPotential`, `entBlockPotential_drift`.
- **Full-chain mixing and finite-sample error**: `entFullPotential`,
  `summable_and_expectedCoalescence_entFullCoupling_le`, `entEstMachine_mixingTime_quarter_le`,
  `entEstMachine_mixingTime_le`, `entEstEstimator_errProb_le_two_mul_of_mixingTime`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 3.4 (`\label{thm:couple}`,
  L594–664) and Theorem 1 (`\label{thm:upper_bound}`, L97).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

private lemma pmfSumToRealEqOne' {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top q a), h, ENNReal.toReal_one]

private lemma entEpochStayKernel_apply_u0_col' {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entEpochStayKernel hn hc p u (entInitEpochU hn hc) = 0 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  rw [entEpochStayKernel_apply, entInitEpochU_def]
  dsimp only
  by_cases hu0 : u.2.1.val = 0
  · have hne : (⟨0, by omega⟩ : Fin (2 * clockStates n c)) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp)
    simp only [hu0, ↓reduceIte, hne]
  · simp only [hu0, ↓reduceIte, clkStayKernel_apply_zero (by omega : 1 ≤ clockStates n c),
      mul_zero]

/-! ### 1. Expected Remaining Intra-Epoch Clock Steps and Clean-Exit Probability -/

section IntraEpochPotentials

/-- Expected remaining intra-epoch steps of the `M`-state Morris clock (`clkStayKernel M`):
`2^M - 2` at `c = 0`, and `2^M - 2^c` at `1 ≤ c < M`. -/
def clkStayRemaining (M : ℕ) (c : Fin M) : ℝ :=
  if c.val = 0 then (2 : ℝ) ^ M - 2 else (2 : ℝ) ^ M - (2 : ℝ) ^ c.val

lemma clkStayRemaining_def (M : ℕ) (c : Fin M) :
    clkStayRemaining M c =
      if c.val = 0 then (2 : ℝ) ^ M - 2 else (2 : ℝ) ^ M - (2 : ℝ) ^ c.val := by
  rfl

lemma clkStayRemaining_nonneg {M : ℕ} (hM : 2 ≤ M) (c : Fin M) :
    0 ≤ clkStayRemaining M c := by
  rw [clkStayRemaining_def]
  split_ifs
  · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM
    linarith
  · have hle : (2 : ℝ) ^ c.val ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two c.isLt.le
    linarith

lemma clkStayRemaining_le {M : ℕ} (_hM : 2 ≤ M) (c : Fin M) :
    clkStayRemaining M c ≤ (2 : ℝ) ^ M - 2 := by
  rw [clkStayRemaining_def]
  split_ifs with hc0
  · exact le_rfl
  · have hc1 : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr hc0
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ c.val := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hc1
    linarith

lemma sum_entEpochStayKernel_clkStayRemaining {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    ∑ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        entEpochStayKernel hn hc p u u' * clkStayRemaining (clockStates n c) u'.2.1 =
      clkStayRemaining (clockStates n c) u.2.1 - 1 := by
  let M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  by_cases hu0 : u.2.1.val = 0
  · have hrhs0 : clkStayRemaining (clockStates n c) u.2.1 = (2 : ℝ) ^ M - 2 := by
      rw [clkStayRemaining_def, ite_eq_left hu0]
    rw [hrhs0]
    let clk1 : Fin (clockStates n c) := ⟨1, by omega⟩
    let cnt1 : Fin (2 * clockStates n c) := ⟨1, by omega⟩
    have hterm : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        entEpochStayKernel hn hc p u u' * clkStayRemaining (clockStates n c) u'.2.1 =
          if u'.2.2 = cnt1 then (p u'.1).toReal * ((1 / 2 : ℝ) *
            ((if u'.2.1 = clk1 then clkStayRemaining (clockStates n c) clk1 else 0) +
              (if h : 2 < clockStates n c then
                if u'.2.1 = ⟨2, h⟩ then clkStayRemaining (clockStates n c) ⟨2, h⟩ else 0
               else 0))) else 0 := fun u' ↦ by
      rw [entEpochStayKernel_apply, ite_eq_left hu0]
      dsimp only [clk1, cnt1]
      by_cases hk : u'.2.2 = ⟨1, by omega⟩
      · simp only [hk, ↓reduceIte]
        by_cases h1 : u'.2.1 = ⟨1, by omega⟩
        · simp only [h1, ↓reduceIte]
          by_cases h2M : 2 < clockStates n c
          · have hne12 : (⟨1, by omega⟩ : Fin (clockStates n c)) ≠ ⟨2, h2M⟩ :=
              Fin.ne_of_val_ne (by simp)
            simp only [dite_eq_left h2M, hne12, ↓reduceIte, add_zero, mul_one]
            ring
          · simp only [dite_eq_right h2M, add_zero, mul_one]
            ring
        · simp only [h1, ↓reduceIte, zero_add]
          by_cases h2M : 2 < clockStates n c
          · by_cases h2 : u'.2.1 = ⟨2, h2M⟩
            · simp only [dite_eq_left h2M, h2, ↓reduceIte, mul_one]
              ring
            · simp only [dite_eq_left h2M, h2, ↓reduceIte, mul_zero, zero_mul]
          · simp only [dite_eq_right h2M, mul_zero, zero_mul]
      · simp only [hk, ↓reduceIte, zero_mul]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext x
      rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n,
        (∑ c' : Fin (clockStates n c), ∑ k : Fin (2 * clockStates n c),
          if k = cnt1 then (p x).toReal * ((1 / 2 : ℝ) *
            ((if c' = clk1 then clkStayRemaining (clockStates n c) clk1 else 0) +
              (if h : 2 < clockStates n c then
                if c' = ⟨2, h⟩ then clkStayRemaining (clockStates n c) ⟨2, h⟩ else 0
               else 0))) else 0) =
        (p x).toReal * ((2 : ℝ) ^ M - 3) := fun x ↦ by
      simp_rw [Fintype.sum_ite_eq']
      have hsum_add : (∑ c' : Fin (clockStates n c), (p x).toReal * ((1 / 2 : ℝ) *
          ((if c' = clk1 then clkStayRemaining (clockStates n c) clk1 else 0) +
            (if h : 2 < clockStates n c then
              if c' = ⟨2, h⟩ then clkStayRemaining (clockStates n c) ⟨2, h⟩ else 0
             else 0)))) =
          (p x).toReal * ((1 / 2 : ℝ) *
            ((∑ c' : Fin (clockStates n c),
                if c' = clk1 then clkStayRemaining (clockStates n c) clk1 else 0) +
              (∑ c' : Fin (clockStates n c), if h : 2 < clockStates n c then
                if c' = ⟨2, h⟩ then clkStayRemaining (clockStates n c) ⟨2, h⟩ else 0 else 0))) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hsum_add]
      have hs1 : (∑ c' : Fin (clockStates n c),
          if c' = clk1 then clkStayRemaining (clockStates n c) clk1 else 0) =
          (2 : ℝ) ^ M - 2 := by
        simp [Finset.sum_ite_eq', clkStayRemaining_def, clk1, M]
      rw [hs1]
      by_cases h2M : 2 < clockStates n c
      · have hs2 : (∑ c' : Fin (clockStates n c), if h : 2 < clockStates n c then
            if c' = ⟨2, h⟩ then clkStayRemaining (clockStates n c) ⟨2, h⟩ else 0 else 0) =
            (2 : ℝ) ^ M - 4 := by
          simp_rw [dite_eq_left h2M]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, clkStayRemaining_def]
          dsimp only [M]
          norm_num
        rw [hs2]
        ring
      · have hMeq : M = 2 := by dsimp only [M] at *; omega
        have hs2 : (∑ c' : Fin (clockStates n c), if h : 2 < clockStates n c then
            if c' = ⟨2, h⟩ then clkStayRemaining (clockStates n c) ⟨2, h⟩ else 0 else 0) = 0 := by
          simp [h2M]
        rw [hs2, hMeq]
        norm_num
    simp_rw [hinner, ← Finset.sum_mul, pmfSumToRealEqOne' p, one_mul]
    ring
  · have hterm : ∀ u' : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c),
        entEpochStayKernel hn hc p u u' * clkStayRemaining (clockStates n c) u'.2.1 =
          (if u'.1 = u.1 then 1 else 0) * (entNextCntPMF hM2 p u.1 u.2.2 u'.2.2).toReal *
            (clkStayKernel (clockStates n c) u.2.1 u'.2.1 *
              clkStayRemaining (clockStates n c) u'.2.1) := fun u' ↦ by
      rw [entEpochStayKernel_apply]
      simp only [hu0, ↓reduceIte]
      ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext x
      rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single u.1 (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hx])]
    simp only [↓reduceIte, one_mul]
    have hpull : ∀ c' : Fin (clockStates n c),
        (∑ k : Fin (2 * clockStates n c), (entNextCntPMF hM2 p u.1 u.2.2 k).toReal *
          (clkStayKernel (clockStates n c) u.2.1 c' * clkStayRemaining (clockStates n c) c')) =
        clkStayKernel (clockStates n c) u.2.1 c' * clkStayRemaining (clockStates n c) c' :=
      fun c' ↦ by rw [← Finset.sum_mul, pmfSumToRealEqOne', one_mul]
    simp_rw [hpull]
    have hterm_c : ∀ c' : Fin (clockStates n c),
        clkStayKernel (clockStates n c) u.2.1 c' * clkStayRemaining (clockStates n c) c' =
          (if c' = u.2.1 then (1 - (2 : ℝ) ^ (-(u.2.1.val : ℤ))) *
            clkStayRemaining (clockStates n c) u.2.1 else 0) +
          if hnext : u.2.1.val + 1 < clockStates n c then
            if c' = ⟨u.2.1.val + 1, hnext⟩ then
              (2 : ℝ) ^ (-(u.2.1.val : ℤ)) *
                clkStayRemaining (clockStates n c) ⟨u.2.1.val + 1, hnext⟩
            else 0
          else 0 := fun c' ↦ by
      rw [clkStayKernel_apply]
      simp only [hu0, ↓reduceIte]
      by_cases hnext : u.2.1.val + 1 < clockStates n c
      · simp only [hnext, ↓reduceDIte]
        have hne : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates n c)) ≠ u.2.1 :=
          Fin.ne_of_val_ne (by simp)
        by_cases h1 : c' = u.2.1 <;> by_cases h2 : c' = ⟨u.2.1.val + 1, hnext⟩
        · exact absurd (h1.symm.trans h2) hne.symm
        · subst h1; simp [hne.symm]
        · subst h2; simp [hne]
        · simp [h1, h2]
      · simp only [hnext, ↓reduceDIte, add_zero]
        by_cases h1 : c' = u.2.1
        · subst h1; simp
        · simp [h1]
    simp_rw [hterm_c, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrem_u : clkStayRemaining (clockStates n c) u.2.1 = (2 : ℝ) ^ M - (2 : ℝ) ^ u.2.1.val := by
      rw [clkStayRemaining_def, ite_eq_right hu0]
    have hzp_eq : (2 : ℝ) ^ (-(u.2.1.val : ℤ)) * (2 : ℝ) ^ u.2.1.val = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    by_cases hnext : u.2.1.val + 1 < clockStates n c
    · simp only [hnext, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hrem_next : clkStayRemaining (clockStates n c) ⟨u.2.1.val + 1, hnext⟩ =
          (2 : ℝ) ^ M - 2 * (2 : ℝ) ^ u.2.1.val := by
        rw [clkStayRemaining_def]
        have hne0 : (⟨u.2.1.val + 1, hnext⟩ : Fin (clockStates n c)).val ≠ 0 := by simp
        rw [ite_eq_right hne0]
        simp [M, pow_succ']
      rw [hrem_u, hrem_next]
      linear_combination -hzp_eq
    · simp only [hnext, ↓reduceDIte, Finset.sum_const_zero, add_zero, hrem_u]
      have htop : u.2.1.val + 1 = M := by have := u.2.1.isLt; dsimp only [M] at *; omega
      have h2M : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ u.2.1.val := by
        conv_lhs => rw [← htop, pow_succ']
      have hzp_M : (2 : ℝ) ^ (-(u.2.1.val : ℤ)) * (2 : ℝ) ^ M = 2 := by
        rw [h2M, mul_left_comm, hzp_eq, mul_one]
      linear_combination -hzp_M + hzp_eq

/-- Clean non-saturating exit indicator vector `R_clean u = ∑_{k ≥ 1} entEpochExitKernel k u`. -/
def entCleanExitVec {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) : ℝ :=
  ∑ k : Fin (2 * clockStates n c), if k.val = 0 then 0 else entEpochExitKernel hn hc p k u

lemma entCleanExitVec_def {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entCleanExitVec hn hc p u =
      ∑ k : Fin (2 * clockStates n c), if k.val = 0 then 0 else entEpochExitKernel hn hc p k u := by
  rfl

lemma entCleanExitVec_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    0 ≤ entCleanExitVec hn hc p u := by
  rw [entCleanExitVec_def]
  exact Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact le_rfl
    · exact entEpochExitKernel_nonneg hn hc p k u

lemma entCleanExitVec_add_sat_eq_exit {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entCleanExitVec hn hc p u +
        entEpochExitKernel hn hc p ⟨0, by have := clockStates_ge_two hn hc; omega⟩ u =
      ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k u := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  let k0 : Fin (2 * clockStates n c) := ⟨0, by omega⟩
  rw [entCleanExitVec_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
  simp only [k0, ↓reduceIte, zero_add]
  have hcongr : (∑ k ∈ Finset.univ.erase k0,
      if k.val = 0 then 0 else entEpochExitKernel hn hc p k u) =
      ∑ k ∈ Finset.univ.erase k0, entEpochExitKernel hn hc p k u :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hne : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
      simp [hne]
  rw [hcongr, add_comm]
  exact Finset.add_sum_erase Finset.univ (fun k ↦ entEpochExitKernel hn hc p k u)
    (Finset.mem_univ k0)

/-- Non-saturation probability starting from intra-epoch state `u`:
`q_clean u = ((1 - Q_ep)⁻¹ *ᵥ entCleanExitVec) u`. -/
def entCleanExitProb {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) : ℝ :=
  ((1 - entEpochStayKernel hn hc p)⁻¹ *ᵥ entCleanExitVec hn hc p) u

lemma entCleanExitProb_def {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entCleanExitProb hn hc p u =
      ((1 - entEpochStayKernel hn hc p)⁻¹ *ᵥ entCleanExitVec hn hc p) u := by
  rfl

lemma entCleanExitProb_nonneg {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    0 ≤ entCleanExitProb hn hc p u := by
  rw [entCleanExitProb_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun v _ ↦ mul_nonneg ?_ (entCleanExitVec_nonneg hn hc p v)
  exact Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (entEpochStayKernel_nonneg hn hc p)
    (perronRoot_entEpochStayKernel_lt_one hn hc p) u v

lemma entCleanExitProb_le_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    entCleanExitProb hn hc p u ≤ 1 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  set Q := entEpochStayKernel hn hc p
  have hinv_nn := Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (entEpochStayKernel_nonneg hn hc p)
    (perronRoot_entEpochStayKernel_lt_one hn hc p)
  have hdet : IsUnit (1 - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_entEpochStayKernel_lt_one hn hc p))
  let exitTot := fun v ↦ ∑ k : Fin (2 * clockStates n c), entEpochExitKernel hn hc p k v
  have hle_exit : ∀ v, entCleanExitVec hn hc p v ≤ exitTot v := fun v ↦ by
    have hsat := entEpochExitKernel_nonneg hn hc p ⟨0, by omega⟩ v
    have hadd := entCleanExitVec_add_sat_eq_exit hn hc p v
    dsimp only [exitTot]
    linarith
  have hexit_eq : exitTot = (1 - Q) *ᵥ (fun _ ↦ (1 : ℝ)) := by
    ext v
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_one,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, exitTot]
    have hr := entEpochStayKernel_row_add_exit hn hc p v
    linarith
  have hmul_one : ((1 - Q)⁻¹ *ᵥ exitTot) u = 1 := by
    rw [hexit_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [entCleanExitProb_def, ← hmul_one, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hle_exit v) (hinv_nn u v)

lemma entCleanExitProb_step_identity {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) :
    ∑ u', entEpochStayKernel hn hc p u u' * (1 - entCleanExitProb hn hc p u') =
      (1 - entCleanExitProb hn hc p u) -
        entEpochExitKernel hn hc p ⟨0, by have := clockStates_ge_two hn hc; omega⟩ u := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  set Q := entEpochStayKernel hn hc p
  have hdet : IsUnit (1 - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_entEpochStayKernel_lt_one hn hc p))
  have hq_eq : ((1 - Q) *ᵥ entCleanExitProb hn hc p) u = entCleanExitVec hn hc p u := by
    change ((1 - Q) *ᵥ ((1 - Q)⁻¹ *ᵥ entCleanExitVec hn hc p)) u = entCleanExitVec hn hc p u
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hq_expand : ((1 - Q) *ᵥ entCleanExitProb hn hc p) u =
      entCleanExitProb hn hc p u - ∑ u', Q u u' * entCleanExitProb hn hc p u' := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hr := entEpochStayKernel_row_add_exit hn hc p u
  have hadd := entCleanExitVec_add_sat_eq_exit hn hc p u
  have hsum_split :
      ∑ u', Q u u' * (1 - entCleanExitProb hn hc p u') =
        (∑ u', Q u u') - ∑ u', Q u u' * entCleanExitProb hn hc p u' := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

lemma entCleanExitProb_u0_eq {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (p : PMF (Fin n)) :
    entCleanExitProb hn hc p (entInitEpochU hn hc) = truncCounterProbLt (clockStates n c) p := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  rw [entCleanExitProb_def, Matrix.mulVec, dotProduct]
  have hmu : ∀ u, ((1 - entEpochStayKernel hn hc p)⁻¹) (entInitEpochU hn hc) u =
      entEpochMu hn hc p u := fun u ↦ (entEpochMu_def hn hc p u).symm
  simp_rw [hmu, entCleanExitVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  let k0 : Fin (2 * clockStates n c) := ⟨0, by omega⟩
  have hk0_eq : (∑ k : Fin (2 * clockStates n c), ∑ u,
      entEpochMu hn hc p u * if k.val = 0 then 0 else entEpochExitKernel hn hc p k u) =
      ∑ k ∈ Finset.univ.erase k0, (infCounterEpochDist (clockStates n c) p k.val).toReal := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    have hz : (∑ u, entEpochMu hn hc p u *
        if k0.val = 0 then 0 else entEpochExitKernel hn hc p k0 u) = 0 := by
      simp [k0]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (fun h ↦
      Finset.ne_of_mem_erase hk (Fin.ext h))
    simp_rw [ite_eq_right (by omega : k.val ≠ 0)]
    exact (sum_entEpochMu_mul_exit hn hc p k).1 hk1
  rw [hk0_eq, truncCounterProbLt_def,
    ← Finset.add_sum_erase (Finset.range (2 * clockStates n c))
      (fun m ↦ (infCounterEpochDist (clockStates n c) p m).toReal)
      (Finset.mem_range.mpr (by omega : 0 < 2 * clockStates n c)),
    infCounterEpochDist_zero hM2 p, ENNReal.toReal_zero, zero_add]
  refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h),
      Finset.mem_range.mpr k.isLt⟩
  · intro _ _ _ _ h; exact Fin.ext h
  · intro m hm
    rw [Finset.mem_erase, Finset.mem_range] at hm
    exact ⟨⟨m, hm.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hm.1 (congrArg Fin.val h), Finset.mem_univ _⟩,
      rfl⟩
  · intro _ _; rfl

end IntraEpochPotentials

/-! ### 2. Five-Region Block Potential and Strict `-1` Drift -/

section BlockPotentialDrift

/-- Maximum value `V_max` of `entSameUPotential` when `u₁ = u₂`:
`(2^M - 2) + 2(2^M - 2)(1 + (S_b - 1) H_{S_b - 1})`. -/
def entSameUPotentialMax (n : ℕ) (c β δ : ℝ) : ℝ :=
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  let C₀ := 2 * ((2 : ℝ) ^ M - 2)
  ((2 : ℝ) ^ M - 2) + C₀ * (1 + ((S_b - 1 : ℕ) : ℝ) * (harmonic (S_b - 1) : ℝ))

lemma entSameUPotentialMax_def (n : ℕ) (c β δ : ℝ) :
    entSameUPotentialMax n c β δ =
      ((2 : ℝ) ^ clockStates n c - 2) +
        (2 * ((2 : ℝ) ^ clockStates n c - 2)) *
          (1 + ((entBiasStates (clockStates n c) β δ - 1 : ℕ) : ℝ) *
            (harmonic (entBiasStates (clockStates n c) β δ - 1) : ℝ)) := by
  rfl

/-- Lyapunov potential on the same-`u` region (`u₁ = u₂`, `sb₁ ≠ sb₂`):
`clkStayRemaining M u.2.1 + C₀ * (1 - q_clean u) + C₀ * samaniegoGapPotential S_b (sb₁, sb₂)`. -/
def entSameUPotential {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (_hβ : 0 < β) (_hδ : 0 < δ)
    (p : PMF (Fin n)) (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb₁ sb₂ : Fin (entBiasStates (clockStates n c) β δ)) : ℝ :=
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  let C₀ := 2 * ((2 : ℝ) ^ M - 2)
  clkStayRemaining M u.2.1 + C₀ * (1 - entCleanExitProb hn hc p u) +
    C₀ * samaniegoGapPotential S_b (sb₁, sb₂)

lemma entSameUPotential_nonneg {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb₁ sb₂ : Fin (entBiasStates (clockStates n c) β δ)) :
    0 ≤ entSameUPotential hn hc hβ hδ p u sb₁ sb₂ := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hrem : 0 ≤ clkStayRemaining (clockStates n c) u.2.1 := clkStayRemaining_nonneg hM2 u.2.1
  have h2M4 : (4 : ℝ) ≤ (2 : ℝ) ^ clockStates n c := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM2
  have hC₀ : 0 ≤ 2 * ((2 : ℝ) ^ clockStates n c - 2) := by linarith
  have hq : 0 ≤ 1 - entCleanExitProb hn hc p u := sub_nonneg.mpr (entCleanExitProb_le_one hn hc p u)
  have hgap : 0 ≤ samaniegoGapPotential (entBiasStates (clockStates n c) β δ) (sb₁, sb₂) :=
    samaniegoGapPotential_nonneg _ _
  rw [entSameUPotential]
  exact add_nonneg (add_nonneg hrem (mul_nonneg hC₀ hq)) (mul_nonneg hC₀ hgap)

lemma entSameUPotential_le {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    (sb₁ sb₂ : Fin (entBiasStates (clockStates n c) β δ)) :
    entSameUPotential hn hc hβ hδ p u sb₁ sb₂ ≤ entSameUPotentialMax n c β δ := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have h2M4 : (4 : ℝ) ≤ (2 : ℝ) ^ clockStates n c := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM2
  have hC₀ : 0 ≤ 2 * ((2 : ℝ) ^ clockStates n c - 2) := by linarith
  have hrem := clkStayRemaining_le hM2 u.2.1
  have hq : 1 - entCleanExitProb hn hc p u ≤ 1 := by
    linarith [entCleanExitProb_nonneg hn hc p u]
  have hgap := samaniegoGapPotential_le (entBiasStates (clockStates n c) β δ) (sb₁, sb₂)
  rw [entSameUPotential, entSameUPotentialMax_def]
  have h1 : 1 - entCleanExitProb hn hc p u +
      samaniegoGapPotential (entBiasStates (clockStates n c) β δ) (sb₁, sb₂) ≤
      1 + ((entBiasStates (clockStates n c) β δ - 1 : ℕ) : ℝ) *
        (harmonic (entBiasStates (clockStates n c) β δ - 1) : ℝ) :=
    add_le_add hq hgap
  have h2 := mul_le_mul_of_nonneg_left h1 hC₀
  linarith

/-- Full 5-region Lyapunov potential `Φ` on `(U × Fin S_b) × (U × Fin S_b)`. -/
def entBlockPotential {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (p : PMF (Fin n))
    (z : ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ)) ×
         ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ))) : ℝ :=
  let M := clockStates n c
  let Vmax := entSameUPotentialMax n c β δ
  if z.1 = z.2 then 0
  else if z.1.1 = z.2.1 then
    entSameUPotential hn hc hβ hδ p z.1.1 z.1.2 z.2.2
  else if z.1.1.2.1 = z.2.1.2.1 then
    if z.1.1.2.1.val = 0 then Vmax + 1
    else Vmax + ((2 : ℝ) ^ M - (2 : ℝ) ^ z.1.1.2.1.val)
  else
    Vmax + (2 : ℝ) ^ M + clkGapPotential M z.1.1.2.1 z.2.1.2.1

lemma entBlockPotential_nonneg {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n)) (z : _) :
    0 ≤ entBlockPotential hn hc hβ hδ p z := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  have h2M4 : (4 : ℝ) ≤ (2 : ℝ) ^ clockStates n c := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM2
  have hVmax_nn : 0 ≤ entSameUPotentialMax n c β δ := by
    have hs := entSameUPotential_nonneg hn hc hβ hδ p (entInitEpochU hn hc)
      ⟨0, by omega⟩ ⟨0, by omega⟩
    exact hs.trans (entSameUPotential_le hn hc hβ hδ p _ _ _)
  rw [entBlockPotential]
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · exact entSameUPotential_nonneg hn hc hβ hδ p _ _ _
  · linarith
  · have hle : (2 : ℝ) ^ z.1.1.2.1.val ≤ (2 : ℝ) ^ clockStates n c :=
      pow_le_pow_right₀ one_le_two z.1.1.2.1.isLt.le
    linarith
  · have hgap := clkGapPotential_nonneg hM2 z.1.1.2.1 z.2.1.2.1
    have h2M0 : (0 : ℝ) ≤ (2 : ℝ) ^ clockStates n c := by positivity
    linarith

lemma entBlockPotential_le_Vmax_of_u_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    {u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)}
    {sb₁ sb₂ : Fin (entBiasStates (clockStates n c) β δ)} :
    entBlockPotential hn hc hβ hδ p ((u, sb₁), (u, sb₂)) ≤
      entSameUPotential hn hc hβ hδ p u sb₁ sb₂ ∧
    entBlockPotential hn hc hβ hδ p ((u, sb₁), (u, sb₂)) ≤ entSameUPotentialMax n c β δ := by
  rw [entBlockPotential]
  by_cases hsb : sb₁ = sb₂
  · subst hsb
    have hs0 := entSameUPotential_nonneg hn hc hβ hδ p u sb₁ sb₁
    simp only [↓reduceIte]
    exact ⟨hs0, hs0.trans (entSameUPotential_le hn hc hβ hδ p u sb₁ sb₁)⟩
  · have hne : (u, sb₁) ≠ (u, sb₂) := fun h ↦ hsb (congrArg Prod.snd h)
    simp only [hne, ↓reduceIte]
    exact ⟨le_rfl, entSameUPotential_le hn hc hβ hδ p u sb₁ sb₂⟩

lemma entBlockPotential_le_clk_eq {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n)) {c₀ : Fin (clockStates n c)} (hc₀ : 1 ≤ c₀.val)
    {z₁ z₂ : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)}
    (h1 : z₁.1.2.1 = c₀) (h2 : z₂.1.2.1 = c₀) :
    entBlockPotential hn hc hβ hδ p (z₁, z₂) ≤
      entSameUPotentialMax n c β δ + ((2 : ℝ) ^ clockStates n c - (2 : ℝ) ^ c₀.val) := by
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by have := clockStates_ge_two hn hc; omega) hβ hδ
  have hc₀_pos : (0 : ℝ) ≤ (2 : ℝ) ^ clockStates n c - (2 : ℝ) ^ c₀.val := by
    have hle : (2 : ℝ) ^ c₀.val ≤ (2 : ℝ) ^ clockStates n c :=
      pow_le_pow_right₀ one_le_two c₀.isLt.le
    linarith
  have hVmax_nn : 0 ≤ entSameUPotentialMax n c β δ := by
    have hs := entSameUPotential_nonneg hn hc hβ hδ p (entInitEpochU hn hc)
      ⟨0, by omega⟩ ⟨0, by omega⟩
    exact hs.trans (entSameUPotential_le hn hc hβ hδ p _ _ _)
  rw [entBlockPotential]
  split_ifs with ha hb hc_eq hzero
  · linarith
  · have hle := entSameUPotential_le hn hc hβ hδ p z₁.1 z₁.2 z₂.2
    linarith
  · exfalso; rw [h1] at hzero; omega
  · rw [h1]
  · exfalso; exact hc_eq (h1.trans h2.symm)

lemma entBlockPotential_le_clk_add {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (w₁ w₂ : (Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
      Fin (entBiasStates (clockStates n c) β δ)) :
    entBlockPotential hn hc hβ hδ p (w₁, w₂) ≤
      entSameUPotentialMax n c β δ + (2 : ℝ) ^ clockStates n c +
        clkGapPotential (clockStates n c) w₁.1.2.1 w₂.1.2.1 := by
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  have h2M4 : (4 : ℝ) ≤ (2 : ℝ) ^ clockStates n c := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM2
  have hVmax_nn : 0 ≤ entSameUPotentialMax n c β δ := by
    have hs := entSameUPotential_nonneg hn hc hβ hδ p (entInitEpochU hn hc)
      ⟨0, by omega⟩ ⟨0, by omega⟩
    exact hs.trans (entSameUPotential_le hn hc hβ hδ p _ _ _)
  have hgap_nn := clkGapPotential_nonneg hM2 w₁.1.2.1 w₂.1.2.1
  rw [entBlockPotential]
  split_ifs with ha hb hc_eq hzero
  · linarith
  · have hle := entSameUPotential_le hn hc hβ hδ p w₁.1 w₁.2 w₂.2
    linarith
  · linarith
  · have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ w₁.1.2.1.val := by positivity
    linarith
  · exact le_rfl

lemma entBlockPotential_le {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (z : ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ)) ×
         ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ))) :
    let M := clockStates n c
    let S_b := entBiasStates M β δ
    entBlockPotential hn hc hβ hδ p z ≤ 5 * (2 : ℝ) ^ M * (S_b : ℝ) * Real.logb 2 S_b := by
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  have h1 := entBlockPotential_le_clk_add hn hc hβ hδ p z.1 z.2
  have hgap := clkGapPotential_le hM2 z.1.1.2.1 z.2.1.2.1
  have hhar := samaniegoMulHarmonic_le_mul_logb_two hSb2
  have hlogSb_ge1 : 1 ≤ Real.logb 2 (S_b : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hSb2)
  have hSb_ge2 : (2 : ℝ) ≤ (S_b : ℝ) := by exact_mod_cast hSb2
  have hSlog_ge2 : (2 : ℝ) ≤ (S_b : ℝ) * Real.logb 2 S_b := by nlinarith
  have h2M_nn : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM2
  have hhar_nn : 0 ≤ ((S_b - 1 : ℕ) : ℝ) * (harmonic (S_b - 1) : ℝ) := by
    have hharm_nn : ∀ m : ℕ, 0 ≤ (harmonic m : ℝ) := fun m ↦ by
      induction m with
      | zero => simp [harmonic_zero]
      | succ m ih =>
        rw [harmonic_succ, Rat.cast_add]
        exact add_nonneg ih (by positivity)
    exact mul_nonneg (Nat.cast_nonneg _) (hharm_nn (S_b - 1))
  have hVmax_le : entSameUPotentialMax n c β δ ≤
      3 * (2 : ℝ) ^ M + 2 * (2 : ℝ) ^ M * ((S_b : ℝ) * Real.logb 2 S_b) := by
    rw [entSameUPotentialMax_def]
    change ((2 : ℝ) ^ M - 2) + 2 * ((2 : ℝ) ^ M - 2) *
        (1 + ((S_b - 1 : ℕ) : ℝ) * (harmonic (S_b - 1) : ℝ)) ≤ _
    have hmul : 2 * ((2 : ℝ) ^ M - 2) *
        (1 + ((S_b - 1 : ℕ) : ℝ) * (harmonic (S_b - 1) : ℝ)) ≤
        2 * (2 : ℝ) ^ M * (1 + (S_b : ℝ) * Real.logb 2 S_b) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  have hbd : entBlockPotential hn hc hβ hδ p z ≤
      (11 / 2 : ℝ) * (2 : ℝ) ^ M + 2 * (2 : ℝ) ^ M * ((S_b : ℝ) * Real.logb 2 S_b) := by
    linarith
  have h11 : (11 / 2 : ℝ) * (2 : ℝ) ^ M ≤
      (11 / 4 : ℝ) * (2 : ℝ) ^ M * ((S_b : ℝ) * Real.logb 2 S_b) := by
    calc (11 / 2 : ℝ) * (2 : ℝ) ^ M
        = (11 / 4 : ℝ) * (2 : ℝ) ^ M * 2 := by ring
      _ ≤ (11 / 4 : ℝ) * (2 : ℝ) ^ M * ((S_b : ℝ) * Real.logb 2 S_b) :=
          mul_le_mul_of_nonneg_left hSlog_ge2 (by positivity)
  change entBlockPotential hn hc hβ hδ p z ≤ _
  linarith

private lemma entSameUPotential_drift {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    (u : Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c))
    {sb₁ sb₂ : Fin (entBiasStates (clockStates n c) β δ)} (hsb : sb₁ ≠ sb₂) :
    ∑ w : ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ)) ×
         ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ)),
        entBlockCoupling hn (by linarith : 0 < c) hβ hδ p ((u, sb₁), (u, sb₂)) w *
          entBlockPotential hn (by linarith : 0 < c) hβ hδ p w ≤
      entSameUPotential hn (by linarith : 0 < c) hβ hδ p u sb₁ sb₂ - 1 := by
  have hc0 : 0 < c := by linarith
  let M := clockStates n c
  let S_b := entBiasStates M β δ
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  let Q_ep := entEpochStayKernel hn hc0 p
  let R_ep := entEpochExitKernel hn hc0 p
  let B := entEpochBiasCoupling M S_b
  let u₀ := entInitEpochU hn hc0
  let k0 : Fin (2 * M) := ⟨0, by omega⟩
  have hB : ∀ k, IsStochasticMatrix (B k) := fun k ↦
    ((isMarkovCoupling_iff _ _).mp (entEpochBiasCoupling_isMarkovCoupling hM2 hSb2 k)).1
  have hne : (u, sb₁) ≠ (u, sb₂) := fun h ↦ hsb (congrArg Prod.snd h)
  have hle_pt : ∀ w,
      entBlockCoupling hn hc0 hβ hδ p ((u, sb₁), (u, sb₂)) w * entBlockPotential hn hc0 hβ hδ p w ≤
        if w.1.1 = w.2.1 then
          (Q_ep u w.1.1 * (if w.1.2 = sb₁ ∧ w.2.2 = sb₂ then 1 else 0) +
            if w.1.1 = u₀ then ∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (w.1.2, w.2.2)
            else 0) * entSameUPotential hn hc0 hβ hδ p w.1.1 w.1.2 w.2.2
        else 0 := by
    rintro ⟨⟨u'₁, sb'₁⟩, ⟨u'₂, sb'₂⟩⟩
    rw [entBlockCoupling_apply]
    dsimp only
    rw [ite_eq_right hne, ite_eq_left (Or.inl rfl)]
    by_cases hu' : u'₁ = u'₂
    · subst hu'
      simp only [↓reduceIte]
      have hw_nn : 0 ≤ Q_ep u u'₁ * (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
          if u'₁ = u₀ then ∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (sb'₁, sb'₂) else 0 := by
        refine add_nonneg (mul_nonneg (entEpochStayKernel_nonneg hn hc0 p u u'₁)
          (by split_ifs <;> norm_num)) ?_
        split_ifs
        · exact Finset.sum_nonneg fun k _ ↦
            mul_nonneg (entEpochExitKernel_nonneg hn hc0 p k u) ((hB k).nonneg _ _)
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left
        (entBlockPotential_le_Vmax_of_u_eq hn hc0 hβ hδ p).1 hw_nn
    · simp [hu']
  have hsum_le :
      (∑ w, entBlockCoupling hn hc0 hβ hδ p ((u, sb₁), (u, sb₂)) w *
          entBlockPotential hn hc0 hβ hδ p w) ≤
        ∑ u', ∑ sb'₁, ∑ sb'₂,
          (Q_ep u u' * (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
            if u' = u₀ then ∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (sb'₁, sb'₂)
            else 0) * entSameUPotential hn hc0 hβ hδ p u' sb'₁ sb'₂ := by
    have hsum_step :
        (∑ w, entBlockCoupling hn hc0 hβ hδ p ((u, sb₁), (u, sb₂)) w *
            entBlockPotential hn hc0 hβ hδ p w) ≤
          ∑ w : ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
                Fin (entBiasStates (clockStates n c) β δ)) ×
              ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
                Fin (entBiasStates (clockStates n c) β δ)),
            (if w.1.1 = w.2.1 then
              (Q_ep u w.1.1 * (if w.1.2 = sb₁ ∧ w.2.2 = sb₂ then 1 else 0) +
                if w.1.1 = u₀ then ∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (w.1.2, w.2.2)
                else 0) * entSameUPotential hn hc0 hβ hδ p w.1.1 w.1.2 w.2.2 else 0) :=
      Finset.sum_le_sum fun w _ ↦ hle_pt w
    refine hsum_step.trans_eq ?_
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext w₁
      rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u'₁ _ ↦ Finset.sum_congr rfl fun sb'₁ _ ↦ ?_
    rw [Fintype.sum_eq_single u'₁ (fun u'₂ hu' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hu'.symm])]
    simp
  let C₀ : ℝ := 2 * ((2 : ℝ) ^ M - 2)
  let R_tot : ℝ := ∑ k : Fin (2 * M), R_ep k u
  have hstay_eval :
      (∑ u', ∑ sb'₁, ∑ sb'₂,
        Q_ep u u' * (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) *
          entSameUPotential hn hc0 hβ hδ p u' sb'₁ sb'₂) =
      (clkStayRemaining (clockStates n c) u.2.1 - 1) +
        C₀ * ((1 - entCleanExitProb hn hc0 p u) - R_ep k0 u) +
        (1 - R_tot) * (C₀ * samaniegoGapPotential S_b (sb₁, sb₂)) := by
    have hinner : ∀ u', (∑ sb'₁, ∑ sb'₂,
        Q_ep u u' * (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) *
          entSameUPotential hn hc0 hβ hδ p u' sb'₁ sb'₂) =
        Q_ep u u' * entSameUPotential hn hc0 hβ hδ p u' sb₁ sb₂ := fun u' ↦ by
      rw [Fintype.sum_eq_single sb₁ (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])]
      rw [Fintype.sum_eq_single sb₂ (fun b hb ↦ by simp [hb])]
      simp
    simp_rw [hinner, entSameUPotential, mul_add, Finset.sum_add_distrib]
    have ht1 : ∑ u', Q_ep u u' * clkStayRemaining (clockStates n c) u'.2.1 =
        clkStayRemaining (clockStates n c) u.2.1 - 1 :=
      sum_entEpochStayKernel_clkStayRemaining hn hc0 p u
    have ht2 : ∑ u', Q_ep u u' * (C₀ * (1 - entCleanExitProb hn hc0 p u')) =
        C₀ * ((1 - entCleanExitProb hn hc0 p u) - R_ep k0 u) := by
      have hpull : (∑ u', Q_ep u u' * (C₀ * (1 - entCleanExitProb hn hc0 p u'))) =
          C₀ * ∑ u', Q_ep u u' * (1 - entCleanExitProb hn hc0 p u') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, entCleanExitProb_step_identity hn hc0 p u]
    have ht3 : ∑ u', Q_ep u u' * (C₀ * samaniegoGapPotential S_b (sb₁, sb₂)) =
        (1 - R_tot) * (C₀ * samaniegoGapPotential S_b (sb₁, sb₂)) := by
      rw [← Finset.sum_mul]
      have hr := entEpochStayKernel_row_add_exit hn hc0 p u
      have hQsum : ∑ u', Q_ep u u' = 1 - R_tot := by dsimp [Q_ep, R_tot, R_ep]; linarith
      rw [hQsum]
    rw [ht1, ht2, ht3]
  have hexit_eval :
      (∑ u', ∑ sb'₁, ∑ sb'₂,
        (if u' = u₀ then ∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (sb'₁, sb'₂) else 0) *
          entSameUPotential hn hc0 hβ hδ p u' sb'₁ sb'₂) =
      R_tot * ((2 : ℝ) ^ M - 2) + C₀ * R_tot * (1 - entCleanExitProb hn hc0 p u₀) +
        R_tot * (C₀ * samaniegoGapPotential S_b (sb₁, sb₂)) - C₀ * entCleanExitVec hn hc0 p u := by
    rw [Fintype.sum_eq_single u₀ (fun u' hu' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hu'])]
    simp only [↓reduceIte]
    have hswap : (∑ sb'₁, ∑ sb'₂,
        (∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (sb'₁, sb'₂)) *
          entSameUPotential hn hc0 hβ hδ p u₀ sb'₁ sb'₂) =
        ∑ k : Fin (2 * M), R_ep k u * ∑ z' : Fin S_b × Fin S_b,
          B k (sb₁, sb₂) z' * entSameUPotential hn hc0 hβ hδ p u₀ z'.1 z'.2 := by
      have hswap1 : ∀ sb'₁ sb'₂,
          (∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (sb'₁, sb'₂)) *
            entSameUPotential hn hc0 hβ hδ p u₀ sb'₁ sb'₂ =
          ∑ k : Fin (2 * M), R_ep k u *
            (B k (sb₁, sb₂) (sb'₁, sb'₂) * entSameUPotential hn hc0 hβ hδ p u₀ sb'₁ sb'₂) := by
        intro sb'₁ sb'₂
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      simp_rw [hswap1]
      have hswap2 : ∀ sb'₁,
          (∑ sb'₂,
            ∑ k : Fin (2 * M), R_ep k u *
              (B k (sb₁, sb₂) (sb'₁, sb'₂) * entSameUPotential hn hc0 hβ hδ p u₀ sb'₁ sb'₂)) =
          ∑ k : Fin (2 * M), ∑ sb'₂, R_ep k u *
            (B k (sb₁, sb₂) (sb'₁, sb'₂) * entSameUPotential hn hc0 hβ hδ p u₀ sb'₁ sb'₂) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sb'₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hinner_k : ∀ k : Fin (2 * M),
        (∑ z' : Fin S_b × Fin S_b, B k (sb₁, sb₂) z' *
          entSameUPotential hn hc0 hβ hδ p u₀ z'.1 z'.2) =
        ((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀) +
          C₀ * (samaniegoGapPotential S_b (sb₁, sb₂) - if k.val = 0 then 0 else 1) := by
      intro k
      have hu₀_clk : clkStayRemaining M u₀.2.1 = (2 : ℝ) ^ M - 2 := by
        rw [clkStayRemaining_def]
        have hz : u₀.2.1.val = 0 := by simp [u₀, entInitEpochU_def]
        simp [hz]
      have hconst : ∑ z' : Fin S_b × Fin S_b, B k (sb₁, sb₂) z' *
          (((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀)) =
          ((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀) := by
        rw [← Finset.sum_mul, (hB k).row_sum (sb₁, sb₂), one_mul]
      have hgap_k := entEpochBiasCoupling_samaniegoGapPotential_drift hSb2 k (sb₁, sb₂)
      simp only [hsb, or_false] at hgap_k
      have hsplit_z : ∀ z' : Fin S_b × Fin S_b,
          B k (sb₁, sb₂) z' * entSameUPotential hn hc0 hβ hδ p u₀ z'.1 z'.2 =
          B k (sb₁, sb₂) z' * (((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀)) +
            C₀ * (B k (sb₁, sb₂) z' * samaniegoGapPotential S_b z') := fun z' ↦ by
        rw [entSameUPotential, hu₀_clk]; ring
      calc ∑ z' : Fin S_b × Fin S_b,
              B k (sb₁, sb₂) z' * entSameUPotential hn hc0 hβ hδ p u₀ z'.1 z'.2
          = ∑ z' : Fin S_b × Fin S_b,
              (B k (sb₁, sb₂) z' *
                  (((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀)) +
                C₀ * (B k (sb₁, sb₂) z' * samaniegoGapPotential S_b z')) :=
            Finset.sum_congr rfl fun z' _ ↦ hsplit_z z'
        _ = (∑ z' : Fin S_b × Fin S_b, B k (sb₁, sb₂) z' *
                (((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀))) +
              C₀ * ∑ z' : Fin S_b × Fin S_b,
                B k (sb₁, sb₂) z' * samaniegoGapPotential S_b z' := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀) +
              C₀ * (samaniegoGapPotential S_b (sb₁, sb₂) - if k.val = 0 then 0 else 1) := by
            dsimp only [B, M, S_b] at hconst ⊢
            rw [hconst, hgap_k]
    have houter : ∀ k : Fin (2 * M),
        R_ep k u * (∑ z' : Fin S_b × Fin S_b, B k (sb₁, sb₂) z' *
          entSameUPotential hn hc0 hβ hδ p u₀ z'.1 z'.2) =
        R_ep k u * (((2 : ℝ) ^ M - 2) + C₀ * (1 - entCleanExitProb hn hc0 p u₀) +
          C₀ * samaniegoGapPotential S_b (sb₁, sb₂)) -
        R_ep k u * (C₀ * if k.val = 0 then (0 : ℝ) else 1) := fun k ↦ by
      rw [hinner_k k]; ring
    rw [Finset.sum_congr rfl (fun k _ ↦ houter k), Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hclean : ∑ k : Fin (2 * M), R_ep k u * (C₀ * if k.val = 0 then (0 : ℝ) else 1) =
        C₀ * entCleanExitVec hn hc0 p u := by
      rw [entCleanExitVec_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hclean]
    dsimp only [R_tot]
    ring
  have hsum_split :
      (∑ u', ∑ sb'₁, ∑ sb'₂,
        (Q_ep u u' * (if sb'₁ = sb₁ ∧ sb'₂ = sb₂ then 1 else 0) +
          if u' = u₀ then ∑ k : Fin (2 * M), R_ep k u * B k (sb₁, sb₂) (sb'₁, sb'₂) else 0) *
          entSameUPotential hn hc0 hβ hδ p u' sb'₁ sb'₂) =
      ((2 : ℝ) ^ M - 2 - C₀ * entCleanExitProb hn hc0 p u₀) * R_tot +
        (entSameUPotential hn hc0 hβ hδ p u sb₁ sb₂ - 1) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hstay_eval, hexit_eval]
    have hsat := entCleanExitVec_add_sat_eq_exit hn hc0 p u
    change entCleanExitVec hn hc0 p u + R_ep k0 u = R_tot at hsat
    rw [entSameUPotential]
    dsimp only [C₀, M, S_b] at hsat ⊢
    linear_combination -(2 * ((2 : ℝ) ^ clockStates n c - 2)) * hsat
  have hq0_gt : 1 / 2 < entCleanExitProb hn hc0 p u₀ := by
    dsimp only [u₀]
    rw [entCleanExitProb_u0_eq]
    exact truncCounterProbLt_gt_half hn hc p
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM2
  have hcoeff_nonpos : (2 : ℝ) ^ M - 2 - C₀ * entCleanExitProb hn hc0 p u₀ ≤ 0 := by
    have hmul : C₀ * (1 / 2 : ℝ) ≤ C₀ * entCleanExitProb hn hc0 p u₀ :=
      mul_le_mul_of_nonneg_left hq0_gt.le (by dsimp [C₀]; linarith)
    dsimp [C₀] at hmul ⊢
    linarith
  have hR_nn : 0 ≤ R_tot := Finset.sum_nonneg fun k _ ↦ entEpochExitKernel_nonneg hn hc0 p k u
  have hneg : ((2 : ℝ) ^ M - 2 - C₀ * entCleanExitProb hn hc0 p u₀) * R_tot ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hR_nn
  linarith

lemma entBlockPotential_drift {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 1 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (z : ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ)) ×
         ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
          Fin (entBiasStates (clockStates n c) β δ))) :
    ∑ w, entBlockCoupling hn (by linarith : 0 < c) hβ hδ p z w *
        entBlockPotential hn (by linarith : 0 < c) hβ hδ p w ≤
      entBlockPotential hn (by linarith : 0 < c) hβ hδ p z - (if z.1 = z.2 then 0 else 1) := by
  have hc0 : 0 < c := by linarith
  let M := clockStates n c
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
  have hMc := entBlockCoupling_isMarkovCoupling hn hc0 hβ hδ p
  have hP := entBlockTrans_isStochasticMatrix hn hc0 hβ hδ p
  rcases z with ⟨⟨u₁, sb₁⟩, ⟨u₂, sb₂⟩⟩
  by_cases h12 : (u₁, sb₁) = (u₂, sb₂)
  · simp only [h12, ↓reduceIte, sub_zero]
    rw [entBlockPotential]
    dsimp only
    simp only [↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun w _ ↦ ?_)
    rw [entBlockCoupling_apply]
    dsimp only
    simp only [↓reduceIte]
    by_cases hw : w.1 = w.2
    · simp only [entBlockPotential, hw, ↓reduceIte, mul_zero]
    · rw [ite_eq_right hw, zero_mul]
  · rw [ite_eq_right h12]
    by_cases hu12 : u₁ = u₂
    · subst hu12
      have hsb : sb₁ ≠ sb₂ := fun h ↦ h12 (congrArg (u₁, ·) h)
      have hpot : entBlockPotential hn hc0 hβ hδ p ((u₁, sb₁), (u₁, sb₂)) =
          entSameUPotential hn hc0 hβ hδ p u₁ sb₁ sb₂ := by
        rw [entBlockPotential, ite_eq_right h12, ite_eq_left rfl]
      rw [hpot]
      exact entSameUPotential_drift hn hc hβ hδ p u₁ hsb
    · by_cases hclk0 : u₁.2.1.val = 0 ∧ u₂.2.1.val = 0
      · have hpot : entBlockPotential hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) =
            entSameUPotentialMax n c β δ + 1 := by
          have hceq : u₁.2.1 = u₂.2.1 := Fin.ext (hclk0.1.trans hclk0.2.symm)
          rw [entBlockPotential, ite_eq_right h12, ite_eq_right hu12, ite_eq_left hceq,
            ite_eq_left hclk0.1]
        rw [hpot]
        have hMcS := ((isMarkovCoupling_iff _ _).mp hMc).1
        have hpt : ∀ w,
            entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                entBlockPotential hn hc0 hβ hδ p w ≤
              entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                entSameUPotentialMax n c β δ := fun w ↦ by
          by_cases hw : w.1.1 = w.2.1
          · rcases w with ⟨⟨u', sb'₁⟩, ⟨u'₂, sb'₂⟩⟩
            dsimp only at hw; subst hw
            exact mul_le_mul_of_nonneg_left
              (entBlockPotential_le_Vmax_of_u_eq hn hc0 hβ hδ p).2 (hMcS.nonneg _ _)
          · have h0 : entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w = 0 := by
              rw [entBlockCoupling_apply]
              dsimp only
              rw [ite_eq_right h12, ite_eq_left (Or.inr hclk0), ite_eq_right hw]
            rw [h0, zero_mul, zero_mul]
        calc ∑ w, entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                entBlockPotential hn hc0 hβ hδ p w
            ≤ ∑ w, entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                entSameUPotentialMax n c β δ := Finset.sum_le_sum fun w _ ↦ hpt w
          _ = entSameUPotentialMax n c β δ := by
                rw [← Finset.sum_mul, hMcS.row_sum _, one_mul]
          _ = entSameUPotentialMax n c β δ + 1 - 1 := by ring
      · by_cases hclk_eq : u₁.2.1 = u₂.2.1
        · have h1_pos : 1 ≤ u₁.2.1.val := by
            by_contra! hle
            have hz1 : u₁.2.1.val = 0 := by omega
            have hz2 : u₂.2.1.val = 0 := by rw [← hclk_eq]; exact hz1
            exact hclk0 ⟨hz1, hz2⟩
          have hz1 : u₁.2.1.val ≠ 0 := by omega
          have hpot : entBlockPotential hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) =
              entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - (2 : ℝ) ^ u₁.2.1.val) := by
            rw [entBlockPotential, ite_eq_right h12, ite_eq_right hu12, ite_eq_left hclk_eq,
              ite_eq_right hz1]
          rw [hpot]
          have hc2_false : ¬ (u₁ = u₂ ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0)) := by
            push Not; exact ⟨hu12, fun h1 h2 ↦ hclk0 ⟨h1, h2⟩⟩
          have hpt_split : ∀ w,
              entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                  entBlockPotential hn hc0 hβ hδ p w =
                (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) *
                  ((entStepAdvCond hn hc0 p u₁ sb₁ w.1 * entStepAdvCond hn hc0 p u₂ sb₂ w.2) *
                    entBlockPotential hn hc0 hβ hδ p w) +
                (1 - (2 : ℝ) ^ (-(u₁.2.1.val : ℤ))) *
                  ((entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w.1 *
                    entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w.2) *
                    entBlockPotential hn hc0 hβ hδ p w) := fun w ↦ by
            rw [entBlockCoupling_apply]
            dsimp only
            rw [ite_eq_right h12, ite_eq_right hc2_false, ite_eq_left hclk_eq]
            ring
          simp_rw [hpt_split, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hadv_le :
              ∑ w, (entStepAdvCond hn hc0 p u₁ sb₁ w.1 * entStepAdvCond hn hc0 p u₂ sb₂ w.2) *
                  entBlockPotential hn hc0 hβ hδ p w ≤
                entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ u₁.2.1.val) := by
            have hpt : ∀ w,
                (entStepAdvCond hn hc0 p u₁ sb₁ w.1 * entStepAdvCond hn hc0 p u₂ sb₂ w.2) *
                    entBlockPotential hn hc0 hβ hδ p w ≤
                  (entStepAdvCond hn hc0 p u₁ sb₁ w.1 * entStepAdvCond hn hc0 p u₂ sb₂ w.2) *
                    (entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ u₁.2.1.val)) :=
              fun ⟨w₁, w₂⟩ ↦ by
                by_cases hnext : u₁.2.1.val + 1 < M
                · have hnext2 : u₂.2.1.val + 1 < M := by rw [← hclk_eq]; exact hnext
                  by_cases hc1 : w₁.1.2.1 = ⟨u₁.2.1.val + 1, hnext⟩
                  · by_cases hc2 : w₂.1.2.1 = ⟨u₁.2.1.val + 1, hnext⟩
                    · have hle := entBlockPotential_le_clk_eq hn hc0 hβ hδ p
                        (c₀ := ⟨u₁.2.1.val + 1, hnext⟩) (by simp) hc1 hc2
                      have hpow : (2 : ℝ) ^ (⟨u₁.2.1.val + 1, hnext⟩ : Fin M).val =
                          2 * (2 : ℝ) ^ u₁.2.1.val := by
                        simp [pow_succ']
                      rw [hpow] at hle
                      exact mul_le_mul_of_nonneg_left hle (mul_nonneg
                        (entStepAdvCond_nonneg hn hc0 hβ hδ p _ _ _)
                        (entStepAdvCond_nonneg hn hc0 hβ hδ p _ _ _))
                    · have ha2 : entStepAdvCond hn hc0 p u₂ sb₂ w₂ = 0 := by
                        rw [entStepAdvCond_apply, dite_eq_left hnext2]
                        have hneq : ¬ (w₂.1.1 = u₂.1 ∧ w₂.1.2.1 = ⟨u₂.2.1.val + 1, hnext2⟩ ∧
                            w₂.2 = sb₂) := fun h ↦ hc2 (h.2.1.trans (Fin.ext (by simp [hclk_eq])))
                        rw [ite_eq_right hneq]
                      simp [ha2]
                  · have ha1 : entStepAdvCond hn hc0 p u₁ sb₁ w₁ = 0 := by
                      rw [entStepAdvCond_apply, dite_eq_left hnext]
                      have hneq : ¬ (w₁.1.1 = u₁.1 ∧ w₁.1.2.1 = ⟨u₁.2.1.val + 1, hnext⟩ ∧
                          w₁.2 = sb₁) := fun h ↦ hc1 h.2.1
                      rw [ite_eq_right hneq]
                    simp [ha1]
                · have htop : u₁.2.1.val + 1 = M := by have := u₁.2.1.isLt; omega
                  have hnext2 : ¬ (u₂.2.1.val + 1 < M) := by rw [← hclk_eq]; exact hnext
                  have h2M_eq : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ u₁.2.1.val := by
                    conv_lhs => rw [← htop, pow_succ']
                  by_cases hu'1 : w₁.1 = entInitEpochU hn hc0
                  · by_cases hu'2 : w₂.1 = entInitEpochU hn hc0
                    · rcases w₁ with ⟨u'₁, sb'₁⟩; rcases w₂ with ⟨u'₂, sb'₂⟩
                      dsimp only at hu'1 hu'2; subst hu'1; subst hu'2
                      have hle := (entBlockPotential_le_Vmax_of_u_eq hn hc0 hβ hδ p
                        (u := entInitEpochU hn hc0) (sb₁ := sb'₁) (sb₂ := sb'₂)).2
                      have hsub0 : (2 : ℝ) ^ M - 2 * (2 : ℝ) ^ u₁.2.1.val = 0 := by linarith
                      rw [hsub0, add_zero]
                      exact mul_le_mul_of_nonneg_left hle (mul_nonneg
                        (entStepAdvCond_nonneg hn hc0 hβ hδ p _ _ _)
                        (entStepAdvCond_nonneg hn hc0 hβ hδ p _ _ _))
                    · have ha2 : entStepAdvCond hn hc0 p u₂ sb₂ w₂ = 0 := by
                        rw [entStepAdvCond_apply, dite_eq_right hnext2, ite_eq_right hu'2]
                      simp [ha2]
                  · have ha1 : entStepAdvCond hn hc0 p u₁ sb₁ w₁ = 0 := by
                      rw [entStepAdvCond_apply, dite_eq_right hnext, ite_eq_right hu'1]
                    simp [ha1]
            refine (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq ?_
            rw [← Finset.sum_mul, Fintype.sum_prod_type]
            have hsum_adv : (∑ w₁, ∑ w₂, entStepAdvCond hn hc0 p u₁ sb₁ w₁ *
                entStepAdvCond hn hc0 p u₂ sb₂ w₂) = 1 := by
              have hinner : ∀ w₁, (∑ w₂, entStepAdvCond hn hc0 p u₁ sb₁ w₁ *
                  entStepAdvCond hn hc0 p u₂ sb₂ w₂) = entStepAdvCond hn hc0 p u₁ sb₁ w₁ :=
                fun w₁ ↦ by rw [← Finset.mul_sum, sum_entStepAdvCond hn hc0 hβ hδ p u₂ sb₂, mul_one]
              simp_rw [hinner, sum_entStepAdvCond hn hc0 hβ hδ p u₁ sb₁]
            rw [hsum_adv, one_mul]
          have hstay_le :
              ∑ w, (entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w.1 *
                    entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w.2) *
                  entBlockPotential hn hc0 hβ hδ p w ≤
                entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - (2 : ℝ) ^ u₁.2.1.val) := by
            have hpt : ∀ w,
                (entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w.1 *
                    entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w.2) *
                    entBlockPotential hn hc0 hβ hδ p w ≤
                  (entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w.1 *
                    entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w.2) *
                    (entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - (2 : ℝ) ^ u₁.2.1.val)) :=
              fun ⟨w₁, w₂⟩ ↦ by
                by_cases hc1 : w₁.1.2.1 = u₁.2.1
                · by_cases hc2 : w₂.1.2.1 = u₁.2.1
                  · exact mul_le_mul_of_nonneg_left
                      (entBlockPotential_le_clk_eq hn hc0 hβ hδ p h1_pos hc1 hc2)
                      (mul_nonneg (entStepStayCond_nonneg hn hc0 p _ _ _)
                        (entStepStayCond_nonneg hn hc0 p _ _ _))
                  · have hs2 : entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w₂ = 0 := by
                      rw [entStepStayCond_apply]
                      have hneq : ¬ (w₂.1.1 = u₂.1 ∧ w₂.1.2.1 = u₂.2.1 ∧ w₂.2 = sb₂) :=
                        fun h ↦ hc2 (h.2.1.trans hclk_eq.symm)
                      rw [ite_eq_right hneq]
                    simp [hs2]
                · have hs1 : entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w₁ = 0 := by
                    rw [entStepStayCond_apply]
                    have hneq : ¬ (w₁.1.1 = u₁.1 ∧ w₁.1.2.1 = u₁.2.1 ∧ w₁.2 = sb₁) :=
                      fun h ↦ hc1 h.2.1
                    rw [ite_eq_right hneq]
                  simp [hs1]
            refine (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq ?_
            rw [← Finset.sum_mul, Fintype.sum_prod_type]
            have hsum_stay : (∑ w₁, ∑ w₂,
                entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w₁ *
                  entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w₂) = 1 := by
              have hinner : ∀ w₁, (∑ w₂,
                  entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w₁ *
                    entStepStayCond (β := β) (δ := δ) hn hc0 p u₂ sb₂ w₂) =
                  entStepStayCond (β := β) (δ := δ) hn hc0 p u₁ sb₁ w₁ := fun w₁ ↦ by
                rw [← Finset.mul_sum, sum_entStepStayCond hn hc0 p u₂ sb₂, mul_one]
              simp_rw [hinner, sum_entStepStayCond hn hc0 p u₁ sb₁]
            rw [hsum_stay, one_mul]
          have hpc0 : 0 ≤ (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) := by positivity
          have hpc1 : 0 ≤ 1 - (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) :=
            sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
          have hzp_eq : (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) * (2 : ℝ) ^ u₁.2.1.val = 1 := by
            rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
          have hcomb := add_le_add (mul_le_mul_of_nonneg_left hadv_le hpc0)
            (mul_le_mul_of_nonneg_left hstay_le hpc1)
          have hrhs : (2 : ℝ) ^ (-(u₁.2.1.val : ℤ)) *
                (entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - 2 * (2 : ℝ) ^ u₁.2.1.val)) +
              (1 - (2 : ℝ) ^ (-(u₁.2.1.val : ℤ))) *
                (entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - (2 : ℝ) ^ u₁.2.1.val)) =
              entSameUPotentialMax n c β δ + ((2 : ℝ) ^ M - (2 : ℝ) ^ u₁.2.1.val) - 1 := by
            linear_combination -hzp_eq
          exact hcomb.trans_eq hrhs
        · have hpot : entBlockPotential hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) =
              entSameUPotentialMax n c β δ + (2 : ℝ) ^ M +
                clkGapPotential M u₁.2.1 u₂.2.1 := by
            rw [entBlockPotential, ite_eq_right h12, ite_eq_right hu12, ite_eq_right hclk_eq]
          rw [hpot]
          have hc2_false : ¬ (u₁ = u₂ ∨ (u₁.2.1.val = 0 ∧ u₂.2.1.val = 0)) := by
            push Not
            exact ⟨hu12, fun h1 h2 ↦ hclk_eq (Fin.ext (h1.trans h2.symm))⟩
          have hpt : ∀ w,
              entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                  entBlockPotential hn hc0 hβ hδ p w ≤
                (entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w.1 *
                  entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w.2) *
                    (entSameUPotentialMax n c β δ + (2 : ℝ) ^ M +
                      clkGapPotential M w.1.1.2.1 w.2.1.2.1) := fun ⟨w₁, w₂⟩ ↦ by
            rw [entBlockCoupling_apply]
            dsimp only
            rw [ite_eq_right h12, ite_eq_right hc2_false, ite_eq_right hclk_eq]
            exact mul_le_mul_of_nonneg_left (entBlockPotential_le_clk_add hn hc0 hβ hδ p w₁ w₂)
              (mul_nonneg (hP.nonneg _ _) (hP.nonneg _ _))
          have hsum_rhs :
              (∑ w : ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
                    Fin (entBiasStates (clockStates n c) β δ)) ×
                  ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
                    Fin (entBiasStates (clockStates n c) β δ)),
                (entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w.1 *
                  entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w.2) *
                  (entSameUPotentialMax n c β δ + (2 : ℝ) ^ M +
                    clkGapPotential M w.1.1.2.1 w.2.1.2.1)) =
                (entSameUPotentialMax n c β δ + (2 : ℝ) ^ M) +
                  ∑ c'₁ : Fin (clockStates n c), ∑ c'₂ : Fin (clockStates n c),
                    clkTransMatrix M u₁.2.1 c'₁ * clkTransMatrix M u₂.2.1 c'₂ *
                      clkGapPotential M c'₁ c'₂ := by
            have hmul_split : ∀ w :
                ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
                  Fin (entBiasStates (clockStates n c) β δ)) ×
                ((Fin n × Fin (clockStates n c) × Fin (2 * clockStates n c)) ×
                  Fin (entBiasStates (clockStates n c) β δ)),
                (entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w.1 *
                  entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w.2) *
                  ((entSameUPotentialMax n c β δ + (2 : ℝ) ^ M) +
                    clkGapPotential M w.1.1.2.1 w.2.1.2.1) =
                (entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w.1 *
                  entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w.2) *
                    (entSameUPotentialMax n c β δ + (2 : ℝ) ^ M) +
                  (entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w.1 *
                    entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w.2) *
                    clkGapPotential M w.1.1.2.1 w.2.1.2.1 := fun _ ↦ mul_add _ _ _
            rw [Finset.sum_congr rfl (fun w _ ↦ hmul_split w), Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_mul, Fintype.sum_prod_type]
              have hs : (∑ w₁, ∑ w₂, entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ *
                  entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂) = 1 := by
                have hin : ∀ w₁, (∑ w₂, entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ *
                    entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂) =
                    entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ := fun w₁ ↦ by
                  rw [← Finset.mul_sum, hP.row_sum _, mul_one]
                simp_rw [hin, hP.row_sum _]
              rw [hs, one_mul]
            · rw [Fintype.sum_prod_type]
              have hfac₁ : ∀ w₁ w₂,
                  entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ *
                      entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ *
                      clkGapPotential M w₁.1.2.1 w₂.1.2.1 =
                    ∑ c'₁ : Fin (clockStates n c), ∑ c'₂ : Fin (clockStates n c),
                      (if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                        (if w₂.1.2.1 = c'₂ then entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0) *
                        clkGapPotential M c'₁ c'₂ := fun w₁ w₂ ↦ by
                rw [Fintype.sum_eq_single w₁.1.2.1 (fun c'₁ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
                  simp [h.symm])]
                rw [Fintype.sum_eq_single w₂.1.2.1 (fun c'₂ h ↦ by simp [h.symm])]
                simp
              simp_rw [hfac₁]
              have hsw1 : ∀ w₁,
                  (∑ w₂,
                    ∑ c'₁ : Fin (clockStates n c), ∑ c'₂ : Fin (clockStates n c),
                      (if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                        (if w₂.1.2.1 = c'₂ then entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0) *
                        clkGapPotential M c'₁ c'₂) =
                  ∑ c'₁ : Fin (clockStates n c), ∑ w₂, ∑ c'₂ : Fin (clockStates n c),
                    (if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                      (if w₂.1.2.1 = c'₂ then entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0) *
                      clkGapPotential M c'₁ c'₂ := fun _ ↦ Finset.sum_comm
              simp_rw [hsw1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c'₁ _ ↦ ?_
              have hsw2 : ∀ w₁,
                  (∑ w₂,
                    ∑ c'₂ : Fin (clockStates n c),
                      (if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                        (if w₂.1.2.1 = c'₂ then entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0) *
                        clkGapPotential M c'₁ c'₂) =
                  ∑ c'₂ : Fin (clockStates n c), ∑ w₂,
                    (if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                      (if w₂.1.2.1 = c'₂ then entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0) *
                      clkGapPotential M c'₁ c'₂ := fun _ ↦ Finset.sum_comm
              simp_rw [hsw2]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c'₂ _ ↦ ?_
              simp_rw [← Finset.sum_mul]
              congr 1
              have hsep : (∑ w₁, ∑ w₂,
                  (if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                  (if w₂.1.2.1 = c'₂ then entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0)) =
                  (∑ w₁, if w₁.1.2.1 = c'₁ then entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w₁ else 0) *
                  (∑ w₂, if w₂.1.2.1 = c'₂ then
                    entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w₂ else 0) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
                rw [Finset.mul_sum]
              rw [hsep]
              dsimp only [M]
              congr 1
              · rw [Fintype.sum_prod_type]
                exact entBlockTrans_clk_marginal hn hc0 hβ hδ p u₁ sb₁ c'₁
              · rw [Fintype.sum_prod_type]
                exact entBlockTrans_clk_marginal hn hc0 hβ hδ p u₂ sb₂ c'₂
          have hdrift := clkTransMatrix_gapPotential_drift hM2 hclk_eq
          calc ∑ w, entBlockCoupling hn hc0 hβ hδ p ((u₁, sb₁), (u₂, sb₂)) w *
                  entBlockPotential hn hc0 hβ hδ p w
              ≤ ∑ w, (entBlockTrans hn hc0 hβ hδ p (u₁, sb₁) w.1 *
                    entBlockTrans hn hc0 hβ hδ p (u₂, sb₂) w.2) *
                    (entSameUPotentialMax n c β δ + (2 : ℝ) ^ M +
                      clkGapPotential M w.1.1.2.1 w.2.1.2.1) :=
                Finset.sum_le_sum fun w _ ↦ hpt w
            _ = (entSameUPotentialMax n c β δ + (2 : ℝ) ^ M) +
                  ∑ c'₁ : Fin M, ∑ c'₂ : Fin M,
                    clkTransMatrix M u₁.2.1 c'₁ * clkTransMatrix M u₂.2.1 c'₂ *
                      clkGapPotential M c'₁ c'₂ := hsum_rhs
            _ ≤ entSameUPotentialMax n c β δ + (2 : ℝ) ^ M +
                  clkGapPotential M u₁.2.1 u₂.2.1 - 1 := by
                linarith

end BlockPotentialDrift

/-! ### 3. Full-Chain Mixing Time and Finite-Sample Error Guarantee -/

section FullChainMixing

/-- Full-chain Lyapunov potential on `Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)`
obtained by pulling `entBlockPotential` back along `entProdEquiv n c β δ`. -/
def entFullPotential {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ)
    (p : PMF (Fin n)) (s : Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) : ℝ :=
  entBlockPotential hn hc hβ hδ p
    ((entProdEquiv n c β δ).symm s.1, (entProdEquiv n c β δ).symm s.2)

lemma entFullPotential_nonneg {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (s : Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) :
    0 ≤ entFullPotential hn hc hβ hδ p s :=
  entBlockPotential_nonneg hn hc hβ hδ p _

lemma entFullPotential_le {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (s : Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) :
    entFullPotential hn hc hβ hδ p s ≤
      20 * (n : ℝ) ^ c * (entBiasStates (clockStates n c) β δ : ℝ) *
        Real.logb 2 (entBiasStates (clockStates n c) β δ) := by
  set M := clockStates n c
  set S_b := entBiasStates M β δ
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by have := clockStates_ge_two hn hc; omega) hβ hδ
  have hlogSb : 0 ≤ Real.logb 2 (S_b : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ S_b))
  have h2M : (2 : ℝ) ^ M < 4 * (n : ℝ) ^ c := two_pow_clockStates_lt hn hc
  have h1 := entBlockPotential_le hn hc hβ hδ p
    ((entProdEquiv n c β δ).symm s.1, (entProdEquiv n c β δ).symm s.2)
  have h2 : 5 * (2 : ℝ) ^ M * (S_b : ℝ) * Real.logb 2 S_b ≤
      5 * (4 * (n : ℝ) ^ c) * (S_b : ℝ) * Real.logb 2 S_b := by
    gcongr
  exact h1.trans (h2.trans_eq (by ring))

lemma entFullPotential_drift {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 1 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (p : PMF (Fin n))
    (s : Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) :
    ∑ w, entFullCoupling hn (by linarith : 0 < c) hβ hδ p s w *
        entFullPotential hn (by linarith : 0 < c) hβ hδ p w ≤
      entFullPotential hn (by linarith : 0 < c) hβ hδ p s - (if s.1 = s.2 then 0 else 1) := by
  have hc0 : 0 < c := by linarith
  let e := entProdEquiv n c β δ
  have hsum : (∑ w, entFullCoupling hn hc0 hβ hδ p s w * entFullPotential hn hc0 hβ hδ p w) =
      ∑ v, entBlockCoupling hn hc0 hβ hδ p (e.symm s.1, e.symm s.2) v *
        entBlockPotential hn hc0 hβ hδ p v := by
    simp_rw [entFullCoupling_apply, entFullPotential]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [e.symm.sum_comp fun a ↦ ∑ b, entBlockCoupling hn hc0 hβ hδ p (e.symm s.1, e.symm s.2)
      (a, e.symm b) * entBlockPotential hn hc0 hβ hδ p (a, e.symm b)]
    exact Finset.sum_congr rfl fun a _ ↦ e.symm.sum_comp fun b ↦
      entBlockCoupling hn hc0 hβ hδ p (e.symm s.1, e.symm s.2) (a, b) *
        entBlockPotential hn hc0 hβ hδ p (a, b)
  rw [hsum, entFullPotential]
  have hiff : (e.symm s.1 = e.symm s.2) ↔ s.1 = s.2 := e.symm.injective.eq_iff
  simpa only [hiff] using entBlockPotential_drift hn hc hβ hδ p (e.symm s.1, e.symm s.2)

/-- Summability and uniform `20 n^c S_b log₂ S_b` expected coalescence bound for
`entFullCoupling` (`lem:sample_comp`). -/
theorem summable_and_expectedCoalescence_entFullCoupling_le {n : ℕ} (hn : 2 ≤ n)
    {c β δ : ℝ} (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n))
    (s₁ s₂ : Fin (entTotalStates n c β δ)) :
    Summable (nonCoalesceProb (entFullCoupling hn (by linarith : 0 < c) hβ hδ p) s₁ s₂) ∧
      expectedCoalescence (entFullCoupling hn (by linarith : 0 < c) hβ hδ p) s₁ s₂ ≤
        20 * (n : ℝ) ^ c * (entBiasStates (clockStates n c) β δ : ℝ) *
          Real.logb 2 (entBiasStates (clockStates n c) β δ) := by
  have hc0 : 0 < c := by linarith
  let Q := entFullCoupling hn hc0 hβ hδ p
  let Φ := entFullPotential hn hc0 hβ hδ p
  have hQ : IsStochasticMatrix Q :=
    ((isMarkovCoupling_iff _ _).mp (entFullCoupling_isMarkovCoupling hn hc0 hβ hδ p)).1
  have hnc_step (s : ℕ) (z : Fin (entTotalStates n c β δ) × Fin (entTotalStates n c β δ)) :
      nonCoalesceProb Q z.1 z.2 s ≤ (Q ^ s *ᵥ Φ) z - (Q ^ (s + 1) *ᵥ Φ) z := by
    have h1 : (Q ^ (s + 1) *ᵥ Φ) z =
        ∑ y, (Q ^ s) z y * ∑ w, Q y w * Φ w := by
      simp only [Matrix.mulVec, dotProduct, pow_succ, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    have h2 : ∑ y, (Q ^ s) z y * ∑ w, Q y w * Φ w ≤
        ∑ y, (Q ^ s) z y * (Φ y - if y.1 = y.2 then 0 else 1) :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (entFullPotential_drift hn hc hβ hδ p y) ((hQ.pow s).nonneg z y)
    have h3 : (∑ y, (Q ^ s) z y * (Φ y - if y.1 = y.2 then 0 else 1)) =
        (Q ^ s *ᵥ Φ) z - nonCoalesceProb Q z.1 z.2 s := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [nonCoalesceProb_def]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y.1 = y.2 <;> simp [hy]
    linarith
  have hrange (t : ℕ) :
      ∑ s ∈ Finset.range t, nonCoalesceProb Q s₁ s₂ s ≤ Φ (s₁, s₂) - (Q ^ t *ᵥ Φ) (s₁, s₂) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      linarith [hnc_step t (s₁, s₂)]
  have hpot_nn (t : ℕ) : 0 ≤ (Q ^ t *ᵥ Φ) (s₁, s₂) :=
    Finset.sum_nonneg fun w _ ↦
      mul_nonneg ((hQ.pow t).nonneg (s₁, s₂) w) (entFullPotential_nonneg hn hc0 hβ hδ p w)
  have hbd (t : ℕ) :
      ∑ s ∈ Finset.range t, nonCoalesceProb Q s₁ s₂ s ≤
        20 * (n : ℝ) ^ c * (entBiasStates (clockStates n c) β δ : ℝ) *
          Real.logb 2 (entBiasStates (clockStates n c) β δ) :=
    (hrange t).trans ((sub_le_self _ (hpot_nn t)).trans (entFullPotential_le hn hc0 hβ hδ p _))
  have hSumm : Summable (nonCoalesceProb Q s₁ s₂) :=
    summable_of_sum_range_le (fun t ↦ nonCoalesceProb_nonneg hQ s₁ s₂ t) hbd
  exact ⟨hSumm, by rw [expectedCoalescence_def]; exact hSumm.tsum_le_of_sum_range_le hbd⟩

/-- Full-chain `(1/4)`-mixing time bound for `entEstMachine` (`thm:couple`, `lem:sample_comp`):
`t_mix ≤ 80 * n^c * S_b * log₂ S_b`. -/
theorem entEstMachine_mixingTime_quarter_le {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    (((entEstMachine hn (by linarith : 0 < c) hβ hδ).transMatrix p).mixingTime
        (entStationary hn (by linarith : 0 < c) hβ hδ p) (1 / 4 : ℝ) : ℝ) ≤
      80 * (n : ℝ) ^ c * (entBiasStates (clockStates n c) β δ : ℝ) *
        Real.logb 2 (entBiasStates (clockStates n c) β δ) := by
  have hc0 : 0 < c := by linarith
  have hPQ := entFullCoupling_isMarkovCoupling hn hc0 hβ hδ p
  have hQc := entFullCoupling_isCoalescentCoupling hn hc0 hβ hδ p
  have hπ := entStationary_isStationaryMeasure hn hc0 hβ hδ p
  have hπp := entStationary_isProbDist hn hc0 hβ hδ p
  have hB : ∀ s₁ s₂,
      Summable (nonCoalesceProb (entFullCoupling hn hc0 hβ hδ p) s₁ s₂) ∧
        expectedCoalescence (entFullCoupling hn hc0 hβ hδ p) s₁ s₂ ≤
          20 * (n : ℝ) ^ c * (entBiasStates (clockStates n c) β δ : ℝ) *
            Real.logb 2 (entBiasStates (clockStates n c) β δ) :=
    summable_and_expectedCoalescence_entFullCoupling_le hn hc hβ hδ p
  have hmix := mixingTime_quarter_le_four_mul_of_coalescent hPQ hQc hπ hπp
    (fun s₁ s₂ ↦ (hB s₁ s₂).1) (fun s₁ s₂ ↦ (hB s₁ s₂).2)
  exact hmix.trans_eq (by ring)

/-- Quantitative `δ`-mixing time bound (`eq:del_mix_upper`) for the full `entEstMachine` chain. -/
theorem entEstMachine_mixingTime_le {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    ((entEstMachine hn (by linarith : 0 < c) hβ hδ).transMatrix p).mixingTime
        (entStationary hn (by linarith : 0 < c) hβ hδ p) δ ≤
      Nat.ceil (Real.logb 2 (1 / δ)) *
        Nat.floor (80 * (n : ℝ) ^ c * (entBiasStates (clockStates n c) β δ : ℝ) *
          Real.logb 2 (entBiasStates (clockStates n c) β δ)) := by
  have hc0 : 0 < c := by linarith
  set P := (entEstMachine hn hc0 hβ hδ).transMatrix p
  set π := entStationary hn hc0 hβ hδ p
  have hP := (entEstMachine hn hc0 hβ hδ).transMatrix_isStochasticMatrix p
  have hPQ := entFullCoupling_isMarkovCoupling hn hc0 hβ hδ p
  have hπ := entStationary_isStationaryMeasure hn hc0 hβ hδ p
  have hπp := entStationary_isProbDist hn hc0 hβ hδ p
  have hSumm : ∀ s₁ s₂, Summable (nonCoalesceProb (entFullCoupling hn hc0 hβ hδ p) s₁ s₂) :=
    fun s₁ s₂ ↦ (summable_and_expectedCoalescence_entFullCoupling_le hn hc hβ hδ p s₁ s₂).1
  obtain ⟨t₀, ht₀⟩ := exists_maxTvDist_le_of_coalescent hPQ hπ hπp hSumm
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hmax : P.maxTvDist π (P.mixingTime π (1 / 4 : ℝ)) ≤ 1 / 4 :=
    Matrix.maxTvDist_mixingTime_le ⟨t₀, ht₀⟩
  have hamp := mixingTime_le_ceil_logb_mul_mixingTime hP hπ hπp hδ hmax
  have hqtr := entEstMachine_mixingTime_quarter_le hn hc hβ hδ p
  exact hamp.trans (Nat.mul_le_mul_left _ (Nat.le_floor hqtr))

/-- Finite-sample `ε`-error probability bound on the full `entEstEstimator` Markov chain: for all
`t` at least the full-chain `δ`-mixing time, `errProb p ε t ≤ 2 * δ`. -/
theorem entEstEstimator_errProb_le_two_mul_of_mixingTime {n : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n)
    (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + psiC c n + β ≤ ε)
    (p : PMF (Fin n)) {t : ℕ}
    (ht : ((entEstMachine hn (by linarith : 0 < c) hβ hδ).transMatrix p).mixingTime
        (entStationary hn (by linarith : 0 < c) hβ hδ p) δ ≤ t) :
    (entEstEstimator hn (by linarith : 0 < c) hβ hδ).errProb p ε t ≤ 2 * δ := by
  classical
  have hc0 : 0 < c := by linarith
  set mach := entEstMachine hn hc0 hβ hδ
  set est := entEstEstimator hn hc0 hβ hδ
  set P := mach.transMatrix p
  set π := entStationary hn hc0 hβ hδ p
  have hP := mach.transMatrix_isStochasticMatrix p
  have hPQ := entFullCoupling_isMarkovCoupling hn hc0 hβ hδ p
  have hπ := entStationary_isStationaryMeasure hn hc0 hβ hδ p
  have hπp := entStationary_isProbDist hn hc0 hβ hδ p
  have hSumm : ∀ s₁ s₂, Summable (nonCoalesceProb (entFullCoupling hn hc0 hβ hδ p) s₁ s₂) :=
    fun s₁ s₂ ↦ (summable_and_expectedCoalescence_entFullCoupling_le hn hc hβ hδ p s₁ s₂).1
  obtain ⟨tδ, htδ⟩ := exists_maxTvDist_le_of_coalescent hPQ hπ hπp hSumm hδ
  have hmix : P.maxTvDist π (P.mixingTime π δ) ≤ δ := Matrix.maxTvDist_mixingTime_le ⟨tδ, htδ⟩
  have ht_tv : P.maxTvDist π t ≤ δ := ((Matrix.maxTvDist_antitone hP hπ) ht).trans hmix
  let distVec : Fin (entTotalStates n c β δ) → ℝ := fun s ↦ (mach.stateDist p t s).toReal
  have hdist_eq : distVec = Pi.single mach.init (1 : ℝ) ᵥ* P ^ t := by
    ext s
    have hvec := congrFun (mach.stateDist_toProbDist_eq_vecMul p t) s
    simp_rw [PMF.toProbDist_apply] at hvec
    change (mach.stateDist p t s).toReal = (Pi.single mach.init (1 : ℝ) ᵥ* P ^ t) s
    rw [hvec, Matrix.vecMul, dotProduct, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w = mach.init
    · subst hw; simp [PMF.pure_apply, P]
    · simp [PMF.pure_apply, hw]
  have htv_dist : tvDistVec distVec π ≤ δ := by
    rw [hdist_eq]
    exact (tvDistVec_vecMul_pow_le_maxTvDist P π t (isProbDist_pi_single _)).trans ht_tv
  let bad : Finset (Fin (entTotalStates n c β δ)) :=
    Finset.univ.filter fun s ↦ |est.estimate s - shannonEntropyBits p| > ε
  have hsum_eq : ∑ s, distVec s = ∑ s, π s := by
    rw [pmfSumToRealEqOne' (mach.stateDist p t), hπp.sum_eq_one]
  have hdiff_le : ∑ s ∈ bad, (distVec s - π s) ≤ δ :=
    (le_abs_self _).trans ((abs_sum_sub_le_tvDistVec hsum_eq bad).trans htv_dist)
  have hstat_le : ∑ s ∈ bad, π s ≤ δ := by
    have hst := (entStationary_errProb_eq hn hc0 hβ hδ p ε).trans_le
      (entStationary_bias_errProb_le hn hc hβ hδ hε p)
    rwa [← Finset.sum_filter] at hst
  rw [est.errProb_eq_sum_ite p ε t, entEstEstimator_machine, ← Finset.sum_filter]
  have hadd : ∑ s ∈ bad, distVec s = ∑ s ∈ bad, π s + ∑ s ∈ bad, (distVec s - π s) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  change ∑ s ∈ bad, distVec s ≤ 2 * δ
  linarith

end FullChainMixing

end Papers.arxiv_2406_06312

end
