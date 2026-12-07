module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v2), https://arxiv.org/abs/2406.18383v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.CondEntropyEq

/-!
# Subadditivity of Non-Aligned Block Entropy Under Real Addition

Proof that the lower and upper non-aligned block entropies $\underline{h}$ and $\overline{h}$ are
subadditive with respect to modular real addition on binary sequences
(`Theorem~\ref{thm:subadditive}`), via the carry-bit entropy decomposition and the
negation-shift reduction (`Lemma~\ref{lem:simplification}`).

## Main declarations
- `lem_simplification_lower`, `lem_simplification_upper`, `lem_simplification`:
  reduction of the lower difference bounds
  $\underline{h}(x) - \overline{h}(y) \le \underline{h}(x+y)$ and
  $\overline{h}(x) - \overline{h}(y) \le \overline{h}(x+y)$ to the upper sum bounds
  (`Lemma~\ref{lem:simplification}`).
- `thm_subadditive_lower`, `thm_subadditive_upper`, `thm_subadditive`:
  full subadditivity inequalities
  $\underline{h}(x) - \overline{h}(y) \le \underline{h}(x+y) \le \underline{h}(x) + \overline{h}(y)$
  and
  $\overline{h}(x) - \overline{h}(y) \le \overline{h}(x+y) \le \overline{h}(x) + \overline{h}(y)$
  (`Theorem~\ref{thm:subadditive}`).

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v2`), Section 3:
- `Lemma~\ref{lem:simplification}`: `lem_simplification_lower`, `lem_simplification_upper`,
  `lem_simplification`.
- `Theorem~\ref{thm:subadditive}`: `thm_subadditive_lower`, `thm_subadditive_upper`,
  `thm_subadditive`.

## Formalization Notes
See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2406.18383v2`
concerning the unnumbered marginal display on line 548 and the cylinder-measure product formula
on line 1062.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_18383

/-! ### 1. Block Entropy Vanishing for Eventually Constant and Dyadic Sequences -/

section EventuallyConstant

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_true_of_not_isProperDigits {x : ℕ → Bool}
    (hx : ¬ Real.IsProperDigits (fun n ↦ boolToFin2 (x n))) :
    ∃ N : ℕ, ∀ n ≥ N, x n = true := by
  obtain ⟨N, hN⟩ := Real.not_isProperDigits_iff.mp hx
  refine ⟨N, fun n hn ↦ ?_⟩
  have h := hN n hn
  cases hxn : x n <;> simp [hxn, boolToFin2_def] at h ⊢

private lemma tendsto_const_div_add_sub_nat (c : ℝ) (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ c / ((n + 1 - ℓ : ℕ) : ℝ)) atTop (nhds 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 - (ℓ : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  refine ((tendsto_const_nhds (x := c)).div_atTop hsub).congr' ?_
  filter_upwards [eventually_ge_atTop ℓ] with n hn
  have hcast : ((n + 1 - ℓ : ℕ) : ℝ) = (n : ℝ) + 1 - (ℓ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hcast]

private lemma tendsto_blockEntropyWord_zero_of_eventually_const {x : ℕ → Bool} {b : Bool} {N : ℕ}
    (hx : ∀ n ≥ N, x n = b) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Tendsto (fun n : ℕ ↦ blockEntropyWord (List.infPrefix x n) ℓ) atTop (nhds 0) := by
  classical
  let u₀ : Fin ℓ → Bool := fun _ ↦ b
  have hfreq_ne : ∀ u : Fin ℓ → Bool, u ≠ u₀ →
      Tendsto (fun n : ℕ ↦ blockFreq (blockToWord u) (List.infPrefix x n)) atTop (nhds 0) := by
    intro u hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_add_sub_nat (N : ℝ) ℓ)
      (Eventually.of_forall fun n ↦ ?_) ?_
    · rw [blockFreq_def]
      positivity
    · filter_upwards [eventually_ge_atTop (N + ℓ)] with n hn
      rw [blockFreq_def, blockToWord_length, List.length_infPrefix]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [occ_blockToWord_eq_card_filter hℓ u (List.infPrefix x n), List.length_infPrefix]
      have hsub : ((Finset.range (n + 1 - ℓ)).filter fun i ↦
          wordToBlock (List.infPrefix x n) i = u) ⊆ Finset.range N := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        by_contra hge
        have hiN : N ≤ i := not_lt.mp hge
        apply hu
        rw [← hi.2]
        funext k
        simp only [wordToBlock_def, u₀]
        have hk_lt : i + k.1 < (List.infPrefix x n).length := by
          rw [List.length_infPrefix]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
          Option.getD_some, List.getElem_infPrefix]
        exact hx (i + k.1) (by omega)
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
  have hfreq_eq :
      Tendsto (fun n : ℕ ↦ blockFreq (blockToWord u₀) (List.infPrefix x n)) atTop (nhds 1) := by
    have hsum_tend :
        Tendsto (fun n : ℕ ↦ ∑ u ∈ Finset.univ.erase u₀,
          blockFreq (blockToWord u) (List.infPrefix x n)) atTop (nhds 0) := by
      simpa using tendsto_finset_sum_real (Finset.univ.erase u₀)
        fun u hu ↦ hfreq_ne u (Finset.ne_of_mem_erase hu)
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_tend :
      Tendsto (fun n : ℕ ↦ 1 - ∑ u ∈ Finset.univ.erase u₀,
        blockFreq (blockToWord u) (List.infPrefix x n)) atTop (nhds 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (N + ℓ)] with n hn
    have hsum_all : ∑ u : Fin ℓ → Bool, blockFreq (blockToWord u) (List.infPrefix x n) = 1 := by
      simp_rw [blockFreq_def, blockToWord_length, List.length_infPrefix, ← Finset.sum_div,
        ← Nat.cast_sum]
      have hocc := sum_occ_blockToWord hℓ (List.infPrefix x n)
      rw [List.length_infPrefix] at hocc
      rw [hocc, div_self]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u : Fin ℓ → Bool ↦ blockFreq (blockToWord u) (List.infPrefix x n)) (Finset.mem_univ u₀)
    linarith
  have hcont : Continuous negMulLog2 := Real.continuous_negMulLog.div_const (Real.log 2)
  have hsum_lim :
      Tendsto (fun n : ℕ ↦ ∑ u : Fin ℓ → Bool,
        negMulLog2 (blockFreq (blockToWord u) (List.infPrefix x n))) atTop
        (nhds (∑ u : Fin ℓ → Bool, negMulLog2 (if u = u₀ then 1 else 0))) := by
    refine tendsto_finset_sum_real Finset.univ fun u _ ↦ ?_
    split_ifs with hu
    · rw [hu]
      exact hcont.continuousAt.tendsto.comp hfreq_eq
    · exact hcont.continuousAt.tendsto.comp (hfreq_ne u hu)
  have hzero : (∑ u : Fin ℓ → Bool, negMulLog2 (if u = u₀ then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs <;> simp [negMulLog2_def]
  rw [hzero] at hsum_lim
  simpa [blockEntropyWord_def, div_eq_inv_mul] using hsum_lim.div_const (ℓ : ℝ)

private lemma blockEntropy_eq_zero_of_eventually_const {x : ℕ → Bool} {b : Bool} {N : ℕ}
    (hx : ∀ n ≥ N, x n = b) :
    lowerBlockEntropy x = 0 ∧ upperBlockEntropy x = 0 := by
  have hlen : ∀ ℓ ≥ 1, lowerBlockEntropyLen ℓ x = 0 ∧ upperBlockEntropyLen ℓ x = 0 := by
    intro ℓ hℓ
    have ht := tendsto_blockEntropyWord_zero_of_eventually_const hx hℓ
    exact ⟨ht.liminf_eq, ht.limsup_eq⟩
  have hlow_ev : (fun ℓ ↦ lowerBlockEntropyLen ℓ x) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
    eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ (hlen ℓ hℓ).1⟩
  have hup_ev : (fun ℓ ↦ upperBlockEntropyLen ℓ x) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
    eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ (hlen ℓ hℓ).2⟩
  refine ⟨?_, ?_⟩
  · have ht := (tendsto_lowerBlockEntropyLen x).congr' hlow_ev
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · have ht := (tendsto_upperBlockEntropyLen x).congr' hup_ev
    exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma seqToReal_eq_div_two_pow_of_eventually_true {x : ℕ → Bool} {N : ℕ}
    (hx : ∀ n ≥ N, x n = true) :
    ∃ m : ℕ, seqToReal x = (m : ℝ) / (2 : ℝ) ^ N := by
  let a : ℕ → Fin 2 := fun n ↦ boolToFin2 (x n)
  have hshift_one : Real.ofDigits (fun i ↦ a (i + N)) = 1 := by
    refine (Real.ofDigits_eq_one_iff one_lt_two).2 fun i ↦ ?_
    simp [a, hx (i + N) (by omega), boolToFin2_def]
  have hdecomp := Real.ofDigits_eq_sum_add_ofDigits a N
  rw [hshift_one] at hdecomp
  norm_num at hdecomp
  let m : ℕ := (∑ i ∈ Finset.range N, (a i : ℕ) * 2 ^ (N - 1 - i)) + 1
  refine ⟨m, ?_⟩
  rw [seqToReal_def]
  change Real.ofDigits a = (m : ℝ) / (2 : ℝ) ^ N
  have hpow_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [eq_div_iff hpow_ne, hdecomp, add_mul, Finset.sum_mul, inv_mul_cancel₀ hpow_ne]
  dsimp only [m]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i < N := Finset.mem_range.1 hi
  rw [Real.ofDigitsTerm, mul_assoc]
  congr 1
  have hpow_eq : ((2 : ℝ) ^ (i + 1))⁻¹ * (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1 - i) := by
    have hN_eq : (2 : ℝ) ^ N = (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ (N - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hN_eq, inv_mul_cancel_left₀ (by positivity)]
  simpa using hpow_eq

private lemma binaryAdd_eventually_false_of_not_isProperDigits {x y : ℕ → Bool}
    (hx : ¬ Real.IsProperDigits (fun n ↦ boolToFin2 (x n)))
    (hy : ¬ Real.IsProperDigits (fun n ↦ boolToFin2 (y n))) :
    ∃ N : ℕ, ∀ n ≥ N, binaryAdd x y n = false := by
  obtain ⟨N₁, hN₁⟩ := eventually_true_of_not_isProperDigits hx
  obtain ⟨N₂, hN₂⟩ := eventually_true_of_not_isProperDigits hy
  obtain ⟨m₁, hm₁⟩ := seqToReal_eq_div_two_pow_of_eventually_true hN₁
  obtain ⟨m₂, hm₂⟩ := seqToReal_eq_div_two_pow_of_eventually_true hN₂
  let K := N₁ + N₂
  let M := m₁ * 2 ^ N₂ + m₂ * 2 ^ N₁
  have hsum : seqToReal x + seqToReal y = (M : ℝ) / (2 : ℝ) ^ K := by
    rw [hm₁, hm₂]
    dsimp only [M, K]
    rw [pow_add]
    push_cast
    have h1 : (2 : ℝ) ^ N₁ ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ N₂ ≠ 0 := by positivity
    field_simp
  let r := M % 2 ^ K
  let q := M / 2 ^ K
  have hdiv_mod : (M : ℝ) / (2 : ℝ) ^ K = (q : ℝ) + (r : ℝ) / (2 : ℝ) ^ K := by
    have hnat : M = 2 ^ K * q + r := (Nat.div_add_mod M (2 ^ K)).symm
    have hcast : (M : ℝ) = (2 : ℝ) ^ K * (q : ℝ) + (r : ℝ) := by exact_mod_cast hnat
    have hpow_ne : (2 : ℝ) ^ K ≠ 0 := by positivity
    rw [hcast, add_div, mul_div_cancel_left₀ _ hpow_ne]
  have hr_lt : (r : ℝ) / (2 : ℝ) ^ K < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.mod_lt M (Nat.two_pow_pos K)
  have hr_nn : 0 ≤ (r : ℝ) / (2 : ℝ) ^ K := by positivity
  have hfract : Int.fract (seqToReal x + seqToReal y) = (r : ℝ) / (2 : ℝ) ^ K := by
    rw [hsum, hdiv_mod, ← Int.cast_natCast q, Int.fract_intCast_add,
      Int.fract_eq_self.2 ⟨hr_nn, hr_lt⟩]
  have hterm : Real.IsTerminatingDigits (Real.digits (Int.fract (seqToReal x + seqToReal y)) 2) :=
    (Real.isTerminatingDigits_digits_iff one_lt_two
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).2 ⟨r, K, hfract⟩
  obtain ⟨N, hN⟩ := hterm
  refine ⟨N, fun n hn ↦ ?_⟩
  have h0 := hN n hn
  rw [binaryAdd_def, realToSeq_def]
  dsimp only
  rw [fin2ToBool_def]
  simp [h0]

end EventuallyConstant

/-! ### 2. Negation-Shift Reduction (`Lemma~\ref{lem:simplification}`) -/

section Simplification

/-- Item 1 of `Lemma~\ref{lem:simplification}`: lower difference bound for $\underline{h}$
follows from the upper sum bound for $\underline{h}$. -/
theorem lem_simplification_lower
    (h : ∀ x y : ℕ → Bool, lowerBlockEntropy (binaryAdd x y) ≤
      lowerBlockEntropy x + upperBlockEntropy y)
    (x y : ℕ → Bool) :
    lowerBlockEntropy x - upperBlockEntropy y ≤ lowerBlockEntropy (binaryAdd x y) := by
  by_cases hx : Real.IsProperDigits (fun n ↦ boolToFin2 (x n))
  · have hstep := h (binaryAdd x y) (binaryNeg y)
    rw [binaryAdd_binaryNeg_of_isProper hx y] at hstep
    have hneg : upperBlockEntropy (binaryNeg y) = upperBlockEntropy y := by
      simp_rw [upperBlockEntropy_def, upperBlockEntropyLen_def, blockEntropyWord_binaryNeg]
    rw [hneg] at hstep
    linarith
  · obtain ⟨N, hN⟩ := eventually_true_of_not_isProperDigits hx
    have hx0 := (blockEntropy_eq_zero_of_eventually_const hN).1
    have hy0 : 0 ≤ upperBlockEntropy y := by
      have ht := tendsto_upperBlockEntropyLen y
      exact ge_of_tendsto' ht fun ℓ ↦
        (lowerBlockEntropyLen_bounds ℓ y).1.trans (lowerBlockEntropyLen_bounds ℓ y).2.1
    have hz0 : 0 ≤ lowerBlockEntropy (binaryAdd x y) := by
      have ht := tendsto_lowerBlockEntropyLen (binaryAdd x y)
      exact ge_of_tendsto' ht fun ℓ ↦ (lowerBlockEntropyLen_bounds ℓ (binaryAdd x y)).1
    linarith

/-- Item 2 of `Lemma~\ref{lem:simplification}`: lower difference bound for $\overline{h}$
follows from the upper sum bound for $\overline{h}$. -/
theorem lem_simplification_upper
    (h : ∀ x y : ℕ → Bool, upperBlockEntropy (binaryAdd x y) ≤
      upperBlockEntropy x + upperBlockEntropy y)
    (x y : ℕ → Bool) :
    upperBlockEntropy x - upperBlockEntropy y ≤ upperBlockEntropy (binaryAdd x y) := by
  by_cases hx : Real.IsProperDigits (fun n ↦ boolToFin2 (x n))
  · have hstep := h (binaryAdd x y) (binaryNeg y)
    rw [binaryAdd_binaryNeg_of_isProper hx y] at hstep
    have hneg : upperBlockEntropy (binaryNeg y) = upperBlockEntropy y := by
      simp_rw [upperBlockEntropy_def, upperBlockEntropyLen_def, blockEntropyWord_binaryNeg]
    rw [hneg] at hstep
    linarith
  · obtain ⟨N, hN⟩ := eventually_true_of_not_isProperDigits hx
    have hx0 := (blockEntropy_eq_zero_of_eventually_const hN).2
    have hy0 : 0 ≤ upperBlockEntropy y := by
      have ht := tendsto_upperBlockEntropyLen y
      exact ge_of_tendsto' ht fun ℓ ↦
        (lowerBlockEntropyLen_bounds ℓ y).1.trans (lowerBlockEntropyLen_bounds ℓ y).2.1
    have hz0 : 0 ≤ upperBlockEntropy (binaryAdd x y) := by
      have ht := tendsto_upperBlockEntropyLen (binaryAdd x y)
      exact ge_of_tendsto' ht fun ℓ ↦
        (lowerBlockEntropyLen_bounds ℓ (binaryAdd x y)).1.trans
          (lowerBlockEntropyLen_bounds ℓ (binaryAdd x y)).2.1
    linarith

/-- `Lemma~\ref{lem:simplification}`: both lower difference bounds follow from the corresponding
upper sum bounds. -/
theorem lem_simplification :
    ((∀ x y : ℕ → Bool, lowerBlockEntropy (binaryAdd x y) ≤
        lowerBlockEntropy x + upperBlockEntropy y) →
      ∀ x y : ℕ → Bool, lowerBlockEntropy x - upperBlockEntropy y ≤
        lowerBlockEntropy (binaryAdd x y)) ∧
    ((∀ x y : ℕ → Bool, upperBlockEntropy (binaryAdd x y) ≤
        upperBlockEntropy x + upperBlockEntropy y) →
      ∀ x y : ℕ → Bool, upperBlockEntropy x - upperBlockEntropy y ≤
        upperBlockEntropy (binaryAdd x y)) :=
  ⟨lem_simplification_lower, lem_simplification_upper⟩

end Simplification

/-! ### 3. Carry-Bit Encoding and Finite-Block Entropy Inequality -/

section CarryBit

private def prefixNatVal (x : ℕ → Bool) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (if x j then 1 else 0) * 2 ^ (m - 1 - j)

private def blockNatVal {k : ℕ} (b : Fin k → Bool) : ℕ :=
  ∑ r : Fin k, (if b r then 1 else 0) * 2 ^ (k - 1 - r.1)

private def natValToBlock (k : ℕ) (m : ℕ) : Fin k → Bool :=
  fun r ↦ decide ((m / 2 ^ (k - 1 - r.1)) % 2 = 1)

private lemma blockNatVal_lt_two_pow {k : ℕ} (b : Fin k → Bool) :
    blockNatVal b < 2 ^ k := by
  induction k with
  | zero =>
    simp [blockNatVal]
  | succ m ih =>
    rw [blockNatVal, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have htail : ∑ x : Fin m, (if b x.succ then 1 else 0) * 2 ^ (m - x.succ.1) =
        blockNatVal (fun x : Fin m ↦ b x.succ) := by
      rw [blockNatVal]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2
      simp only [Fin.val_succ]
      omega
    rw [htail]
    have hlt := ih (fun x : Fin m ↦ b x.succ)
    have hhead : (if b 0 then 1 else 0) * 2 ^ m ≤ 2 ^ m := by
      cases b 0 <;> simp
    rw [pow_succ']
    omega

private lemma natValToBlock_blockNatVal {k : ℕ} (b : Fin k → Bool) :
    natValToBlock k (blockNatVal b) = b := by
  induction k with
  | zero =>
    funext r
    exact Fin.elim0 r
  | succ m ih =>
    let tail : Fin m → Bool := fun x ↦ b x.succ
    have hdecomp : blockNatVal b = (if b 0 then 1 else 0) * 2 ^ m + blockNatVal tail := by
      rw [blockNatVal, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      rw [blockNatVal]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2
      simp only [Fin.val_succ]
      omega
    have htail_lt : blockNatVal tail < 2 ^ m := blockNatVal_lt_two_pow tail
    funext r
    refine Fin.cases ?_ ?_ r
    · simp only [natValToBlock, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hdecomp]
      rw [mul_comm ((if b 0 then 1 else 0)) (2 ^ m),
        Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt htail_lt, add_zero]
      cases b 0 <;> simp
    · intro j
      have hexp : m = (m - 1 - j.1) + (j.1 + 1) := by omega
      have hpow : 2 ^ m = 2 ^ (m - 1 - j.1) * 2 ^ (j.1 + 1) := by
        conv_lhs => rw [hexp, pow_add]
      have hdiv : blockNatVal b / 2 ^ (m - 1 - j.1) =
          (if b 0 then 1 else 0) * 2 ^ (j.1 + 1) + blockNatVal tail / 2 ^ (m - 1 - j.1) := by
        rw [hdecomp, hpow, ← mul_assoc, mul_comm ((if b 0 then 1 else 0)) (2 ^ (m - 1 - j.1)),
          mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _)]
      have hmod : (blockNatVal b / 2 ^ (m - 1 - j.1)) % 2 =
          (blockNatVal tail / 2 ^ (m - 1 - j.1)) % 2 := by
        rw [hdiv, pow_succ, ← mul_assoc, mul_comm _ 2, Nat.mul_add_mod]
      have hidx : m + 1 - 1 - j.succ.1 = m - 1 - j.1 := by
        simp only [Fin.val_succ]
        omega
      simp only [natValToBlock, hidx, hmod]
      exact congrFun (ih tail) j

private lemma two_pow_mul_seqToReal (x : ℕ → Bool) (m : ℕ) :
    (2 : ℝ) ^ m * seqToReal x =
      (prefixNatVal x m : ℝ) + seqToReal (fun j ↦ x (j + m)) := by
  rw [seqToReal_def, seqToReal_def]
  have hmul := Real.mul_pow_ofDigits_eq (fun n ↦ boolToFin2 (x n)) m
  norm_num at hmul
  rw [hmul]
  congr 1
  dsimp only [prefixNatVal]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases x j <;> simp [boolToFin2_def]

private lemma prefixNatVal_add (x : ℕ → Bool) {i k n : ℕ} (hik : i + k ≤ n) :
    prefixNatVal x (i + k) =
      prefixNatVal x i * 2 ^ k + blockNatVal (wordToBlock (ℓ := k) (List.infPrefix x n) i) := by
  dsimp only [prefixNatVal]
  rw [Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j < i := Finset.mem_range.1 hj
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  · rw [blockNatVal]
    refine Finset.sum_bij (fun (r : ℕ) (hr : r ∈ Finset.range k) ↦
        (⟨r, Finset.mem_range.1 hr⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h
      exact congrArg Fin.val h
    · intro r _
      exact ⟨r.1, Finset.mem_range.2 r.2, Fin.ext rfl⟩
    · intro r hr
      have hrk : r < k := Finset.mem_range.1 hr
      have hidx : i + r < (List.infPrefix x n).length := by
        rw [List.length_infPrefix]
        omega
      have hget : wordToBlock (ℓ := k) (List.infPrefix x n) i ⟨r, hrk⟩ = x (i + r) := by
        simp only [wordToBlock_def]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
          Option.getD_some, List.getElem_infPrefix]
      rw [hget]
      congr 2
      dsimp only
      omega

private def initCarry (x y : ℕ → Bool) : ℕ :=
  if 1 ≤ seqToReal x + seqToReal y then 1 else 0

private def carryInt (x y : ℕ → Bool) (m : ℕ) : ℤ :=
  (prefixNatVal (binaryAdd x y) m : ℤ) + (2 ^ m * initCarry x y : ℤ) -
    (prefixNatVal x m : ℤ) - (prefixNatVal y m : ℤ)

private def carryBit (x y : ℕ → Bool) (m : ℕ) : Bool :=
  decide (carryInt x y m = 1)

private lemma seqToReal_binaryAdd_eq_sub_initCarry {x y : ℕ → Bool}
    (hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n))) :
    seqToReal (binaryAdd x y) = seqToReal x + seqToReal y - (initCarry x y : ℝ) := by
  have hsum_nn : 0 ≤ seqToReal x + seqToReal y :=
    add_nonneg (seqToReal_nonneg x) (seqToReal_nonneg y)
  have hsum_lt2 : seqToReal x + seqToReal y < 2 := by
    rcases hprop with hx | hy
    · linarith [(hx.ofDigits_mem_Ico one_lt_two).2, seqToReal_le_one y, seqToReal_def x]
    · linarith [(hy.ofDigits_mem_Ico one_lt_two).2, seqToReal_le_one x, seqToReal_def y]
  rw [seqToReal_binaryAdd]
  dsimp only [initCarry]
  split_ifs with h1
  · have hfl : ⌊seqToReal x + seqToReal y⌋ = 1 :=
      Int.floor_eq_iff.2 ⟨by norm_num; exact h1, by norm_num; exact hsum_lt2⟩
    have hf : Int.fract (seqToReal x + seqToReal y) =
        seqToReal x + seqToReal y - (⌊seqToReal x + seqToReal y⌋ : ℝ) := rfl
    rw [hf, hfl]
    norm_num
  · push Not at h1
    rw [Int.fract_eq_self.2 ⟨hsum_nn, h1⟩]
    norm_num

private lemma carryInt_bounds {x y : ℕ → Bool}
    (hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n))) (m : ℕ) :
    carryInt x y m = 0 ∨ carryInt x y m = 1 := by
  let z := binaryAdd x y
  have hz_eq := congrArg (fun r : ℝ ↦ (2 : ℝ) ^ m * r) (seqToReal_binaryAdd_eq_sub_initCarry hprop)
  rw [mul_sub, mul_add] at hz_eq
  change (2 : ℝ) ^ m * seqToReal z =
    (2 : ℝ) ^ m * seqToReal x + (2 : ℝ) ^ m * seqToReal y -
      (2 : ℝ) ^ m * (initCarry x y : ℝ) at hz_eq
  rw [two_pow_mul_seqToReal z m, two_pow_mul_seqToReal x m, two_pow_mul_seqToReal y m] at hz_eq
  have hcast : (carryInt x y m : ℝ) =
      seqToReal (fun j ↦ x (j + m)) + seqToReal (fun j ↦ y (j + m)) -
        seqToReal (fun j ↦ z (j + m)) := by
    dsimp only [carryInt, z]
    push_cast
    linarith
  have hz_prop : Real.IsProperDigits (fun j ↦ boolToFin2 (z (j + m))) :=
    Real.isProperDigits_shift_iff.2 (isProperDigits_realToSeq _)
  have hz_lt1 : seqToReal (fun j ↦ z (j + m)) < 1 := by
    rw [seqToReal_def]
    exact (hz_prop.ofDigits_mem_Ico one_lt_two).2
  have hz_nn : 0 ≤ seqToReal (fun j ↦ z (j + m)) := seqToReal_nonneg _
  have hxy_lt2 : seqToReal (fun j ↦ x (j + m)) + seqToReal (fun j ↦ y (j + m)) < 2 := by
    rcases hprop with hx | hy
    · have hx' : Real.IsProperDigits (fun j ↦ boolToFin2 (x (j + m))) :=
        Real.isProperDigits_shift_iff.2 hx
      have hx_lt1 : seqToReal (fun j ↦ x (j + m)) < 1 := by
        rw [seqToReal_def]
        exact (hx'.ofDigits_mem_Ico one_lt_two).2
      linarith [seqToReal_le_one (fun j ↦ y (j + m))]
    · have hy' : Real.IsProperDigits (fun j ↦ boolToFin2 (y (j + m))) :=
        Real.isProperDigits_shift_iff.2 hy
      have hy_lt1 : seqToReal (fun j ↦ y (j + m)) < 1 := by
        rw [seqToReal_def]
        exact (hy'.ofDigits_mem_Ico one_lt_two).2
      linarith [seqToReal_le_one (fun j ↦ x (j + m))]
  have hxy_nn : 0 ≤ seqToReal (fun j ↦ x (j + m)) + seqToReal (fun j ↦ y (j + m)) :=
    add_nonneg (seqToReal_nonneg _) (seqToReal_nonneg _)
  have hgt : (-1 : ℝ) < (carryInt x y m : ℝ) := by linarith
  have hlt : (carryInt x y m : ℝ) < (2 : ℝ) := by linarith
  have hgt_int : (-1 : ℤ) < carryInt x y m := by exact_mod_cast hgt
  have hlt_int : carryInt x y m < (2 : ℤ) := by exact_mod_cast hlt
  omega

private lemma wordToBlock_binaryAdd_eq {x y : ℕ → Bool}
    (hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n)))
    {i ℓ n : ℕ} (h : i + (ℓ + 1) ≤ n) :
    wordToBlock (ℓ := ℓ + 1) (List.infPrefix (binaryAdd x y) n) i =
      natValToBlock (ℓ + 1)
        ((blockNatVal (wordToBlock (ℓ := ℓ + 1) (List.infPrefix x n) i) +
            blockNatVal (wordToBlock (ℓ := ℓ + 1) (List.infPrefix y n) i) +
            if carryBit x y (i + (ℓ + 1)) then 1 else 0) % 2 ^ (ℓ + 1)) := by
  let k := ℓ + 1
  let bx := wordToBlock (ℓ := k) (List.infPrefix x n) i
  let by_ := wordToBlock (ℓ := k) (List.infPrefix y n) i
  let bz := wordToBlock (ℓ := k) (List.infPrefix (binaryAdd x y) n) i
  have hrel : (blockNatVal bz : ℤ) + (2 ^ k : ℤ) * carryInt x y i =
      (blockNatVal bx : ℤ) + (blockNatVal by_ : ℤ) + carryInt x y (i + k) := by
    dsimp only [carryInt, bx, by_, bz]
    rw [prefixNatVal_add (binaryAdd x y) h, prefixNatVal_add x h, prefixNatVal_add y h, pow_add]
    push_cast
    ring
  have hc_ik : carryInt x y (i + k) = ((if carryBit x y (i + k) then 1 else 0 : ℕ) : ℤ) := by
    dsimp only [carryBit]
    rcases carryInt_bounds hprop (i + k) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hc_i : carryInt x y i = 0 ∨ carryInt x y i = 1 := carryInt_bounds hprop i
  have hbz_lt : blockNatVal bz < 2 ^ k := blockNatVal_lt_two_pow bz
  have hnat : blockNatVal bz + 2 ^ k * (if carryBit x y i then 1 else 0) =
      blockNatVal bx + blockNatVal by_ + (if carryBit x y (i + k) then 1 else 0) := by
    have hc_i' : carryInt x y i = ((if carryBit x y i then 1 else 0 : ℕ) : ℤ) := by
      dsimp only [carryBit]
      rcases hc_i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hc_i', hc_ik] at hrel
    exact_mod_cast hrel
  have hmod : blockNatVal bz =
      (blockNatVal bx + blockNatVal by_ + (if carryBit x y (i + k) then 1 else 0)) % 2 ^ k := by
    rw [← hnat, mul_comm (2 ^ k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbz_lt]
  change bz = natValToBlock k _
  rw [← natValToBlock_blockNatVal bz, hmod]

private lemma blockSampleMeasure_map_cast {n₁ n₂ ℓ : ℕ} (h : n₁ = n₂) :
    (blockSampleMeasure n₁ ℓ).map (Fin.cast (by rw [h])) = blockSampleMeasure n₂ ℓ := by
  subst h
  simp

private lemma blockEntropyWord_binaryAdd_le {x y : ℕ → Bool}
    (hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n)))
    {ℓ n : ℕ} (hℓn : ℓ < n) :
    blockEntropyWord (List.infPrefix (binaryAdd x y) n) (ℓ + 1) ≤
      blockEntropyWord (List.infPrefix x n) (ℓ + 1) +
        blockEntropyWord (List.infPrefix y n) (ℓ + 1) + 1 / ((ℓ + 1 : ℕ) : ℝ) := by
  let z := binaryAdd x y
  have hlen_x : ℓ < (List.infPrefix x n).length := by rw [List.length_infPrefix]; exact hℓn
  have hlen_y : ℓ < (List.infPrefix y n).length := by rw [List.length_infPrefix]; exact hℓn
  have hlen_z : ℓ < (List.infPrefix z n).length := by rw [List.length_infPrefix]; exact hℓn
  have _ : IsProbabilityMeasure (blockSampleMeasure n ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓn
  let P := blockSampleMeasure n ℓ
  let X_rv : Fin (n - ℓ) → (Fin (ℓ + 1) → Bool) :=
    fun i ↦ wordToBlock (ℓ := ℓ + 1) (List.infPrefix x n) i.1
  let Y_rv : Fin (n - ℓ) → (Fin (ℓ + 1) → Bool) :=
    fun i ↦ wordToBlock (ℓ := ℓ + 1) (List.infPrefix y n) i.1
  let C_rv : Fin (n - ℓ) → Bool := fun i ↦ carryBit x y (i.1 + (ℓ + 1))
  let Z_rv : Fin (n - ℓ) → (Fin (ℓ + 1) → Bool) :=
    fun i ↦ wordToBlock (ℓ := ℓ + 1) (List.infPrefix z n) i.1
  let g : ((Fin (ℓ + 1) → Bool) × (Fin (ℓ + 1) → Bool)) × Bool → (Fin (ℓ + 1) → Bool) :=
    fun p ↦ natValToBlock (ℓ + 1)
      ((blockNatVal p.1.1 + blockNatVal p.1.2 + if p.2 then 1 else 0) % 2 ^ (ℓ + 1))
  have hZ_comp : Z_rv = g ∘ fun i ↦ ((X_rv i, Y_rv i), C_rv i) := by
    funext i
    exact wordToBlock_binaryAdd_eq hprop (by omega)
  have hZ_le_W : InformationTheory.shannonEntropyRVReal Z_rv P ≤
      InformationTheory.shannonEntropyRVReal (fun i ↦ ((X_rv i, Y_rv i), C_rv i)) P := by
    let W_rv := fun i ↦ ((X_rv i, Y_rv i), C_rv i)
    have h1 := InformationTheory.shannonEntropyRVReal_prod_eq_left
      (U := W_rv) (V := Z_rv) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h2 := InformationTheory.shannonEntropyRVReal_prod_eq_right
      (U := W_rv) (V := Z_rv) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hdet : InformationTheory.condEntropyRVReal Z_rv W_rv P = 0 := by
      rw [hZ_comp]
      exact InformationTheory.condEntropyRVReal_comp_self
        (g := g) Measurable.of_discrete Measurable.of_discrete.aemeasurable
    have hnn := InformationTheory.condEntropyRVReal_nonneg W_rv Z_rv P
    linarith
  have hW_le : InformationTheory.shannonEntropyRVReal (fun i ↦ ((X_rv i, Y_rv i), C_rv i)) P ≤
      InformationTheory.shannonEntropyRVReal X_rv P +
        InformationTheory.shannonEntropyRVReal Y_rv P +
        InformationTheory.shannonEntropyRVReal C_rv P := by
    have h1 := InformationTheory.shannonEntropyRVReal_prod_le_add
      (U := fun i ↦ (X_rv i, Y_rv i)) (V := C_rv) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h2 := InformationTheory.shannonEntropyRVReal_prod_le_add
      (U := X_rv) (V := Y_rv) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    linarith
  have hC_le : InformationTheory.shannonEntropyRVReal C_rv P ≤ Real.log 2 := by
    rw [InformationTheory.shannonEntropyRVReal_def]
    have hc := InformationTheory.shannonEntropyReal_le_log_card (P.map C_rv)
    have hcard : Fintype.card Bool = 2 := by simp
    rwa [hcard, Nat.cast_ofNat] at hc
  have hsum_ent : InformationTheory.shannonEntropyRVReal Z_rv P ≤
      InformationTheory.shannonEntropyRVReal X_rv P +
        InformationTheory.shannonEntropyRVReal Y_rv P + Real.log 2 := by
    linarith
  have htuple_eq : ∀ u : ℕ → Bool,
      wordTupleRV (List.infPrefix u n) ℓ 0 ℓ =
        fun i : Fin ((List.infPrefix u n).length - ℓ) ↦
          wordToBlock (ℓ := ℓ + 1) (List.infPrefix u n) i.1 := by
    intro u
    funext i r
    simp [wordTupleRV_def, wordBlockRV_def, wordToBlock_def]
  have hjoint_to_block : ∀ (u : ℕ → Bool) (hlen : ℓ < (List.infPrefix u n).length),
      blockEntropyWord (List.infPrefix u n) (ℓ + 1) =
        InformationTheory.shannonEntropyRVReal
          (fun i : Fin (n - ℓ) ↦ wordToBlock (ℓ := ℓ + 1) (List.infPrefix u n) i.1) P /
          (Real.log 2 * ((ℓ + 1 : ℕ) : ℝ)) := by
    intro u hlen
    have hj := wordBlockJointEntropy_eq_blockEntropyWord (w := List.infPrefix u n) hlen
    have hpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos ℓ)
    rw [wordBlockJointEntropy_def, shannonEntropyBase2_def, htuple_eq u] at hj
    have hlen_eq : (List.infPrefix u n).length = n := List.length_infPrefix u n
    let e : Fin ((List.infPrefix u n).length - ℓ) ≃ᵐ Fin (n - ℓ) :=
      { toFun := Fin.cast (by rw [hlen_eq])
        invFun := Fin.cast (by rw [hlen_eq])
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hmap : (blockSampleMeasure (List.infPrefix u n).length ℓ).map e = P :=
      blockSampleMeasure_map_cast hlen_eq
    have hent : InformationTheory.shannonEntropyRVReal
        (fun i : Fin ((List.infPrefix u n).length - ℓ) ↦
          wordToBlock (ℓ := ℓ + 1) (List.infPrefix u n) i.1)
        (blockSampleMeasure (List.infPrefix u n).length ℓ) =
        InformationTheory.shannonEntropyRVReal
          (fun i : Fin (n - ℓ) ↦ wordToBlock (ℓ := ℓ + 1) (List.infPrefix u n) i.1) P := by
      rw [← hmap, InformationTheory.shannonEntropyRVReal_def,
        InformationTheory.shannonEntropyRVReal_def,
        Measure.map_map Measurable.of_discrete e.measurable]
      rfl
    rw [hent] at hj
    have hdiv : blockEntropyWord (List.infPrefix u n) (ℓ + 1) =
        (InformationTheory.shannonEntropyRVReal
          (fun i : Fin (n - ℓ) ↦ wordToBlock (ℓ := ℓ + 1) (List.infPrefix u n) i.1) P /
          Real.log 2) / ((ℓ + 1 : ℕ) : ℝ) := by
      rw [hj, mul_div_cancel_right₀ _ hpos.ne']
    rw [hdiv, div_div]
  have hden_pos : 0 < Real.log 2 * ((ℓ + 1 : ℕ) : ℝ) :=
    mul_pos log_two_pos (Nat.cast_pos.2 (Nat.succ_pos ℓ))
  rw [hjoint_to_block z hlen_z, hjoint_to_block x hlen_x, hjoint_to_block y hlen_y]
  have h1_eq : Real.log 2 / (Real.log 2 * ((ℓ + 1 : ℕ) : ℝ)) = 1 / ((ℓ + 1 : ℕ) : ℝ) := by
    rw [← div_div, div_self log_two_pos.ne']
  rw [← h1_eq, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hsum_ent hden_pos.le

end CarryBit

/-! ### 4. Subadditivity of Non-Aligned Block Entropy (`Theorem~\ref{thm:subadditive}`) -/

section MainTheorem

private lemma lowerBlockEntropy_binaryAdd_le_of_proper {x y : ℕ → Bool}
    (hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n))) :
    lowerBlockEntropy (binaryAdd x y) ≤ lowerBlockEntropy x + upperBlockEntropy y := by
  have hlen : ∀ ℓ : ℕ, lowerBlockEntropyLen (ℓ + 1) (binaryAdd x y) ≤
      lowerBlockEntropyLen (ℓ + 1) x + upperBlockEntropyLen (ℓ + 1) y +
        1 / ((ℓ + 1 : ℕ) : ℝ) := by
    intro ℓ
    let u : ℕ → ℝ := fun n ↦ blockEntropyWord (List.infPrefix y n) (ℓ + 1)
    let v : ℕ → ℝ := fun n ↦ blockEntropyWord (List.infPrefix x n) (ℓ + 1)
    let c : ℝ := 1 / ((ℓ + 1 : ℕ) : ℝ)
    have hu0 : ∀ n, 0 ≤ u n := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hu1 : ∀ n, u n ≤ 1 := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
    have hv0 : ∀ n, 0 ≤ v n := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hv1 : ∀ n, v n ≤ 1 := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
    have hz0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix (binaryAdd x y) n) (ℓ + 1) :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hev : ∀ᶠ n : ℕ in atTop,
        blockEntropyWord (List.infPrefix (binaryAdd x y) n) (ℓ + 1) ≤ (u + v) n + c :=
      eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ by
        have hstep := blockEntropyWord_binaryAdd_le hprop (by omega : ℓ < n)
        dsimp only [u, v, c]
        rw [Pi.add_apply]
        linarith⟩
    have huv_bdd_le : IsBoundedUnder (· ≤ ·) atTop (u + v) :=
      isBoundedUnder_le_of_le (C := 2) fun n ↦ by rw [Pi.add_apply]; linarith [hu1 n, hv1 n]
    have huv_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (u + v) :=
      isBoundedUnder_ge_of_ge (C := 0) fun n ↦ by rw [Pi.add_apply]; linarith [hu0 n, hv0 n]
    have hlim_sum : liminf (u + v) atTop ≤ limsup u atTop + liminf v atTop :=
      liminf_add_le (isBoundedUnder_ge_of_ge hu0) (isBoundedUnder_le_of_le hu1)
        (isBoundedUnder_ge_of_ge hv0) (isCoboundedUnder_ge_of_le hv1)
    calc lowerBlockEntropyLen (ℓ + 1) (binaryAdd x y)
        ≤ liminf (fun n ↦ (u + v) n + c) atTop :=
          liminf_le_liminf hev (isBoundedUnder_ge_of_ge hz0)
            (isCoboundedUnder_ge_of_le (C := 2 + c) fun n ↦ by
              rw [Pi.add_apply]; linarith [hu1 n, hv1 n])
      _ = liminf (u + v) atTop + c :=
          liminf_add_const atTop (u + v) c huv_bdd_le.isCoboundedUnder_ge huv_bdd_ge
      _ ≤ (limsup u atTop + liminf v atTop) + c := add_le_add_left hlim_sum c
      _ = lowerBlockEntropyLen (ℓ + 1) x + upperBlockEntropyLen (ℓ + 1) y +
            1 / ((ℓ + 1 : ℕ) : ℝ) := by
          rw [lowerBlockEntropyLen_def, upperBlockEntropyLen_def]
          dsimp only [u, v, c]
          ring
  have ht_z : Tendsto (fun ℓ : ℕ ↦ lowerBlockEntropyLen (ℓ + 1) (binaryAdd x y)) atTop
      (nhds (lowerBlockEntropy (binaryAdd x y))) :=
    (tendsto_lowerBlockEntropyLen (binaryAdd x y)).comp (tendsto_add_atTop_nat 1)
  have ht_x : Tendsto (fun ℓ : ℕ ↦ lowerBlockEntropyLen (ℓ + 1) x) atTop
      (nhds (lowerBlockEntropy x)) :=
    (tendsto_lowerBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
  have ht_y : Tendsto (fun ℓ : ℕ ↦ upperBlockEntropyLen (ℓ + 1) y) atTop
      (nhds (upperBlockEntropy y)) :=
    (tendsto_upperBlockEntropyLen y).comp (tendsto_add_atTop_nat 1)
  have ht_err : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hsub : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub
  have ht_rhs : Tendsto (fun ℓ : ℕ ↦ lowerBlockEntropyLen (ℓ + 1) x +
      upperBlockEntropyLen (ℓ + 1) y + 1 / ((ℓ + 1 : ℕ) : ℝ)) atTop
      (nhds (lowerBlockEntropy x + upperBlockEntropy y)) := by
    simpa only [add_zero] using (ht_x.add ht_y).add ht_err
  exact le_of_tendsto_of_tendsto' ht_z ht_rhs hlen

private lemma upperBlockEntropy_binaryAdd_le_of_proper {x y : ℕ → Bool}
    (hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n))) :
    upperBlockEntropy (binaryAdd x y) ≤ upperBlockEntropy x + upperBlockEntropy y := by
  have hlen : ∀ ℓ : ℕ, upperBlockEntropyLen (ℓ + 1) (binaryAdd x y) ≤
      upperBlockEntropyLen (ℓ + 1) x + upperBlockEntropyLen (ℓ + 1) y +
        1 / ((ℓ + 1 : ℕ) : ℝ) := by
    intro ℓ
    let u : ℕ → ℝ := fun n ↦ blockEntropyWord (List.infPrefix x n) (ℓ + 1)
    let v : ℕ → ℝ := fun n ↦ blockEntropyWord (List.infPrefix y n) (ℓ + 1)
    let c : ℝ := 1 / ((ℓ + 1 : ℕ) : ℝ)
    have hu0 : ∀ n, 0 ≤ u n := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hu1 : ∀ n, u n ≤ 1 := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
    have hv0 : ∀ n, 0 ≤ v n := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hv1 : ∀ n, v n ≤ 1 := fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).2
    have hz0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix (binaryAdd x y) n) (ℓ + 1) :=
      fun n ↦ (blockEntropyWord_bounds _ (ℓ + 1)).1
    have hev : ∀ᶠ n : ℕ in atTop,
        blockEntropyWord (List.infPrefix (binaryAdd x y) n) (ℓ + 1) ≤ (u + v) n + c :=
      eventually_atTop.2 ⟨ℓ + 1, fun n hn ↦ by
        have hstep := blockEntropyWord_binaryAdd_le hprop (by omega : ℓ < n)
        dsimp only [u, v, c]
        rw [Pi.add_apply]
        linarith⟩
    have huv_bdd_le : IsBoundedUnder (· ≤ ·) atTop (u + v) :=
      isBoundedUnder_le_of_le (C := 2) fun n ↦ by rw [Pi.add_apply]; linarith [hu1 n, hv1 n]
    have huv_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (u + v) :=
      isBoundedUnder_ge_of_ge (C := 0) fun n ↦ by rw [Pi.add_apply]; linarith [hu0 n, hv0 n]
    have hlim_sum : limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop :=
      limsup_add_le (isBoundedUnder_ge_of_ge hu0) (isBoundedUnder_le_of_le hu1)
        (isCoboundedUnder_le_of_ge hv0) (isBoundedUnder_le_of_le hv1)
    calc upperBlockEntropyLen (ℓ + 1) (binaryAdd x y)
        ≤ limsup (fun n ↦ (u + v) n + c) atTop :=
          limsup_le_limsup hev (isCoboundedUnder_le_of_ge hz0)
            (isBoundedUnder_le_of_le (C := 2 + c) fun n ↦ by
              rw [Pi.add_apply]; linarith [hu1 n, hv1 n])
      _ = limsup (u + v) atTop + c :=
          limsup_add_const atTop (u + v) c huv_bdd_le huv_bdd_ge.isCoboundedUnder_le
      _ ≤ (limsup u atTop + limsup v atTop) + c := add_le_add_left hlim_sum c
      _ = upperBlockEntropyLen (ℓ + 1) x + upperBlockEntropyLen (ℓ + 1) y +
            1 / ((ℓ + 1 : ℕ) : ℝ) := by
          rw [upperBlockEntropyLen_def, upperBlockEntropyLen_def]
  have ht_z : Tendsto (fun ℓ : ℕ ↦ upperBlockEntropyLen (ℓ + 1) (binaryAdd x y)) atTop
      (nhds (upperBlockEntropy (binaryAdd x y))) :=
    (tendsto_upperBlockEntropyLen (binaryAdd x y)).comp (tendsto_add_atTop_nat 1)
  have ht_x : Tendsto (fun ℓ : ℕ ↦ upperBlockEntropyLen (ℓ + 1) x) atTop
      (nhds (upperBlockEntropy x)) :=
    (tendsto_upperBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
  have ht_y : Tendsto (fun ℓ : ℕ ↦ upperBlockEntropyLen (ℓ + 1) y) atTop
      (nhds (upperBlockEntropy y)) :=
    (tendsto_upperBlockEntropyLen y).comp (tendsto_add_atTop_nat 1)
  have ht_err : Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / ((ℓ + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hsub : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub
  have ht_rhs : Tendsto (fun ℓ : ℕ ↦ upperBlockEntropyLen (ℓ + 1) x +
      upperBlockEntropyLen (ℓ + 1) y + 1 / ((ℓ + 1 : ℕ) : ℝ)) atTop
      (nhds (upperBlockEntropy x + upperBlockEntropy y)) := by
    simpa only [add_zero] using (ht_x.add ht_y).add ht_err
  exact le_of_tendsto_of_tendsto' ht_z ht_rhs hlen

private lemma lowerBlockEntropy_binaryAdd_le (x y : ℕ → Bool) :
    lowerBlockEntropy (binaryAdd x y) ≤ lowerBlockEntropy x + upperBlockEntropy y := by
  by_cases hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n))
  · exact lowerBlockEntropy_binaryAdd_le_of_proper hprop
  · push Not at hprop
    obtain ⟨Nx, hNx⟩ := eventually_true_of_not_isProperDigits hprop.1
    obtain ⟨Ny, hNy⟩ := eventually_true_of_not_isProperDigits hprop.2
    obtain ⟨Nz, hNz⟩ := binaryAdd_eventually_false_of_not_isProperDigits hprop.1 hprop.2
    rw [(blockEntropy_eq_zero_of_eventually_const hNz).1,
      (blockEntropy_eq_zero_of_eventually_const hNx).1,
      (blockEntropy_eq_zero_of_eventually_const hNy).2, add_zero]

private lemma upperBlockEntropy_binaryAdd_le (x y : ℕ → Bool) :
    upperBlockEntropy (binaryAdd x y) ≤ upperBlockEntropy x + upperBlockEntropy y := by
  by_cases hprop : Real.IsProperDigits (fun n ↦ boolToFin2 (x n)) ∨
      Real.IsProperDigits (fun n ↦ boolToFin2 (y n))
  · exact upperBlockEntropy_binaryAdd_le_of_proper hprop
  · push Not at hprop
    obtain ⟨Nx, hNx⟩ := eventually_true_of_not_isProperDigits hprop.1
    obtain ⟨Ny, hNy⟩ := eventually_true_of_not_isProperDigits hprop.2
    obtain ⟨Nz, hNz⟩ := binaryAdd_eventually_false_of_not_isProperDigits hprop.1 hprop.2
    rw [(blockEntropy_eq_zero_of_eventually_const hNz).2,
      (blockEntropy_eq_zero_of_eventually_const hNx).2,
      (blockEntropy_eq_zero_of_eventually_const hNy).2, add_zero]

/-- Lower non-aligned block entropy subadditivity
$\underline{h}(x) - \overline{h}(y) \le \underline{h}(x + y) \le \underline{h}(x) + \overline{h}(y)$
(`Theorem~\ref{thm:subadditive}`, first display). -/
theorem thm_subadditive_lower (x y : ℕ → Bool) :
    lowerBlockEntropy x - upperBlockEntropy y ≤ lowerBlockEntropy (binaryAdd x y) ∧
      lowerBlockEntropy (binaryAdd x y) ≤ lowerBlockEntropy x + upperBlockEntropy y :=
  ⟨lem_simplification_lower lowerBlockEntropy_binaryAdd_le x y,
    lowerBlockEntropy_binaryAdd_le x y⟩

/-- Upper non-aligned block entropy subadditivity
$\overline{h}(x) - \overline{h}(y) \le \overline{h}(x + y) \le \overline{h}(x) + \overline{h}(y)$
(`Theorem~\ref{thm:subadditive}`, second display). -/
theorem thm_subadditive_upper (x y : ℕ → Bool) :
    upperBlockEntropy x - upperBlockEntropy y ≤ upperBlockEntropy (binaryAdd x y) ∧
      upperBlockEntropy (binaryAdd x y) ≤ upperBlockEntropy x + upperBlockEntropy y :=
  ⟨lem_simplification_upper upperBlockEntropy_binaryAdd_le x y,
    upperBlockEntropy_binaryAdd_le x y⟩

/-- Subadditivity of non-aligned block entropy under modular real addition
(`Theorem~\ref{thm:subadditive}`). -/
theorem thm_subadditive (x y : ℕ → Bool) :
    (lowerBlockEntropy x - upperBlockEntropy y ≤ lowerBlockEntropy (binaryAdd x y) ∧
        lowerBlockEntropy (binaryAdd x y) ≤ lowerBlockEntropy x + upperBlockEntropy y) ∧
      (upperBlockEntropy x - upperBlockEntropy y ≤ upperBlockEntropy (binaryAdd x y) ∧
        upperBlockEntropy (binaryAdd x y) ≤ upperBlockEntropy x + upperBlockEntropy y) :=
  ⟨thm_subadditive_lower x y, thm_subadditive_upper x y⟩

end MainTheorem

end Papers.arxiv_2406_18383
