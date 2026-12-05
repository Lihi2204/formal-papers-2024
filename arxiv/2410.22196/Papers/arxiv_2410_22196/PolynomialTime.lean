module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v1),
https://arxiv.org/abs/2410.22196v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.BitComplexity
public import Papers.arxiv_2410_22196.IterationBound

/-!
# End-to-End Polynomial-Time LLL Bounds and Rational Bit Complexity

End-to-end total arithmetic operation bounds (`O(k⁷)` for integer bases and `O(k⁸)` for rational
bases), total schoolbook bit-operation complexity (`O(k¹⁴)` for rational bases), asymptotic
`Asymptotics.IsBigO` formulations, the unified correctness-and-polynomial-time theorem for rational
input bases (Theorem 4.9), and a concrete non-integer rational non-vacuity witness from Section 4
of Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction*
(`arXiv:2410.22196v1`).

## Main declarations

- **Total arithmetic operations (`O(k⁷)` integer, `O(k⁸)` rational)**:
  `Papers.arxiv_2410_22196.lllIntTotalArithOps`,
  `Papers.arxiv_2410_22196.lllIntTotalArithOps_le_poly`,
  `Papers.arxiv_2410_22196.isBigO_lllIntTotalArithOps`,
  `Papers.arxiv_2410_22196.lll_integer_polynomial_time`,
  `Papers.arxiv_2410_22196.lllRatTotalArithOps`,
  `Papers.arxiv_2410_22196.lllRatTotalArithOps_le_poly`,
  `Papers.arxiv_2410_22196.isBigO_lllRatTotalArithOps`.
- **Total schoolbook bit-operation complexity (`O(k¹⁴)`)**:
  `Papers.arxiv_2410_22196.lllRatTotalBitCost`,
  `Papers.arxiv_2410_22196.lllRatTotalBitCost_le`,
  `Papers.arxiv_2410_22196.lllRatTotalBitCost_le_poly`,
  `Papers.arxiv_2410_22196.isBigO_lllRatTotalBitCost`.
- **Unified Theorem 4.9**:
  `Papers.arxiv_2410_22196.lll_rational_output_and_stopTime`,
  `Papers.arxiv_2410_22196.lll_rational_polynomial_time`.
- **Non-integer rational non-vacuity witness**:
  `Papers.arxiv_2410_22196.planarHalfRatBasis`,
  `Papers.arxiv_2410_22196.isBitBoundedRat_planarHalfRatBasis`,
  `Papers.arxiv_2410_22196.linearIndependent_planarHalfRatBasis`,
  `Papers.arxiv_2410_22196.lllRatStepBitCost_planarHalfRatBasis_le`,
  `Papers.arxiv_2410_22196.lllRatTotalBitCost_planarHalfRatBasis_pos_and_le`.

## Source correspondence

Corresponds to Section 4 (`main.tex:598-606, 610-638`) of `main.tex`
(`arXiv:2410.22196v1`):
- Integer total arithmetic operations `O(k⁷)` (`main.tex:604-606`):
  `Papers.arxiv_2410_22196.lllIntTotalArithOps_le_poly`,
  `Papers.arxiv_2410_22196.isBigO_lllIntTotalArithOps`,
  `Papers.arxiv_2410_22196.lll_integer_polynomial_time`.
- Rational total bit-operation complexity `O(k¹⁴)` and Theorem 4.9 (`main.tex:628-638`):
  `Papers.arxiv_2410_22196.lllRatTotalBitCost_le`,
  `Papers.arxiv_2410_22196.lllRatTotalBitCost_le_poly`,
  `Papers.arxiv_2410_22196.isBigO_lllRatTotalBitCost`,
  `Papers.arxiv_2410_22196.lll_rational_output_and_stopTime`,
  `Papers.arxiv_2410_22196.lll_rational_polynomial_time`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

section TotalArithOps

/-- Total elementary arithmetic operations executed along `lllTrace δ B` up to termination
`lllStopTime δ B h`. -/
noncomputable def lllIntTotalArithOps {n k : ℕ} (δ : ℝ) (B : Fin n → EuclideanSpace ℝ (Fin k))
    (h : LLLTerminates δ B) : ℕ :=
  ∑ t ∈ Finset.range (lllStopTime δ B h), lllRatStepArithOps n k (lllTrace δ B t).idx

/-- Definitional unfolding of `lllIntTotalArithOps`. -/
theorem lllIntTotalArithOps_def {n k : ℕ} (δ : ℝ) (B : Fin n → EuclideanSpace ℝ (Fin k))
    (h : LLLTerminates δ B) :
    lllIntTotalArithOps δ B h =
      ∑ t ∈ Finset.range (lllStopTime δ B h), lllRatStepArithOps n k (lllTrace δ B t).idx :=
  rfl

/-- For every `δ ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0` such that for any ambient
dimension `1 ≤ k` and `ℝ`-linearly independent `c`-bit integer basis
`B : Fin n → EuclideanSpace ℝ (Fin k)`, `lllIntTotalArithOps δ B` is at most `C * k ^ 7`. -/
theorem lllIntTotalArithOps_le_poly {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {B : Fin n → EuclideanSpace ℝ (Fin k)}
      (hB_bit : IsBitBoundedInt c B) (hB : LinearIndependent ℝ B),
      lllIntTotalArithOps δ B (lllTerminates_of_isIntBasis hδ hB_bit.isIntBasis hB) ≤
        C * k ^ 7 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lllStopTime_le_poly_of_isBitBoundedInt hδ c
  refine ⟨C₀ * 25, Nat.mul_pos hC₀_pos (by decide), ?_⟩
  intro n k hk B hB_bit hB
  have hnk : n ≤ k := rank_le_dim_of_linearIndependent hB
  have hstop := hC₀ hk hB_bit hB
  rw [lllIntTotalArithOps_def]
  calc ∑ t ∈ Finset.range (lllStopTime δ B _), lllRatStepArithOps n k (lllTrace δ B t).idx
      ≤ ∑ _t ∈ Finset.range (lllStopTime δ B _), 25 * k ^ 3 :=
        Finset.sum_le_sum fun _ _ ↦ lllRatStepArithOps_le_cube hnk hk
    _ = lllStopTime δ B _ * (25 * k ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    _ ≤ (C₀ * k ^ 4) * (25 * k ^ 3) := Nat.mul_le_mul_right _ hstop
    _ = C₀ * 25 * k ^ 7 := by ring

/-- Asymptotic `O(k⁷)` total arithmetic operation bound along `Filter.atTop` for `δ ∈ (1 / 4, 1)`
and any sequence of `ℝ`-linearly independent `c`-bit integer bases
`B k : Fin (n k) → EuclideanSpace ℝ (Fin k)`. -/
theorem isBigO_lllIntTotalArithOps {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ)
    {n : ℕ → ℕ} {B : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin k)}
    (hB_bit : ∀ k, IsBitBoundedInt c (B k)) (hB : ∀ k, LinearIndependent ℝ (B k)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (lllIntTotalArithOps δ (B k)
        (lllTerminates_of_isIntBasis hδ (hB_bit k).isIntBasis (hB k)) : ℝ))
      (fun k : ℕ ↦ ((k ^ 7 : ℕ) : ℝ)) := by
  obtain ⟨C, _, hC⟩ := lllIntTotalArithOps_le_poly hδ c
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC hk (hB_bit k) (hB k))

/-- For every `δ ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0` such that for any ambient
dimension `1 ≤ k` and `ℝ`-linearly independent `c`-bit integer basis
`B : Fin n → EuclideanSpace ℝ (Fin k)`, the LLL algorithm terminates in at most `C * k ^ 4`
iterations and `C * k ^ 7` arithmetic operations, outputting a `δ`-LLL reduced, `ℝ`-linearly
independent integer basis generating `latticeOf B`. -/
theorem lll_integer_polynomial_time {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {B : Fin n → EuclideanSpace ℝ (Fin k)}
      (hB_bit : IsBitBoundedInt c B) (hB : LinearIndependent ℝ B),
      let hT := lllTerminates_of_isIntBasis hδ hB_bit.isIntBasis hB
      IsDeltaLLLReduced δ (lllOutput δ B hT) ∧
        latticeOf (lllOutput δ B hT) = latticeOf B ∧
        LinearIndependent ℝ (lllOutput δ B hT) ∧
        IsIntBasis (lllOutput δ B hT) ∧
        lllStopTime δ B hT ≤ C * k ^ 4 ∧
        lllIntTotalArithOps δ B hT ≤ C * k ^ 7 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := lllStopTime_le_poly_of_isBitBoundedInt hδ c
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := lllIntTotalArithOps_le_poly hδ c
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), ?_⟩
  intro n k hk B hB_bit hB
  let hT := lllTerminates_of_isIntBasis hδ hB_bit.isIntBasis hB
  refine ⟨isDeltaLLLReduced_lllOutput hδ B hT, latticeOf_lllOutput δ B hT,
    (linearIndependent_lllOutput_iff δ hT).mpr hB, hB_bit.isIntBasis.lllOutput δ hT,
    (hC₁ hk hB_bit hB).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    (hC₂ hk hB_bit hB).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

/-- Total elementary rational arithmetic operations executed along `lllRatTrace δ Q₀` up to
termination `lllStopTime (δ : ℝ) (ratBasisToReal Q₀) h`. -/
noncomputable def lllRatTotalArithOps {n k : ℕ} (δ : ℚ) (Q₀ : Fin n → Fin k → ℚ)
    (h : LLLTerminates (δ : ℝ) (ratBasisToReal Q₀)) : ℕ :=
  ∑ t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) h),
    lllRatStepArithOps n k (lllRatTrace δ Q₀ t).idx

/-- Definitional unfolding of `lllRatTotalArithOps`. -/
theorem lllRatTotalArithOps_def {n k : ℕ} (δ : ℚ) (Q₀ : Fin n → Fin k → ℚ)
    (h : LLLTerminates (δ : ℝ) (ratBasisToReal Q₀)) :
    lllRatTotalArithOps δ Q₀ h =
      ∑ t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) h),
        lllRatStepArithOps n k (lllRatTrace δ Q₀ t).idx :=
  rfl

/-- For every rational `δ` with `(δ : ℝ) ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0`
such that for any ambient dimension `1 ≤ k` and `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, `lllRatTotalArithOps δ Q₀` is at most
`C * k ^ 8`. -/
theorem lllRatTotalArithOps_le_poly {δ : ℚ} (hδ : (δ : ℝ) ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {Q₀ : Fin n → Fin k → ℚ},
      IsBitBoundedRat c Q₀ → ∀ (hli : LinearIndependent ℝ (ratBasisToReal Q₀)),
      lllRatTotalArithOps δ Q₀
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli) ≤ C * k ^ 8 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lllStopTime_le_poly_of_isBitBoundedRat hδ c
  refine ⟨C₀ * 25, Nat.mul_pos hC₀_pos (by decide), ?_⟩
  intro n k hk Q₀ hQ₀ hli
  have hnk : n ≤ k := rank_le_dim_of_linearIndependent hli
  have hstop := hC₀ hk hQ₀ hli
  rw [lllRatTotalArithOps_def]
  calc ∑ t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) _),
        lllRatStepArithOps n k (lllRatTrace δ Q₀ t).idx
      ≤ ∑ _t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) _), 25 * k ^ 3 :=
        Finset.sum_le_sum fun _ _ ↦ lllRatStepArithOps_le_cube hnk hk
    _ = lllStopTime (δ : ℝ) (ratBasisToReal Q₀) _ * (25 * k ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    _ ≤ (C₀ * k ^ 5) * (25 * k ^ 3) := Nat.mul_le_mul_right _ hstop
    _ = C₀ * 25 * k ^ 8 := by ring

/-- Asymptotic `O(k⁸)` total arithmetic operation bound along `Filter.atTop` for rational `δ`
with `(δ : ℝ) ∈ (1 / 4, 1)` and any sequence of `c`-bit rational tables
`Q k : Fin (n k) → Fin k → ℚ` with `ℝ`-linearly independent `ratBasisToReal (Q k)`. -/
theorem isBigO_lllRatTotalArithOps {δ : ℚ} (hδ : (δ : ℝ) ∈ Set.Ioo (1 / 4) 1) (c : ℕ)
    {n : ℕ → ℕ} {Q : ∀ k, Fin (n k) → Fin k → ℚ} (hQ : ∀ k, IsBitBoundedRat c (Q k))
    (hli : ∀ k, LinearIndependent ℝ (ratBasisToReal (Q k))) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (lllRatTotalArithOps δ (Q k)
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal (Q k)) (hli k)) : ℝ))
      (fun k : ℕ ↦ ((k ^ 8 : ℕ) : ℝ)) := by
  obtain ⟨C, _, hC⟩ := lllRatTotalArithOps_le_poly hδ c
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC hk (hQ k) (hli k))

end TotalArithOps

section TotalBitComplexity

/-- Total schoolbook bit-operation cost executed along `lllRatTrace δ Q₀` up to termination
`lllStopTime (δ : ℝ) (ratBasisToReal Q₀) h`. -/
noncomputable def lllRatTotalBitCost {n k : ℕ} (δ : ℚ) (Q₀ : Fin n → Fin k → ℚ)
    (h : LLLTerminates (δ : ℝ) (ratBasisToReal Q₀)) : ℕ :=
  ∑ t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) h),
    lllRatStepBitCost δ (lllRatTrace δ Q₀ t)

/-- Definitional unfolding of `lllRatTotalBitCost`. -/
theorem lllRatTotalBitCost_def {n k : ℕ} (δ : ℚ) (Q₀ : Fin n → Fin k → ℚ)
    (h : LLLTerminates (δ : ℝ) (ratBasisToReal Q₀)) :
    lllRatTotalBitCost δ Q₀ h =
      ∑ t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) h),
        lllRatStepBitCost δ (lllRatTrace δ Q₀ t) :=
  rfl

/-- For rational `δ` with `(δ : ℝ) ∈ (1 / 4, 1)`, `1 ≤ k`, and a `c`-bit rational table
`Q₀ : Fin n → Fin k → ℚ` with `ℝ`-linearly independent `ratBasisToReal Q₀`, the total schoolbook
bit-operation cost `lllRatTotalBitCost δ Q₀` is at most
`(1 + 4 * (4 * c + 1) * ⌈log_{1 / δ} 2⌉₊) * (25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2) *
k ^ 14`. -/
theorem lllRatTotalBitCost_le {n k c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ∈ Set.Ioo (1 / 4) 1)
    (hk : 1 ≤ k) {Q₀ : Fin n → Fin k → ℚ} (hQ₀ : IsBitBoundedRat c Q₀)
    (hli : LinearIndependent ℝ (ratBasisToReal Q₀)) :
    let L : ℕ := ⌈Real.logb (1 / (δ : ℝ)) 2⌉₊
    lllRatTotalBitCost δ Q₀ (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli) ≤
      (1 + 4 * (4 * c + 1) * L) * (25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2) * k ^ 14 := by
  intro L
  have hstep_le : ∀ t : ℕ, lllRatStepBitCost δ (lllRatTrace δ Q₀ t) ≤
      25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9 :=
    fun t ↦ lllRatStepBitCost_le hδ.2.le hk hQ₀ hli t
  have hstop_le : lllStopTime (δ : ℝ) (ratBasisToReal Q₀)
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli) ≤
      (1 + 4 * (4 * c + 1) * L) * k ^ 5 := by
    let d : ℕ := ratBasisDenomLCM Q₀
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q₀).ne'
    have hInt_d : IsIntBasis ((d : ℝ) • ratBasisToReal Q₀) :=
      isIntBasis_ratBasisDenomLCM_smul_of_eq Q₀ (ratBasisToReal_apply Q₀)
    have hli_d : LinearIndependent ℝ ((d : ℝ) • ratBasisToReal Q₀) :=
      (linearIndependent_smul_iff hd _).mpr hli
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (lllStopTime_le_of_idx_ge _ (t := 0) (Nat.zero_le _)).trans (Nat.zero_le _)
    · have hnk : n ≤ k := rank_le_dim_of_linearIndependent hli
      have hb : 1 < 1 / (δ : ℝ) := (one_lt_div (by linarith [hδ.1])).mpr hδ.2
      have hlog :=
        logb_basisSize_ratBasisDenomLCM_smul_le hQ₀ (ratBasisToReal_apply Q₀) hli hn hk hb
      have hn2 : n ^ 2 + n ≤ 2 * k ^ 2 := by nlinarith
      have hcnk : c * n * k ≤ c * k ^ 2 := by
        rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left c hnk)
      have hck2 : c ≤ c * k ^ 2 := Nat.le_mul_of_pos_right c (pow_pos hk 2)
      have hk2 : k ≤ k ^ 2 := by nlinarith
      have hck : 2 * (c * n * k + c) + k - 1 ≤ (4 * c + 1) * k ^ 2 :=
        (Nat.sub_le _ 1).trans (by linarith)
      have hlog_le : Real.logb (1 / (δ : ℝ)) (basisSize ((d : ℝ) • ratBasisToReal Q₀)) ≤
          ((2 * (4 * c + 1) * L * k ^ 4 : ℕ) : ℝ) := by
        calc Real.logb (1 / (δ : ℝ)) (basisSize ((d : ℝ) • ratBasisToReal Q₀))
            ≤ ((n ^ 2 + n : ℕ) : ℝ) * ((2 * (c * n * k + c) + k - 1 : ℕ) : ℝ) *
                Real.logb (1 / (δ : ℝ)) 2 := hlog
          _ ≤ ((2 * k ^ 2 : ℕ) : ℝ) * (((4 * c + 1) * k ^ 2 : ℕ) : ℝ) * (L : ℝ) :=
              mul_le_mul (mul_le_mul (by exact_mod_cast hn2) (by exact_mod_cast hck)
                (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.le_ceil _)
                (Real.logb_nonneg hb (by norm_num)) (by positivity)
          _ = ((2 * (4 * c + 1) * L * k ^ 4 : ℕ) : ℝ) := by push_cast; ring
      have hfl : ⌊Real.logb (1 / (δ : ℝ)) (basisSize ((d : ℝ) • ratBasisToReal Q₀))⌋₊ ≤
          2 * (4 * c + 1) * L * k ^ 4 :=
        (Nat.floor_mono hlog_le).trans_eq (Nat.floor_natCast _)
      have hstop_eq :
          lllStopTime (δ : ℝ) (ratBasisToReal Q₀)
            (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli) =
          lllStopTime (δ : ℝ) ((d : ℝ) • ratBasisToReal Q₀)
            (lllTerminates_of_isIntBasis hδ hInt_d hli_d) :=
        (lllStopTime_smul hd (δ : ℝ) (ratBasisToReal Q₀)
          (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli)).symm
      have hstop := lllStopTime_le_of_isIntBasis hδ hInt_d hli_d
      have hk15 : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 5)
      have hk45 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by decide : 4 ≤ 5)
      rw [hstop_eq]
      calc lllStopTime (δ : ℝ) ((d : ℝ) • ratBasisToReal Q₀)
              (lllTerminates_of_isIntBasis hδ hInt_d hli_d)
          ≤ (n - 1) + 2 * ⌊Real.logb (1 / (δ : ℝ))
              (basisSize ((d : ℝ) • ratBasisToReal Q₀))⌋₊ := hstop
        _ ≤ k + 2 * (2 * (4 * c + 1) * L * k ^ 4) :=
            Nat.add_le_add ((Nat.sub_le n 1).trans hnk) (Nat.mul_le_mul_left 2 hfl)
        _ ≤ k ^ 5 + 4 * (4 * c + 1) * L * k ^ 5 := by
            rw [show 2 * (2 * (4 * c + 1) * L * k ^ 4) = 4 * (4 * c + 1) * L * k ^ 4 by ring]
            exact Nat.add_le_add hk15 (Nat.mul_le_mul_left _ hk45)
        _ = (1 + 4 * (4 * c + 1) * L) * k ^ 5 := by ring
  rw [lllRatTotalBitCost_def]
  calc ∑ t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) _),
        lllRatStepBitCost δ (lllRatTrace δ Q₀ t)
      ≤ ∑ _t ∈ Finset.range (lllStopTime (δ : ℝ) (ratBasisToReal Q₀) _),
          25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9 :=
        Finset.sum_le_sum fun t _ ↦ hstep_le t
    _ = lllStopTime (δ : ℝ) (ratBasisToReal Q₀) _ *
          (25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9) := by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    _ ≤ ((1 + 4 * (4 * c + 1) * L) * k ^ 5) *
          (25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2 * k ^ 9) :=
        Nat.mul_le_mul_right _ hstop_le
    _ = (1 + 4 * (4 * c + 1) * L) * (25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2) * k ^ 14 := by
        ring

/-- For every rational `δ` with `(δ : ℝ) ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0`
such that for any ambient dimension `1 ≤ k` and `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ`
with `ℝ`-linearly independent `ratBasisToReal Q₀`, `lllRatTotalBitCost δ Q₀` is at most
`C * k ^ 14`. -/
theorem lllRatTotalBitCost_le_poly {c : ℕ} {δ : ℚ} (hδ : (δ : ℝ) ∈ Set.Ioo (1 / 4) 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {Q₀ : Fin n → Fin k → ℚ},
      IsBitBoundedRat c Q₀ → ∀ (hli : LinearIndependent ℝ (ratBasisToReal Q₀)),
      lllRatTotalBitCost δ Q₀
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli) ≤ C * k ^ 14 := by
  refine ⟨(1 + 4 * (4 * c + 1) * ⌈Real.logb (1 / (δ : ℝ)) 2⌉₊) *
      (25 * (2 * ratBitSize δ + 204 * c + 122) ^ 2), by positivity, ?_⟩
  intro n k hk Q₀ hQ₀ hli
  exact lllRatTotalBitCost_le hδ hk hQ₀ hli

/-- Asymptotic `O(k¹⁴)` total bit-operation complexity bound along `Filter.atTop` for rational
`δ` with `(δ : ℝ) ∈ (1 / 4, 1)` and any sequence of `c`-bit rational tables
`Q k : Fin (n k) → Fin k → ℚ` with `ℝ`-linearly independent `ratBasisToReal (Q k)`. -/
theorem isBigO_lllRatTotalBitCost {δ : ℚ} (hδ : (δ : ℝ) ∈ Set.Ioo (1 / 4) 1) (c : ℕ)
    {n : ℕ → ℕ} {Q : ∀ k, Fin (n k) → Fin k → ℚ} (hQ : ∀ k, IsBitBoundedRat c (Q k))
    (hli : ∀ k, LinearIndependent ℝ (ratBasisToReal (Q k))) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (lllRatTotalBitCost δ (Q k)
        (lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal (Q k)) (hli k)) : ℝ))
      (fun k : ℕ ↦ ((k ^ 14 : ℕ) : ℝ)) := by
  obtain ⟨C, _, hC⟩ := lllRatTotalBitCost_le_poly (c := c) hδ
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (hC hk (hQ k) (hli k))

end TotalBitComplexity

section Theorem4_9

/-- For every real parameter `δ ∈ (1 / 4, 1)` and bit bound `c`, there exists `C > 0` such that
for any ambient dimension `1 ≤ k` and `c`-bit rational table `Q₀ : Fin n → Fin k → ℚ` with
`ℝ`-linearly independent `ratBasisToReal Q₀`, the LLL algorithm terminates in at most `C * k ^ 5`
iterations and outputs a `δ`-LLL reduced, `ℝ`-linearly independent rational-coordinate basis
generating `latticeOf (ratBasisToReal Q₀)`. -/
theorem lll_rational_output_and_stopTime {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {Q₀ : Fin n → Fin k → ℚ},
      IsBitBoundedRat c Q₀ → ∀ (hli : LinearIndependent ℝ (ratBasisToReal Q₀)),
      let hT := lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli
      IsDeltaLLLReduced δ (lllOutput δ (ratBasisToReal Q₀) hT) ∧
        latticeOf (lllOutput δ (ratBasisToReal Q₀) hT) = latticeOf (ratBasisToReal Q₀) ∧
        LinearIndependent ℝ (lllOutput δ (ratBasisToReal Q₀) hT) ∧
        IsRatBasis (lllOutput δ (ratBasisToReal Q₀) hT) ∧
        lllStopTime δ (ratBasisToReal Q₀) hT ≤ C * k ^ 5 := by
  obtain ⟨C, hC_pos, hC⟩ := lllStopTime_le_poly_of_isBitBoundedRat hδ c
  refine ⟨C, hC_pos, ?_⟩
  intro n k hk Q₀ hQ₀ hli
  obtain ⟨hred, hlat, hout_li, hout_rat⟩ :=
    lllOutput_spec_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli
  exact ⟨hred, hlat, hout_li, hout_rat, hC hk hQ₀ hli⟩

/-- For every rational parameter `δ` with `(δ : ℝ) ∈ (1 / 4, 1)` and bit bound `c`, there exists
`C > 0` such that for any ambient dimension `1 ≤ k` and `c`-bit rational table
`Q₀ : Fin n → Fin k → ℚ` with `ℝ`-linearly independent `ratBasisToReal Q₀`, the LLL algorithm
terminates in at most `C * k ^ 5` iterations, `C * k ^ 8` rational operations, and `C * k ^ 14`
schoolbook bit operations, outputting a `δ`-LLL reduced, `ℝ`-linearly independent
rational-coordinate basis generating `latticeOf (ratBasisToReal Q₀)`. -/
theorem lll_rational_polynomial_time {δ : ℚ} (hδ : (δ : ℝ) ∈ Set.Ioo (1 / 4) 1) (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n k : ℕ}, 1 ≤ k → ∀ {Q₀ : Fin n → Fin k → ℚ},
      IsBitBoundedRat c Q₀ → ∀ (hli : LinearIndependent ℝ (ratBasisToReal Q₀)),
      let hT := lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli
      IsDeltaLLLReduced (δ : ℝ) (lllOutput (δ : ℝ) (ratBasisToReal Q₀) hT) ∧
        latticeOf (lllOutput (δ : ℝ) (ratBasisToReal Q₀) hT) = latticeOf (ratBasisToReal Q₀) ∧
        LinearIndependent ℝ (lllOutput (δ : ℝ) (ratBasisToReal Q₀) hT) ∧
        IsRatBasis (lllOutput (δ : ℝ) (ratBasisToReal Q₀) hT) ∧
        lllStopTime (δ : ℝ) (ratBasisToReal Q₀) hT ≤ C * k ^ 5 ∧
        lllRatTotalArithOps δ Q₀ hT ≤ C * k ^ 8 ∧
        lllRatTotalBitCost δ Q₀ hT ≤ C * k ^ 14 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := lllStopTime_le_poly_of_isBitBoundedRat hδ c
  obtain ⟨C₂, _, hC₂⟩ := lllRatTotalArithOps_le_poly hδ c
  obtain ⟨C₃, _, hC₃⟩ := lllRatTotalBitCost_le_poly (c := c) hδ
  refine ⟨max C₁ (max C₂ C₃), lt_of_lt_of_le hC₁_pos (le_max_left _ _), ?_⟩
  intro n k hk Q₀ hQ₀ hli
  obtain ⟨hred, hlat, hout_li, hout_rat⟩ :=
    lllOutput_spec_of_isRatBasis hδ (isRatBasis_ratBasisToReal Q₀) hli
  exact ⟨hred, hlat, hout_li, hout_rat,
    (hC₁ hk hQ₀ hli).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    (hC₂ hk hQ₀ hli).trans
      (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))),
    (hC₃ hk hQ₀ hli).trans
      (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))⟩

end Theorem4_9

section NonVacuityWitness

/-- Non-integer rational planar basis `{(1/2, 1), (1, 1/2)}` in `ℚ²` witnessing joint non-vacuity.
-/
def planarHalfRatBasis (j : Fin 2) : Fin 2 → ℚ :=
  if j = 0 then ![1 / 2, 1] else ![1, 1 / 2]

/-- Definitional unfolding of `planarHalfRatBasis`. -/
theorem planarHalfRatBasis_def (j : Fin 2) :
    planarHalfRatBasis j = if j = 0 then ![1 / 2, 1] else ![1, 1 / 2] := rfl

/-- Coordinate evaluation of `planarHalfRatBasis`. -/
@[simp, grind =]
theorem planarHalfRatBasis_apply (j r : Fin 2) :
    planarHalfRatBasis j r =
      if j = 0 then (![1 / 2, 1] : Fin 2 → ℚ) r else (![1, 1 / 2] : Fin 2 → ℚ) r := by
  fin_cases j <;> rfl

/-- `planarHalfRatBasis` has `IsBitBoundedRat 2` bit-bounded rational entries. -/
theorem isBitBoundedRat_planarHalfRatBasis : IsBitBoundedRat 2 planarHalfRatBasis := by
  rw [isBitBoundedRat_iff]; intro j r; fin_cases j <;> fin_cases r <;>
    exact ⟨by norm_num [planarHalfRatBasis_apply], by norm_num [planarHalfRatBasis_apply]⟩

/-- `planarHalfRatBasis` is `ℝ`-linearly independent in `ℝ²`. -/
theorem linearIndependent_planarHalfRatBasis :
    LinearIndependent ℝ (ratBasisToReal planarHalfRatBasis) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ha
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ha
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    ratBasisToReal_apply] at h0 h1
  norm_num [planarHalfRatBasis_apply] at h0 h1
  intro s; fin_cases s <;> [exact (by linarith : a 0 = 0); exact (by linarith : a 1 = 0)]

/-- Non-vacuity witness: at `δ = 3 / 4`, `0 < lllRatStepBitCost` at `t = 0` and the `O(k⁹)` step
bound holds for all `t`. -/
theorem lllRatStepBitCost_planarHalfRatBasis_le :
    0 < lllRatStepBitCost (3 / 4) (lllRatTrace (3 / 4) planarHalfRatBasis 0) ∧
      ∀ t : ℕ, lllRatStepBitCost (3 / 4) (lllRatTrace (3 / 4) planarHalfRatBasis t) ≤
        25 * (2 * ratBitSize (3 / 4) + 204 * 2 + 122) ^ 2 * 2 ^ 9 :=
  ⟨by decide, fun t ↦ lllRatStepBitCost_le (by norm_num) (by decide)
    isBitBoundedRat_planarHalfRatBasis linearIndependent_planarHalfRatBasis t⟩

/-- Joint non-vacuity witness on the non-integer rational basis `planarHalfRatBasis` at
`δ = 3 / 4`: the LLL output is `3 / 4`-LLL reduced with exact lattice preservation, and
`lllRatTotalBitCost` is strictly positive and bounded by the `O(k¹⁴)` schoolbook bit-complexity
estimate. -/
theorem lllRatTotalBitCost_planarHalfRatBasis_pos_and_le :
    let hδ : ((3 / 4 : ℚ) : ℝ) ∈ Set.Ioo (1 / 4) 1 := by norm_num
    let hT := lllTerminates_of_isRatBasis hδ (isRatBasis_ratBasisToReal planarHalfRatBasis)
      linearIndependent_planarHalfRatBasis
    IsDeltaLLLReduced ((3 / 4 : ℚ) : ℝ)
        (lllOutput ((3 / 4 : ℚ) : ℝ) (ratBasisToReal planarHalfRatBasis) hT) ∧
      latticeOf (lllOutput ((3 / 4 : ℚ) : ℝ) (ratBasisToReal planarHalfRatBasis) hT) =
        latticeOf (ratBasisToReal planarHalfRatBasis) ∧
      0 < lllRatTotalBitCost (3 / 4) planarHalfRatBasis hT ∧
      lllRatTotalBitCost (3 / 4) planarHalfRatBasis hT ≤
        (1 + 4 * (4 * 2 + 1) * ⌈Real.logb (1 / ((3 / 4 : ℚ) : ℝ)) 2⌉₊) *
          (25 * (2 * ratBitSize (3 / 4) + 204 * 2 + 122) ^ 2) * 2 ^ 14 := by
  intro hδ hT
  have hspec := lllOutput_spec_of_isRatBasis hδ (isRatBasis_ratBasisToReal planarHalfRatBasis)
    linearIndependent_planarHalfRatBasis
  have hstop_pos :
      0 < lllStopTime ((3 / 4 : ℚ) : ℝ) (ratBasisToReal planarHalfRatBasis) hT := by
    by_contra h0
    have hz : lllStopTime ((3 / 4 : ℚ) : ℝ) (ratBasisToReal planarHalfRatBasis) hT = 0 := by omega
    have hspec_t := lllStopTime_spec ((3 / 4 : ℚ) : ℝ) (ratBasisToReal planarHalfRatBasis) hT
    rw [hz, lllTrace_zero, lllInitState_idx] at hspec_t
    omega
  have hmem0 : 0 ∈ Finset.range
      (lllStopTime ((3 / 4 : ℚ) : ℝ) (ratBasisToReal planarHalfRatBasis) hT) :=
    Finset.mem_range.mpr hstop_pos
  have hstep0 : 0 < lllRatStepBitCost (3 / 4) (lllRatTrace (3 / 4) planarHalfRatBasis 0) :=
    lllRatStepBitCost_planarHalfRatBasis_le.1
  have htot_pos : 0 < lllRatTotalBitCost (3 / 4) planarHalfRatBasis hT := by
    rw [lllRatTotalBitCost_def]
    exact lt_of_lt_of_le hstep0
      (Finset.single_le_sum
        (f := fun t ↦ lllRatStepBitCost (3 / 4) (lllRatTrace (3 / 4) planarHalfRatBasis t))
        (fun _ _ ↦ Nat.zero_le _) hmem0)
  exact ⟨hspec.1, hspec.2.1, htot_pos,
    lllRatTotalBitCost_le hδ (by decide) isBitBoundedRat_planarHalfRatBasis
      linearIndependent_planarHalfRatBasis⟩

end NonVacuityWitness

end Papers.arxiv_2410_22196
