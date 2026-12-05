module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.HilbertProjection

/-!
# Finite-Horizon Hilbert Space Projection Prediction and Intended-Domain Witness

Formalizes the finite-horizon prediction theory (Section 3, Part C) of Maksym Luz and Mikhail
Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`
(`main.tex`, L857–992), together with a concrete non-degenerate
intended-domain witness on `HVec (Fin 2)` jointly inhabiting all hypotheses with exact positive
mean-square prediction error.

## Main declarations

- **Finite-horizon coefficient operators**: `truncSeq`, `dTau`, `finiteTransformN`,
  `finiteDiffSeqN`, `optimalSpectralCharN`, `qMatNApply` (with exported `_def` rewrite lemmas),
  `finiteDiffSeqN_eq_zero_of_gt`, `finitePoly_finiteDiffSeqN_eq`, `optimalSpectralCharN_eq`.
- **Finite-horizon projection optimality and MSE**: `theorem_3_2_optimality`,
  `theorem_3_2_mse_operator_eq`.
- **Non-degenerate `HVec (Fin 2)` witness**: `exF`, `exG`, `exPInv`, `exE0`,
  `witness_optimality_and_mse`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
- `\label{nas predst A_T_e_c}`, `\label{koefv_N_cont}`, `\label{koef_N b_cont}`,
  `\label{nas predst H_T_e_c}`, `\label{a_b_N_relation}` (L864–929).
- `\label{thm2AN_e_n_c}` (L932–991).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Finite-Horizon Sequence Truncations and Polynomial Transformations -/

/-- Truncation of sequence `a : ℕ → HVec ι` to indices `0 ≤ j ≤ N`. -/
def truncSeq {ι : Type*} (N : ℕ) (a : ℕ → HVec ι) (j : ℕ) : HVec ι :=
  if j ≤ N then a j else 0

theorem truncSeq_def {ι : Type*} (N : ℕ) (a : ℕ → HVec ι) (j : ℕ) :
    truncSeq N a j = if j ≤ N then a j else 0 := by rfl

/-- Power-series coefficients `d_τ(k)` of `(∑_{j=0}^∞ x^{τ j})^d` for `τ > 0`. -/
def dTau (d τ k : ℕ) : ℂ :=
  if d = 0 ∨ τ = 0 then (if k = 0 then 1 else 0)
  else if τ ∣ k then (Nat.choose (k / τ + d - 1) (d - 1) : ℂ) else 0

theorem dTau_def (d τ k : ℕ) :
    dTau d τ k =
      if d = 0 ∨ τ = 0 then (if k = 0 then 1 else 0)
      else if τ ∣ k then (Nat.choose (k / τ + d - 1) (d - 1) : ℂ) else 0 := by rfl

/-- Finite-horizon upper-triangular transformation `D^τ_N a_N` supported on `0 ≤ j ≤ N`. -/
def finiteTransformN {ι : Type*} (d τ N : ℕ) (a : ℕ → HVec ι) (j : ℕ) : HVec ι :=
  if j ≤ N then ∑ m ∈ Finset.Icc j N, dTau d τ (m - j) • a m else 0

theorem finiteTransformN_def {ι : Type*} (d τ N : ℕ) (a : ℕ → HVec ι) (j : ℕ) :
    finiteTransformN d τ N a j =
      if j ≤ N then ∑ m ∈ Finset.Icc j N, dTau d τ (m - j) • a m else 0 := by rfl

/-- Finite-horizon differenced sequence `a^{τ,N}` supported on `0 ≤ j ≤ N + τ * d`. -/
def finiteDiffSeqN {ι : Type*} (d τ N : ℕ) (a : ℕ → HVec ι) (j : ℕ) : HVec ι :=
  ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) •
    (if τ * l ≤ j then truncSeq N a (j - τ * l) else 0)

theorem finiteDiffSeqN_def {ι : Type*} (d τ N : ℕ) (a : ℕ → HVec ι) (j : ℕ) :
    finiteDiffSeqN d τ N a j =
      ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) •
        (if τ * l ≤ j then truncSeq N a (j - τ * l) else 0) := by rfl

/-- Finite-horizon optimal spectral characteristic `h_{τ, N}`. -/
def optimalSpectralCharN {ι : Type*} (d τ N : ℕ) (g pInv : ℝ → HOp ι)
    (a : ℕ → HVec ι) (C_N : ℝ → HVec ι) (ω : ℝ) : HVec ι :=
  optimalSpectralChar d τ g pInv (trigPoly N (finiteTransformN d τ N a))
    (trigPoly (N + τ * d) (finiteDiffSeqN d τ N a)) C_N ω

theorem optimalSpectralCharN_def {ι : Type*} (d τ N : ℕ) (g pInv : ℝ → HOp ι)
    (a : ℕ → HVec ι) (C_N : ℝ → HVec ι) (ω : ℝ) :
    optimalSpectralCharN d τ N g pInv a C_N ω =
      optimalSpectralChar d τ g pInv (trigPoly N (finiteTransformN d τ N a))
        (trigPoly (N + τ * d) (finiteDiffSeqN d τ N a)) C_N ω := by rfl

/-- Action of the truncated block operator `Q_N` on `a_N`. -/
def qMatNApply {ι : Type*} (d N : ℕ) (f g pInv : ℝ → HOp ι)
    (a : ℕ → HVec ι) (l : ℕ) : HVec ι :=
  if l ≤ N then ∑ j ∈ Finset.range (N + 1), qBlock d f g pInv l j (a j) else 0

theorem qMatNApply_def {ι : Type*} (d N : ℕ) (f g pInv : ℝ → HOp ι)
    (a : ℕ → HVec ι) (l : ℕ) :
    qMatNApply d N f g pInv a l =
      if l ≤ N then ∑ j ∈ Finset.range (N + 1), qBlock d f g pInv l j (a j) else 0 := by rfl

/-- `finiteDiffSeqN d τ N a` vanishes identically above degree `N + τ * d`. -/
theorem finiteDiffSeqN_eq_zero_of_gt {ι : Type*} (d τ N : ℕ) (a : ℕ → HVec ι) {j : ℕ}
    (hj : N + τ * d < j) : finiteDiffSeqN d τ N a j = 0 := by
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  split_ifs with hle
  · have hmul := Nat.mul_le_mul_left τ hl'
    simp [truncSeq, show ¬ (j - τ * l ≤ N) by omega]
  · simp

/-- Polynomial factorization `(1 - e^{iωτ})^d • trigPoly N a ω` of `finiteDiffSeqN`. -/
theorem finitePoly_finiteDiffSeqN_eq {ι : Type*} (d τ N : ℕ) (a : ℕ → HVec ι) (ω : ℝ) :
    trigPoly (N + τ * d) (finiteDiffSeqN d τ N a) ω =
      (1 - cexp (I * ω * τ)) ^ d • trigPoly N a ω := by
  rw [trigPoly_def]; simp_rw [finiteDiffSeqN, Finset.smul_sum]; rw [Finset.sum_comm]
  have hl_eq : ∀ l ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (N + τ * d + 1), cexp (I * ω * j) •
        (((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) •
          (if τ * l ≤ j then truncSeq N a (j - τ * l) else 0)) =
      ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ) * cexp (I * ω * τ) ^ l) • trigPoly N a ω := fun l hl ↦ by
    have hld := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsplit : ∀ j ∈ Finset.range (N + τ * d + 1),
        cexp (I * ω * j) • (((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) •
          (if τ * l ≤ j then truncSeq N a (j - τ * l) else 0)) =
        if τ * l ≤ j ∧ j ≤ N + τ * l then
          ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ) * cexp (I * ω * τ) ^ l) •
            (cexp (I * ω * (j - τ * l : ℕ)) • a (j - τ * l)) else 0 := fun j _ ↦ by
      by_cases h1 : τ * l ≤ j
      · by_cases h2 : j ≤ N + τ * l
        · simp only [h1, h2, and_self, ↓reduceIte, truncSeq, show j - τ * l ≤ N by omega, smul_smul]
          congr 1; have hj : (j : ℂ) = (τ * l : ℕ) + (j - τ * l : ℕ) := by norm_cast; omega
          rw [hj, mul_add, exp_add, ← exp_nat_mul,
            show I * (ω : ℂ) * (τ * l : ℕ) = (l : ℂ) * (I * ω * τ) by push_cast; ring]; ring
        · simp only [h1, h2, and_false, ↓reduceIte, truncSeq, show ¬ (j - τ * l ≤ N) by omega,
            smul_zero]
      · simp only [h1, false_and, ↓reduceIte, smul_zero]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, ← Finset.smul_sum, trigPoly_def]; congr 1
    refine Finset.sum_bij (fun j _ ↦ j - τ * l) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq; simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm; have hmul := Nat.mul_le_mul_left τ hld
      exact ⟨m + τ * l, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
  rw [Finset.sum_congr rfl hl_eq, ← Finset.sum_smul]; congr 1
  rw [sub_eq_add_neg, add_comm (1 : ℂ) _, add_pow]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, mul_one, neg_pow]; ring

/-- Three-term expansion of `optimalSpectralCharN` into target, noise-difference, and Wiener-Hopf
terms. -/
theorem optimalSpectralCharN_eq {ι : Type*} (d τ N : ℕ) (g pInv : ℝ → HOp ι)
    (a : ℕ → HVec ι) (C_N : ℝ → HVec ι) (ω : ℝ) :
    optimalSpectralCharN d τ N g pInv a C_N ω =
      incFactor d τ ω • trigPoly N (finiteTransformN d τ N a) ω -
      invIncFactor d τ ω • transposeOp (pInv ω)
        (transposeOp (g ω) (trigPoly (N + τ * d) (finiteDiffSeqN d τ N a) ω)) -
      invIncFactor d τ ω • transposeOp (pInv ω) (C_N ω) := by
  simp only [optimalSpectralCharN, optimalSpectralChar_def, map_add, smul_add, sub_add_eq_sub_sub]

/-! ### 2. Finite-Horizon Prediction Optimality and MSE Operator Formula -/

section FiniteHorizonOptimality

variable {ι : Type*} {d τ N : ℕ} {f g pInv : ℝ → HOp ι}
  {a c_N : ℕ → HVec ι} {C_N : ℝ → HVec ι}

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev uIocπ : Measure ℝ := volume.restrict (Set.uIoc (-Real.pi) Real.pi)
private abbrev IIπ {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) : Prop :=
  IntervalIntegrable φ volume (-Real.pi) Real.pi

private lemma summable_norm_of_trunc (M : ℕ) (x : ℕ → HVec ι)
    (hx : ∀ j, M < j → x j = 0) : Summable fun j ↦ ‖x j‖ :=
  summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj; simp [hx j hj]

private lemma trigPoly_eq_trigSeries_of_trunc (M : ℕ) (x : ℕ → HVec ι)
    (hx : ∀ j, M < j → x j = 0) : trigPoly M x = trigSeries x := by
  funext ω
  rw [trigPoly_def, trigSeries_def]
  exact (tsum_eq_sum fun j hj ↦ by rw [Finset.mem_range, not_lt] at hj; simp [hx j hj]).symm

private lemma trigPoly_eq_trigSeries_truncSeq (N : ℕ) (a : ℕ → HVec ι) :
    trigPoly N a = trigSeries (truncSeq N a) := by
  funext ω
  have htr := congrFun (trigPoly_eq_trigSeries_of_trunc N (truncSeq N a)
    (fun j hj ↦ by simp [truncSeq, Nat.not_le.mpr hj])) ω
  rw [← htr, trigPoly_def, trigPoly_def]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [truncSeq, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]

/-- Finite-horizon prediction optimality: `optimalSpectralCharN` satisfies past-orthogonality,
past-admissibility, and minimizes `predictionMSE` over all past-admissible spectral
characteristics. -/
theorem theorem_3_2_optimality (hτ : 0 < τ)
    (hc_sum : Summable fun j ↦ ‖c_N j‖) (hC_ser : C_N = trigSeries c_N)
    (hspec : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hT_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g ω ∘L pInv ω))
      volume (-Real.pi) Real.pi)
    (hQ_int : IntervalIntegrable (fun ω ↦ f ω ∘L pInv ω ∘L g ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, finiteTransformN d τ N a l -
        ∑' j : ℕ, tBlock d τ g pInv l j (finiteDiffSeqN d τ N a j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_N j)) :
    IsOrthogonalToPast d τ f g (trigPoly N (finiteTransformN d τ N a)) (trigPoly N a)
        (optimalSpectralCharN d τ N g pInv a C_N) ∧
      IsPastAdmissible d τ (optimalSpectralCharN d τ N g pInv a C_N) ∧
      ∀ h : ℝ → HVec ι, IsPastAdmissible d τ h →
        IntervalIntegrable (mseIntegrand d τ f g (trigPoly N (finiteTransformN d τ N a))
          (trigPoly N a) h) volume (-Real.pi) Real.pi →
        predictionMSE d τ f g (trigPoly N (finiteTransformN d τ N a)) (trigPoly N a)
            (optimalSpectralCharN d τ N g pInv a C_N) ≤
          predictionMSE d τ f g (trigPoly N (finiteTransformN d τ N a)) (trigPoly N a) h := by
  have ha_s := summable_norm_of_trunc N (truncSeq N a) fun j hj ↦ by
    simp [truncSeq, Nat.not_le.mpr hj]
  have hb_s := summable_norm_of_trunc N (finiteTransformN d τ N a) fun j hj ↦ by
    simp [finiteTransformN, Nat.not_le.mpr hj]
  have hat_s := summable_norm_of_trunc (N + τ * d) (finiteDiffSeqN d τ N a) fun j hj ↦
    finiteDiffSeqN_eq_zero_of_gt d τ N a hj
  have hB_s := trigPoly_eq_trigSeries_of_trunc N (finiteTransformN d τ N a) fun j hj ↦ by
    simp [finiteTransformN, Nat.not_le.mpr hj]
  have hAt_s := trigPoly_eq_trigSeries_of_trunc (N + τ * d) (finiteDiffSeqN d τ N a) fun j hj ↦
    finiteDiffSeqN_eq_zero_of_gt d τ N a hj
  have hA_ae : ∀ᵐ (ω : ℝ) ∂Iocπ, trigPoly (N + τ * d) (finiteDiffSeqN d τ N a) ω =
      (1 - cexp (I * ω * τ)) ^ d • trigPoly N a ω :=
    Eventually.of_forall (finitePoly_finiteDiffSeqN_eq d τ N a)
  exact ⟨theorem_3_1_isOrthogonalToPast hτ hc_sum hC_ser (hspec.mono fun _ h ↦ h.2.2.1) hA_ae,
    theorem_3_1_isPastAdmissible hτ hb_s hat_s hc_sum hB_s hAt_s hC_ser hP_int hT_int hsolve,
    fun _ hh_adm hh_int ↦ theorem_3_1_pythagorean_optimality hτ ha_s hb_s hat_s hc_sum
      (trigPoly_eq_trigSeries_truncSeq N a) hB_s hAt_s hC_ser hspec hA_ae hP_int hT_int hQ_int
      hsolve hh_adm hh_int⟩

/-- Finite-horizon MSE operator formula
`⟨D^τ_N a_N - T_τ a_{τ,N}, c_N⟩ + ⟨Q_N a_N, a_N⟩`. -/
theorem theorem_3_2_mse_operator_eq (hτ : 0 < τ)
    (hc_sum : Summable fun j ↦ ‖c_N j‖) (hC_ser : C_N = trigSeries c_N)
    (hspec : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hQ_int : IntervalIntegrable (fun ω ↦ f ω ∘L pInv ω ∘L g ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, finiteTransformN d τ N a l -
        ∑' j : ℕ, tBlock d τ g pInv l j (finiteDiffSeqN d τ N a j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_N j)) :
    predictionMSE d τ f g (trigPoly N (finiteTransformN d τ N a)) (trigPoly N a)
        (optimalSpectralCharN d τ N g pInv a C_N) =
      (seqPairing (fun l ↦ finiteTransformN d τ N a l -
          ∑' j : ℕ, tBlock d τ g pInv l j (finiteDiffSeqN d τ N a j)) c_N +
        seqPairing (qMatNApply d N f g pInv a) (truncSeq N a)).re := by
  have ha_s := summable_norm_of_trunc N (truncSeq N a) fun j hj ↦ by
    simp [truncSeq, Nat.not_le.mpr hj]
  have hA_ae : ∀ᵐ (ω : ℝ) ∂Iocπ, trigPoly (N + τ * d) (finiteDiffSeqN d τ N a) ω =
      (1 - cexp (I * ω * τ)) ^ d • trigPoly N a ω :=
    Eventually.of_forall (finitePoly_finiteDiffSeqN_eq d τ N a)
  rw [show optimalSpectralCharN d τ N g pInv a C_N =
      optimalSpectralChar d τ g pInv (trigPoly N (finiteTransformN d τ N a))
        (trigPoly (N + τ * d) (finiteDiffSeqN d τ N a)) C_N from rfl,
    theorem_3_1_mse_operator_eq hτ ha_s hc_sum (trigPoly_eq_trigSeries_truncSeq N a) hC_ser
      hspec hA_ae hP_int hQ_int hsolve]
  congr 2; rw [seqPairing_def, seqPairing_def]; refine tsum_congr fun l ↦ ?_
  by_cases hl : l ≤ N
  · have hq : ∑' j : ℕ, qBlock d f g pInv l j (truncSeq N a j) =
        ∑ j ∈ Finset.range (N + 1), qBlock d f g pInv l j (a j) := by
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj; simp [truncSeq, Nat.not_le.mpr hj]]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [truncSeq, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    rw [qMatNApply, ite_eq_left_iff.mpr (fun h ↦ (h hl).elim), hq]
  · simp [qMatNApply, truncSeq, hl]

end FiniteHorizonOptimality

/-! ### 3. Non-Degenerate Intended-Domain Witness on `HVec (Fin 2)` -/

section Witness

/-- Non-degenerate Hermitian signal density `f(ω) = ω² (25 / |1 - e^{iω}|² - 1) I` on
`HVec (Fin 2)`. -/
def exF (ω : ℝ) : HOp (Fin 2) :=
  ((ω ^ 2 * (25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1) : ℝ) : ℂ) • 1

theorem exF_def (ω : ℝ) :
    exF ω = ((ω ^ 2 * (25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 - 1) : ℝ) : ℂ) • 1 := by rfl

/-- Constant positive-definite noise spectral density `g(ω) = I` on `HVec (Fin 2)`. -/
def exG (_ : ℝ) : HOp (Fin 2) := 1

theorem exG_def (ω : ℝ) : exG ω = 1 := by rfl

/-- Pointwise inverse of `combinedDensity 1 exF exG` on `HVec (Fin 2)`. -/
def exPInv (ω : ℝ) : HOp (Fin 2) :=
  (((25 : ℝ)⁻¹ * incWeight 1 1 ω : ℝ) : ℂ) • 1

theorem exPInv_def (ω : ℝ) :
    exPInv ω = (((25 : ℝ)⁻¹ * incWeight 1 1 ω : ℝ) : ℂ) • 1 := by rfl

/-- First standard basis vector `e₀` in `HVec (Fin 2)`. -/
def exE0 : HVec (Fin 2) := stdBasis 0

theorem exE0_def : exE0 = stdBasis (0 : Fin 2) := by rfl

private lemma pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp

private lemma isPositive_ofReal_smul_one {ι : Type*} {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (1 : HOp ι)).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change inner ℂ (((r : ℂ) • (1 : HOp ι)) x) y = inner ℂ x (((r : ℂ) • (1 : HOp ι)) y)
    simp only [smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right, conj_ofReal]
  · change 0 ≤ RCLike.re (inner ℂ (((r : ℂ) • (1 : HOp ι)) x) x)
    simp only [smul_apply, one_apply_eq_self, inner_smul_left, conj_ofReal, RCLike.re_to_complex,
      re_ofReal_mul]
    exact mul_nonneg hr (by simpa [RCLike.re_to_complex] using inner_self_nonneg (𝕜 := ℂ) (x := x))

private lemma exSpec_ae : ∀ᵐ ω ∂Iocπ, (exF ω).IsPositive ∧ (exG ω).IsPositive ∧
    exPInv ω ∘L combinedDensity 1 exF exG ω = 1 ∧
    combinedDensity 1 exF exG ω ∘L exPInv ω = 1 := by
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω0, hexp⟩
  have hexp1 : cexp (I * ω) ≠ 1 := by simpa using hexp
  have hpos : 0 < ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hexp1.symm))
  have hle2 : ‖(1 : ℂ) - cexp (I * ω)‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_one, mul_comm, norm_exp_ofReal_mul_I]; norm_num)
  have hdiv : (1 : ℝ) ≤ 25 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 := by
    rw [one_le_div hpos]; nlinarith [norm_nonneg ((1 : ℂ) - cexp (I * ω))]
  have hcomb : combinedDensity 1 exF exG ω = ((25 * (incWeight 1 1 ω)⁻¹ : ℝ) : ℂ) • 1 := by
    simp only [combinedDensity_def, exF, exG, mul_one, ← add_smul]
    congr 1; rw [← ofReal_pow, ← ofReal_add,
      show (incWeight 1 1 ω)⁻¹ = ω ^ 2 / ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 by simp [incWeight_def]]
    congr 1; field_simp [hpos.ne']; ring
  have hw := incWeight_ne_zero (d := 1) hω0 hexp
  refine ⟨isPositive_ofReal_smul_one (mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr hdiv)),
    ContinuousLinearMap.isPositive_one, ?_, ?_⟩
  · rw [hcomb, exPInv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, clm_comp_one,
      smul_smul, ← ofReal_mul, show (25 * (incWeight 1 1 ω)⁻¹) * ((25 : ℝ)⁻¹ * incWeight 1 1 ω) =
        1 by field_simp [hw], ofReal_one, one_smul]
  · rw [hcomb, exPInv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, clm_comp_one,
      smul_smul, ← ofReal_mul, show ((25 : ℝ)⁻¹ * incWeight 1 1 ω) * (25 * (incWeight 1 1 ω)⁻¹) =
        1 by field_simp [hw], ofReal_one, one_smul]

private lemma exP_ae : (fun ω : ℝ ↦ ((incWeight 1 1 ω)⁻¹ : ℂ) • exPInv ω) =ᵐ[uIocπ]
    fun _ ↦ ((25 : ℂ)⁻¹ • (1 : HOp (Fin 2))) := by
  dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨hω, hexp⟩
  rw [exPInv, smul_smul, ← ofReal_inv, ← ofReal_mul,
    show (incWeight 1 1 ω)⁻¹ * ((25 : ℝ)⁻¹ * incWeight 1 1 ω) = (25 : ℝ)⁻¹ by
      field_simp [incWeight_ne_zero (d := 1) hω hexp]]; simp

private lemma exQ_ae : (fun ω : ℝ ↦ exF ω ∘L exPInv ω ∘L exG ω) =ᵐ[uIocπ] fun ω ↦
    (((1 : ℝ) - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 / 25 : ℝ) : ℂ) • (1 : HOp (Fin 2)) := by
  dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
  filter_upwards [ae_ne_zero_and_cexp_ne_one (τ := 1) Nat.one_pos] with ω ⟨_, hexp⟩
  have hnorm1 : ‖(1 : ℂ) - cexp (I * ω)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by simpa using hexp : cexp (I * ω) ≠ 1).symm)
  simp only [exF, exPInv, exG, clm_comp_one, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, smul_smul, ← ofReal_mul]
  congr 2; simp only [incWeight_def, Nat.cast_one, mul_one]; field_simp [hnorm1]

private lemma exPBlock_eq (l j : ℕ) : pBlock 1 1 exPInv l j =
    if j = l then (25 : ℂ)⁻¹ • (1 : HOp (Fin 2)) else 0 := by
  have hae : (fun ω : ℝ ↦ (cexp (I * ω * ((j : ℤ) - (l : ℤ))) * ((incWeight 1 1 ω)⁻¹ : ℂ)) •
        transposeOp (exPInv ω)) =ᵐ[uIocπ] fun ω ↦ cexp (I * ω * ((j : ℤ) - (l : ℤ))) •
        ((25 : ℂ)⁻¹ • (1 : HOp (Fin 2))) := exP_ae.mono fun ω hω ↦ by
    dsimp only at hω ⊢; rw [← smul_smul, ← transposeOp_smul]
    exact congrArg (cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp ·) hω |>.trans
      (by rw [transposeOp_smul, transposeOp_one])
  rw [pBlock_def, intervalIntegral.integral_congr_ae_restrict hae,
    intervalIntegral.integral_smul_const, ← Int.cast_sub, integral_cexp_int_mul]
  by_cases hjl : j = l
  · subst hjl; simp only [sub_self, ↓reduceIte, smul_smul]; congr 1; field_simp [Real.pi_ne_zero]
  · simp only [show ¬ ((j : ℤ) - (l : ℤ) = 0) by omega, hjl, ↓reduceIte, zero_smul, smul_zero]

private lemma exQ00_eq :
    qBlock 1 exF exG exPInv 0 0 = (23 / 25 : ℂ) • (1 : HOp (Fin 2)) := by
  have hae : (fun ω : ℝ ↦ transposeOp (exF ω ∘L exPInv ω ∘L exG ω)) =ᵐ[uIocπ] fun ω ↦
      (((23 / 25 : ℂ) + (25 : ℂ)⁻¹ * cexp (I * ω * (1 : ℤ)) +
        (25 : ℂ)⁻¹ * cexp (I * ω * (-1 : ℤ))) • (1 : HOp (Fin 2))) := by
    filter_upwards [exQ_ae] with ω hω
    rw [hω, transposeOp_smul, transposeOp_one]; congr 1
    have hm := mul_sub_cexp_conj 1 ω; simp only [Nat.cast_one, mul_one] at hm
    rw [ofReal_sub, ofReal_one, ofReal_div, ofReal_pow, ← hm]
    simp only [ofReal_ofNat, Int.cast_one, Int.cast_neg, mul_one, mul_neg]
    have hprod : cexp (I * ω) * cexp (-(I * ω)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [show -I * (ω : ℂ) = -(I * ω) by ring]; linear_combination -(25 : ℂ)⁻¹ * hprod
  rw [qBlock_def]; simp only [Nat.cast_zero, sub_self, mul_zero, exp_zero, one_smul]
  rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_smul_const]
  have hi : ∫ ω in (-Real.pi)..Real.pi, ((23 / 25 : ℂ) + (25 : ℂ)⁻¹ * cexp (I * ω * (1 : ℤ)) +
      (25 : ℂ)⁻¹ * cexp (I * ω * (-1 : ℤ))) = (23 / 25 : ℂ) * (2 * Real.pi) := by
    have hc1 : IIπ (fun _ : ℝ ↦ (23 / 25 : ℂ)) := intervalIntegrable_const
    have hc2 : IIπ (fun ω : ℝ ↦ (25 : ℂ)⁻¹ * cexp (I * ω * (1 : ℤ))) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc3 : IIπ (fun ω : ℝ ↦ (25 : ℂ)⁻¹ * cexp (I * ω * (-1 : ℤ))) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cexp_int_mul 1, integral_cexp_int_mul (-1)]
    simp [sub_neg_eq_add, two_mul, real_smul]; ring
  rw [hi, smul_smul]; congr 1; field_simp [Real.pi_ne_zero]

/-- Joint verification of all spectral positivity, admissibility, orthogonality, optimality, and
exact positive MSE (`24`) properties on `HVec (Fin 2)` for `d = 1`, `τ = 1`, `g = I`,
`f(ω) = ω² (25 / |1 - e^{iω}|² - 1) I`, and `a₀ = e₀`. -/
theorem witness_optimality_and_mse :
    let a : ℕ → HVec (Fin 2) := truncSeq 0 (fun _ ↦ exE0)
    let c : ℕ → HVec (Fin 2) := fun j ↦
      if j = 0 then (24 : ℂ) • exE0 else if j = 1 then exE0 else 0
    let hStar := optimalSpectralCharN 1 1 0 exG exPInv a (trigSeries c)
    IsOrthogonalToPast 1 1 exF exG (fun _ ↦ exE0) (fun _ ↦ exE0) hStar ∧
      IsPastAdmissible 1 1 hStar ∧
      (∀ h : ℝ → HVec (Fin 2), IsPastAdmissible 1 1 h →
        IntervalIntegrable (mseIntegrand 1 1 exF exG (fun _ ↦ exE0) (fun _ ↦ exE0) h)
          volume (-Real.pi) Real.pi →
        predictionMSE 1 1 exF exG (fun _ ↦ exE0) (fun _ ↦ exE0) hStar ≤
          predictionMSE 1 1 exF exG (fun _ ↦ exE0) (fun _ ↦ exE0) h) ∧
      predictionMSE 1 1 exF exG (fun _ ↦ exE0) (fun _ ↦ exE0) hStar = 24 := by
  intro a c hStar
  have hP_int : IIπ (fun ω ↦ ((incWeight 1 1 ω)⁻¹ : ℂ) • exPInv ω) :=
    intervalIntegrable_const.congr_ae exP_ae.symm
  have hT_int : IIπ (fun ω ↦ ((incWeight 1 1 ω)⁻¹ : ℂ) • (exG ω ∘L exPInv ω)) := by
    simpa [exG, clm_one_comp] using hP_int
  have hQ_int : IIπ (fun ω ↦ exF ω ∘L exPInv ω ∘L exG ω) :=
    ((by fun_prop : Continuous fun ω : ℝ ↦ (((1 : ℝ) - ‖(1 : ℂ) - cexp (I * ω)‖ ^ 2 / 25 : ℝ) :
      ℂ) • (1 : HOp (Fin 2))).intervalIntegrable _ _).congr_ae exQ_ae.symm
  have htBlock_val : ∀ l j : ℕ, tBlock 1 1 exG exPInv l j = pBlock 1 1 exPInv l j := fun l j ↦ by
    simp [tBlock_def, pBlock_def, exG, clm_one_comp]
  have hdiag : ∀ (l : ℕ) (x : ℕ → HVec (Fin 2)),
      ∑' j : ℕ, pBlock 1 1 exPInv l j (x j) = (25 : ℂ)⁻¹ • x l := fun l x ↦ by
    simp_rw [exPBlock_eq]
    rw [tsum_congr fun j ↦ show (if j = l then (25 : ℂ)⁻¹ • (1 : HOp (Fin 2)) else 0) (x j) =
        if j = l then (25 : ℂ)⁻¹ • x j else 0 by split_ifs <;> simp]
    exact tsum_ite_eq l (fun j ↦ (25 : ℂ)⁻¹ • x j)
  have ha_val : ∀ j : ℕ, a j = if j = 0 then exE0 else 0 := fun j ↦ by simp [a, truncSeq]
  have hb_val : ∀ l : ℕ, finiteTransformN 1 1 0 a l = if l = 0 then exE0 else 0 := fun l ↦ by
    rcases l with _ | l <;> simp [finiteTransformN, dTau, a, truncSeq]
  have hat_val : ∀ j : ℕ, finiteDiffSeqN 1 1 0 a j =
      if j = 0 then exE0 else if j = 1 then -exE0 else 0 := fun j ↦ by
    rcases j with _ | _ | j <;> simp [finiteDiffSeqN, Finset.sum_range_succ, a, truncSeq]
  have hsolve : ∀ l : ℕ, finiteTransformN 1 1 0 a l -
      ∑' j : ℕ, tBlock 1 1 exG exPInv l j (finiteDiffSeqN 1 1 0 a j) =
      ∑' j : ℕ, pBlock 1 1 exPInv l j (c j) := fun l ↦ by
    simp_rw [htBlock_val, hdiag, hb_val l, hat_val l]
    rcases l with _ | _ | l
    · dsimp [c]; simp only [smul_smul]; module
    · dsimp [c]; simp only [zero_sub, smul_neg, neg_neg]
    · dsimp [c]; simp
  have hc_sum : Summable fun j ↦ ‖c j‖ := summable_norm_of_trunc 1 c fun j hj ↦ by
    dsimp [c]; split_ifs <;> first | omega | rfl
  have hB_eq : trigPoly 0 (finiteTransformN 1 1 0 a) = fun _ ↦ exE0 := by
    funext ω; simp [trigPoly_def, hb_val]
  have hA_eq : trigPoly 0 a = fun _ ↦ exE0 := by funext ω; simp [trigPoly_def, ha_val]
  have hopt := theorem_3_2_optimality (d := 1) (τ := 1) (N := 0) Nat.one_pos hc_sum rfl
    exSpec_ae hP_int hT_int hQ_int hsolve
  have hmse := theorem_3_2_mse_operator_eq (d := 1) (τ := 1) (N := 0) Nat.one_pos hc_sum rfl
    exSpec_ae hP_int hQ_int hsolve
  rw [hB_eq, hA_eq] at hopt hmse
  refine ⟨hopt.1, hopt.2.1, hopt.2.2, ?_⟩
  rw [hmse]
  have he0_inner : inner ℂ exE0 exE0 = 1 := by rw [exE0, inner_stdBasis_left, stdBasis_self]
  have hp_val : seqPairing (fun l ↦ finiteTransformN 1 1 0 a l -
      ∑' j : ℕ, tBlock 1 1 exG exPInv l j (finiteDiffSeqN 1 1 0 a j)) c = (577 / 25 : ℂ) := by
    simp_rw [hsolve, hdiag, seqPairing_eq_tsum_inner]
    rw [tsum_eq_sum (s := Finset.range 2) fun l hl' ↦ by
      rw [Finset.mem_range, not_lt] at hl'
      have hc0 : c l = 0 := by dsimp [c]; split_ifs <;> first | omega | rfl
      simp [hc0], Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [c]
    simp only [inner_smul_left, inner_smul_right, he0_inner, map_ofNat, mul_one]; norm_num
  have hq_val : seqPairing (qMatNApply 1 0 exF exG exPInv a) (truncSeq 0 a) = (23 / 25 : ℂ) := by
    rw [seqPairing_eq_tsum_inner, tsum_eq_sum (s := Finset.range 1) fun l hl ↦ by
      rw [Finset.mem_range, not_lt] at hl; simp [truncSeq, Nat.not_le.mpr hl],
      Finset.sum_range_one]
    simp only [qMatNApply, truncSeq, le_refl, ↓reduceIte, zero_add, Finset.sum_range_one, ha_val,
      exQ00_eq, smul_apply, one_apply_eq_self, inner_smul_right, he0_inner, mul_one]
  rw [hp_val, hq_val]; norm_num

end Witness

end Papers.arxiv_2401_08642
