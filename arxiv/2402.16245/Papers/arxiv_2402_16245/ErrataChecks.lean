module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v1), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_16245.BIOSChannel
public import Papers.arxiv_2402_16245.Decoding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of Source Discrepancy Counterexamples and Repaired Statements

Formal verification on genuine coding-theoretic carriers of the three source discrepancies
documented in
`README.md#formalization-notes` (all under standard Lean axioms):

1. **Algorithm 1 row-index erratum** (`algorithm1Literal_ne_one_counterexample`): in
   `RowReduction(ℓ)`, adding `G(ℓ, :)` instead of `G(i, :)` fails on the $2 \times 2$
   lower-triangular staircase generator matrix $G = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$,
   whereas `parallelGE` reduces `G` to `1` (`algorithm1Repaired_eq_one`).
2. **Partially RCU bound $\ell = 0$ erratum** (`literalPartialRCU_fails_bsc_counterexample`): for
   $k = 1$, $n = 1$, $w = (1)$, and $\mathrm{BSC}(1/4)$, the literal formula with factor
   $2^{n_0 R_0} - 1 = 0$ evaluates to $0$, whereas `ensembleAvgMlErrProb` equals $1/4 > 0$.
3. **Two-dimensional Gaussian Q-function prefactor erratum**
   (`literalPsiPrefactor_ne_exact_counterexample`): for the $[3, 2]$ staircase generator matrix
   $G = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \end{pmatrix}$, rows $\bm{c}_1, \bm{c}_2$ have
   correlation $\rho_{12} = 1/2$, where $\sqrt{1 - \rho_{12}} \ne \sqrt{1 - \rho_{12}^2}$, making
   the literal integral strictly smaller than the exact bivariate Gaussian orthant integral.

## Main declarations

- `Papers.arxiv_2402_16245.algorithm1LiteralAux`,
  `Papers.arxiv_2402_16245.algorithm1Literal`,
  `Papers.arxiv_2402_16245.algorithm1Literal_ne_one_counterexample`,
  `Papers.arxiv_2402_16245.algorithm1Repaired_eq_one`.
- `Papers.arxiv_2402_16245.literalPartialRCUSum`,
  `Papers.arxiv_2402_16245.literalPartialRCU_fails_bsc_counterexample`.
- `Papers.arxiv_2402_16245.errataCounterexampleGenMatrix3x2`,
  `Papers.arxiv_2402_16245.literalPsiPrefactor_ne_exact_counterexample`.

## Source correspondence

Corresponds to `Random_Staircase_Generator_Matrix_Code_Ensembles.tex`
(`arXiv:2402.16245v1`), Algorithm 1 (`\label{algorithm:GE}`, line 630), Eq. (30) (`\label{Eq:RCU}`,
line 769), and Eq. (37) (`\label{Eq:Psi}`, line 834).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open Finset InformationTheory Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2402_16245

/-! ### Erratum 1: Algorithm 1 row-index update in `RowReduction(ℓ)` -/

section Algorithm1Erratum

/-- Literal implementation of Algorithm 1 `RowReduction(ℓ)` adding row `G' ℓ` instead of
row `G' idx` when entry `idx` equals `1`. -/
def algorithm1LiteralAux {k n : ℕ} (hk : k ≤ n) (G' : Matrix (Fin k) (Fin n) (ZMod 2))
    (ℓ : Fin k) : ℕ → (Fin n → ZMod 2)
  | 0 => G' ℓ
  | m + 1 =>
    let row := algorithm1LiteralAux hk G' ℓ m
    let idx := ℓ.1 - 1 - m
    if h : idx < k then
      if row ⟨idx, lt_of_lt_of_le h hk⟩ = 1 then row + G' ℓ else row
    else row

/-- Literal matrix produced by Algorithm 1 when adding `G' ℓ` at each reduction step. -/
def algorithm1Literal {k n : ℕ} (hk : k ≤ n) (G' : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun ℓ j ↦ algorithm1LiteralAux hk G' ℓ ℓ.1 j

/-- Concrete $2 \times 2$ lower-triangular staircase generator matrix with profile `![1, 1]`. -/
def errataCounterexampleGenMatrix2x2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then 1 else 0

/-- `errataCounterexampleGenMatrix2x2` is a genuine staircase generator matrix with profile
`![1, 1]`. -/
theorem isStaircaseMatrix_errataCounterexampleGenMatrix2x2 :
    IsStaircaseMatrix ![1, 1] errataCounterexampleGenMatrix2x2 := by
  intro ℓ c
  fin_cases ℓ <;> fin_cases c <;> decide

/-- **Counterexample to literal Algorithm 1**: on the $2 \times 2$ staircase generator matrix
`errataCounterexampleGenMatrix2x2`, the literal `G'(ℓ, :)` update fails to produce the $2 \times 2$
identity matrix. -/
theorem algorithm1Literal_ne_one_counterexample :
    leftBlock (le_refl 2) (algorithm1Literal (le_refl 2) errataCounterexampleGenMatrix2x2) ≠ 1 := by
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  revert h11
  decide

/-- **Repaired Algorithm 1**: using row `G'(i, :)` (`parallelGE`) reduces
`errataCounterexampleGenMatrix2x2` to the $2 \times 2$ identity matrix. -/
theorem algorithm1Repaired_eq_one :
    leftBlock (le_refl 2) (parallelGE (le_refl 2) errataCounterexampleGenMatrix2x2) = 1 := by
  have hL : leftBlock (le_refl 2) errataCounterexampleGenMatrix2x2 =
      errataCounterexampleGenMatrix2x2 := by
    ext r c
    fin_cases r <;> fin_cases c <;> rfl
  refine leftBlock_parallelGE_eq_one (le_refl 2) ⟨?_, ?_⟩
  · intro r c hrc
    rw [hL]
    fin_cases r <;> fin_cases c <;> revert hrc <;> decide
  · intro r
    rw [hL]
    fin_cases r <;> decide

end Algorithm1Erratum

/-! ### Erratum 2: Partially RCU bound at `ℓ = 0` for `k = 1` -/

section PartialRCUErratum

/-- Literal partially RCU sum
$\sum_{\ell=0}^{k-1} \mathbb{E}[\min(1, (2^\ell - 1)\mathrm{PEP}_\ell(\bm{Y}))]$
from Eqs. (30) & (32). -/
noncomputable def literalPartialRCUSum {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℝ :=
  ∑ ℓ : Fin k, ∑ y : Fin n → Y, (dmcExtend n W 0 y).toReal *
    min 1 (((2 : ℝ) ^ ℓ.1 - 1) *
      ((∑ c : Fin n → ZMod 2,
        @ite ℝ (IsLayerCodeword w ℓ c ∧ dmcExtend n W 0 y ≤ dmcExtend n W c y)
          (Classical.propDecidable _) 1 0) /
        (2 : ℝ) ^ staircaseStart w ℓ))

/-- For $k = 1$, `literalPartialRCUSum` evaluates identically to `0`. -/
theorem literalPartialRCUSum_k_one_eq_zero {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) (w : Fin 1 → ℕ) :
    literalPartialRCUSum W n w = 0 := by
  simp [literalPartialRCUSum]

/-- **Counterexample to literal Eq. (32) at $k = 1$**: for the $[1, 1]$ repetition SGMC with
profile `![1]` over the BIOS channel `BSC(1/4)`, the literal partially RCU upper bound equals `0`
whereas the true ensemble-average ML frame error probability equals `1 / 4`. -/
theorem literalPartialRCU_fails_bsc_counterexample :
    let W := binarySymmetricChannelZMod2 (1 / 4) (by norm_num) (by norm_num)
    IsBIOSChannel W ∧ IsStaircaseProfile 1 1 ![1] ∧
      literalPartialRCUSum W 1 ![1] = 0 ∧
      ensembleAvgMlErrProb W 1 ![1] = 1 / 4 := by
  dsimp only
  refine ⟨isBIOSChannel_binarySymmetricChannelZMod2 _ _ _,
    ⟨fun i ↦ by fin_cases i; decide, by decide⟩,
    literalPartialRCUSum_k_one_eq_zero _ 1 ![1], ?_⟩
  let W := binarySymmetricChannelZMod2 (1 / 4) (by norm_num) (by norm_num)
  have hbios : IsBIOSChannel W := isBIOSChannel_binarySymmetricChannelZMod2 _ _ _
  have hw0f : W 0 false = ENNReal.ofReal (3 / 4) := by
    change binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) false false = _
    rw [binarySymmetricChannel_apply]
    norm_num
  have hw1f : W 1 false = ENNReal.ofReal (1 / 4) := by
    change binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) true false = _
    rw [binarySymmetricChannel_apply]
    simp
  have hw0t : W 0 true = ENNReal.ofReal (1 / 4) := by
    change binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) false true = _
    rw [binarySymmetricChannel_apply]
    simp
  have hw1t : W 1 true = ENNReal.ofReal (3 / 4) := by
    change binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) true true = _
    rw [binarySymmetricChannel_apply]
    norm_num
  rw [hbios.ensembleAvgMlErrProb_eq_mlErrProb_zero]
  let G₀ : StaircaseEnsemble 1 1 ![1] := (staircaseEnsembleEquiv ![1]).symm (fun _ ↦ 0)
  have hG₀_00 : G₀.1 0 0 = 1 :=
    G₀.2.apply_staircase 0 0 (by simp [staircaseStart_zero])
      (by simp [staircaseStart_zero, staircaseEnd_eq_start_add])
  have hcard : Fintype.card (StaircaseEnsemble 1 1 ![1]) = 1 := by
    rw [card_staircaseEnsemble]
    have hempty : IsEmpty (BelowStaircaseCoord 1 1 ![1]) := by
      refine ⟨fun p ↦ ?_⟩
      rcases p with ⟨⟨r, c⟩, hlt⟩
      fin_cases r
      simp [staircaseStart_zero] at hlt
    rw [Fintype.card_eq_zero, pow_zero]
  have hunique : ∀ G : StaircaseEnsemble 1 1 ![1], G = G₀ := by
    intro G
    apply (staircaseEnsembleEquiv ![1]).injective
    ext ⟨⟨r, c⟩, hlt⟩
    fin_cases r
    simp [staircaseStart_zero] at hlt
  have huniv_sing : (univ : Finset (StaircaseEnsemble 1 1 ![1])) = {G₀} := by
    ext G
    simp [hunique G]
  rw [hcard, Nat.cast_one, div_one, huniv_sing, sum_singleton, mlErrProb_def]
  have hsum_y : ∑ y : Fin 1 → Bool,
      @ite ℝ (∃ k' : Fin (2 ^ 1), k' ≠ (msgEquivFin 1).symm 0 ∧
        dmcExtend 1 W (msgEquivFin 1 ((msgEquivFin 1).symm 0) ᵥ* G₀.1) y ≤
          dmcExtend 1 W (msgEquivFin 1 k' ᵥ* G₀.1) y)
        (Classical.propDecidable _)
        (dmcExtend 1 W (msgEquivFin 1 ((msgEquivFin 1).symm 0) ᵥ* G₀.1) y).toReal 0 =
      (W 0 true).toReal := by
    have heq_univ : (univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext y
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases hy : y 0
      · left; ext i; fin_cases i; exact hy
      · right; ext i; fin_cases i; exact hy
    rw [heq_univ, sum_pair (by
      intro h
      have := congr_fun h 0
      simp at this)]
    have hm1 : ((fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* G₀.1) (0 : Fin 1) = 1 := by
      simp [Matrix.vecMul, dotProduct, hG₀_00]
    have hfalse : ¬ ∃ k' : Fin (2 ^ 1), k' ≠ (msgEquivFin 1).symm 0 ∧
        dmcExtend 1 W (msgEquivFin 1 ((msgEquivFin 1).symm 0) ᵥ* G₀.1) (fun _ ↦ false) ≤
          dmcExtend 1 W (msgEquivFin 1 k' ᵥ* G₀.1) (fun _ ↦ false) := by
      rintro ⟨k', hk', hle⟩
      have hk1 : msgEquivFin 1 k' = fun _ ↦ 1 := by
        have hne : msgEquivFin 1 k' ≠ 0 := fun h0 ↦ hk' ((msgEquivFin 1).injective (by simp [h0]))
        have h0ne : (msgEquivFin 1 k') 0 ≠ 0 := fun h0 ↦ hne (by ext j; fin_cases j; exact h0)
        generalize hx : (msgEquivFin 1 k') 0 = x at h0ne ⊢
        fin_cases x
        · exact absurd rfl h0ne
        · ext i
          fin_cases i
          exact hx
      simp only [Equiv.apply_symm_apply, Matrix.zero_vecMul, hk1, dmcExtend_apply, PMF.pi_apply,
        Fin.prod_univ_one, Pi.zero_apply, hm1] at hle
      rw [hw0f, hw1f, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
      linarith
    have htrue : ∃ k' : Fin (2 ^ 1), k' ≠ (msgEquivFin 1).symm 0 ∧
        dmcExtend 1 W (msgEquivFin 1 ((msgEquivFin 1).symm 0) ᵥ* G₀.1) (fun _ ↦ true) ≤
          dmcExtend 1 W (msgEquivFin 1 k' ᵥ* G₀.1) (fun _ ↦ true) := by
      refine ⟨(msgEquivFin 1).symm (fun _ ↦ 1), fun h ↦ ?_, ?_⟩
      · have h1 := congr_arg (msgEquivFin 1) h
        simp only [Equiv.apply_symm_apply] at h1
        have := congr_fun h1 0
        simp at this
      · simp only [Equiv.apply_symm_apply, Matrix.zero_vecMul, dmcExtend_apply, PMF.pi_apply,
          Fin.prod_univ_one, Pi.zero_apply, hm1]
        rw [hw0t, hw1t, ENNReal.ofReal_le_ofReal_iff (by norm_num)]
        linarith
    split_ifs
    simp [dmcExtend_apply]
  rw [hsum_y, hw0t, ENNReal.toReal_ofReal (by norm_num)]

end PartialRCUErratum

/-! ### Erratum 3: Integrand prefactor in two-dimensional Gaussian Q-function (Eq. (37)) -/

section PsiPrefactorErratum

/-- Concrete $[3, 2]$ staircase generator matrix with profile `![2, 1]` whose two rows have
Hamming weights `2` and `2` and difference weight `2`, giving correlation `ρ = 1 / 2`. -/
def errataCounterexampleGenMatrix3x2 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 => 1
    | 1, 0 | 1, 2 => 1
    | _, _ => 0

/-- `errataCounterexampleGenMatrix3x2` is a staircase generator matrix with profile `![2, 1]`. -/
theorem isStaircaseMatrix_errataCounterexampleGenMatrix3x2 :
    IsStaircaseMatrix ![2, 1] errataCounterexampleGenMatrix3x2 := by
  intro ℓ c
  fin_cases ℓ <;> fin_cases c <;> decide

/-- Literal integrand of Eq. (37) using `√(1 - ρ)` instead of `√(1 - ρ^2)`. -/
noncomputable def literalPsiIntegrand (a ρ θ : ℝ) : ℝ :=
  (Real.sqrt (1 - ρ) / (1 - ρ * Real.sin (2 * θ))) *
    Real.exp (-(a ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) / ((1 - ρ ^ 2) * Real.sin θ ^ 2))

/-- Exact integrand of Simon–Alouini's two-dimensional Gaussian Q-function using `√(1 - ρ^2)`. -/
noncomputable def exactPsiIntegrand (a ρ θ : ℝ) : ℝ :=
  (Real.sqrt (1 - ρ ^ 2) / (1 - ρ * Real.sin (2 * θ))) *
    Real.exp (-(a ^ 2 / 2) * (1 - ρ * Real.sin (2 * θ)) / ((1 - ρ ^ 2) * Real.sin θ ^ 2))

/-- **Counterexample to literal Eq. (37) prefactor**: for the two rows `c₁, c₂` of
`errataCounterexampleGenMatrix3x2`, the correlation coefficient equals `ρ = 1 / 2`, where
`√(1 - ρ) ≠ √(1 - ρ^2)` and `literalPsiIntegrand a (1 / 2) θ < exactPsiIntegrand a (1 / 2) θ`
for all `a, θ : ℝ`. -/
theorem literalPsiPrefactor_ne_exact_counterexample (a θ : ℝ) :
    let c₁ := errataCounterexampleGenMatrix3x2 0
    let c₂ := errataCounterexampleGenMatrix3x2 1
    let ρ : ℝ := ((hammingNorm c₁ : ℝ) + (hammingNorm c₂ : ℝ) -
      (hammingNorm (c₁ - c₂) : ℝ)) /
        (2 * Real.sqrt ((hammingNorm c₁ : ℝ) * (hammingNorm c₂ : ℝ)))
    ρ = 1 / 2 ∧ literalPsiIntegrand a ρ θ < exactPsiIntegrand a ρ θ := by
  dsimp only
  have hc1 : hammingNorm (errataCounterexampleGenMatrix3x2 0) = 2 := by decide
  have hc2 : hammingNorm (errataCounterexampleGenMatrix3x2 1) = 2 := by decide
  have hdiff : hammingNorm
      (errataCounterexampleGenMatrix3x2 0 - errataCounterexampleGenMatrix3x2 1) = 2 := by
    decide
  have hρ : (((hammingNorm (errataCounterexampleGenMatrix3x2 0) : ℝ) +
      (hammingNorm (errataCounterexampleGenMatrix3x2 1) : ℝ) -
      (hammingNorm (errataCounterexampleGenMatrix3x2 0 -
        errataCounterexampleGenMatrix3x2 1) : ℝ)) /
      (2 * Real.sqrt ((hammingNorm (errataCounterexampleGenMatrix3x2 0) : ℝ) *
        (hammingNorm (errataCounterexampleGenMatrix3x2 1) : ℝ)))) = 1 / 2 := by
    rw [hc1, hc2, hdiff]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hρ, ?_⟩
  rw [hρ]
  simp only [exactPsiIntegrand, literalPsiIntegrand]
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * Real.sin (2 * θ) := by
    have hsin_le : Real.sin (2 * θ) ≤ 1 := Real.sin_le_one _
    linarith
  have hexp_pos : 0 < Real.exp (-(a ^ 2 / 2) * (1 - (1 / 2 : ℝ) * Real.sin (2 * θ)) /
      ((1 - (1 / 2 : ℝ) ^ 2) * Real.sin θ ^ 2)) := Real.exp_pos _
  have hnum : (1 : ℝ) - 1 / 2 < 1 - (1 / 2) ^ 2 := by norm_num
  have hsqrt_lt : Real.sqrt (1 - (1 / 2 : ℝ)) < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) :=
    Real.sqrt_lt_sqrt (by norm_num) hnum
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hsqrt_lt hden_pos) hexp_pos

end PsiPrefactorErratum

end Papers.arxiv_2402_16245
