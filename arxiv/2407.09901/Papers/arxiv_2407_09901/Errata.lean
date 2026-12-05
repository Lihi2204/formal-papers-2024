module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2407_09901.Defs
public import Papers.arxiv_2407_09901.EliminationLyapunov
public import Papers.arxiv_2407_09901.EliminationStepper
public import Papers.arxiv_2407_09901.PNOA
public import Papers.arxiv_2407_09901.StandardEquations

import PaperLib.Optimization.Control.DiscreteLyapunov.SpectralSolvability
import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formalization Notes Counterexamples and Sharp Repairs

Counterexamples and sharp repairs for the nine errata in
`SPSD_approximation_II.tex` (`arXiv:2407.09901`):
1. Lemma 2.1 (, `L247`--`L249`);
2. Definition 2.4 (, `L242`);
3. Eqs. `(3.14)` `(i-2)`, `(2-ii)`, `(4-ii)` (`L479`, `L791`, `L1038`);
4. Case 2 determinant after `(3.27)` (`L605`);
5. Remark 3.4 (, `L863`);
6. Theorems 4.1 (`(4.7)`, `L913`) & 4.2 (`L1025`);
7. Section 5 Ornstein--Uhlenbeck limit (`L1100`);
8. Section 5 `|\nabla_0(\theta)|` after `(5.5)` (`L1165`--`L1168`);
9. Corollary 4.1(2) (, `L1073`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2407_09901

private lemma charpoly_eq_sub_half_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 1) (hdet : M.det = 1 / 4) :
    M.charpoly = (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
  rw [Matrix.charpoly_fin_two, htr, hdet, sub_sq]
  have h2 : (2 : Polynomial ℝ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  rw [mul_assoc (2 : Polynomial ℝ), mul_comm Polynomial.X (Polynomial.C (1 / 2 : ℝ)),
    ← mul_assoc, h2, ← map_mul, ← map_pow]
  norm_num
private lemma isContractingInvertible_of_sub_half_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hchar : M.charpoly = (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2) :
    IsContractingInvertible M := by
  rw [isContractingInvertible_iff]; intro μ hμ
  rw [hchar, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    pow_eq_zero_iff (by decide), sub_eq_zero] at hμ
  rw [show μ = 1 / 2 by simpa using hμ]; norm_num

private lemma coordToFirstPerm_two_zero : coordToFirstPerm 2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coordToFirstPerm_apply]

private lemma elimIter_two_zero_one (M : Matrix (Fin 2) (Fin 2) ℝ) (ν : ℕ → Fin 2) :
    elimIter M 0 ν 1 = M := by
  rw [elimIter_succ, elimStep_zero, elimIter_zero, coordToFirstPerm_two_zero, inv_one,
    Matrix.one_mul, Matrix.mul_one]

/-! ### 1. Lemma 2.1 (, `L247`--`L249`): Omitted `C.IsSymm` Hypothesis -/

/-- **Erratum 1 Counterexample (Lemma 2.1)**: with `A = 0` and non-symmetric `C` on `Fin 2`,
no symmetric `B` solves `\Im_d(B, 0, C) = 0`, yet `lemma2_1_barraud_general` gives `B = C`. -/
theorem errata_lemma2_1_missing_symm_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0;
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0;
    (∀ s₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ s₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), s₁ * s₂ ≠ 1) ∧ ¬ C.IsSymm ∧
      (¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ discreteLyapunovOp B A C = 0) ∧
      (∃! B : Matrix (Fin 2) (Fin 2) ℝ, discreteLyapunovOp B A C = 0) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 0
  set C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA0 : A.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]; intro μ hμ
    have hm : A.map Complex.ofRealHom = 0 := by ext i j; simp [A]
    rw [hm, spectrum.zero_eq] at hμ; rcases Set.mem_singleton_iff.mp hμ with rfl; norm_num
  have hspec := hA0.forall_spectrum_mul_ne_one
  have hCn : ¬ C.IsSymm := fun hs ↦ by have h := congrFun (congrFun hs.eq 0) 1; simp [C] at h
  refine ⟨hspec, hCn, ?_, lemma2_1_barraud_general hspec C⟩
  rintro ⟨B, hBs, hBeq⟩
  rw [discreteLyapunovOp_def, Matrix.zero_mul, Matrix.zero_mul, zero_sub, neg_add_eq_zero] at hBeq
  exact hCn (hBeq ▸ hBs)

/-- **Erratum 1 Sharp Repair (Lemma 2.1)**: a symmetric solution exists iff `C.IsSymm`. -/
theorem errata_lemma2_1_symm_iff {l : ℕ} {A C : Matrix (Fin l) (Fin l) ℝ}
    (hspec : ∀ s₁ ∈ spectrum ℂ (A.map Complex.ofRealHom),
      ∀ s₂ ∈ spectrum ℂ (A.map Complex.ofRealHom), s₁ * s₂ ≠ 1) :
    (∃ B : Matrix (Fin l) (Fin l) ℝ, B.IsSymm ∧ discreteLyapunovOp B A C = 0) ↔ C.IsSymm := by
  refine ⟨fun ⟨B, hBs, hBeq⟩ ↦ ?_, fun hC ↦ (lemma2_1_barraud_symm hspec hC).exists⟩
  have hC : C = B - A * B * Aᵀ := by
    rw [discreteLyapunovOp_def] at hBeq
    calc C = -(A * B * Aᵀ - B) + (A * B * Aᵀ - B + C) := by abel
      _ = B - A * B * Aᵀ := by rw [hBeq, add_zero]; abel
  rw [hC, Matrix.IsSymm, Matrix.transpose_sub, hBs.eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hBs.eq, Matrix.mul_assoc]

/-! ### 2. Definition 2.4 (, `L242`): Illustrative Matrix Display Entries -/

private lemma isStandardCM_tail {l : ℕ} (c : ℝ) (hc0 : 0 < |c|) (hc1 : |c| < 1) (hl : 0 < l) :
    IsStandardCM (standardCM fun j : Fin l ↦ if j.val + 1 = l then c else 0) := by
  let cf : Fin l → ℝ := fun j ↦ if j.val + 1 = l then c else 0
  rw [isStandardCM_iff]; refine ⟨?_, cf, rfl⟩
  rw [isContractingInvertible_iff]; intro μ hμ; rw [charpoly_standardCM] at hμ
  have hsum : (∑ j : Fin l, Polynomial.C (cf j) * Polynomial.X ^ (l - 1 - j.val)) =
      Polynomial.C c := by
    let last : Fin l := ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩
    rw [Finset.sum_eq_single last]
    · simp [cf, last, Nat.sub_add_cancel hl]
    · intro j _ hj; simp [cf, show j.val + 1 ≠ l from fun h ↦ hj (Fin.ext (by dsimp [last]; omega))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hμ
  have hpow : ‖μ‖ ^ l = |c| := by
    have hn := congrArg norm hμ
    rw [norm_pow, norm_neg, show (algebraMap ℝ ℂ) c = (c : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs] at hn
    exact hn
  exact ⟨by_contra fun h0 ↦ by
      have h0' := le_antisymm (not_lt.mp h0) (norm_nonneg μ)
      rw [h0', zero_pow hl.ne'] at hpow; linarith,
    by_contra fun hge ↦ by have := one_le_pow₀ (n := l) (not_lt.mp hge); linarith⟩

/-- **Erratum 2 Counterexample (Definition 2.4, `L242`)**: on `Fin 3`, `standardCM ![0, 0, 1 / 4]`
has `a₁ = 0`, `a₃ = 1 / 4`, and `(3, 2)` entry `1 / 4 ≠ a₁`; on `Fin 2`, `standardCM ![0, 1 / 4]`
has `(2, 2)` entry `1 + a₂ = 5 / 4 ≠ 1`. -/
theorem errata_def2_4_display_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := standardCM ![0, 0, 1 / 4];
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := standardCM ![0, 1 / 4];
    IsStandardCM A ∧ charpolySubCoeff A 1 = 0 ∧ charpolySubCoeff A 3 = 1 / 4 ∧
      contractionRelatedMatrix A 2 1 = 1 / 4 ∧
      contractionRelatedMatrix A 2 1 ≠ charpolySubCoeff A 1 ∧ IsStandardCM A₂ ∧
      contractionRelatedMatrix A₂ 1 1 = 5 / 4 ∧ contractionRelatedMatrix A₂ 1 1 ≠ 1 := by
  dsimp only
  have hcf3 : (![0, 0, (1 / 4 : ℝ)] : Fin 3 → ℝ) = fun j ↦ if j.val + 1 = 3 then 1 / 4 else 0 := by
    ext i; fin_cases i <;> simp
  have hcf2 : (![0, (1 / 4 : ℝ)] : Fin 2 → ℝ) = fun j ↦ if j.val + 1 = 2 then 1 / 4 else 0 := by
    ext i; fin_cases i <;> simp
  have hA3 : IsStandardCM (standardCM ![0, 0, (1 / 4 : ℝ)]) := by
    rw [hcf3]; exact isStandardCM_tail (1 / 4) (by norm_num) (by norm_num) (by decide)
  have hA2 : IsStandardCM (standardCM ![0, (1 / 4 : ℝ)]) := by
    rw [hcf2]; exact isStandardCM_tail (1 / 4) (by norm_num) (by norm_num) (by decide)
  have ha1 : charpolySubCoeff (standardCM ![0, 0, (1 / 4 : ℝ)]) 1 = 0 := by
    simpa using charpolySubCoeff_standardCM ![0, 0, (1 / 4 : ℝ)] 0
  have ha3 : charpolySubCoeff (standardCM ![0, 0, (1 / 4 : ℝ)]) 3 = 1 / 4 := by
    simpa using charpolySubCoeff_standardCM ![0, 0, (1 / 4 : ℝ)] 2
  have hG21 : contractionRelatedMatrix (standardCM ![0, 0, (1 / 4 : ℝ)]) 2 1 = 1 / 4 := by
    rw [contractionRelatedMatrix_apply]
    simp only [Fin.val_two, Fin.val_one, OfNat.ofNat_ne_zero, ↓reduceIte, one_ne_zero,
      show (2 : Fin 3) ≠ 1 by decide, zero_add]
    change charpolySubCoeff (standardCM ![0, 0, 1 / 4]) 1 +
      charpolySubCoeff (standardCM ![0, 0, 1 / 4]) 3 = 1 / 4
    rw [ha1, ha3]; norm_num
  have ha2 : charpolySubCoeff (standardCM ![0, (1 / 4 : ℝ)]) 2 = 1 / 4 := by
    simpa using charpolySubCoeff_standardCM ![0, (1 / 4 : ℝ)] 1
  have ha0 : charpolySubCoeff (standardCM ![0, (1 / 4 : ℝ)]) 0 = 0 :=
    charpolySubCoeff_of_lt_one _ (by omega)
  have hG11 : contractionRelatedMatrix (standardCM ![0, (1 / 4 : ℝ)]) 1 1 = 5 / 4 := by
    rw [contractionRelatedMatrix_apply]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte, sub_self]
    change 1 + (charpolySubCoeff (standardCM ![0, 1 / 4]) 0 +
      charpolySubCoeff (standardCM ![0, 1 / 4]) 2) = 5 / 4
    rw [ha0, ha2]; norm_num
  exact ⟨hA3, ha1, ha3, hG21, by rw [hG21, ha1]; norm_num, hA2, hG11, by rw [hG11]; norm_num⟩

/-- **Erratum 2 Sharp Repair (Definition 2.4)**: exact Eq. `(2.1)` entries in row `l` column `2`
(`3 ≤ l`) and row `2` column `2` (`2 ≤ l`) are `a_{l - 2} + a_l` and `1 + a_2`. -/
theorem errata_def2_4_sharp_entries {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    (∀ hl3 : 3 ≤ l, contractionRelatedMatrix A ⟨l - 1, by omega⟩ ⟨1, by omega⟩ =
        charpolySubCoeff A ((l : ℤ) - 2) + charpolySubCoeff A l) ∧
      (∀ hl2 : 2 ≤ l, contractionRelatedMatrix A ⟨1, by omega⟩ ⟨1, by omega⟩ =
        1 + charpolySubCoeff A 2) := by
  refine ⟨fun hl3 ↦ ?_, fun hl2 ↦ ?_⟩
  · rw [contractionRelatedMatrix_apply]
    have hrc : (⟨l - 1, by omega⟩ : Fin l) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp only [show l - 1 ≠ 0 by omega, one_ne_zero, ↓reduceIte, hrc, zero_add]
    congr 2 <;> omega
  · rw [contractionRelatedMatrix_apply]; simp only [one_ne_zero, ↓reduceIte, sub_self]
    rw [charpolySubCoeff_of_lt_one A (by omega), zero_add]; congr 1

/-! ### 3. Eqs. `(3.14)` `(i-2)`, `(2-ii)`, `(4-ii)` (`L479`, `L791`, `L1038`): Stopping Index -/

/-- **Erratum 3 Counterexample (Eqs. `(3.14)`)**: on `Fin 2`, `A = [[1/2, 0], [1/2, 1/2]]` is
`IsContractingInvertible`, and `\mathbb{S}_2^2 = \emptyset` at `η = 1` holds vacuously, yet
`elimIter A 0 ν 1 1 0 = 1 / 2 ≠ 0`, so `IsElimPivotChain A 0 1 ν` fails. -/
theorem errata_eq3_14_stopping_index_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 0 then 1 / 2
      else if i = 1 ∧ j = 1 then 1 / 2 else 0;
    IsContractingInvertible A ∧
      (∀ ν : ℕ → Fin 2, ∀ j : Fin 2, 2 ≤ j.val → elimIter A 0 ν 1 j 0 = 0) ∧
      (∀ ν : ℕ → Fin 2, elimIter A 0 ν 1 1 0 = 1 / 2 ∧ elimIter A 0 ν 1 1 0 ≠ 0) ∧
      (∀ ν : ℕ → Fin 2, ¬ IsElimPivotChain A 0 1 ν) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 0 then 1 / 2
    else if i = 1 ∧ j = 1 then 1 / 2 else 0
  have hA : IsContractingInvertible A := isContractingInvertible_of_sub_half_sq
    (charpoly_eq_sub_half_sq (by simp [Matrix.trace, A]; norm_num)
      (by rw [Matrix.det_fin_two]; simp [A]; norm_num))
  refine ⟨hA, fun _ j hj ↦ absurd hj (Nat.not_le.mpr j.isLt),
    fun _ ↦ by rw [elimIter_two_zero_one]; simp [A],
    fun _ hc ↦ by
      have h := hc.stop_col 1 (by decide)
      rw [elimIter_two_zero_one] at h; simp [A] at h⟩

/-- **Erratum 3 Sharp Repair**: using `\mathbb{S}_n^{\eta_k}`, `canonicalElimEta A 0 = 2` with
`IsElimPivotChain A 0 2 (fun _ ↦ 1)`, and any `IsElimPivotChain` ensures `(3.23)`. -/
theorem errata_eq3_14_sharp_repair :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 0 then 1 / 2
      else if i = 1 ∧ j = 1 then 1 / 2 else 0;
    IsElimPivotChain A 0 2 (fun _ ↦ 1) ∧ canonicalElimEta A 0 = 2 ∧
      ∀ {m η : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} {φ : Fin m} {ν : ℕ → Fin m},
        IsElimPivotChain B φ η ν →
        ∀ r c : Fin m, η ≤ r.val → c.val < η → elimIter B φ ν η r c = 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 0 then 1 / 2
    else if i = 1 ∧ j = 1 then 1 / 2 else 0
  have hc2 : IsElimPivotChain A 0 2 (fun _ ↦ 1) := by
    refine ⟨by decide, by decide, fun i hi1 hi2 ↦ ?_,
      fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt)⟩
    obtain rfl : i = 1 := by omega
    refine ⟨by decide, ?_⟩
    rw [elimPivot_of_pos_lt A 0 _ le_rfl (by decide), elimIter_two_zero_one]; simp [A]
  have hcan_eta : canonicalElimEta A 0 = 2 := by
    have hcan := canonicalElim_isElimPivotChain A 0
    have hle := hcan.le_n; have hge := hcan.one_le
    generalize hη : canonicalElimEta A 0 = η at hcan hle hge
    by_contra hne; obtain rfl : η = 1 := by omega
    have hstop := hcan.stop_col 1 le_rfl; rw [elimIter_two_zero_one] at hstop; simp [A] at hstop
  exact ⟨hc2, hcan_eta, fun hval r c hr hc ↦ elimIter_lowerLeft_eq_zero _ _ hval hr hc⟩

/-! ### 4. Case 2 Proof After `(3.27)` (`L605`): Determinant Sum vs. Product -/

/-- **Erratum 4 Counterexample (Case 2 after `(3.27)`, `L605`)**: `A = standardCM ![-1, 1 / 4]`
lies in `\mathscr{T}(2)` with repeated eigenvalue `1 / 2`, yet `(A - 1).det = 1 / 4 ≠ 1`. -/
theorem errata_case2_det_sum_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := standardCM ![-1, 1 / 4];
    IsStandardCM A ∧ (∀ μ : ℂ, Polynomial.aeval μ A.charpoly = 0 ↔ μ = 1 / 2) ∧
      (A - 1).det = 1 / 4 ∧ (-1 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) + (1 - 1 / 2 : ℝ)) = 1 ∧
      (A - 1).det ≠ (-1 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) + (1 - 1 / 2 : ℝ)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := standardCM ![-1, 1 / 4]
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 :=
    charpoly_eq_sub_half_sq (by simp [Matrix.trace, A, standardCM_apply])
      (by rw [Matrix.det_fin_two]; simp [A, standardCM_apply])
  have heig : ∀ μ : ℂ, Polynomial.aeval μ A.charpoly = 0 ↔ μ = 1 / 2 := fun μ ↦ by
    rw [hchar, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      pow_eq_zero_iff (by decide), sub_eq_zero]; simp
  have hdet : (A - 1).det = 1 / 4 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, A, standardCM_apply, Matrix.one_apply]
    norm_num
  exact ⟨isStandardCM_iff.mpr ⟨isContractingInvertible_of_sub_half_sq hchar, ![-1, 1 / 4], rfl⟩,
    heig, hdet, by norm_num, by rw [hdet]; norm_num⟩

/-- **Erratum 4 Sharp Repair**: `(M - 1).det = (-1)^m * M.charpoly.eval 1`, giving the exact
eigenvalue product `(-1)^m ∏_i (1 - λ_i)` over `ℂ` and invertibility under `M.IsSchurStable`. -/
theorem errata_case2_det_prod_repair {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (M - 1).det = (-1 : ℝ) ^ m * M.charpoly.eval 1 ∧
      (∀ lam : Fin m → ℂ,
        M.charpoly.map Complex.ofRealHom = ∏ i : Fin m, (Polynomial.X - Polynomial.C (lam i)) →
          ((M - 1).det : ℂ) = (-1 : ℂ) ^ m * ∏ i : Fin m, (1 - lam i)) ∧
      (M.IsSchurStable → (M - 1).det ≠ 0 ∧ IsUnit (M - 1)) := by
  have heval : (M - 1).det = (-1 : ℝ) ^ m * M.charpoly.eval 1 := by
    have h1 : M.charpoly.eval 1 = (1 - M).det := by
      rw [Matrix.eval_charpoly]
      have hsc : Matrix.scalar (Fin m) (1 : ℝ) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc]
    have hneg : (1 - M).det = (-1 : ℝ) ^ m * (M - 1).det := by
      rw [show (1 - M : Matrix (Fin m) (Fin m) ℝ) = -(M - 1) by abel, Matrix.det_neg,
        Fintype.card_fin]
    rw [h1, hneg, ← mul_assoc, ← mul_pow]; simp
  refine ⟨heval, fun lam hsplit ↦ ?_, fun hschur ↦ ?_⟩
  · have hc : ((M - 1).det : ℂ) = (-1 : ℂ) ^ m * (M.charpoly.map Complex.ofRealHom).eval 1 := by
      have h' := congrArg Complex.ofRealHom heval
      rw [map_mul, map_pow, map_neg, map_one, ← Polynomial.eval_map_apply,
        Complex.ofRealHom.map_one] at h'
      exact h'
    rw [hc, hsplit, Polynomial.eval_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp
  · have h1_not : (1 : ℂ) ∉ spectrum ℂ (M.map Complex.ofRealHom) := fun hm ↦ by
      have hlt := (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur) 1 hm
      norm_num at hlt
    have hev1 : M.charpoly.eval 1 ≠ 0 := fun h0 ↦ h1_not <| by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      have hsc : (1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) = Matrix.scalar (Fin m) (1 : ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hsc, ← Matrix.eval_charpoly, Matrix.charpoly_map M Complex.ofRealHom]
      have hmap : (M.charpoly.map Complex.ofRealHom).eval (1 : ℂ) = 0 := by
        rw [← Complex.ofRealHom.map_one, Polynomial.eval_map_apply, h0, map_zero]
      exact hmap
    have hdet0 : (M - 1).det ≠ 0 := by
      rw [heval]; exact mul_ne_zero (pow_ne_zero m (by norm_num)) hev1
    exact ⟨hdet0, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet0)⟩

/-! ### 5. Remark 3.4 (, `L863`): `X_{\epsilon, i} \neq 0` vs. `X^\star_i \neq 0` -/

/-- Linear scalar Kolmogorov drift `f(t, x) = -x` for the Remark 3.4 counterexample. -/
def errataRem34Drift (_ : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := -x
theorem errataRem34Drift_def (t : ℝ) (x : Fin 1 → ℝ) : errataRem34Drift t x = -x := by rfl
@[simp, grind =] theorem errataRem34Drift_apply (t : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    errataRem34Drift t x i = -x i := by rfl

/-- Constant unit relative noise matrix `g(t, x) = 1` for the Remark 3.4 counterexample. -/
def errataRem34RelNoise (_ : ℝ) (_ : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1
theorem errataRem34RelNoise_def (t : ℝ) (x : Fin 1 → ℝ) : errataRem34RelNoise t x = 1 := by rfl
@[simp, grind =] theorem errataRem34RelNoise_apply (t : ℝ) (x : Fin 1 → ℝ) (i j : Fin 1) :
    errataRem34RelNoise t x i j = 1 := by
  simp [errataRem34RelNoise_def, Subsingleton.elim i j]

/-- Geometric Brownian motion `X_ε(t, ω) = x₀(0) * exp((-1 - ε/2) t + √ε W(t, ω))`. -/
def errataRem34GBMSol (ε : ℝ) (x₀ : Fin 1 → ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 1)) : Fin 1 → ℝ :=
  fun _ ↦ x₀ 0 * Real.exp ((-1 - ε / 2) * (t : ℝ) + Real.sqrt ε * multiWienerCoord 0 t ω)
theorem errataRem34GBMSol_def (ε : ℝ) (x₀ : Fin 1 → ℝ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
    errataRem34GBMSol ε x₀ t ω = fun _ ↦
      x₀ 0 * Real.exp ((-1 - ε / 2) * (t : ℝ) + Real.sqrt ε * multiWienerCoord 0 t ω) := by rfl
@[simp, grind =] theorem errataRem34GBMSol_apply (ε : ℝ) (x₀ : Fin 1 → ℝ) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin 1)) (i : Fin 1) : errataRem34GBMSol ε x₀ t ω i =
      x₀ 0 * Real.exp ((-1 - ε / 2) * (t : ℝ) + Real.sqrt ε * multiWienerCoord 0 t ω) := by rfl

private lemma isMultiLocalItoProcess_sq_helper
    {X : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ} {X₀ : MultiWienerSpace (Fin 1) → ℝ}
    {a : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ} {b : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + (b 0 t ω) ^ 2) (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
  refine hcomp.congr_ae (hX.isStronglyPredictable_X.pow 2)
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add
      ((hX.locallyBrownianIntegrable_diff 0).isStronglyPredictable.pow 2))
    (fun k ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1, Fin.sum_univ_one]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

private lemma isMultiLocalItoProcess_exp_linear_combo (c σ : ℝ) :
    IsMultiLocalItoProcess (fun t (ω : MultiWienerSpace (Fin 1)) ↦
        Real.exp (c * (t : ℝ) + σ * multiWienerCoord 0 t ω))
      (fun _ ↦ 1)
      (fun t ω ↦ (c + σ ^ 2 / 2) * Real.exp (c * (t : ℝ) + σ * multiWienerCoord 0 t ω))
      (fun _ t ω ↦ σ * Real.exp (c * (t : ℝ) + σ * multiWienerCoord 0 t ω)) := by
  have h0 := IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 1) 0
  have hW : IsMultiLocalItoProcess (multiWienerCoord (κ := Fin 1) 0)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1) :=
    h0.congr_ae h0.isStronglyPredictable_X stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [Fin.eq_zero j]; simp)
  have hexp := ((hW.smul σ).comp_contDiff (F := Real.exp) Real.contDiff_exp).exp_mul c
  have hpredX : IsStronglyPredictable (multiWienerFiltration (Fin 1))
      (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        Real.exp (c * (t : ℝ) + σ * multiWienerCoord 0 t ω)) := by
    rw [show (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
      Real.exp (c * (t : ℝ) + σ * multiWienerCoord 0 t ω)) = fun (t : ℝ≥0) ω ↦
        Real.exp (c * (t : ℝ)) * Real.exp (σ * multiWienerCoord 0 t ω) from
      funext fun _ ↦ funext fun _ ↦ Real.exp_add _ _]
    exact hexp.isStronglyPredictable_X
  have hd1 : deriv Real.exp = Real.exp := Real.deriv_exp
  have hd2 : deriv (deriv Real.exp) = Real.exp := by rw [hd1, Real.deriv_exp]
  refine hexp.congr_ae hpredX (hpredX.const_mul (c + σ ^ 2 / 2)) (fun _ ↦ hpredX.const_mul σ)
    (.of_forall fun _ _ ↦ (Real.exp_add _ _).symm) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      rw [hd2, hd1, Fin.sum_univ_one, Real.exp_add]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1, Real.exp_add]; ring)

private lemma isWienerSDESol_errataRem34GBMSol {ε : ℝ} (hε : 0 < ε) (x₀ : Fin 1 → ℝ) :
    IsWienerSDESol errataRem34Drift (kolmogorovNoiseMatrix errataRem34RelNoise) ε x₀
      (errataRem34GBMSol ε x₀) := by
  rw [isWienerSDESol_iff]; intro i; rw [Fin.eq_zero i]
  have hb := (isMultiLocalItoProcess_exp_linear_combo (-1 - ε / 2) (Real.sqrt ε)).smul (x₀ 0)
  have hdiff : (fun j (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ √ε * kolmogorovNoiseMatrix
        errataRem34RelNoise (t : ℝ) (errataRem34GBMSol ε x₀ t ω) 0 j) =
      fun _ (t : ℝ≥0) ω ↦ √ε * (x₀ 0 * Real.exp ((-1 - ε / 2) * (t : ℝ) +
        √ε * multiWienerCoord 0 t ω)) := by
    ext j t ω; simp [kolmogorovNoiseMatrix_apply]
  rw [hdiff]
  exact hb.congr_ae hb.isStronglyPredictable_X hb.isStronglyPredictable_X.neg
    (fun _ ↦ hb.isStronglyPredictable_X.const_mul (Real.sqrt ε))
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [errataRem34GBMSol_apply, errataRem34Drift_apply, Real.sq_sqrt hε.le]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by ring)

private lemma rem34_pnoaAssumption :
    PNOAAssumptionOn Set.univ errataRem34Drift
      (kolmogorovNoiseMatrix errataRem34RelNoise) 1 (fun _ _ ↦ 0) := by
  let f := errataRem34Drift; let Gc := kolmogorovNoiseMatrix errataRem34RelNoise
  let XStar : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  have horb_sol : IsPeriodicODESolOn f Set.univ 1 XStar :=
    isPeriodicODESolOn_iff.mpr ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ rfl, fun t _ ↦ by
      rw [show f t (XStar t) = 0 by ext i; simp [f, XStar]]
      exact hasDerivWithinAt_const t (Set.Ici 0) (0 : Fin 1 → ℝ)⟩
  have horb_uniq : ∀ Y, IsPeriodicODESolOn f Set.univ 1 Y → ∀ t : ℝ, 0 ≤ t → Y t = XStar t := by
    intro Y hY
    let π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hconst : ∀ b : ℝ, 0 ≤ b → Real.exp b * Y b 0 = Y 0 0 := fun b hb ↦ by
      let u : ℝ → ℝ := fun s ↦ Real.exp s * Y s 0
      have hc : ContinuousOn u (Set.Icc 0 b) := Real.continuous_exp.continuousOn.mul
        fun s hs ↦ (π.hasFDerivAt.comp_hasDerivWithinAt s
          (hY.hasDerivWithinAt s hs.1)).continuousWithinAt.mono Set.Icc_subset_Ici_self
      have hd : ∀ s ∈ Set.Ico 0 b, HasDerivWithinAt u 0 (Set.Ici s) s := fun s hs ↦ by
        have hYd : HasDerivWithinAt (fun r ↦ Y r 0) (-Y s 0) (Set.Ici s) s := by
          simpa [π, f, Function.comp_def] using (π.hasFDerivAt.comp_hasDerivWithinAt s
            (hY.hasDerivWithinAt s hs.1)).mono (Set.Ici_subset_Ici.mpr hs.1)
        have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp r) (Real.exp s) (Set.Ici s) s :=
          (Real.hasDerivAt_exp s).hasDerivWithinAt
        exact (hexp.mul hYd).congr_deriv (by ring)
      simpa [u] using constant_of_has_deriv_right_zero hc hd b (Set.right_mem_Icc.mpr hb)
    have h1 := hconst 1 zero_le_one
    have hper0 : Y 1 0 = Y 0 0 := by simpa using congrFun (hY.periodic 0) 0
    rw [hper0] at h1
    have hY0 : Y 0 0 = 0 :=
      (mul_eq_zero.mp (by linarith : (Real.exp 1 - 1) * Y 0 0 = 0)).resolve_left
        (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne')
    intro t ht
    have ht0 : Y t 0 = 0 := (mul_eq_zero.mp (by simpa [hY0] using hconst t ht)).resolve_left
      (Real.exp_pos t).ne'
    ext i; rw [Fin.eq_zero i, ht0]
  have hsde : ∀ ε : ℝ, 0 < ε → ∀ x₀ ∈ (Set.univ : Set (Fin 1 → ℝ)),
      ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → (Fin 1 → ℝ), IsWienerSDESol f Gc ε x₀ X ∧
        (∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, X t ω ∈ Set.univ) ∧
        ∀ Y : ℝ≥0 → MultiWienerSpace (Fin 1) → (Fin 1 → ℝ), IsWienerSDESol f Gc ε x₀ Y →
          (∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, Y t ω ∈ Set.univ) →
          ∀ i : Fin 1, (fun t ω ↦ Y t ω i) ≡ᵐ[multiWienerMeasure (Fin 1)] (fun t ω ↦ X t ω i) := by
    intro ε hε x₀ _
    refine ⟨errataRem34GBMSol ε x₀, isWienerSDESol_errataRem34GBMSol hε x₀,
      .of_forall fun _ _ ↦ Set.mem_univ _, fun Y hY _ i ↦ ?_⟩
    have hY0 := (isWienerSDESol_iff.mp hY) 0
    have hY0' : IsMultiLocalItoProcess (fun t ω ↦ Y t ω 0) (fun _ ↦ x₀ 0)
        (fun t ω ↦ -Y t ω 0) (fun _ t ω ↦ Real.sqrt ε * Y t ω 0) :=
      hY0.congr_ae hY0.isStronglyPredictable_X hY0.isStronglyPredictable_X.neg
        (fun _ ↦ hY0.isStronglyPredictable_X.const_mul (Real.sqrt ε)) (.of_forall fun _ _ ↦ rfl)
        (.of_forall fun _ ↦ rfl) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [f])
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [Gc])
    let V : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun t ω ↦
      Real.exp ((1 + ε / 2) * (t : ℝ) + (-Real.sqrt ε) * multiWienerCoord 0 t ω)
    have h0 := isMultiLocalItoProcess_exp_linear_combo (1 + ε / 2) (-Real.sqrt ε)
    have hV : IsMultiLocalItoProcess V (fun _ ↦ 1) (fun t ω ↦ (1 + ε) * V t ω)
        (fun _ t ω ↦ -Real.sqrt ε * V t ω) :=
      h0.congr_ae h0.isStronglyPredictable_X (h0.isStronglyPredictable_X.const_mul (1 + ε))
        (fun _ ↦ h0.isStronglyPredictable_X.const_mul (-Real.sqrt ε)) (.of_forall fun _ _ ↦ rfl)
        (.of_forall fun _ ↦ rfl) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          simp only [V, neg_sq, Real.sq_sqrt hε.le]; ring)
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
    have hprod : IsMultiLocalItoProcess (fun t ω ↦ Y t ω 0 * V t ω) (fun _ ↦ x₀ 0)
        (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) :=
      ((((isMultiLocalItoProcess_sq_helper (hY0'.add hV)).sub
        (isMultiLocalItoProcess_sq_helper hY0')).sub
        (isMultiLocalItoProcess_sq_helper hV)).smul (1 / 2)).congr_ae
        (hY0'.isStronglyPredictable_X.mul hV.isStronglyPredictable_X)
        stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
        (.of_forall fun _ _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
        (.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
          simp only [Pi.sub_apply, Pi.add_apply]; ring_nf; rw [Real.sq_sqrt hε.le]; ring)
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
    have hz0 : ∀ᵐ ω ∂multiWienerMeasure (Fin 1), ∀ t : ℝ≥0, multiWienerLocalItoIntegral
        (fun (_ : Fin 1) (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 1)) ↦ (0 : ℝ)) t ω = 0 := by
      filter_upwards [(isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1)
        0).localItoIntegral_zero_indist (.of_forall (continuous_multiWienerCoord 0))] with ω hω t
      rw [multiWienerLocalItoIntegral_apply, Fin.sum_univ_one]; exact hω t
    filter_upwards [hprod.eq_indist, hz0] with ω hω hz t
    have hYV : Y t ω 0 * V t ω = x₀ 0 := by rw [hω t, integral_zero, hz t, add_zero, add_zero]
    have hVi : V t ω * Real.exp ((-1 - ε / 2) * (t : ℝ) +
        Real.sqrt ε * multiWienerCoord 0 t ω) = 1 := by
      dsimp only [V]; rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    rw [Fin.eq_zero i, errataRem34GBMSol_apply]
    calc Y t ω 0 = (Y t ω 0 * V t ω) * Real.exp ((-1 - ε / 2) * (t : ℝ) +
          Real.sqrt ε * multiWienerCoord 0 t ω) := by rw [mul_assoc, hVi, mul_one]
      _ = _ := by rw [hYV]
  have hjac : pnoaDriftJacobian f XStar = fun _ ↦ -1 := by
    ext t i j; rw [Fin.eq_zero i, Fin.eq_zero j, pnoaDriftJacobian_apply, spatialJacobian_apply]
    rw [show (fun s : ℝ ↦ f t (Function.update (XStar t) 0 s) 0) = fun s : ℝ ↦ -s by
      ext s; simp [f]]; simp
  have hnoise : pnoaNoiseMatrix Gc XStar = fun _ ↦ 0 := by
    ext t i j; simp [Gc, XStar, pnoaNoiseMatrix_apply]
  have hmono : IsContractingInvertible (fundamentalMatrix (pnoaDriftJacobian f XStar) 1) := by
    rw [hjac, fundamentalMatrix_const, one_smul,
      show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ -1 from by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp,
      Matrix.exp_diagonal, isContractingInvertible_iff]
    intro μ hμ
    have hchar : (Matrix.diagonal (NormedSpace.exp fun _ : Fin 1 ↦ (-1 : ℝ))).charpoly =
        Polynomial.X - Polynomial.C (Real.exp (-1)) := by
      rw [Matrix.charpoly, Matrix.det_fin_one]; simp [Real.exp_eq_exp_ℝ]
    rw [hchar, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hμ
    rw [hμ, show (algebraMap ℝ ℂ) (Real.exp (-1)) = (Real.exp (-1) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  exact ⟨zero_lt_one, fun _ _ ↦ rfl, fun _ _ ↦ by ext i j; simp, horb_sol, horb_uniq, hsde,
    hjac ▸ continuous_const, hnoise ▸ continuous_const, hmono⟩

/-- **Erratum 5 Counterexample (Remark 3.4, `L863`)**: `PNOAAssumptionOn` holds with `X^\star ≡ 0`
and `X_ε t ω i ≠ 0` everywhere for `ε > 0`, yet `\Gamma^\star = 0`, `sd.ξ = 0`, and
`pnoaInitCov` / `pnoaCov` vanish. -/
theorem errata_rem3_4_nonzero_Xeps_counterexample :
    ∃ hA : PNOAAssumptionOn Set.univ errataRem34Drift
        (kolmogorovNoiseMatrix errataRem34RelNoise) 1 (fun _ _ ↦ 0),
      (∀ ε : ℝ, 0 < ε → IsWienerSDESol errataRem34Drift (kolmogorovNoiseMatrix errataRem34RelNoise)
          ε (fun _ ↦ 1) (errataRem34GBMSol ε (fun _ ↦ 1)) ∧
        (∀ t ω i, errataRem34GBMSol ε (fun _ ↦ 1) t ω i ≠ 0)) ∧
      (∀ t : ℝ, pnoaNoiseMatrix (kolmogorovNoiseMatrix errataRem34RelNoise) (fun _ _ ↦ 0) t = 0 ∧
        ¬ (pnoaNoiseMatrix (kolmogorovNoiseMatrix errataRem34RelNoise) (fun _ _ ↦ 0) t *
          (pnoaNoiseMatrix (kolmogorovNoiseMatrix errataRem34RelNoise) (fun _ _ ↦ 0) t)ᵀ).PosDef) ∧
      (∀ (sd : PNOASpectralData hA) {η : Fin sd.ξ → ℕ} {ν : Fin sd.ξ → ℕ → Fin 1}
        (hval : ∀ k : Fin sd.ξ, IsElimPivotChain (pnoaRotMonodromy sd) (sd.φ k) (η k) (ν k))
        {ε t : ℝ}, 0 < ε → sd.ξ = 0 ∧ pnoaInitCov sd hval ε = 0 ∧ pnoaCov sd hval ε t = 0 ∧
          ¬ (pnoaInitCov sd hval ε).PosDef ∧ ¬ (pnoaCov sd hval ε t).PosDef) := by
  have hA := rem34_pnoaAssumption
  have hΓ : ∀ s : ℝ,
      pnoaNoiseMatrix (kolmogorovNoiseMatrix errataRem34RelNoise) (fun _ _ ↦ 0) s = 0 :=
    fun s ↦ by ext i j; simp [pnoaNoiseMatrix_apply]
  have hnot_pd0 : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun hpd ↦ by
    have hp := hpd.dotProduct_mulVec_pos (x := (fun _ ↦ 1 : Fin 1 → ℝ))
      (fun h ↦ by simpa using congrFun h 0)
    simp at hp
  refine ⟨hA, fun ε hε ↦ ⟨isWienerSDESol_errataRem34GBMSol hε _, fun t ω i ↦ ?_⟩,
    fun t ↦ ⟨hΓ t, by rw [hΓ t, Matrix.zero_mul]; exact hnot_pd0⟩, fun sd η ν hval ε t _ ↦ ?_⟩
  · simp only [errataRem34GBMSol_apply, one_mul, ne_eq]; exact (Real.exp_pos _).ne'
  · have hgram0 : pnoaGramianAtPeriod hA = 0 := by
      rw [pnoaGramianAtPeriod_def, diffusionGramian_def]; simp [hΓ]
    have hξ0 : sd.ξ = 0 := by
      by_contra hne; let k₀ : Fin sd.ξ := ⟨0, Nat.pos_of_ne_zero hne⟩
      have heq := congrFun (congrFun sd.diag_eq (sd.φ k₀)) (sd.φ k₀)
      rw [hgram0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] at heq
      have hge : sd.lam k₀ ≤ ∑ k : Fin sd.ξ,
          (sd.lam k • diagUnit 1 (sd.φ k)) (sd.φ k₀) (sd.φ k₀) := by
        simpa [diagUnit_apply] using Finset.single_le_sum
          (f := fun k : Fin sd.ξ ↦ (sd.lam k • diagUnit 1 (sd.φ k)) (sd.φ k₀) (sd.φ k₀))
          (fun k _ ↦ by
            have hk : 0 ≤ sd.lam k := (sd.lam_pos k).le
            simp only [Matrix.smul_apply, smul_eq_mul, diagUnit_apply]; split_ifs <;> positivity)
          (Finset.mem_univ k₀)
      rw [← Matrix.sum_apply] at hge; linarith [sd.lam_pos k₀]
    have hsempty : (Finset.univ : Finset (Fin sd.ξ)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun (k : Fin sd.ξ) ↦ by have hk := k.isLt; omega⟩
    have hinit0 : pnoaInitCov sd hval ε = 0 := by
      rw [pnoaInitCov_def, hsempty, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    have hcov0 : pnoaCov sd hval ε t = 0 := by
      rw [pnoaCov_def, periodicCovariance_def, hinit0, diffusionGramian_def]; simp [hΓ]
    exact ⟨hξ0, hinit0, hcov0, fun h ↦ hnot_pd0 (hinit0 ▸ h), fun h ↦ hnot_pd0 (hcov0 ▸ h)⟩

/-! ### 6. Theorems 4.1 (`(4.7)`, `L913`) & 4.2 (`L1025`): History Vector Sum vs. Product -/

/-- Misprinted sum-form history vector from `(4.7)` (`L913`) and Theorem 4.2 (`L1025`). -/
noncomputable def elimSumHistoryVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) (j : ℕ) : Fin n → ℝ :=
  (∑ i ∈ Finset.range j, let Ak := elimIter A φ ν i; let Pk := elimStepP n i (ν i);
    let Qk := elimStepQ n i (Pk * Ak * Pk⁻¹); ((Qk⁻¹)ᵀ * Pk)) *ᵥ (coordToFirstPerm n φ *ᵥ z)

theorem elimSumHistoryVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n)
    (ν : ℕ → Fin n) (z : Fin n → ℝ) (j : ℕ) : elimSumHistoryVec A φ ν z j =
      (∑ i ∈ Finset.range j, let Ak := elimIter A φ ν i; let Pk := elimStepP n i (ν i);
        let Qk := elimStepQ n i (Pk * Ak * Pk⁻¹); ((Qk⁻¹)ᵀ * Pk)) *ᵥ
        (coordToFirstPerm n φ *ᵥ z) := by rfl

@[simp, grind =] theorem elimSumHistoryVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin n) (ν : ℕ → Fin n) (z : Fin n → ℝ) (j : ℕ) (r : Fin n) :
    elimSumHistoryVec A φ ν z j r =
      ((∑ i ∈ Finset.range j, let Ak := elimIter A φ ν i; let Pk := elimStepP n i (ν i);
        let Qk := elimStepQ n i (Pk * Ak * Pk⁻¹); ((Qk⁻¹)ᵀ * Pk)) *ᵥ
        (coordToFirstPerm n φ *ᵥ z)) r := by rfl

/-- **Erratum 6 Counterexample (Theorems 4.1 `(4.7)` and 4.2)**: on `Fin 2` with
`A = standardCM ![0, 1 / 4]`, `elimSumHistoryVec` violates telescoping (`Y₁ = ![1, 0]`) and the
`(4.7)` lower bound (`Y₂ = ![0, 1]`, `64 / 15 > 16 / 15`). -/
theorem errata_thm4_1_4_2_history_sum_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := standardCM ![0, 1 / 4];
    let ν : ℕ → Fin 2 := fun i ↦ if i = 1 then 1 else 0;
    ∃ (hA : IsContractingInvertible A) (hval : IsElimPivotChain A 0 2 ν),
      elimPivotProd A 0 ν 2 = 1 ∧ elimSolMatrix hA 0 hval = (16 / 15 : ℝ) • 1 ∧
      elimMinEig hA 0 hval = 16 / 15 ∧
      (let Y₁ : Fin 2 → ℝ := ![1, 0]; elimSumHistoryVec A 0 ν Y₁ 2 0 = 2 ∧
        elimSumHistoryVec A 0 ν Y₁ 1 0 = 1 ∧
        elimSumHistoryVec A 0 ν Y₁ 2 0 ≠ elimSumHistoryVec A 0 ν Y₁ 1 0) ∧
      (let Y₂ : Fin 2 → ℝ := ![0, 1];
        elimMinEig hA 0 hval * (elimPivotProd A 0 ν 2) ^ 2 *
          ((Y₂ 0) ^ 2 + (elimSumHistoryVec A 0 ν Y₂ 2 1) ^ 2) = 64 / 15 ∧
        Y₂ ⬝ᵥ (elimSolMatrix hA 0 hval *ᵥ Y₂) = 16 / 15 ∧
        Y₂ ⬝ᵥ (elimSolMatrix hA 0 hval *ᵥ Y₂) <
          elimMinEig hA 0 hval * (elimPivotProd A 0 ν 2) ^ 2 *
            ((Y₂ 0) ^ 2 + (elimSumHistoryVec A 0 ν Y₂ 2 1) ^ 2)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := standardCM ![0, 1 / 4]
  set ν : ℕ → Fin 2 := fun i ↦ if i = 1 then 1 else 0
  have hcf2 : (![0, (1 / 4 : ℝ)] : Fin 2 → ℝ) = fun j ↦ if j.val + 1 = 2 then 1 / 4 else 0 := by
    ext i; fin_cases i <;> simp
  have hA : IsContractingInvertible A := by
    have hstd := isStandardCM_tail (l := 2) (1 / 4) (by norm_num) (by norm_num) (by decide)
    rw [isStandardCM_iff, ← hcf2] at hstd; exact hstd.1
  have hval : IsElimPivotChain A 0 2 ν := by
    refine ⟨by decide, by decide, fun i hi1 hi2 ↦ ?_,
      fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt)⟩
    obtain rfl : i = 1 := by omega
    refine ⟨by simp [ν], ?_⟩
    rw [elimPivot_of_pos_lt A 0 ν le_rfl (by decide), elimIter_two_zero_one]; simp [ν, A]
  have hpiv : elimPivotProd A 0 ν 2 = 1 := by
    rw [elimPivotProd_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, elimPivot_zero, one_mul, elimPivot_of_pos_lt A 0 ν le_rfl (by decide),
      elimIter_two_zero_one]
    simp [ν, A]
  have hlyap : discreteLyapunovOp ((16 / 15 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A
      (diagUnit 2 0) = 0 := by
    ext r c; rw [discreteLyapunovOp_apply]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, A, standardCM_apply]; norm_num
  have hsol : elimSolMatrix hA 0 hval = (16 / 15 : ℝ) • 1 :=
    (eq_elimSolMatrix_of_discreteLyapunovOp_eq_zero hA 0 hval hlyap).symm
  have hP1 : elimStepP 2 1 (ν 1) = 1 := by
    rw [elimStepP_of_ne_zero one_ne_zero]; exact pivotShiftPerm_self (by simp [ν])
  have hQ1 : elimStepQ 2 1 (elimStepP 2 1 (ν 1) * elimIter A 0 ν 1 *
      (elimStepP 2 1 (ν 1))⁻¹) = 1 := by
    rw [elimStepQ_of_ne_zero one_ne_zero]; ext i j
    fin_cases i <;> fin_cases j <;> simp [gaussElimMatrix_apply]
  have hpref2 : elimPrefixProd A 0 ν 2 = 1 := by
    rw [elimPrefixProd_succ, elimPrefixProd_succ, elimPrefixProd_zero, elimStepP_zero,
      elimStepQ_zero, Matrix.one_mul, Matrix.mul_one, hQ1, hP1, Matrix.one_mul, Matrix.mul_one]
  have hquad_eq : elimQuadCore hA 0 hval = (16 / 15 : ℝ) • 1 := by
    have hfull : elimFullTransform A 0 hval.le_n ν = elimStdTransform A 0 hval.le_n ν := by
      rw [elimFullTransform_def, hpref2, coordToFirstPerm_two_zero, Matrix.mul_one, Matrix.mul_one]
      ext i j; simp [blockDiagPadId_apply, i.isLt, j.isLt]
    have hpad0 : blockDiagPadZero 2 2 (elimToeplitzCore hA 0 hval) =
        elimToeplitzCore hA 0 hval := by ext i j; simp [blockDiagPadZero_apply, i.isLt, j.isLt]
    have hsol' := hsol; rw [elimSolMatrix_def, hpiv, one_pow, one_smul] at hsol'
    rw [elimQuadCore_def, ← hfull, ← hpad0]; exact hsol'
  have hmin : elimMinEig hA 0 hval = 16 / 15 := by
    rw [elimMinEig_def]
    have heig : ∀ i : Fin 2, (elimQuadCore_posDef hA 0 hval).1.eigenvalues i = 16 / 15 := fun i ↦ by
      have hH := (elimQuadCore_posDef hA 0 hval).1
      let v : Fin 2 → ℝ := (hH.eigenvectorBasis i : Fin 2 → ℝ)
      have hv : v ≠ 0 := (WithLp.equiv 2 (Fin 2 → ℝ)).injective.ne
        (hH.eigenvectorBasis.orthonormal.ne_zero i)
      have h1 : elimQuadCore hA 0 hval *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
      have h2 : elimQuadCore hA 0 hval *ᵥ v = (16 / 15 : ℝ) • v := by
        rw [hquad_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact smul_left_injective ℝ hv (h1.symm.trans h2)
    simp [heig]
  have hsum2 : ∀ Y : Fin 2 → ℝ, elimSumHistoryVec A 0 ν Y 2 = (2 : ℝ) • Y := fun Y ↦ by
    have hQ1' : elimStepQ 2 1 (1 * elimIter A 0 ν 1) = 1 := by
      simpa only [hP1, inv_one, Matrix.mul_one] using hQ1
    simp only [elimSumHistoryVec_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      elimStepP_zero, elimStepQ_zero, inv_one, Matrix.transpose_one, Matrix.mul_one, hP1, hQ1',
      coordToFirstPerm_two_zero, Matrix.one_mulVec, Matrix.add_mulVec]
    exact (two_smul ℝ Y).symm
  have hsum1 : ∀ Y : Fin 2 → ℝ, elimSumHistoryVec A 0 ν Y 1 = Y := fun Y ↦ by
    simp only [elimSumHistoryVec_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      elimStepP_zero, elimStepQ_zero, inv_one, Matrix.transpose_one, Matrix.mul_one,
      coordToFirstPerm_two_zero, Matrix.one_mulVec]
  refine ⟨hA, hval, hpiv, hsol, hmin, ?_, ?_⟩
  · rw [hsum2, hsum1]; simp
  · rw [hsum2, hmin, hpiv, hsol]; simp [dotProduct, Matrix.smul_mulVec]; norm_num

/-- **Erratum 6 Sharp Repair**: replacing `\sum` with `elimHistoryVec` (`\prod`) restores both
`elimHistoryVec_telescoping` and `elimSolMatrix_quad_lower_bound`. -/
theorem errata_thm4_1_4_2_history_prod_repair :
    let A : Matrix (Fin 2) (Fin 2) ℝ := standardCM ![0, 1 / 4];
    let ν : ℕ → Fin 2 := fun i ↦ if i = 1 then 1 else 0;
    ∃ (hA : IsContractingInvertible A) (hval : IsElimPivotChain A 0 2 ν),
      (∀ Y : Fin 2 → ℝ, elimHistoryVec A 0 ν Y 2 0 = elimHistoryVec A 0 ν Y 1 0) ∧
      (∀ Y : Fin 2 → ℝ, elimMinEig hA 0 hval * (elimPivotProd A 0 ν 2) ^ 2 *
          ((Y 0) ^ 2 + (elimHistoryVec A 0 ν Y 2 1) ^ 2) ≤
        Y ⬝ᵥ (elimSolMatrix hA 0 hval *ᵥ Y)) := by
  dsimp only; obtain ⟨hA, hval, _⟩ := errata_thm4_1_4_2_history_sum_counterexample
  refine ⟨hA, hval, fun Y ↦ elimHistoryVec_telescoping _ 0 _ Y (by decide) (by decide), fun Y ↦ ?_⟩
  have hlb := elimSolMatrix_quad_lower_bound hA 0 hval Y
  have hattach : (Finset.Ico 1 2).attach = {⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩⟩} := by
    decide
  rw [hattach, Finset.sum_singleton] at hlb; exact hlb

/-! ### 7. Section 5, Eq. `(5.3)` Limit (`L1100`): `\lim_{t \to 0} \mathbb{E}[r(t)]` -/

/-- **Erratum 7 Counterexample (Section 5, `L1100`)**: for `r₀ = 0`, `rbar = 1`, `m₀ = 1`,
`\mathbb{E}[r(t)] = 1 - e^{-t} → 0 ≠ 1` as `t → 0`. -/
theorem errata_sec5_ou_mean_t0_counterexample :
    Tendsto (fun t : ℝ ↦ (1 : ℝ) + (0 - 1) * Real.exp (-1 * t)) (𝓝 0) (𝓝 0) ∧ (0 : ℝ) ≠ 1 := by
  have hc : Continuous fun t : ℝ ↦ (1 : ℝ) + (0 - 1) * Real.exp (-1 * t) :=
    continuous_const.add (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)))
  exact ⟨by simpa using (hc.continuousAt (x := 0)).tendsto, zero_ne_one⟩

/-- **Erratum 7 Sharp Repair (Section 5, `L1100`)**: `\lim_{t → 0} \mathbb{E}[r(t)] = r₀`
(equals `rbar` iff `r₀ = rbar`), `\lim_{t → ∞} \mathbb{E}[r(t)] = rbar` (`m₀ > 0`), and
`\lim_{t → 0} \mathbb{V}ar(r(t)) = 0`. -/
theorem errata_sec5_ou_mean_sharp_repair (r₀ rbar m₀ σ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ rbar + (r₀ - rbar) * Real.exp (-m₀ * t)) (𝓝 0) (𝓝 r₀) ∧
      (Tendsto (fun t : ℝ ↦ rbar + (r₀ - rbar) * Real.exp (-m₀ * t)) (𝓝 0) (𝓝 rbar) ↔
        r₀ = rbar) ∧
      (0 < m₀ →
        Tendsto (fun t : ℝ ↦ rbar + (r₀ - rbar) * Real.exp (-m₀ * t)) atTop (𝓝 rbar)) ∧
      (m₀ ≠ 0 →
        Tendsto (fun t : ℝ ↦ σ₀ ^ 2 / (2 * m₀) * (1 - Real.exp (-2 * m₀ * t))) (𝓝 0) (𝓝 0)) := by
  have hcm : Continuous fun t : ℝ ↦ rbar + (r₀ - rbar) * Real.exp (-m₀ * t) :=
    continuous_const.add (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)))
  have hlim0 : Tendsto (fun t : ℝ ↦ rbar + (r₀ - rbar) * Real.exp (-m₀ * t)) (𝓝 0) (𝓝 r₀) := by
    simpa using (hcm.continuousAt (x := 0)).tendsto
  refine ⟨hlim0, ⟨fun hb ↦ tendsto_nhds_unique hlim0 hb, fun heq ↦ heq ▸ hlim0⟩, fun hm0 ↦ ?_,
    fun _ ↦ ?_⟩
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-m₀ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hm0)
        tendsto_id).congr fun t ↦ by dsimp; ring)
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  · have hcv : Continuous fun t : ℝ ↦ σ₀ ^ 2 / (2 * m₀) * (1 - Real.exp (-2 * m₀ * t)) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
        continuous_id)))
    simpa using (hcv.continuousAt (x := 0)).tendsto

/-! ### 8. Section 5, `|\nabla_0(\theta)|` After `(5.5)` (`L1165`--`L1168`): Determinant Sign -/

/-- Paper's misprinted expression after `(5.5)` (`L1165`) for `|\nabla_0(\theta)|`. -/
def errataPaperDetExpr (rbar m₀ σ₀ θ : ℝ) : ℝ := (σ₀ * Real.pi) ^ 2 *
  ((Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
    (Real.exp (2 * rbar * θ) - 1) / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
    ((Real.exp ((rbar + m₀) * θ) - 1) /
      ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) ^ 2)

theorem errataPaperDetExpr_def (rbar m₀ σ₀ θ : ℝ) : errataPaperDetExpr rbar m₀ σ₀ θ =
    (σ₀ * Real.pi) ^ 2 * ((Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
      (Real.exp (2 * rbar * θ) - 1) / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
      ((Real.exp ((rbar + m₀) * θ) - 1) /
        ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) ^ 2) := by rfl

/-- Closed form of `\int_0^\theta e^{a s} \sin^2(2\pi s / \theta)\,ds`. -/
def errataSinSqExpIntegral (a θ : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * (Real.exp (a * θ) - 1) / (a * (a ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))

theorem errataSinSqExpIntegral_def (a θ : ℝ) : errataSinSqExpIntegral a θ =
    8 * Real.pi ^ 2 * (Real.exp (a * θ) - 1) / (a * (a ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)) := by rfl

/-- Exact `(1, 1)` entry `\hbar_{11}(\theta)` of `\nabla_0(\theta)` (`L1152`). -/
def errataHbar11 (rbar m₀ b σ₀ θ : ℝ) : ℝ := (σ₀ * rbar * Real.pi) ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2) *
  ((Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
    (Real.exp (2 * rbar * θ) - 1) / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
    16 * (Real.exp ((rbar + m₀) * θ) - 1) /
      ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)))

theorem errataHbar11_def (rbar m₀ b σ₀ θ : ℝ) : errataHbar11 rbar m₀ b σ₀ θ =
    (σ₀ * rbar * Real.pi) ^ 2 / (b ^ 2 * (rbar - m₀) ^ 2) *
      ((Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) +
        (Real.exp (2 * rbar * θ) - 1) / (rbar * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        16 * (Real.exp ((rbar + m₀) * θ) - 1) /
          ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) := by rfl

/-- Exact `(1, 2)` entry `\hbar_{12}(\theta)` of `\nabla_0(\theta)` (`L1153`). -/
def errataHbar12 (rbar m₀ b σ₀ θ : ℝ) : ℝ := σ₀ ^ 2 * Real.pi ^ 2 * rbar / (b * (rbar - m₀)) *
  ((Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
    8 * (Real.exp ((rbar + m₀) * θ) - 1) /
      ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2)))

theorem errataHbar12_def (rbar m₀ b σ₀ θ : ℝ) : errataHbar12 rbar m₀ b σ₀ θ =
    σ₀ ^ 2 * Real.pi ^ 2 * rbar / (b * (rbar - m₀)) *
      ((Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) -
        8 * (Real.exp ((rbar + m₀) * θ) - 1) /
          ((rbar + m₀) * ((rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2))) := by rfl

/-- Exact `(2, 2)` entry `\hbar_{22}(\theta)` of `\nabla_0(\theta)` (`L1154`). -/
def errataHbar22 (m₀ σ₀ θ : ℝ) : ℝ :=
  σ₀ ^ 2 * Real.pi ^ 2 * (Real.exp (2 * m₀ * θ) - 1) / (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2))

theorem errataHbar22_def (m₀ σ₀ θ : ℝ) : errataHbar22 m₀ σ₀ θ =
    σ₀ ^ 2 * Real.pi ^ 2 * (Real.exp (2 * m₀ * θ) - 1) /
      (m₀ * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2)) := by rfl

/-- Exact `2 × 2` matrix `\nabla_0(\theta)` (`L1134`--`L1155`). -/
def errataNabla0 (rbar m₀ b σ₀ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then errataHbar11 rbar m₀ b σ₀ θ
    else if i = 1 ∧ j = 1 then errataHbar22 m₀ σ₀ θ else errataHbar12 rbar m₀ b σ₀ θ

theorem errataNabla0_def (rbar m₀ b σ₀ θ : ℝ) : errataNabla0 rbar m₀ b σ₀ θ =
    Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then errataHbar11 rbar m₀ b σ₀ θ
      else if i = 1 ∧ j = 1 then errataHbar22 m₀ σ₀ θ else errataHbar12 rbar m₀ b σ₀ θ) := by rfl

@[simp, grind =] theorem errataNabla0_apply (rbar m₀ b σ₀ θ : ℝ) (i j : Fin 2) :
    errataNabla0 rbar m₀ b σ₀ θ i j = if i = 0 ∧ j = 0 then errataHbar11 rbar m₀ b σ₀ θ
      else if i = 1 ∧ j = 1 then errataHbar22 m₀ σ₀ θ else errataHbar12 rbar m₀ b σ₀ θ := by rfl

private lemma integral_exp_sin_sq_period {a θ : ℝ} (ha : a ≠ 0) (hθ : 0 < θ) :
    ∫ s in (0 : ℝ)..θ, Real.exp (a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2 =
      errataSinSqExpIntegral a θ := by
  let ω := 4 * Real.pi / θ; let D := a ^ 2 + ω ^ 2; have hD : D ≠ 0 := by positivity
  let F : ℝ → ℝ := fun s ↦
    (Real.exp (a * s) / 2) * (1 / a - (a * Real.cos (ω * s) + ω * Real.sin (ω * s)) / D)
  have hFd : ∀ s ∈ Set.uIcc 0 θ,
      HasDerivAt F (Real.exp (a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2) s := fun s _ ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (a * x) / 2) (a * Real.exp (a * s) / 2) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp.div_const 2
    have hωs : HasDerivAt (fun x ↦ ω * x) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hcomb := ((hasDerivAt_const s (1 / a)).sub
      ((((Real.hasDerivAt_cos (ω * s)).comp s hωs).const_mul a).add
        (((Real.hasDerivAt_sin (ω * s)).comp s hωs).const_mul ω) |>.div_const D)).congr_deriv
      (by ring : 0 - (a * (-Real.sin (ω * s) * ω) + ω * (Real.cos (ω * s) * ω)) / D =
        -(a * (-Real.sin (ω * s) * ω) + ω * (Real.cos (ω * s) * ω)) / D)
    refine (hexp.mul hcomb).congr_deriv ?_
    have htrig : 1 - Real.cos (ω * s) = 2 * (Real.sin (2 * Real.pi * s / θ)) ^ 2 := by
      rw [show ω * s = 2 * (2 * Real.pi * s / θ) by dsimp [ω]; ring, Real.cos_two_mul,
        Real.cos_sq']; ring
    have hcos : Real.cos (ω * s) = 1 - 2 * (Real.sin (2 * Real.pi * s / θ)) ^ 2 := by linarith
    dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    rw [hcos]; field_simp [ha, hD]; dsimp [D]; ring
  have hc : Continuous fun s : ℝ ↦ Real.exp (a * s) * (Real.sin (2 * Real.pi * s / θ)) ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const θ)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hc.intervalIntegrable 0 θ)]
  have hωθ : ω * θ = 4 * Real.pi := by dsimp [ω]; field_simp [hθ.ne']
  have hcos : Real.cos (ω * θ) = 1 := by
    rw [hωθ, show (4 : ℝ) * Real.pi = (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  have hsin : Real.sin (ω * θ) = 0 := by
    rw [hωθ, show (4 : ℝ) * Real.pi = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  dsimp only [F]; rw [hcos, hsin, errataSinSqExpIntegral_def]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, Real.exp_zero]
  dsimp only [D, ω]
  have h1 : a * (a ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2) ≠ 0 := mul_ne_zero ha (by positivity)
  have h2 : a ^ 2 + (4 * Real.pi / θ) ^ 2 ≠ 0 := by positivity
  field_simp [ha, hθ.ne', h1, h2]; ring

/-- **Erratum 8 Sharp Repair (Section 5, `L1152`--`L1168`)**: for `σ₀, θ, m₀, rbar > 0`,
`rbar ≠ m₀`, `b ≠ 0`, `\det \nabla_0(\theta) =`
`(\frac{\sigma_0^2 \overline{r}}{b(\overline{r} - m_0)})^2 (J_1 J_2 - J_{12}^2) > 0`
and `\nabla_0(\theta)` is strictly positive definite (`PosDef`). -/
theorem errata_sec5_nabla0_det_sharp_repair {rbar m₀ b σ₀ θ : ℝ}
    (hr : 0 < rbar) (hm : 0 < m₀) (hneq : rbar ≠ m₀) (hb : b ≠ 0) (hσ : 0 < σ₀) (hθ : 0 < θ) :
    let J1 := errataSinSqExpIntegral (2 * m₀) θ;
    let J2 := errataSinSqExpIntegral (2 * rbar) θ;
    let J12 := errataSinSqExpIntegral (rbar + m₀) θ;
    (errataNabla0 rbar m₀ b σ₀ θ).det =
        (σ₀ ^ 2 * rbar / (b * (rbar - m₀))) ^ 2 * (J1 * J2 - J12 ^ 2) ∧
      0 < (errataNabla0 rbar m₀ b σ₀ θ).det ∧ (errataNabla0 rbar m₀ b σ₀ θ).PosDef := by
  dsimp only
  let f : ℝ → ℝ := fun s ↦ Real.exp (m₀ * s) * Real.sin (2 * Real.pi * s / θ)
  let g : ℝ → ℝ := fun s ↦ Real.exp (rbar * s) * Real.sin (2 * Real.pi * s / θ)
  let J1 := errataSinSqExpIntegral (2 * m₀) θ; let J2 := errataSinSqExpIntegral (2 * rbar) θ
  let J12 := errataSinSqExpIntegral (rbar + m₀) θ
  have hdiff : rbar - m₀ ≠ 0 := sub_ne_zero.mpr hneq
  have hJ1_int : J1 = ∫ s in (0 : ℝ)..θ, f s ^ 2 := by
    dsimp only [J1]; rw [← integral_exp_sin_sq_period (mul_pos two_pos hm).ne' hθ]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [f]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hJ2_int : J2 = ∫ s in (0 : ℝ)..θ, g s ^ 2 := by
    dsimp only [J2]; rw [← integral_exp_sin_sq_period (mul_pos two_pos hr).ne' hθ]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [g]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hJ12_int : J12 = ∫ s in (0 : ℝ)..θ, f s * g s := by
    dsimp only [J12]; rw [← integral_exp_sin_sq_period (add_pos hr hm).ne' hθ]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [f, g]
      rw [show Real.exp (m₀ * s) * Real.sin (2 * Real.pi * s / θ) *
          (Real.exp (rbar * s) * Real.sin (2 * Real.pi * s / θ)) =
          (Real.exp (m₀ * s) * Real.exp (rbar * s)) * (Real.sin (2 * Real.pi * s / θ)) ^ 2 by ring,
        ← Real.exp_add]; ring_nf
  have hfc : Continuous f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const θ))
  have hgc : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const θ))
  have hs1 : Real.sin (2 * Real.pi * (θ / 4) / θ) = 1 := by
    rw [show 2 * Real.pi * (θ / 4) / θ = Real.pi / 2 by field_simp [hθ.ne']; ring,
      Real.sin_pi_div_two]
  have hs2 : Real.sin (2 * Real.pi * (3 * θ / 4) / θ) = -1 := by
    rw [show 2 * Real.pi * (3 * θ / 4) / θ = Real.pi + Real.pi / 2 by
      field_simp [hθ.ne']; ring, Real.sin_add_pi_div_two, Real.cos_pi]
  have hquad_pos : ∀ t : ℝ, 0 < J2 * t ^ 2 + 2 * J12 * t + J1 := fun t ↦ by
    have hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 θ := (hfc.pow 2).intervalIntegrable 0 θ
    have hg2 : IntervalIntegrable (fun s ↦ t ^ 2 * g s ^ 2) volume 0 θ :=
      ((hgc.pow 2).const_mul (t ^ 2)).intervalIntegrable 0 θ
    have hfg : IntervalIntegrable (fun s ↦ 2 * t * (f s * g s)) volume 0 θ :=
      ((hfc.mul hgc).const_mul (2 * t)).intervalIntegrable 0 θ
    have hid : ∫ s in (0 : ℝ)..θ, (f s + t * g s) ^ 2 = J2 * t ^ 2 + 2 * J12 * t + J1 := by
      rw [show (fun s ↦ (f s + t * g s) ^ 2) = fun s ↦ f s ^ 2 + 2 * t * (f s * g s) +
          t ^ 2 * g s ^ 2 from funext fun _ ↦ by ring,
        intervalIntegral.integral_add (hf2.add hfg) hg2, intervalIntegral.integral_add hf2 hfg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← hJ1_int, ← hJ2_int, ← hJ12_int]; ring
    have hint : 0 < ∫ s in (0 : ℝ)..θ, (f s + t * g s) ^ 2 := by
      refine intervalIntegral.integral_pos hθ ((hfc.add (hgc.const_mul t)).pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ?_
      by_cases h1 : f (θ / 4) + t * g (θ / 4) ≠ 0
      · exact ⟨θ / 4, ⟨by linarith, by linarith⟩, sq_pos_of_ne_zero h1⟩
      · rw [not_ne_iff] at h1
        refine ⟨3 * θ / 4, ⟨by linarith, by linarith⟩, sq_pos_of_ne_zero fun h2 ↦ ?_⟩
        dsimp only [f, g] at h1 h2; rw [hs1, mul_one, mul_one] at h1
        rw [hs2, mul_neg_one, mul_neg_one] at h2
        have ht1 : Real.exp (m₀ * (θ / 4)) = -t * Real.exp (rbar * (θ / 4)) := by linarith
        have ht2 : Real.exp (m₀ * (3 * θ / 4)) = -t * Real.exp (rbar * (3 * θ / 4)) := by linarith
        have hdiv : Real.exp ((m₀ - rbar) * (θ / 4)) = Real.exp ((m₀ - rbar) * (3 * θ / 4)) := by
          rw [show (m₀ - rbar) * (θ / 4) = m₀ * (θ / 4) - rbar * (θ / 4) by ring,
            show (m₀ - rbar) * (3 * θ / 4) = m₀ * (3 * θ / 4) - rbar * (3 * θ / 4) by ring,
            Real.exp_sub, Real.exp_sub, ht1, ht2]
          field_simp [(Real.exp_pos _).ne']
        have heq := mul_left_cancel₀ (sub_ne_zero.mpr hneq.symm) (Real.exp_injective hdiv)
        linarith
    rwa [hid] at hint
  have hJ1_pos : 0 < J1 := by simpa using hquad_pos 0
  have hJ2_pos : 0 < J2 := by
    rw [hJ2_int]
    refine intervalIntegral.integral_pos hθ (hgc.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨θ / 4, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only [g]; rw [hs1, mul_one]; positivity
  have hcs : 0 < J1 * J2 - J12 ^ 2 := by
    have hv := hquad_pos (-J12 / J2)
    rw [show J2 * (-J12 / J2) ^ 2 + 2 * J12 * (-J12 / J2) + J1 = (J1 * J2 - J12 ^ 2) / J2 by
      field_simp [hJ2_pos.ne']; ring, div_pos_iff_of_pos_right hJ2_pos] at hv
    exact hv
  have h00 : errataNabla0 rbar m₀ b σ₀ θ 0 0 = errataHbar11 rbar m₀ b σ₀ θ := by simp
  have h11 : errataNabla0 rbar m₀ b σ₀ θ 1 1 = errataHbar22 m₀ σ₀ θ := by simp
  have h01 : errataNabla0 rbar m₀ b σ₀ θ 0 1 = errataHbar12 rbar m₀ b σ₀ θ := by simp
  have h10 : errataNabla0 rbar m₀ b σ₀ θ 1 0 = errataHbar12 rbar m₀ b σ₀ θ := by simp
  have hdet_eq : (errataNabla0 rbar m₀ b σ₀ θ).det =
      (σ₀ ^ 2 * rbar / (b * (rbar - m₀))) ^ 2 * (J1 * J2 - J12 ^ 2) := by
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    dsimp only [errataHbar11, errataHbar12, errataHbar22, J1, J2, J12, errataSinSqExpIntegral]
    have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
    have d2 : rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
    have d3 : (rbar + m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
    rw [show (2 * m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 = 4 * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2) by
        ring,
      show (2 * rbar) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 = 4 * (rbar ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2) by
        ring]
    field_simp [hm.ne', hr.ne', (add_pos hr hm).ne', hdiff, hb, d1, d2, d3]; ring
  have hdet_pos : 0 < (errataNabla0 rbar m₀ b σ₀ θ).det := by
    rw [hdet_eq]
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ.ne') hr.ne')
      (mul_ne_zero hb hdiff))) hcs
  have h22_pos : 0 < errataHbar22 m₀ σ₀ θ := by
    have h22_eq : errataHbar22 m₀ σ₀ θ = σ₀ ^ 2 * J1 := by
      dsimp only [errataHbar22, J1, errataSinSqExpIntegral]
      have d1 : m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
      rw [show (2 * m₀) ^ 2 * θ ^ 2 + 16 * Real.pi ^ 2 =
        4 * (m₀ ^ 2 * θ ^ 2 + 4 * Real.pi ^ 2) by ring]
      field_simp [hm.ne', d1]; ring
    rw [h22_eq]; exact mul_pos (sq_pos_of_pos hσ) hJ1_pos
  have hsymm : (errataNabla0 rbar m₀ b σ₀ θ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [errataNabla0_apply]
  refine ⟨hdet_eq, hdet_pos, Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans hsymm.eq) fun v hv ↦ ?_⟩
  rw [star_trivial]
  set h11e := errataHbar11 rbar m₀ b σ₀ θ; set h12e := errataHbar12 rbar m₀ b σ₀ θ
  set h22e := errataHbar22 m₀ σ₀ θ
  have hquad : v ⬝ᵥ (errataNabla0 rbar m₀ b σ₀ θ *ᵥ v) =
      (h22e * v 1 + h12e * v 0) ^ 2 / h22e +
        (errataNabla0 rbar m₀ b σ₀ θ).det * (v 0) ^ 2 / h22e := by
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h11, h01, h10]
    field_simp [h22_pos.ne']; ring
  rw [hquad]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
    rw [hv0]; simpa using div_pos (sq_pos_of_ne_zero (mul_ne_zero h22_pos.ne' hv1)) h22_pos
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) h22_pos.le)
      (div_pos (mul_pos hdet_pos (sq_pos_of_ne_zero hv0)) h22_pos)

/-- **Erratum 8 Counterexample (Section 5, `L1165`)**: on Example 5.1 Case (I) parameters
(`rbar = 1 / 2`, `m₀ = 3 / 10`, `b = 1 / 2`, `σ₀ = 1 / 10`, `θ = 50`), `errataPaperDetExpr < 0`
whereas `0 < (errataNabla0 ...).det`. -/
theorem errata_sec5_nabla0_det_counterexample :
    errataPaperDetExpr (1 / 2) (3 / 10) (1 / 10) 50 < 0 ∧
      0 < (errataNabla0 (1 / 2) (3 / 10) (1 / 2) (1 / 10) 50).det := by
  have he1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  set E : ℝ := Real.exp 10
  have hE : 1024 < E := by
    rw [show E = Real.exp 1 ^ 10 by dsimp only [E]; rw [← Real.exp_nat_mul]; norm_num]
    exact lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have hE30 : Real.exp (2 * (3 / 10 : ℝ) * 50) = E ^ 3 := by
    dsimp only [E]; rw [← Real.exp_nat_mul]; norm_num
  have hE50 : Real.exp (2 * (1 / 2 : ℝ) * 50) = E ^ 5 := by
    dsimp only [E]; rw [← Real.exp_nat_mul]; norm_num
  have hE40 : Real.exp ((1 / 2 + 3 / 10 : ℝ) * 50) = E ^ 4 := by
    dsimp only [E]; rw [← Real.exp_nat_mul]; norm_num
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hE3_pos : 0 < E ^ 3 := by positivity
  have hE5_pos : 0 < E ^ 5 := by positivity
  have hA : (E ^ 3 - 1) / ((3 / 10 : ℝ) * ((3 / 10 : ℝ) ^ 2 * 50 ^ 2 + 4 * Real.pi ^ 2)) <
      E ^ 3 := by
    have hden : 1 < (3 / 10 : ℝ) * ((3 / 10 : ℝ) ^ 2 * 50 ^ 2 + 4 * Real.pi ^ 2) := by
      have : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hB : (E ^ 5 - 1) / ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * 50 ^ 2 + 4 * Real.pi ^ 2)) < E ^ 5 := by
    have hden : 1 < (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * 50 ^ 2 + 4 * Real.pi ^ 2) := by
      have : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hC : E ^ 4 / 3000 < (E ^ 4 - 1) /
      (((1 / 2 + 3 / 10 : ℝ)) * (((1 / 2 + 3 / 10 : ℝ)) ^ 2 * 50 ^ 2 + 16 * Real.pi ^ 2)) := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
    have hden_lt : ((1 / 2 + 3 / 10 : ℝ)) *
        (((1 / 2 + 3 / 10 : ℝ)) ^ 2 * 50 ^ 2 + 16 * Real.pi ^ 2) < 1408 := by nlinarith
    have hE4_gt : 2 < E ^ 4 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ hE (by norm_num) (by norm_num : 4 ≠ 0))
    calc E ^ 4 / 3000 < (E ^ 4 / 2) / 1408 := by nlinarith
      _ < (E ^ 4 - 1) / 1408 := div_lt_div_of_pos_right (by linarith) (by norm_num)
      _ < _ := div_lt_div_of_pos_left (by linarith) (by positivity) hden_lt
  have hC2 : E ^ 8 / 9000000 < ((E ^ 4 - 1) / (((1 / 2 + 3 / 10 : ℝ)) *
      (((1 / 2 + 3 / 10 : ℝ)) ^ 2 * 50 ^ 2 + 16 * Real.pi ^ 2))) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hC (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
    linarith [show (E ^ 4 / 3000) ^ 2 = E ^ 8 / 9000000 by ring]
  have hdiff_neg : (E ^ 3 - 1) / ((3 / 10 : ℝ) * ((3 / 10 : ℝ) ^ 2 * 50 ^ 2 + 4 * Real.pi ^ 2)) +
      (E ^ 5 - 1) / ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * 50 ^ 2 + 4 * Real.pi ^ 2)) -
      ((E ^ 4 - 1) / (((1 / 2 + 3 / 10 : ℝ)) *
        (((1 / 2 + 3 / 10 : ℝ)) ^ 2 * 50 ^ 2 + 16 * Real.pi ^ 2))) ^ 2 < 0 := by
    have hE3 : 18000000 < E ^ 3 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ hE (by norm_num) (by norm_num : 3 ≠ 0))
    have hE5_ge : E ^ 3 < E ^ 5 := by
      have hE2 : 1 < E ^ 2 := by nlinarith
      calc E ^ 3 = E ^ 3 * 1 := (mul_one _).symm
        _ < E ^ 3 * E ^ 2 := mul_lt_mul_of_pos_left hE2 hE3_pos
        _ = E ^ 5 := by ring
    have hdom : 2 * E ^ 5 < E ^ 8 / 9000000 := by
      rw [show E ^ 8 = E ^ 3 * E ^ 5 by ring]; nlinarith
    linarith
  have hneg : errataPaperDetExpr (1 / 2) (3 / 10) (1 / 10) 50 < 0 := by
    rw [errataPaperDetExpr_def, hE30, hE50, hE40]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos)) hdiff_neg
  exact ⟨hneg, (errata_sec5_nabla0_det_sharp_repair (rbar := 1 / 2) (m₀ := 3 / 10) (b := 1 / 2)
    (σ₀ := 1 / 10) (θ := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1⟩

/-! ### 9. Corollary 4.1(2) (, `L1073`): `\overline{\delta}_{k_3}` vs `\delta_{k_3}` -/

/-- **Erratum 9 Counterexample (Corollary 4.1(2), `L1073`)**: on `n = 2` with
`A₃ = [[1/2, 1], [0, 1/2]]`, `μ₁ = 0` gives `δ₁ = 1 < 2` and singular `elimSolMatrix`, while
`\overline{μ}₁ = 1` has `\overline{\delta}₁ = 2`, yet `\amalg_{2, 0} - \lambda \amalg_{2, 1}`
is not `PosSemidef` for any `\lambda > 0`. -/
theorem errata_cor4_1_cond2_counterexample :
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 / 2 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then 1 / 2 else 0;
    ∃ hA₃ : IsContractingInvertible A₃,
      (∀ (δ : ℕ) (ς : ℕ → Fin 2), IsElimPivotChain A₃ 0 δ ς → δ = 1) ∧
      canonicalElimEta A₃ 0 = 1 ∧ (∀ {δ : ℕ} {ς : ℕ → Fin 2} (hval : IsElimPivotChain A₃ 0 δ ς),
        elimSolMatrix hA₃ 0 hval = (4 / 3 : ℝ) • diagUnit 2 0 ∧
        ¬ (elimSolMatrix hA₃ 0 hval).PosDef) ∧ IsElimPivotChain A₃ 1 2 (fun _ ↦ 1) ∧
      (∀ lam : ℝ, 0 < lam → ¬ (diagUnit 2 0 - lam • diagUnit 2 1).PosSemidef) := by
  dsimp only
  set A₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 1 / 2 else 0
  have hA₃ : IsContractingInvertible A₃ := isContractingInvertible_of_sub_half_sq
    (charpoly_eq_sub_half_sq (by simp [Matrix.trace, A₃]; norm_num)
      (by rw [Matrix.det_fin_two]; simp [A₃]; norm_num))
  have hδ1 : ∀ (δ : ℕ) (ς : ℕ → Fin 2), IsElimPivotChain A₃ 0 δ ς → δ = 1 := fun δ ς hv ↦ by
    have h1 := hv.one_le; have h2 := hv.le_n; by_contra hne
    obtain ⟨_, hpiv⟩ := hv.pivot_ok 1 le_rfl (by omega)
    have hς1 : ς 1 = 1 := Fin.ext (by have := (ς 1).isLt; omega)
    rw [elimPivot_of_pos_lt A₃ 0 ς le_rfl (by decide), elimIter_two_zero_one, hς1] at hpiv
    simp [A₃] at hpiv
  have hlyap : discreteLyapunovOp ((4 / 3 : ℝ) • diagUnit 2 0) A₃ (diagUnit 2 0) = 0 := by
    ext r c; rw [discreteLyapunovOp_apply]
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, A₃, diagUnit_apply]; norm_num
  have hchain_bar : IsElimPivotChain A₃ 1 2 (fun _ ↦ 1) := by
    refine ⟨by decide, by decide, fun i hi1 hi2 ↦ ?_,
      fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt)⟩
    obtain rfl : i = 1 := by omega
    refine ⟨by decide, ?_⟩
    have hc1 : coordToFirstEquiv 2 1 1 = 0 :=
      Fin.ext (coordToFirstEquiv_of_pos_le 1 1 one_pos le_rfl)
    have hc0 : coordToFirstEquiv 2 1 0 = 1 := coordToFirstEquiv_zero 2 1
    have hfin : (⟨1 - 1, by decide⟩ : Fin 2) = 0 := rfl
    rw [elimPivot_of_pos_lt A₃ 1 _ le_rfl (by decide), elimIter_succ, elimStep_zero, elimIter_zero,
      coordToFirstPerm_conj_apply, hfin, hc1, hc0]
    simp [A₃]
  refine ⟨hA₃, hδ1, hδ1 _ _ (canonicalElim_isElimPivotChain A₃ 0), fun {δ ς} hval ↦ ?_,
    hchain_bar, fun lam hlam hpsd ↦ ?_⟩
  · have heq : elimSolMatrix hA₃ 0 hval = (4 / 3 : ℝ) • diagUnit 2 0 :=
      (eq_elimSolMatrix_of_discreteLyapunovOp_eq_zero hA₃ 0 hval hlyap).symm
    refine ⟨heq, fun hpd ↦ ?_⟩
    have hpos := hpd.dotProduct_mulVec_pos (x := (![0, 1] : Fin 2 → ℝ))
      (fun h ↦ by simpa using congrFun h 1)
    rw [heq] at hpos; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, diagUnit_apply] at hpos
  · have hnn := hpsd.dotProduct_mulVec_nonneg (![0, 1] : Fin 2 → ℝ)
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, diagUnit_apply] at hnn; linarith

end Papers.arxiv_2407_09901
