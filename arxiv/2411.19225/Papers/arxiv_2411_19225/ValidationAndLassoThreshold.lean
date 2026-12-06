module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Carini, Isabella Furci, Sara
   Sommariva, "Sparse optimization for estimating the cross-power spectrum in linear inverse
   models : from theory to the application in brain connectivity", arXiv:2411.19225 (v1),
   https://arxiv.org/abs/2411.19225. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Papers.arxiv_2411_19225.CrossPowerSpectrum
public import Papers.arxiv_2411_19225.SmartKronecker
public import Papers.arxiv_2411_19225.TwoStepAndFista

/-!
# Numerical Validation Models, Exact LASSO Null-Solution Threshold, and Localization Metrics

This module formalizes Section 5 of Carini, Furci, and Sommariva
(`arXiv:2411.19225v1`), proved under standard Lean axioms.

## Main declarations

- `MVARCoeffSeq`, `mvarCompanionMatrix`, `IsStableMVAR`, `isStableMVAR_zero`: MVAR($P$)
  coefficient sequences, block companion matrix, eigenvalue stability ($|\mu| < 1$), and stability
  of the zero MVAR($P$) process.
- `IsConfig1Matrix`, `IsConfig2Matrix`, `IsConfig1Coeff`, `IsConfig2Coeff`,
  `IsConfig1Coeff.toConfig2Coeff`, `isConfig1Matrix_mul`, `isConfig2Matrix_mul`: three-source
  connectivity configurations ($1 \to 2$ with decoupled $3$, and $1 \to 2, 3$) and multiplicative
  closure of their matrix patterns.
- `l2SignalNorm`, `SatisfiesNormBalance`, `alphaBandBins`, `SatisfiesAlphaBandConcentration`:
  source $\ell_2$-norm balance ($< 3\times$) and $[8, 12]\,\mathrm{Hz}$ $\alpha$-band concentration
  ($\ge 1.2 = 6/5$ times full-spectrum mean).
- `lInfNorm`, `inner_le_lInfNorm_mul_l1Norm`, `lassoNullThreshold`,
  `lassoNullThreshold_eq_max_blocks`, `lassoNullThreshold_eq_max_smartKron`: $\ell_\infty$ norm,
  Hölder inequality, and exact LASSO null-solution threshold
  $\lambda_{\mathrm{null}} = 2 \|\mathcal{G}^\top b\|_\infty$.
- `oneStepLassoObj_zero_le_iff`, `oneStepLassoObj_zero_lt_of_gt`,
  `alg1Seq_eq_zero_of_ge_threshold`, `alg1Run_eq_zero_of_ge_threshold`: sharp zero-solution
  threshold theorem and Algorithm 1 sparsity collapse when $\lambda_{\mathrm{null}} \le \lambda$.
- `paperPrintedLambdaStar`, `paperPrintedLambdaStar_counterexample_nonnull_minimizer`,
  `paperPrintedLambdaStar_counterexample_transpose`: counterexamples proving printed
  $\lambda^* = 2 \|\mathcal{G} (\mathrm{Re}(\vecS{y}), \mathrm{Im}(\vecS{y}))^\top\|_\infty^2$
  omits the transpose on $\mathcal{G}$ and squares the norm.
- `snrTikhonovParam`, `snrTikhonovParam_pos`, `pairWasserstein2Dist`,
  `pairWasserstein2Dist_triangle`, `pairWasserstein2Dist_eq_zero_iff`: SNR-scaled Tikhonov
  parameter $\xi \cdot 10^{-\mathrm{SNR}/10}$ and pairwise Wasserstein $2$-distance on
  $\mathbb{R}^3$.
- `strictUpperPairs`, `maxStrictUpperAbs`, `edgeThreshold`, `supraThresholdEdges`,
  `minPairWasserstein2Dist`, `localizationErrMatrix`, `localizationErrRe`, `localizationErrIm`,
  `localizationErrMatrix_zero_of_exact_recovery`, `localizationErrMatrix_smul_pos`,
  `witnessConfig1Coeff`, `witnessConfig2Coeff`, `witness_validation_nonvacuity`: supra-threshold
  graph extraction, normalized localization errors $\mathrm{Err}^{\mathrm{Re}},
  \mathrm{Err}^{\mathrm{Im}}$, and joint non-vacuity witness.

## Source correspondence

Corresponds to `template.tex` Section 5:
Subsection 5.1 and Eqs. (21)–(22)
(`MVARCoeffSeq`, `mvarCompanionMatrix`, `IsStableMVAR`, `IsConfig1Coeff`, `IsConfig2Coeff`,
`SatisfiesNormBalance`, `SatisfiesAlphaBandConcentration`); Subsection 5.2
(`lassoNullThreshold`, `oneStepLassoObj_zero_le_iff`, `snrTikhonovParam`,
`pairWasserstein2Dist`, `localizationErrRe`, `localizationErrIm` in Eq. (24));
and Subsection 5.3 (`alg1Run_eq_zero_of_ge_threshold`,
`localizationErrMatrix_smul_pos`).

## Formalization Notes

- Subsection 5.2 (`arXiv:2411.19225v1`): the threshold formula printed as
  $\lambda^* = 2 \|\boldsymbol{\mathcal{G}} (\mathrm{Re}(\vecS{y}), \mathrm{Im}(\vecS{y}))^\top
  \|_\infty^2$ omits the transpose on $\boldsymbol{\mathcal{G}}$ (size $2m^2 \times 2n^2$) and
  includes an extraneous square, whereas the exact null-solution threshold for
  $\arg\min_s \|\boldsymbol{\mathcal{G}} s - b\|_2^2 + \lambda \|s\|_1$ is
  $\lambda_{\mathrm{null}} = 2 \|\boldsymbol{\mathcal{G}}^\top (\mathrm{Re}(\vecS{y}),
  \mathrm{Im}(\vecS{y}))^\top \|_\infty$. See
  `paperPrintedLambdaStar_counterexample_nonnull_minimizer` and
  `paperPrintedLambdaStar_counterexample_transpose`.
- Subsection 5.2, Eq. (24) and Subsection 5.3, Table 1 (`arXiv:2411.19225v1`): `supraThresholdEdges`
  enforces $0 < |M_{ij}|$ (so `supraThresholdEdges 0 = ∅`) and `localizationErrMatrix` is guarded
  by `0 < maxStrictUpperAbs M` (evaluating to $0$ when no non-null edge exists, avoiding $0 / 0$
  totalization), while agreeing identically with Eq. (24) whenever `0 < maxStrictUpperAbs M`
  (`mem_supraThresholdEdges_of_pos`).
-/

public section

open scoped ComplexOrder Kronecker Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19225

/-! ### 1. MVAR(P) Connectivity Configurations and Signal Selection Criteria -/

section MvarConnectivityConfigurations

/-- Sequence of $P$ real $d \times d$ lag coefficient matrices of an $\mathrm{MVAR}(P)$ process. -/
abbrev MVARCoeffSeq (d P : ℕ) : Type := Fin P → Matrix (Fin d) (Fin d) ℝ

/-- Block companion matrix of an $\mathrm{MVAR}(P)$ coefficient sequence: block $(0, k)$ is
$A(k)$, subdiagonal block $(r + 1, r)$ is $I_d$, and all other blocks are $0$. -/
def mvarCompanionMatrix {d P : ℕ} (A : MVARCoeffSeq d P) :
    Matrix (Fin P × Fin d) (Fin P × Fin d) ℝ :=
  Matrix.of fun (p₁, i₁) (p₂, i₂) ↦
    if p₁.val = 0 then A p₂ i₁ i₂
    else if p₁.val = p₂.val + 1 then (1 : Matrix (Fin d) (Fin d) ℝ) i₁ i₂
    else 0

lemma mvarCompanionMatrix_def {d P : ℕ} (A : MVARCoeffSeq d P) :
    mvarCompanionMatrix A =
      Matrix.of fun (p₁, i₁) (p₂, i₂) ↦
        if p₁.val = 0 then A p₂ i₁ i₂
        else if p₁.val = p₂.val + 1 then (1 : Matrix (Fin d) (Fin d) ℝ) i₁ i₂
        else 0 := by rfl

@[simp, grind =]
lemma mvarCompanionMatrix_apply {d P : ℕ} (A : MVARCoeffSeq d P)
    (p₁ : Fin P) (i₁ : Fin d) (p₂ : Fin P) (i₂ : Fin d) :
    mvarCompanionMatrix A (p₁, i₁) (p₂, i₂) =
      if p₁.val = 0 then A p₂ i₁ i₂
      else if p₁.val = p₂.val + 1 then (1 : Matrix (Fin d) (Fin d) ℝ) i₁ i₂
      else 0 := by rfl

lemma mvarCompanionMatrix_apply_zero {d P : ℕ} (hP : 0 < P) (A : MVARCoeffSeq d P)
    (p₂ : Fin P) (i₁ i₂ : Fin d) :
    mvarCompanionMatrix A (⟨0, hP⟩, i₁) (p₂, i₂) = A p₂ i₁ i₂ := by rfl

lemma mvarCompanionMatrix_apply_succ {d P : ℕ} (A : MVARCoeffSeq d P)
    (r : Fin P) (hr : r.val + 1 < P) (i₁ i₂ : Fin d) :
    mvarCompanionMatrix A (⟨r.val + 1, hr⟩, i₁) (r, i₂) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i₁ i₂ := by simp

/-- Eigenvalue stability predicate for an $\mathrm{MVAR}(P)$ process: every complex eigenvalue
$\mu$ of the block companion matrix satisfies $\|\mu\| < 1$. -/
def IsStableMVAR {d P : ℕ} (A : MVARCoeffSeq d P) : Prop :=
  ∀ μ : ℂ,
    Module.End.HasEigenvalue ((mvarCompanionMatrix A).map ((↑) : ℝ → ℂ)).toLin' μ →
      ‖μ‖ < 1

lemma isStableMVAR_def {d P : ℕ} (A : MVARCoeffSeq d P) :
    IsStableMVAR A =
      (∀ μ : ℂ,
        Module.End.HasEigenvalue ((mvarCompanionMatrix A).map ((↑) : ℝ → ℂ)).toLin' μ →
          ‖μ‖ < 1) := by rfl

lemma isStableMVAR_iff {d P : ℕ} (A : MVARCoeffSeq d P) :
    IsStableMVAR A ↔
      ∀ μ : ℂ,
        Module.End.HasEigenvalue ((mvarCompanionMatrix A).map ((↑) : ℝ → ℂ)).toLin' μ →
          ‖μ‖ < 1 := Iff.rfl

private lemma zero_companion_pow_mulVec {d P : ℕ} (k : ℕ) (v : Fin P × Fin d → ℂ)
    (p : Fin P) (i : Fin d) :
    ((((mvarCompanionMatrix (0 : MVARCoeffSeq d P)).map ((↑) : ℝ → ℂ)) ^ k) *ᵥ v) (p, i) =
      if hk : k ≤ p.val then v (⟨p.val - k, by omega⟩, i) else 0 := by
  let M : Matrix (Fin P × Fin d) (Fin P × Fin d) ℂ :=
    (mvarCompanionMatrix (0 : MVARCoeffSeq d P)).map ((↑) : ℝ → ℂ)
  change ((M ^ k) *ᵥ v) (p, i) = _
  induction k generalizing p with
  | zero => simp [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    by_cases hp0 : p.val = 0
    · rw [dite_eq_right (by omega : ¬ (k + 1 ≤ p.val))]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [M, mvarCompanionMatrix_apply, hp0]
    · let q₀ : Fin P := ⟨p.val - 1, by omega⟩
      have hsum_q :
          (∑ q : Fin P, ∑ j : Fin d, M (p, i) (q, j) * ((M ^ k) *ᵥ v) (q, j)) =
            ∑ j : Fin d, M (p, i) (q₀, j) * ((M ^ k) *ᵥ v) (q₀, j) := by
        refine Finset.sum_eq_single q₀ ?_ (fun hq₀ ↦ absurd (Finset.mem_univ q₀) hq₀)
        intro q _ hq
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne_val : p.val ≠ q.val + 1 := fun heq ↦ hq (Fin.ext (by dsimp only [q₀]; omega))
        simp [M, mvarCompanionMatrix_apply, hp0, hne_val]
      rw [hsum_q]
      have hsum_j :
          (∑ j : Fin d, M (p, i) (q₀, j) * ((M ^ k) *ᵥ v) (q₀, j)) = ((M ^ k) *ᵥ v) (q₀, i) := by
        rw [Finset.sum_eq_single i]
        · have hpq : p.val = q₀.val + 1 := by dsimp only [q₀]; omega
          simp [M, mvarCompanionMatrix_apply, hpq]
        · intro j _ hj
          simp [M, mvarCompanionMatrix_apply, hp0, hj.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum_j, ih q₀]
      by_cases hk : k + 1 ≤ p.val
      · have hk' : k ≤ q₀.val := by dsimp only [q₀]; omega
        rw [dite_eq_left hk, dite_eq_left hk']
        congr 2; ext; dsimp only [q₀]; omega
      · have hk' : ¬ (k ≤ q₀.val) := by dsimp only [q₀]; omega
        rw [dite_eq_right hk, dite_eq_right hk']

/-- The zero $\mathrm{MVAR}(P)$ process is stable: its companion matrix is nilpotent of index at
most $P$, so $0$ is its only possible eigenvalue. -/
theorem isStableMVAR_zero {d P : ℕ} : IsStableMVAR (0 : MVARCoeffSeq d P) := by
  intro μ hμ
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  let M : Matrix (Fin P × Fin d) (Fin P × Fin d) ℂ :=
    (mvarCompanionMatrix (0 : MVARCoeffSeq d P)).map ((↑) : ℝ → ℂ)
  have hMv : M *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]
  have hP_zero : (M ^ P) *ᵥ v = 0 := by
    ext ⟨p, i⟩
    rw [zero_companion_pow_mulVec P v p i, dite_eq_right (not_le.mpr p.isLt), Pi.zero_apply]
  have hμP : (μ ^ P) • v = 0 := by rw [← hpow P, hP_zero]
  have hμ_zero : μ = 0 :=
    (smul_eq_zero.mp hμP).elim eq_zero_of_pow_eq_zero (fun hv0 ↦ absurd hv0 hv_ne)
  rw [hμ_zero, norm_zero]
  exact zero_lt_one

/-- Sparsity pattern of a $3 \times 3$ matrix in Configuration 1 ($1 \to 2$, decoupled $3$). -/
def IsConfig1Matrix (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0

lemma isConfig1Matrix_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConfig1Matrix M = (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0) := by rfl

lemma isConfig1Matrix_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConfig1Matrix M ↔ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := Iff.rfl

/-- Sparsity pattern of a $3 \times 3$ matrix in Configuration 2 ($1 \to 2$ and $1 \to 3$). -/
def IsConfig2Matrix (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0

lemma isConfig2Matrix_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConfig2Matrix M = (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0) := by rfl

lemma isConfig2Matrix_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsConfig2Matrix M ↔ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 := Iff.rfl

/-- Every Configuration 1 matrix satisfies the Configuration 2 sparsity pattern. -/
theorem IsConfig1Matrix.toConfig2Matrix {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsConfig1Matrix M) :
    IsConfig2Matrix M :=
  ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.2⟩

/-- The $3 \times 3$ identity matrix satisfies the Configuration 1 pattern. -/
theorem isConfig1Matrix_one : IsConfig1Matrix (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [IsConfig1Matrix]

/-- The $3 \times 3$ identity matrix satisfies the Configuration 2 pattern. -/
theorem isConfig2Matrix_one : IsConfig2Matrix (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  isConfig1Matrix_one.toConfig2Matrix

/-- The Configuration 1 matrix pattern is closed under matrix multiplication. -/
theorem isConfig1Matrix_mul {M N : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsConfig1Matrix M) (hN : IsConfig1Matrix N) : IsConfig1Matrix (M * N) := by
  rcases hM with ⟨hM01, hM02, hM12, hM20, hM21⟩; rcases hN with ⟨hN01, hN02, hN12, hN20, hN21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hM01, hM02, hM12, hM20, hM21,
      hN01, hN02, hN12, hN20, hN21]

/-- The Configuration 2 matrix pattern is closed under matrix multiplication. -/
theorem isConfig2Matrix_mul {M N : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsConfig2Matrix M) (hN : IsConfig2Matrix N) : IsConfig2Matrix (M * N) := by
  rcases hM with ⟨hM01, hM02, hM12, hM21⟩; rcases hN with ⟨hN01, hN02, hN12, hN21⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hM01, hM02, hM12, hM21, hN01, hN02, hN12, hN21]

/-- Configuration 1 $\mathrm{MVAR}(P)$ coefficient structure (unidirectional $1 \to 2$ with
decoupled source $3$). -/
def IsConfig1Coeff {P : ℕ} (A : MVARCoeffSeq 3 P) : Prop :=
  ∀ k : Fin P, (A k) 0 1 = 0 ∧ (A k) 0 2 = 0 ∧ (A k) 1 2 = 0 ∧ (A k) 2 0 = 0 ∧ (A k) 2 1 = 0

lemma isConfig1Coeff_def {P : ℕ} (A : MVARCoeffSeq 3 P) :
    IsConfig1Coeff A =
      (∀ k : Fin P,
        (A k) 0 1 = 0 ∧ (A k) 0 2 = 0 ∧ (A k) 1 2 = 0 ∧ (A k) 2 0 = 0 ∧ (A k) 2 1 = 0) := by rfl

lemma isConfig1Coeff_iff {P : ℕ} (A : MVARCoeffSeq 3 P) :
    IsConfig1Coeff A ↔
      ∀ k : Fin P,
        (A k) 0 1 = 0 ∧ (A k) 0 2 = 0 ∧ (A k) 1 2 = 0 ∧ (A k) 2 0 = 0 ∧ (A k) 2 1 = 0 := Iff.rfl

/-- Configuration 2 $\mathrm{MVAR}(P)$ coefficient structure (unidirectional $1 \to 2$ and
$1 \to 3$). -/
def IsConfig2Coeff {P : ℕ} (A : MVARCoeffSeq 3 P) : Prop :=
  ∀ k : Fin P, (A k) 0 1 = 0 ∧ (A k) 0 2 = 0 ∧ (A k) 1 2 = 0 ∧ (A k) 2 1 = 0

lemma isConfig2Coeff_def {P : ℕ} (A : MVARCoeffSeq 3 P) :
    IsConfig2Coeff A =
      (∀ k : Fin P, (A k) 0 1 = 0 ∧ (A k) 0 2 = 0 ∧ (A k) 1 2 = 0 ∧ (A k) 2 1 = 0) := by rfl

lemma isConfig2Coeff_iff {P : ℕ} (A : MVARCoeffSeq 3 P) :
    IsConfig2Coeff A ↔
      ∀ k : Fin P, (A k) 0 1 = 0 ∧ (A k) 0 2 = 0 ∧ (A k) 1 2 = 0 ∧ (A k) 2 1 = 0 := Iff.rfl

/-- Every Configuration 1 $\mathrm{MVAR}(P)$ sequence is a special case of Configuration 2. -/
theorem IsConfig1Coeff.toConfig2Coeff {P : ℕ} {A : MVARCoeffSeq 3 P} (hA : IsConfig1Coeff A) :
    IsConfig2Coeff A :=
  fun k ↦ ⟨(hA k).1, (hA k).2.1, (hA k).2.2.1, (hA k).2.2.2.2⟩

/-- Discrete $\ell_2$ norm $\|z\|_2 = \sqrt{\sum_{t=0}^{T-1} z(t)^2}$ of a scalar signal. -/
noncomputable def l2SignalNorm {T : ℕ} (z : Fin T → ℝ) : ℝ :=
  Real.sqrt (∑ t : Fin T, (z t) ^ 2)

lemma l2SignalNorm_def {T : ℕ} (z : Fin T → ℝ) :
    l2SignalNorm z = Real.sqrt (∑ t : Fin T, (z t) ^ 2) := by rfl

/-- `l2SignalNorm` is always nonnegative. -/
theorem l2SignalNorm_nonneg {T : ℕ} (z : Fin T → ℝ) : 0 ≤ l2SignalNorm z := Real.sqrt_nonneg _

/-- Channel energy balance criterion: every channel's $\ell_2$ norm is strictly less than $3$
times every other channel's $\ell_2$ norm. -/
def SatisfiesNormBalance {d T : ℕ} (z : Fin T → (Fin d → ℝ)) : Prop :=
  ∀ i j : Fin d, l2SignalNorm (fun t ↦ z t i) < 3 * l2SignalNorm (fun t ↦ z t j)

lemma satisfiesNormBalance_def {d T : ℕ} (z : Fin T → (Fin d → ℝ)) :
    SatisfiesNormBalance z =
      (∀ i j : Fin d, l2SignalNorm (fun t ↦ z t i) < 3 * l2SignalNorm (fun t ↦ z t j)) := by rfl

lemma satisfiesNormBalance_iff {d T : ℕ} (z : Fin T → (Fin d → ℝ)) :
    SatisfiesNormBalance z ↔
      ∀ i j : Fin d, l2SignalNorm (fun t ↦ z t i) < 3 * l2SignalNorm (fun t ↦ z t j) := Iff.rfl

/-- Subset of discrete frequency bins falling in the $[8, 12]\,\mathrm{Hz}$ $\alpha$ band. -/
noncomputable def alphaBandBins {F : ℕ} (freq : Fin F → ℝ) : Finset (Fin F) :=
  Finset.univ.filter fun k ↦ 8 ≤ freq k ∧ freq k ≤ 12

lemma alphaBandBins_def {F : ℕ} (freq : Fin F → ℝ) :
    alphaBandBins freq = Finset.univ.filter fun k ↦ 8 ≤ freq k ∧ freq k ≤ 12 := by rfl

@[simp, grind =]
lemma mem_alphaBandBins {F : ℕ} (freq : Fin F → ℝ) (k : Fin F) :
    k ∈ alphaBandBins freq ↔ 8 ≤ freq k ∧ freq k ≤ 12 := by simp [alphaBandBins_def]

/-- Spectral $\alpha$-band concentration criterion: at least one bin lies in $[8, 12]\,\mathrm{Hz}$,
and the $[8, 12]\,\mathrm{Hz}$ average of the summed power spectra is at least $6/5 = 1.2$ times
the full-spectrum average. -/
def SatisfiesAlphaBandConcentration {d F : ℕ} (freq : Fin F → ℝ)
    (S : Fin F → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (alphaBandBins freq).Nonempty ∧
    (6 / 5 : ℝ) * ((∑ k : Fin F, ∑ i : Fin d, (S k i i).re) / (F : ℝ)) ≤
      (∑ k ∈ alphaBandBins freq, ∑ i : Fin d, (S k i i).re) / ((alphaBandBins freq).card : ℝ)

lemma satisfiesAlphaBandConcentration_def {d F : ℕ} (freq : Fin F → ℝ)
    (S : Fin F → Matrix (Fin d) (Fin d) ℂ) :
    SatisfiesAlphaBandConcentration freq S =
      ((alphaBandBins freq).Nonempty ∧
        (6 / 5 : ℝ) * ((∑ k : Fin F, ∑ i : Fin d, (S k i i).re) / (F : ℝ)) ≤
          (∑ k ∈ alphaBandBins freq, ∑ i : Fin d, (S k i i).re) /
            ((alphaBandBins freq).card : ℝ)) := by rfl

lemma satisfiesAlphaBandConcentration_iff {d F : ℕ} (freq : Fin F → ℝ)
    (S : Fin F → Matrix (Fin d) (Fin d) ℂ) :
    SatisfiesAlphaBandConcentration freq S ↔
      (alphaBandBins freq).Nonempty ∧
        (6 / 5 : ℝ) * ((∑ k : Fin F, ∑ i : Fin d, (S k i i).re) / (F : ℝ)) ≤
          (∑ k ∈ alphaBandBins freq, ∑ i : Fin d, (S k i i).re) /
            ((alphaBandBins freq).card : ℝ) := Iff.rfl

end MvarConnectivityConfigurations

/-! ### 2. Exact LASSO Null-Solution Threshold, Printed $\lambda^*$ Erratum, and SNR Parameter -/

section LassoNullThreshold

/-- Euclidean $\ell_\infty$ norm $\|v\|_\infty = \max_i |v_i|$ on `EuclideanSpace ℝ ι`. -/
noncomputable def lInfNorm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ Real.toNNReal |v i| : ℝ≥0) : ℝ)

lemma lInfNorm_def {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    lInfNorm v = ((Finset.univ.sup fun i : ι ↦ Real.toNNReal |v i| : ℝ≥0) : ℝ) := by rfl

/-- `lInfNorm` is always nonnegative. -/
theorem lInfNorm_nonneg {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) : 0 ≤ lInfNorm v :=
  NNReal.coe_nonneg _

/-- `lInfNorm` vanishes at `0`. -/
@[simp, grind =]
theorem lInfNorm_zero {ι : Type*} [Fintype ι] : lInfNorm (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [lInfNorm_def]

/-- Every coordinate magnitude $|v_i|$ is bounded above by `lInfNorm v`. -/
theorem abs_le_lInfNorm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    |v i| ≤ lInfNorm v := by
  have hle : Real.toNNReal |v i| ≤ Finset.univ.sup fun j : ι ↦ Real.toNNReal |v j| :=
    Finset.le_sup (f := fun j : ι ↦ Real.toNNReal |v j|) (Finset.mem_univ i)
  have hcoe : ((Real.toNNReal |v i| : ℝ≥0) : ℝ) ≤ lInfNorm v := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal |v i| (abs_nonneg _)] at hcoe

/-- Upper-bound characterization of `lInfNorm`: for $0 \le c$, $\|v\|_\infty \le c$ iff
$|v_i| \le c$ for every coordinate $i$. -/
theorem lInfNorm_le_iff {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) {c : ℝ} (hc : 0 ≤ c) :
    lInfNorm v ≤ c ↔ ∀ i : ι, |v i| ≤ c := by
  refine ⟨fun h i ↦ (abs_le_lInfNorm v i).trans h, fun h ↦ ?_⟩
  have hnn : (Finset.univ.sup fun i : ι ↦ Real.toNNReal |v i|) ≤ Real.toNNReal c :=
    Finset.sup_le fun i _ ↦ Real.toNNReal_le_toNNReal (h i)
  have hcoe := NNReal.coe_le_coe.mpr hnn
  rwa [Real.coe_toNNReal c hc] at hcoe

/-- Block decomposition of `lInfNorm` on a disjoint sum `α ⊕ β`. -/
theorem lInfNorm_sumElim {α β : Type*} [Fintype α] [Fintype β] (u₁ : α → ℝ) (u₂ : β → ℝ) :
    lInfNorm (WithLp.toLp 2 (Sum.elim u₁ u₂)) =
      max (lInfNorm (WithLp.toLp 2 u₁)) (lInfNorm (WithLp.toLp 2 u₂)) := by
  refine le_antisymm ?_ ?_
  · rw [lInfNorm_le_iff _ (le_max_of_le_left (lInfNorm_nonneg _))]
    rintro (a | b)
    · exact (abs_le_lInfNorm (WithLp.toLp 2 u₁) a).trans (le_max_left _ _)
    · exact (abs_le_lInfNorm (WithLp.toLp 2 u₂) b).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [lInfNorm_le_iff _ (lInfNorm_nonneg _)]
      intro a; exact abs_le_lInfNorm (WithLp.toLp 2 (Sum.elim u₁ u₂)) (Sum.inl a)
    · rw [lInfNorm_le_iff _ (lInfNorm_nonneg _)]
      intro b; exact abs_le_lInfNorm (WithLp.toLp 2 (Sum.elim u₁ u₂)) (Sum.inr b)

/-- Dual $(\ell_1, \ell_\infty)$ inner-product bound $\langle x, y \rangle \le \|y\|_\infty \|x\|_1$
on `EuclideanSpace ℝ ι`. -/
theorem inner_le_lInfNorm_mul_l1Norm {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ ≤ lInfNorm y * l1Norm x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, l1Norm_def, Finset.mul_sum]
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : y.ofLp i * x.ofLp i ≤ |y.ofLp i| * |x.ofLp i| := by
    rw [← abs_mul]; exact le_abs_self _
  exact h1.trans (mul_le_mul_of_nonneg_right (abs_le_lInfNorm y i) (abs_nonneg _))

/-- Exact zero-solution threshold $\lambda_{\mathrm{null}} = 2 \|\mathcal{G}^\top b\|_\infty$
for the one-step LASSO objective $\|\mathcal{G} s - b\|_2^2 + \lambda \|s\|_1$. -/
noncomputable def lassoNullThreshold {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) : ℝ :=
  2 * lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp))

lemma lassoNullThreshold_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) :
    lassoNullThreshold G b = 2 * lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)) := by rfl

/-- `lassoNullThreshold` is always nonnegative. -/
theorem lassoNullThreshold_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) :
    0 ≤ lassoNullThreshold G b :=
  mul_nonneg two_pos.le (lInfNorm_nonneg _)

/-- Block decomposition of `lassoNullThreshold` across the real and imaginary vectorized blocks
via $(G \otimes G)^\top$. -/
theorem lassoNullThreshold_eq_max_blocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) :
    lassoNullThreshold G b =
      2 * max
        (lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (b.ofLp ∘ Sum.inl))))
        (lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (b.ofLp ∘ Sum.inr)))) := by
  have hb_elim : b.ofLp = Sum.elim (b.ofLp ∘ Sum.inl) (b.ofLp ∘ Sum.inr) := by
    ext p; rcases p with p | p <;> rfl
  have hmul : (fwdBlockMatrix G)ᵀ *ᵥ b.ofLp =
      Sum.elim ((G ⊗ₖ G)ᵀ *ᵥ (b.ofLp ∘ Sum.inl)) ((G ⊗ₖ G)ᵀ *ᵥ (b.ofLp ∘ Sum.inr)) := by
    rw [hb_elim, fwdBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
  rw [lassoNullThreshold_def, hmul, lInfNorm_sumElim]

/-- Matrix-free evaluation of `lassoNullThreshold` using `smartKronMulVec Gᵀ`. -/
theorem lassoNullThreshold_eq_max_smartKron {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m))) :
    lassoNullThreshold G b =
      2 * max
        (lInfNorm (WithLp.toLp 2
          ((smartKronMulVec Gᵀ ((b.ofLp ∘ Sum.inl) ∘ finProdFinEquiv.symm)) ∘
            finProdFinEquiv)))
        (lInfNorm (WithLp.toLp 2
          ((smartKronMulVec Gᵀ ((b.ofLp ∘ Sum.inr) ∘ finProdFinEquiv.symm)) ∘
            finProdFinEquiv))) := by
  rw [lassoNullThreshold_eq_max_blocks,
    transpose_kronecker_self_mulVec_eq_smartKronMulVec G (b.ofLp ∘ Sum.inl),
    transpose_kronecker_self_mulVec_eq_smartKronMulVec G (b.ofLp ∘ Sum.inr)]

private lemma oneStepLassoObj_sub_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) (lam : ℝ)
    (s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))) :
    oneStepLassoObj G b lam s - oneStepLassoObj G b lam 0 =
      ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp)‖ ^ 2 -
        2 * ⟪s, WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)⟫ + lam * l1Norm s := by
  let As : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂)) := WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp)
  have h0 : oneStepLassoObj G b lam 0 = ‖b‖ ^ 2 := by
    have hsub0 :
        WithLp.toLp 2 (fwdBlockMatrix G *ᵥ (0 : EuclideanSpace ℝ _).ofLp - b.ofLp) = -b := by
      ext p; simp [Matrix.mulVec_zero]
    rw [oneStepLassoObj_apply, oneStepSmoothObj_apply, hsub0, norm_neg, l1Norm_zero, mul_zero,
      add_zero]
  have hres : WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp - b.ofLp) = As - b := by ext p; rfl
  have hinner : ⟪As, b⟫ = ⟪s, WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change b.ofLp ⬝ᵥ (fwdBlockMatrix G *ᵥ s.ofLp) = ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp) ⬝ᵥ s.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [oneStepLassoObj_apply, oneStepSmoothObj_apply, hres, norm_sub_sq_real, h0, hinner]
  ring

/-- **Exact LASSO Zero-Solution Threshold Theorem**: on any nonempty source index type `ι₁`,
$s = 0$ is a global minimizer of `oneStepLassoObj G b lam` if and only if
$\lambda_{\mathrm{null}} \le \lambda$. -/
theorem oneStepLassoObj_zero_le_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) (lam : ℝ) :
    (∀ s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)),
      oneStepLassoObj G b lam 0 ≤ oneStepLassoObj G b lam s) ↔
      lassoNullThreshold G b ≤ lam := by
  classical
  let g : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) :=
    WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)
  refine ⟨fun hmin ↦ ?_, fun hle s ↦ ?_⟩
  · have hcoord : ∀ p : (ι₁ × ι₁) ⊕ (ι₁ × ι₁), 2 * |g p| ≤ lam := by
      intro p
      by_contra hlt
      push Not at hlt
      let σ : ℝ := if 0 ≤ g p then 1 else -1
      have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      have hσ_mul : σ * g p = |g p| := by
        dsimp only [σ]; split_ifs with hp
        · rw [one_mul, abs_of_nonneg hp]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hp)]
      let e_p : (ι₁ × ι₁) ⊕ (ι₁ × ι₁) → ℝ := Pi.single p (1 : ℝ)
      let C : ℝ := ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ e_p)‖ ^ 2
      have hC_nonneg : 0 ≤ C := sq_nonneg _
      let ε : ℝ := (2 * |g p| - lam) / (2 * (C + 1))
      have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
      let s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁)) :=
        WithLp.toLp 2 (Pi.single p (ε * σ))
      have hs_l1 : l1Norm s = ε := by
        rw [l1Norm_def, Finset.sum_eq_single p]
        · dsimp only [s]; rw [Pi.single_eq_same, abs_mul, abs_of_pos hε_pos, hσ_abs, mul_one]
        · intro q _ hqp; dsimp only [s]; rw [Pi.single_eq_of_ne hqp, abs_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      have hs_inner : ⟪s, g⟫ = ε * |g p| := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [dotProduct]
        rw [Finset.sum_eq_single p]
        · dsimp only [s]; rw [Pi.single_eq_same]
          calc g.ofLp p * (ε * σ) = ε * (σ * g p) := by ring
            _ = ε * |g p| := by rw [hσ_mul]
        · intro q _ hqp; dsimp only [s]; rw [Pi.single_eq_of_ne hqp, mul_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      have hs_norm : ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp)‖ ^ 2 = ε ^ 2 * C := by
        have hvec : WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp) =
            (ε * σ) • WithLp.toLp 2 (fwdBlockMatrix G *ᵥ e_p) := by
          ext q
          have hsingle : (Pi.single p (ε * σ) : (ι₁ × ι₁) ⊕ (ι₁ × ι₁) → ℝ) = (ε * σ) • e_p := by
            ext r; by_cases hr : r = p <;> simp [e_p, hr]
          simp only [s, hsingle, Matrix.mulVec_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos, hσ_abs, mul_one,
          mul_pow]
      have hdiff := hmin s
      rw [← sub_nonneg, oneStepLassoObj_sub_zero, hs_norm, hs_inner, hs_l1] at hdiff
      have hfac : 0 ≤ ε * (ε * C + (lam - 2 * |g p|)) := by linarith
      have hnonneg_fac : 0 ≤ ε * C + (lam - 2 * |g p|) :=
        nonneg_of_mul_nonneg_right hfac hε_pos
      have hεC_le : ε * C ≤ (2 * |g p| - lam) / 2 := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]; nlinarith
      linarith
    obtain ⟨i₀⟩ := ‹Nonempty ι₁›
    have hlam_nonneg : 0 ≤ lam :=
      (mul_nonneg two_pos.le (abs_nonneg (g (Sum.inl (i₀, i₀))))).trans
        (hcoord (Sum.inl (i₀, i₀)))
    rw [lassoNullThreshold_def]
    have hhalf : lInfNorm g ≤ lam / 2 := by
      rw [lInfNorm_le_iff g (div_nonneg hlam_nonneg two_pos.le)]
      intro p; linarith [hcoord p]
    linarith
  · rw [← sub_nonneg, oneStepLassoObj_sub_zero]
    have hsq : 0 ≤ ‖WithLp.toLp 2 (fwdBlockMatrix G *ᵥ s.ofLp)‖ ^ 2 := sq_nonneg _
    have hbound : 2 * ⟪s, g⟫ ≤ lassoNullThreshold G b * l1Norm s := by
      rw [lassoNullThreshold_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (inner_le_lInfNorm_mul_l1Norm s g) two_pos.le
    have hlam_mul : lassoNullThreshold G b * l1Norm s ≤ lam * l1Norm s :=
      mul_le_mul_of_nonneg_right hle (l1Norm_nonneg s)
    linarith

/-- Strict global optimality of $s = 0$ for `oneStepLassoObj G b lam` whenever
$\lambda_{\mathrm{null}} < \lambda$. -/
theorem oneStepLassoObj_zero_lt_of_gt {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (b : EuclideanSpace ℝ ((ι₂ × ι₂) ⊕ (ι₂ × ι₂))) {lam : ℝ}
    (hgt : lassoNullThreshold G b < lam)
    {s : EuclideanSpace ℝ ((ι₁ × ι₁) ⊕ (ι₁ × ι₁))} (hs : s ≠ 0) :
    oneStepLassoObj G b lam 0 < oneStepLassoObj G b lam s := by
  obtain ⟨p, hp⟩ : ∃ p, s p ≠ 0 := by
    by_contra hall; push Not at hall; apply hs; ext p; exact hall p
  have hne : Nonempty ι₁ := by rcases p with ⟨i, _⟩ | ⟨i, _⟩ <;> exact ⟨i⟩
  have hl1_pos : 0 < l1Norm s := by
    rw [l1Norm_def]
    exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨p, Finset.mem_univ p, abs_pos.mpr hp⟩
  have hge := (oneStepLassoObj_zero_le_iff G b (lassoNullThreshold G b)).mpr le_rfl s
  rw [oneStepLassoObj_apply, oneStepLassoObj_apply, l1Norm_zero, mul_zero, add_zero] at hge ⊢
  have hstrict : lassoNullThreshold G b * l1Norm s < lam * l1Norm s :=
    mul_lt_mul_of_pos_right hgt hl1_pos
  linarith

/-- Sparsity collapse at large regularization parameters: when $0 < L$ and
$\lambda_{\mathrm{null}} \le \lambda$, every iterate `alg1Seq G SY 0 lam L k` initialized at $0$
keeps primal and extrapolated blocks identically zero. -/
theorem alg1Seq_eq_zero_of_ge_threshold {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (SY : Matrix ι₂ ι₂ ℂ) {lam L : ℝ} (hL : 0 < L)
    (hlam : lassoNullThreshold G (WithLp.toLp 2 (realImagVec SY)) ≤ lam) (k : ℕ) :
    (alg1Seq G SY 0 lam L k).s₁ = 0 ∧
      (alg1Seq G SY 0 lam L k).s₂ = 0 ∧
      (alg1Seq G SY 0 lam L k).w₁ = 0 ∧
      (alg1Seq G SY 0 lam L k).w₂ = 0 := by
  have hblocks := lassoNullThreshold_eq_max_blocks G (WithLp.toLp 2 (realImagVec SY))
  have hinl : (WithLp.toLp 2 (realImagVec SY)).ofLp ∘ Sum.inl = (SY.map Complex.re).vec := by
    ext p; simp [realImagVec_def]
  have hinr : (WithLp.toLp 2 (realImagVec SY)).ofLp ∘ Sum.inr = (SY.map Complex.im).vec := by
    ext p; simp [realImagVec_def]
  rw [hinl, hinr] at hblocks
  have hre_le : 2 * lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (SY.map Complex.re).vec)) ≤ lam := by
    have h1 := le_max_left
      (lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (SY.map Complex.re).vec)))
      (lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (SY.map Complex.im).vec)))
    linarith
  have him_le : 2 * lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (SY.map Complex.im).vec)) ≤ lam := by
    have h2 := le_max_right
      (lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (SY.map Complex.re).vec)))
      (lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ (SY.map Complex.im).vec)))
    linarith
  have hshrink_zero (v : ι₂ × ι₂ → ℝ)
      (hv : 2 * lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ v)) ≤ lam) :
      shrinkageOp (lam / L) ((0 : EuclideanSpace ℝ (ι₁ × ι₁)) -
        (2 / L) • WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ
          ((G ⊗ₖ G) *ᵥ (0 : EuclideanSpace ℝ (ι₁ × ι₁)).ofLp - v))) = 0 := by
    ext p
    simp only [PiLp.zero_apply]
    rw [shrinkageOp_apply, Real.softThreshold_of_abs_le]
    have hmul0 : (G ⊗ₖ G) *ᵥ (0 : EuclideanSpace ℝ (ι₁ × ι₁)).ofLp - v = -v := by
      rw [WithLp.ofLp_zero, Matrix.mulVec_zero, zero_sub]
    have hcoord :
        ((0 : EuclideanSpace ℝ (ι₁ × ι₁)) -
          (2 / L) • WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ
            ((G ⊗ₖ G) *ᵥ (0 : EuclideanSpace ℝ (ι₁ × ι₁)).ofLp - v))) p =
          (2 / L) * (((G ⊗ₖ G)ᵀ *ᵥ v) p) := by
      simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, hmul0,
        Matrix.mulVec_neg, Pi.neg_apply, smul_eq_mul]
      ring
    rw [hcoord, abs_mul, abs_of_pos (div_pos two_pos hL)]
    have habs_p := abs_le_lInfNorm (WithLp.toLp 2 ((G ⊗ₖ G)ᵀ *ᵥ v)) p
    have hmul_le : 2 * |((G ⊗ₖ G)ᵀ *ᵥ v) p| ≤ lam := by linarith
    calc 2 / L * |((G ⊗ₖ G)ᵀ *ᵥ v) p| = (2 * |((G ⊗ₖ G)ᵀ *ᵥ v) p|) / L := by ring
      _ ≤ lam / L := div_le_div_of_nonneg_right hmul_le hL.le
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext p; simp [alg1Seq_zero, alg1Init_def]
  | succ k ih =>
    rcases ih with ⟨hs₁, hs₂, hw₁, hw₂⟩
    rw [alg1Seq_succ, alg1Step_def]
    dsimp only
    rw [hw₁, hw₂, hs₁, hs₂]
    have hs₁' := hshrink_zero (SY.map Complex.re).vec hre_le
    have hs₂' := hshrink_zero (SY.map Complex.im).vec him_le
    refine ⟨hs₁', hs₂', ?_, ?_⟩
    · rw [hs₁', sub_self, smul_zero, add_zero]
    · rw [hs₂', sub_self, smul_zero, add_zero]

/-- Bounded loop `alg1Run` also returns identically zero primal and extrapolated blocks whenever
$0 < L$ and $\lambda_{\mathrm{null}} \le \lambda$. -/
theorem alg1Run_eq_zero_of_ge_threshold {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Matrix ι₂ ι₁ ℝ) (SY : Matrix ι₂ ι₂ ℂ) {lam L : ℝ} (hL : 0 < L)
    (hlam : lassoNullThreshold G (WithLp.toLp 2 (realImagVec SY)) ≤ lam)
    (K : ℕ) (eps : ℝ) :
    (alg1Run G SY 0 lam L K eps).s₁ = 0 ∧
      (alg1Run G SY 0 lam L K eps).s₂ = 0 ∧
      (alg1Run G SY 0 lam L K eps).w₁ = 0 ∧
      (alg1Run G SY 0 lam L K eps).w₂ = 0 := by
  obtain ⟨m, -, hm⟩ := alg1Run_eq_alg1Seq G SY 0 lam L K eps
  rw [hm]
  exact alg1Seq_eq_zero_of_ge_threshold G SY hL hlam m

/-- Formula $\lambda^* = 2 \|\mathcal{G} b\|_\infty^2$ printed in Section 5.2
(`arXiv:2411.19225v1`), which omits the transpose on $\mathcal{G}$ and squares the infinity
norm. -/
noncomputable def paperPrintedLambdaStar {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m))) : ℝ :=
  2 * (lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp))) ^ 2

lemma paperPrintedLambdaStar_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ ((Fin m × Fin m) ⊕ (Fin m × Fin m))) :
    paperPrintedLambdaStar G b =
      2 * (lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp))) ^ 2 := by rfl

/-- Counterexample showing that `paperPrintedLambdaStar G b` fails to be an upper bound for
non-null LASSO solutions: for $m = 1$, $G = I_1$, and Hermitian $S^y = [1/4]$,
$\lambda^* = 1/8 < 1/2 = \lambda_{\mathrm{null}}$ and there exists $s \ne 0$ achieving strictly
lower one-step LASSO objective value than $s = 0$ at $\lambda = \lambda^*$. -/
theorem paperPrintedLambdaStar_counterexample_nonnull_minimizer :
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let SY : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 / 4 : ℂ)
    let b : EuclideanSpace ℝ ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) :=
      WithLp.toLp 2 (realImagVec SY)
    let s : EuclideanSpace ℝ ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ (3 / 16 : ℝ)) (fun _ ↦ 0))
    SY.IsHermitian ∧
      paperPrintedLambdaStar G b = 1 / 8 ∧
      lassoNullThreshold G b = 1 / 2 ∧
      paperPrintedLambdaStar G b < lassoNullThreshold G b ∧
      s ≠ 0 ∧
      oneStepLassoObj G b (paperPrintedLambdaStar G b) s <
        oneStepLassoObj G b (paperPrintedLambdaStar G b) 0 := by
  intro G SY b s
  have hSY : SY.IsHermitian := by ext i j; simp [SY]
  have hfwd_one : fwdBlockMatrix G = 1 := by
    ext (p | p) (q | q) <;> (fin_cases p; fin_cases q; simp [G])
  have hb_self : lInfNorm (WithLp.toLp 2 b.ofLp) = 1 / 4 :=
    le_antisymm
      ((lInfNorm_le_iff _ (by norm_num)).2 fun p ↦ by rcases p with p | p <;> simp [b, SY])
      (by have h0 := abs_le_lInfNorm (WithLp.toLp 2 b.ofLp) (Sum.inl (0, 0))
          simp only [b, SY, realImagVec_apply_inl, Matrix.of_apply] at h0
          norm_num at h0; exact h0)
  have hb_norm : lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp)) = 1 / 4 := by
    rw [hfwd_one, Matrix.one_mulVec, hb_self]
  have htr_norm : lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)) = 1 / 4 := by
    rw [hfwd_one, Matrix.transpose_one, Matrix.one_mulVec, hb_self]
  have hprinted : paperPrintedLambdaStar G b = 1 / 8 := by
    rw [paperPrintedLambdaStar_def, hb_norm]; norm_num
  have hthresh : lassoNullThreshold G b = 1 / 2 := by
    rw [lassoNullThreshold_def, htr_norm]; norm_num
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hval := congr_arg (fun v : EuclideanSpace ℝ _ ↦ v (Sum.inl (0, 0))) h0; simp [s] at hval
  have hobj_lt : oneStepLassoObj G b (paperPrintedLambdaStar G b) s <
      oneStepLassoObj G b (paperPrintedLambdaStar G b) 0 := by
    rw [hprinted, ← sub_neg, oneStepLassoObj_sub_zero, hfwd_one, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.one_mulVec]
    have hsq : ‖WithLp.toLp 2 s.ofLp‖ ^ 2 = (3 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [s, Fintype.sum_sum_type]
    have hinner : ⟪s, WithLp.toLp 2 b.ofLp⟫ = (3 / 16 : ℝ) * (1 / 4 : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fintype.sum_sum_type, s, b, SY, realImagVec_def]; norm_num
    have hl1 : l1Norm s = 3 / 16 := by rw [l1Norm_def]; simp [s, Fintype.sum_sum_type]; norm_num
    rw [hsq, hinner, hl1]; norm_num
  exact ⟨hSY, hprinted, hthresh, by linarith, hs_ne, hobj_lt⟩

/-- Counterexample showing that omitting the transpose on $\mathcal{G}$ in
`paperPrintedLambdaStar` alters the $\ell_\infty$ norm even on a $2 \times 2$ square matrix and
unit-scale Hermitian spectrum $S^y$. -/
theorem paperPrintedLambdaStar_counterexample_transpose :
    let G : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else 0
    let SY : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let b : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :=
      WithLp.toLp 2 (realImagVec SY)
    SY.IsHermitian ∧
      lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp)) = 1 ∧
      lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)) = 4 ∧
      lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp)) ≠
        lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)) := by
  intro G SY b
  have hSY : SY.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [SY]
  have hfwd_entries :
      ∀ p, (fwdBlockMatrix G *ᵥ b.ofLp) p = if p = Sum.inl (0, 0) then 1 else 0 := by
    rintro (⟨i, j⟩ | ⟨i, j⟩) <;> fin_cases i <;> fin_cases j <;>
      simp [fwdBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap, G, b, SY, realImagVec_def]
  have htr_entries : ∀ p, ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp) p = match p with
      | Sum.inl (0, 0) => 1 | Sum.inl (0, 1) => 2
      | Sum.inl (1, 0) => 2 | Sum.inl (1, 1) => 4 | Sum.inr _ => 0 := by
    rintro (⟨i, j⟩ | ⟨i, j⟩) <;> fin_cases i <;> fin_cases j <;>
      simp [fwdBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.kroneckerMap, G, b, SY, realImagVec_def]; norm_num
  have hfwd_val : lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp)) = 1 :=
    le_antisymm ((lInfNorm_le_iff _ zero_le_one).2 fun p ↦ by
      rw [WithLp.ofLp_toLp, hfwd_entries p]; split_ifs <;> norm_num)
      (by have h0 := abs_le_lInfNorm (WithLp.toLp 2 (fwdBlockMatrix G *ᵥ b.ofLp)) (Sum.inl (0, 0))
          rw [WithLp.ofLp_toLp, hfwd_entries (Sum.inl (0, 0))] at h0; norm_num at h0; exact h0)
  have htr_val : lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)) = 4 :=
    le_antisymm ((lInfNorm_le_iff _ (by norm_num)).2 fun p ↦ by
      rcases p with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
        simp [htr_entries] <;> norm_num)
      (by
        have h1 := abs_le_lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix G)ᵀ *ᵥ b.ofLp)) (Sum.inl (1, 1))
        rw [WithLp.ofLp_toLp, htr_entries (Sum.inl (1, 1))] at h1; norm_num at h1; exact h1)
  exact ⟨hSY, hfwd_val, htr_val, by rw [hfwd_val, htr_val]; norm_num⟩

/-- SNR-scaled Tikhonov parameter $\lambda = \xi \cdot 10^{-\mathrm{SNR}/10}$ (Section 5.2). -/
noncomputable def snrTikhonovParam (xi snrDb : ℝ) : ℝ :=
  xi * (10 : ℝ) ^ (-snrDb / 10)

lemma snrTikhonovParam_def (xi snrDb : ℝ) :
    snrTikhonovParam xi snrDb = xi * (10 : ℝ) ^ (-snrDb / 10) := by rfl

/-- For $\xi > 0$, `snrTikhonovParam xi snrDb` is strictly positive. -/
theorem snrTikhonovParam_pos {xi : ℝ} (hxi : 0 < xi) (snrDb : ℝ) :
    0 < snrTikhonovParam xi snrDb :=
  mul_pos hxi (Real.rpow_pos_of_pos (by norm_num) _)

end LassoNullThreshold

/-! ### 3. Pairwise Wasserstein 2-Distance and Localization Error Metrics -/

section LocalizationErrors

/-- Pairwise Wasserstein $2$-distance
$d((w_1, w_2), (v_1, v_2)) = \sqrt{\frac{1}{2} \min(\|w_1 - v_1\|_2^2 + \|w_2 - v_2\|_2^2,\,
\|w_1 - v_2\|_2^2 + \|w_2 - v_1\|_2^2)}$ on unordered pairs of $3$-D locations. -/
noncomputable def pairWasserstein2Dist (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) *
    min (‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2) (‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2))

lemma pairWasserstein2Dist_def (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₁ w₂ v₁ v₂ =
      Real.sqrt ((1 / 2 : ℝ) *
        min (‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2) (‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2)) := by rfl

/-- `pairWasserstein2Dist` is always nonnegative. -/
theorem pairWasserstein2Dist_nonneg (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ pairWasserstein2Dist w₁ w₂ v₁ v₂ :=
  Real.sqrt_nonneg _

/-- `pairWasserstein2Dist` vanishes on identical pairs. -/
@[simp, grind =]
theorem pairWasserstein2Dist_self (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₁ w₂ w₁ w₂ = 0 := by
  rw [pairWasserstein2Dist_def]
  have hmin : min (‖w₁ - w₁‖ ^ 2 + ‖w₂ - w₂‖ ^ 2) (‖w₁ - w₂‖ ^ 2 + ‖w₂ - w₁‖ ^ 2) = 0 := by
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact min_eq_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hmin, mul_zero, Real.sqrt_zero]

/-- `pairWasserstein2Dist` is invariant under swapping the first pair of locations. -/
theorem pairWasserstein2Dist_swap_left (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₂ w₁ v₁ v₂ = pairWasserstein2Dist w₁ w₂ v₁ v₂ := by
  rw [pairWasserstein2Dist_def, pairWasserstein2Dist_def,
    add_comm (‖w₂ - v₁‖ ^ 2) (‖w₁ - v₂‖ ^ 2),
    add_comm (‖w₂ - v₂‖ ^ 2) (‖w₁ - v₁‖ ^ 2), min_comm]

/-- `pairWasserstein2Dist` is invariant under swapping the second pair of locations. -/
theorem pairWasserstein2Dist_swap_right (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₁ w₂ v₂ v₁ = pairWasserstein2Dist w₁ w₂ v₁ v₂ := by
  rw [pairWasserstein2Dist_def, pairWasserstein2Dist_def, min_comm]

/-- Symmetry of `pairWasserstein2Dist` between its two unordered pairs. -/
theorem pairWasserstein2Dist_comm (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₁ w₂ v₁ v₂ = pairWasserstein2Dist v₁ v₂ w₁ w₂ := by
  rw [pairWasserstein2Dist_def, pairWasserstein2Dist_def,
    norm_sub_rev w₁ v₁, norm_sub_rev w₂ v₂, norm_sub_rev w₁ v₂, norm_sub_rev w₂ v₁,
    add_comm (‖v₂ - w₁‖ ^ 2) (‖v₁ - w₂‖ ^ 2)]

/-- Identity of indiscernibles up to permutation for `pairWasserstein2Dist`. -/
theorem pairWasserstein2Dist_eq_zero_iff (w₁ w₂ v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₁ w₂ v₁ v₂ = 0 ↔
      (w₁ = v₁ ∧ w₂ = v₂) ∨ (w₁ = v₂ ∧ w₂ = v₁) := by
  have h1 : 0 ≤ ‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ ‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin 3)) :
      ‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2 = 0 ↔ x₁ = y₁ ∧ x₂ = y₂ := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      norm_eq_zero, norm_eq_zero, sub_eq_zero, sub_eq_zero]
  have hmin : min (‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2) (‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2) = 0 ↔
      ‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2 = 0 ∨ ‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2 = 0 := by
    rcases min_cases (‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2) (‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2) with
      ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · exact ⟨Or.inl, fun hz ↦ hz.elim id fun hb ↦ le_antisymm (h.trans_eq hb) h1⟩
    · exact ⟨Or.inr, fun hz ↦ hz.elim (fun ha ↦ le_antisymm (h.le.trans_eq ha) h2) id⟩
  rw [pairWasserstein2Dist_def, Real.sqrt_eq_zero (mul_nonneg (by norm_num) (le_min h1 h2)),
    mul_eq_zero, or_iff_right_of_imp (fun h ↦ by norm_num at h), hmin, hsum, hsum]

private lemma sqrt_sum_sq_add_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have hA : 0 ≤ a₁ ^ 2 + a₂ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ b₁ ^ 2 + b₂ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hsq :
      (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 =
        (a₁ ^ 2 + a₂ ^ 2) +
          2 * (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) +
          (b₁ ^ 2 + b₂ ^ 2) := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  rw [hsq]
  have hcross : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    have hprod_sq :
        Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) =
          Real.sqrt ((a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) :=
      (Real.sqrt_mul hA (b₁ ^ 2 + b₂ ^ 2)).symm
    rw [hprod_sq, ← Real.sqrt_sq (add_nonneg (mul_nonneg ha₁ hb₁) (mul_nonneg ha₂ hb₂))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), mul_nonneg ha₁ hb₁, mul_nonneg ha₂ hb₂]
  linarith

private lemma pairWasserstein2Dist_triangle_step
    (x₁ x₂ y₁ y₂ z₁ z₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist x₁ x₂ z₁ z₂ ≤
      Real.sqrt ((1 / 2 : ℝ) * (‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2)) +
        Real.sqrt ((1 / 2 : ℝ) * (‖y₁ - z₁‖ ^ 2 + ‖y₂ - z₂‖ ^ 2)) := by
  have hmin_le :
      min (‖x₁ - z₁‖ ^ 2 + ‖x₂ - z₂‖ ^ 2) (‖x₁ - z₂‖ ^ 2 + ‖x₂ - z₁‖ ^ 2) ≤
        (‖x₁ - y₁‖ + ‖y₁ - z₁‖) ^ 2 + (‖x₂ - y₂‖ + ‖y₂ - z₂‖) ^ 2 := by
    refine (min_le_left _ _).trans (add_le_add ?_ ?_)
    · have h1 : ‖x₁ - z₁‖ ≤ ‖x₁ - y₁‖ + ‖y₁ - z₁‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x₁ - y₁) (y₁ - z₁)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · have h2 : ‖x₂ - z₂‖ ≤ ‖x₂ - y₂‖ + ‖y₂ - z₂‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x₂ - y₂) (y₂ - z₂)
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsqrt_le :
      pairWasserstein2Dist x₁ x₂ z₁ z₂ ≤
        Real.sqrt (1 / 2 : ℝ) *
          Real.sqrt ((‖x₁ - y₁‖ + ‖y₁ - z₁‖) ^ 2 + (‖x₂ - y₂‖ + ‖y₂ - z₂‖) ^ 2) := by
    rw [pairWasserstein2Dist_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmin_le (by norm_num))
  have hvec := sqrt_sum_sq_add_le
    (norm_nonneg (x₁ - y₁)) (norm_nonneg (x₂ - y₂))
    (norm_nonneg (y₁ - z₁)) (norm_nonneg (y₂ - z₂))
  calc
    pairWasserstein2Dist x₁ x₂ z₁ z₂ ≤
        Real.sqrt (1 / 2 : ℝ) *
          Real.sqrt ((‖x₁ - y₁‖ + ‖y₁ - z₁‖) ^ 2 + (‖x₂ - y₂‖ + ‖y₂ - z₂‖) ^ 2) := hsqrt_le
    _ ≤ Real.sqrt (1 / 2 : ℝ) *
          (Real.sqrt (‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2) +
            Real.sqrt (‖y₁ - z₁‖ ^ 2 + ‖y₂ - z₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hvec (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 / 2 : ℝ) * (‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2)) +
          Real.sqrt ((1 / 2 : ℝ) * (‖y₁ - z₁‖ ^ 2 + ‖y₂ - z₂‖ ^ 2)) := by
        rw [mul_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Triangle inequality for `pairWasserstein2Dist` on unordered pairs in $\mathbb{R}^3$. -/
theorem pairWasserstein2Dist_triangle (w₁ w₂ v₁ v₂ u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    pairWasserstein2Dist w₁ w₂ u₁ u₂ ≤
      pairWasserstein2Dist w₁ w₂ v₁ v₂ + pairWasserstein2Dist v₁ v₂ u₁ u₂ := by
  rw [pairWasserstein2Dist_def w₁ w₂ v₁ v₂, pairWasserstein2Dist_def v₁ v₂ u₁ u₂]
  rcases min_cases (‖w₁ - v₁‖ ^ 2 + ‖w₂ - v₂‖ ^ 2) (‖w₁ - v₂‖ ^ 2 + ‖w₂ - v₁‖ ^ 2) with
    ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases (‖v₁ - u₁‖ ^ 2 + ‖v₂ - u₂‖ ^ 2) (‖v₁ - u₂‖ ^ 2 + ‖v₂ - u₁‖ ^ 2) with
    ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h1, h2]
  · exact pairWasserstein2Dist_triangle_step w₁ w₂ v₁ v₂ u₁ u₂
  · rw [← pairWasserstein2Dist_swap_right w₁ w₂ u₁ u₂]
    exact pairWasserstein2Dist_triangle_step w₁ w₂ v₁ v₂ u₂ u₁
  · rw [← pairWasserstein2Dist_swap_right w₁ w₂ u₁ u₂,
      add_comm (‖v₁ - u₁‖ ^ 2) (‖v₂ - u₂‖ ^ 2)]
    exact pairWasserstein2Dist_triangle_step w₁ w₂ v₂ v₁ u₂ u₁
  · rw [add_comm (‖v₁ - u₂‖ ^ 2) (‖v₂ - u₁‖ ^ 2)]
    exact pairWasserstein2Dist_triangle_step w₁ w₂ v₂ v₁ u₁ u₂

/-- Finset of strict upper-triangular index pairs $\{(i, j) \mid i < j\}$. -/
def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2

lemma strictUpperPairs_def (n : ℕ) :
    strictUpperPairs n = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by rfl

@[simp, grind =]
lemma mem_strictUpperPairs {n : ℕ} (p : Fin n × Fin n) :
    p ∈ strictUpperPairs n ↔ p.1 < p.2 := by simp [strictUpperPairs_def]

/-- Maximum absolute value $\max_{i < j} |M_{ij}|$ over strict upper-triangular entries. -/
noncomputable def maxStrictUpperAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (((strictUpperPairs n).sup fun p : Fin n × Fin n ↦ Real.toNNReal |M p.1 p.2| : ℝ≥0) : ℝ)

lemma maxStrictUpperAbs_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    maxStrictUpperAbs M =
      (((strictUpperPairs n).sup fun p : Fin n × Fin n ↦ Real.toNNReal |M p.1 p.2| : ℝ≥0) : ℝ) :=
  by rfl

/-- `maxStrictUpperAbs` is always nonnegative. -/
theorem maxStrictUpperAbs_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ maxStrictUpperAbs M :=
  NNReal.coe_nonneg _

/-- Every strict upper-triangular entry magnitude $|M_{ij}|$ ($i < j$) is bounded above by
`maxStrictUpperAbs M`. -/
theorem abs_le_maxStrictUpperAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n × Fin n} (hp : p ∈ strictUpperPairs n) :
    |M p.1 p.2| ≤ maxStrictUpperAbs M := by
  have hle : Real.toNNReal |M p.1 p.2| ≤
      (strictUpperPairs n).sup fun q : Fin n × Fin n ↦ Real.toNNReal |M q.1 q.2| :=
    Finset.le_sup (f := fun q : Fin n × Fin n ↦ Real.toNNReal |M q.1 q.2|) hp
  have hcoe := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal |M p.1 p.2| (abs_nonneg _)] at hcoe

/-- Half-maximum edge-selection threshold $\tau = \frac{1}{2} \max_{i < j} |M_{ij}|$. -/
noncomputable def edgeThreshold {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * maxStrictUpperAbs M

lemma edgeThreshold_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    edgeThreshold M = (1 / 2 : ℝ) * maxStrictUpperAbs M := by rfl

/-- `edgeThreshold` is always nonnegative. -/
theorem edgeThreshold_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ edgeThreshold M :=
  mul_nonneg (by norm_num) (maxStrictUpperAbs_nonneg M)

/-- Reconstructed supra-threshold edges
$\{(i, j) \mid i < j,\, 0 < |M_{ij}|,\, |M_{ij}| \ge \tau\}$;
empty when $\max_{i < j} |M_{ij}| = 0$ (no non-null interaction). -/
noncomputable def supraThresholdEdges {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact (strictUpperPairs n).filter fun p ↦ 0 < |M p.1 p.2| ∧ edgeThreshold M ≤ |M p.1 p.2|

@[simp, grind =]
lemma mem_supraThresholdEdges {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    p ∈ supraThresholdEdges M ↔
      p ∈ strictUpperPairs n ∧ 0 < |M p.1 p.2| ∧ edgeThreshold M ≤ |M p.1 p.2| := by
  classical
  simp [supraThresholdEdges]

/-- The supra-threshold edge set of the zero matrix is empty. -/
@[simp]
lemma supraThresholdEdges_zero (n : ℕ) :
    supraThresholdEdges (0 : Matrix (Fin n) (Fin n) ℝ) = ∅ := by
  ext p; simp

/-- When $\max_{i < j} |M_{ij}| > 0$, `supraThresholdEdges M` agrees identically with the
unfiltered Eq. (24) condition $|M_{ij}| \ge \tau$. -/
theorem mem_supraThresholdEdges_of_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : 0 < maxStrictUpperAbs M) (p : Fin n × Fin n) :
    p ∈ supraThresholdEdges M ↔ p ∈ strictUpperPairs n ∧ edgeThreshold M ≤ |M p.1 p.2| := by
  rw [mem_supraThresholdEdges]
  refine ⟨fun ⟨hp, _, hle⟩ ↦ ⟨hp, hle⟩, fun ⟨hp, hle⟩ ↦ ⟨hp, ?_, hle⟩⟩
  have hτ : 0 < edgeThreshold M := mul_pos (by norm_num) hM
  exact hτ.trans_le hle

/-- Minimum pairwise Wasserstein $2$-distance over `trueEdges` ($0$ if `trueEdges = ∅`). -/
noncomputable def minPairWasserstein2Dist {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m)) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if h : trueEdges.Nonempty then
    trueEdges.inf' h fun e ↦ pairWasserstein2Dist u₁ u₂ (v e.1) (v e.2)
  else 0

lemma minPairWasserstein2Dist_def {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m)) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    minPairWasserstein2Dist v trueEdges u₁ u₂ =
      if h : trueEdges.Nonempty then
        trueEdges.inf' h fun e ↦ pairWasserstein2Dist u₁ u₂ (v e.1) (v e.2)
      else 0 := by rfl

/-- `minPairWasserstein2Dist` is always nonnegative. -/
theorem minPairWasserstein2Dist_nonneg {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m)) (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ minPairWasserstein2Dist v trueEdges u₁ u₂ := by
  rw [minPairWasserstein2Dist_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun e _ ↦ pairWasserstein2Dist_nonneg u₁ u₂ (v e.1) (v e.2)
  · exact le_rfl

/-- `minPairWasserstein2Dist` is bounded above by the pairwise distance to any true edge. -/
theorem minPairWasserstein2Dist_le_of_mem {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 3))
    {trueEdges : Finset (Fin m × Fin m)} {e : Fin m × Fin m} (he : e ∈ trueEdges)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    minPairWasserstein2Dist v trueEdges u₁ u₂ ≤ pairWasserstein2Dist u₁ u₂ (v e.1) (v e.2) := by
  rw [minPairWasserstein2Dist_def]
  split_ifs with h
  · exact (Finset.inf'_le_iff h).2 ⟨e, he, le_rfl⟩
  · exact absurd ⟨e, he⟩ h

/-- Weighted localization error functional for a real $n \times n$ connectivity matrix $M$
($0$ when $\max_{i < j} |M_{ij}| = 0$, avoiding $0 / 0$). -/
noncomputable def localizationErrMatrix {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if 0 < maxStrictUpperAbs M then
    ∑ e ∈ supraThresholdEdges M,
      (|M e.1 e.2| / maxStrictUpperAbs M) *
        minPairWasserstein2Dist v trueEdges (w e.1) (w e.2)
  else 0

lemma localizationErrMatrix_def {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    localizationErrMatrix w v trueEdges M =
      if 0 < maxStrictUpperAbs M then
        ∑ e ∈ supraThresholdEdges M,
          (|M e.1 e.2| / maxStrictUpperAbs M) *
            minPairWasserstein2Dist v trueEdges (w e.1) (w e.2)
      else 0 := by rfl

/-- Real-part cross-power spectrum localization error $\mathrm{Err}^{\mathrm{Re}}$. -/
noncomputable def localizationErrRe {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  localizationErrMatrix w v trueEdges (SHat.map Complex.re)

lemma localizationErrRe_def {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ) :
    localizationErrRe w v trueEdges SHat =
      localizationErrMatrix w v trueEdges (SHat.map Complex.re) := by rfl

/-- Imaginary-part cross-power spectrum localization error $\mathrm{Err}^{\mathrm{Im}}$. -/
noncomputable def localizationErrIm {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  localizationErrMatrix w v trueEdges (SHat.map Complex.im)

lemma localizationErrIm_def {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ) :
    localizationErrIm w v trueEdges SHat =
      localizationErrMatrix w v trueEdges (SHat.map Complex.im) := by rfl

/-- `localizationErrMatrix` is always nonnegative. -/
theorem localizationErrMatrix_nonneg {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ localizationErrMatrix w v trueEdges M := by
  rw [localizationErrMatrix_def]
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (abs_nonneg _) (maxStrictUpperAbs_nonneg M))
        (minPairWasserstein2Dist_nonneg v trueEdges _ _)
  · exact le_rfl

/-- `localizationErrRe` is always nonnegative. -/
theorem localizationErrRe_nonneg {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ localizationErrRe w v trueEdges SHat :=
  localizationErrMatrix_nonneg w v trueEdges _

/-- `localizationErrIm` is always nonnegative. -/
theorem localizationErrIm_nonneg {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ localizationErrIm w v trueEdges SHat :=
  localizationErrMatrix_nonneg w v trueEdges _

/-- Exact recovery guarantee: whenever every supra-threshold edge matches a true edge up to
permutation of endpoints, `localizationErrMatrix` vanishes. -/
theorem localizationErrMatrix_zero_of_exact_recovery {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hexact : ∀ e ∈ supraThresholdEdges M,
      ∃ t ∈ trueEdges, (w e.1 = v t.1 ∧ w e.2 = v t.2) ∨ (w e.1 = v t.2 ∧ w e.2 = v t.1)) :
    localizationErrMatrix w v trueEdges M = 0 := by
  rw [localizationErrMatrix_def]
  split_ifs
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    obtain ⟨t, ht, hmatch⟩ := hexact e he
    have hdist0 : minPairWasserstein2Dist v trueEdges (w e.1) (w e.2) = 0 := by
      refine le_antisymm ?_ (minPairWasserstein2Dist_nonneg v trueEdges (w e.1) (w e.2))
      exact (minPairWasserstein2Dist_le_of_mem v ht (w e.1) (w e.2)).trans_eq
        ((pairWasserstein2Dist_eq_zero_iff (w e.1) (w e.2) (v t.1) (v t.2)).mpr hmatch)
    rw [hdist0, mul_zero]
  · rfl

/-- `localizationErrRe` vanishes when every real supra-threshold edge matches a true edge. -/
theorem localizationErrRe_zero_of_exact_recovery {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ)
    (hexact : ∀ e ∈ supraThresholdEdges (SHat.map Complex.re),
      ∃ t ∈ trueEdges, (w e.1 = v t.1 ∧ w e.2 = v t.2) ∨ (w e.1 = v t.2 ∧ w e.2 = v t.1)) :
    localizationErrRe w v trueEdges SHat = 0 :=
  localizationErrMatrix_zero_of_exact_recovery w v trueEdges _ hexact

/-- `localizationErrIm` vanishes when every imaginary supra-threshold edge matches a true edge. -/
theorem localizationErrIm_zero_of_exact_recovery {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    (SHat : Matrix (Fin n) (Fin n) ℂ)
    (hexact : ∀ e ∈ supraThresholdEdges (SHat.map Complex.im),
      ∃ t ∈ trueEdges, (w e.1 = v t.1 ∧ w e.2 = v t.2) ∨ (w e.1 = v t.2 ∧ w e.2 = v t.1)) :
    localizationErrIm w v trueEdges SHat = 0 :=
  localizationErrMatrix_zero_of_exact_recovery w v trueEdges _ hexact

private lemma maxStrictUpperAbs_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    maxStrictUpperAbs (c • M) = c * maxStrictUpperAbs M := by
  refine le_antisymm ?_ ?_
  · rw [maxStrictUpperAbs_def]
    have hnn : ((strictUpperPairs n).sup fun p ↦ Real.toNNReal |(c • M) p.1 p.2|) ≤
        Real.toNNReal (c * maxStrictUpperAbs M) :=
      Finset.sup_le fun p hp ↦ Real.toNNReal_le_toNNReal <| by
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left (abs_le_maxStrictUpperAbs M hp) hc.le
    have hcoe := NNReal.coe_le_coe.mpr hnn
    rwa [Real.coe_toNNReal _ (mul_nonneg hc.le (maxStrictUpperAbs_nonneg M))] at hcoe
  · have hsup : maxStrictUpperAbs M ≤ maxStrictUpperAbs (c • M) / c := by
      rw [maxStrictUpperAbs_def]
      have hnn : ((strictUpperPairs n).sup fun q ↦ Real.toNNReal |M q.1 q.2|) ≤
          Real.toNNReal (maxStrictUpperAbs (c • M) / c) :=
        Finset.sup_le fun q hq ↦ Real.toNNReal_le_toNNReal <| by
          rw [le_div_iff₀ hc, mul_comm]
          have hq_le := abs_le_maxStrictUpperAbs (c • M) hq
          rwa [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc] at hq_le
      have hcoe := NNReal.coe_le_coe.mpr hnn
      rwa [Real.coe_toNNReal _ (div_nonneg (maxStrictUpperAbs_nonneg _) hc.le)] at hcoe
    exact (mul_le_mul_of_nonneg_left hsup hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

/-- Positive-scaling invariance of `localizationErrMatrix`: multiplying $M$ by $c > 0$ preserves
the supra-threshold edge set and normalized localization error. -/
theorem localizationErrMatrix_smul_pos {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    {c : ℝ} (hc : 0 < c) (M : Matrix (Fin n) (Fin n) ℝ) :
    localizationErrMatrix w v trueEdges (c • M) = localizationErrMatrix w v trueEdges M := by
  have hmax : maxStrictUpperAbs (c • M) = c * maxStrictUpperAbs M :=
    maxStrictUpperAbs_smul_pos hc M
  have hedges : supraThresholdEdges (c • M) = supraThresholdEdges M := by
    ext p
    simp only [mem_supraThresholdEdges, edgeThreshold_def, hmax, Matrix.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos hc, mul_pos_iff_of_pos_left hc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hmul : (1 / 2 : ℝ) * (c * maxStrictUpperAbs M) =
        c * ((1 / 2 : ℝ) * maxStrictUpperAbs M) := by ring
    rw [hmul, mul_le_mul_iff_of_pos_left hc]
  have hpos : (0 < maxStrictUpperAbs (c • M)) ↔ (0 < maxStrictUpperAbs M) := by
    rw [hmax, mul_pos_iff_of_pos_left hc]
  rw [localizationErrMatrix_def, localizationErrMatrix_def, hedges]
  simp only [hpos]
  split_ifs
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, hmax, mul_div_mul_left _ _ hc.ne']
  · rfl

/-- Positive real scaling invariance of `localizationErrRe`. -/
theorem localizationErrRe_smul_pos {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    {c : ℝ} (hc : 0 < c) (SHat : Matrix (Fin n) (Fin n) ℂ) :
    localizationErrRe w v trueEdges (c • SHat) = localizationErrRe w v trueEdges SHat := by
  have hmap : (c • SHat).map Complex.re = c • (SHat.map Complex.re) := by
    ext i j; simp [Complex.real_smul]
  rw [localizationErrRe_def, localizationErrRe_def, hmap]
  exact localizationErrMatrix_smul_pos w v trueEdges hc _

/-- Positive real scaling invariance of `localizationErrIm`. -/
theorem localizationErrIm_smul_pos {n m : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin 3))
    (v : Fin m → EuclideanSpace ℝ (Fin 3))
    (trueEdges : Finset (Fin m × Fin m))
    {c : ℝ} (hc : 0 < c) (SHat : Matrix (Fin n) (Fin n) ℂ) :
    localizationErrIm w v trueEdges (c • SHat) = localizationErrIm w v trueEdges SHat := by
  have hmap : (c • SHat).map Complex.im = c • (SHat.map Complex.im) := by
    ext i j; simp [Complex.real_smul]
  rw [localizationErrIm_def, localizationErrIm_def, hmap]
  exact localizationErrMatrix_smul_pos w v trueEdges hc _

end LocalizationErrors

/-! ### 4. Concrete Joint Non-Vacuity Witness -/

section ValidationNonVacuityWitness

/-- Concrete two-lag Configuration 1 $\mathrm{MVAR}(2)$ coefficient sequence with diagonal
$1/2$ at lag $1$ and unidirectional couplings $a_{2,1}(1) = 1/3$, $a_{2,1}(2) = 1/6$. -/
noncomputable def witnessConfig1Coeff : MVARCoeffSeq 3 2
  | ⟨0, _⟩ =>
    Matrix.of fun i j : Fin 3 ↦
      if i = j then (1 / 2 : ℝ) else if i = 1 ∧ j = 0 then (1 / 3 : ℝ) else 0
  | ⟨1, _⟩ =>
    Matrix.of fun i j : Fin 3 ↦
      if i = 1 ∧ j = 0 then (1 / 6 : ℝ) else 0

/-- Concrete two-lag Configuration 2 $\mathrm{MVAR}(2)$ coefficient sequence extending
`witnessConfig1Coeff` with couplings $a_{3,1}(1) = 1/4$ and $a_{3,1}(2) = 1/8$. -/
noncomputable def witnessConfig2Coeff : MVARCoeffSeq 3 2
  | ⟨0, _⟩ =>
    Matrix.of fun i j : Fin 3 ↦
      if i = j then (1 / 2 : ℝ)
      else if i = 1 ∧ j = 0 then (1 / 3 : ℝ)
      else if i = 2 ∧ j = 0 then (1 / 4 : ℝ)
      else 0
  | ⟨1, _⟩ =>
    Matrix.of fun i j : Fin 3 ↦
      if i = 1 ∧ j = 0 then (1 / 6 : ℝ)
      else if i = 2 ∧ j = 0 then (1 / 8 : ℝ)
      else 0

/-- `witnessConfig1Coeff` satisfies Configuration 1 (`IsConfig1Coeff`). -/
theorem witnessConfig1Coeff_isConfig1 : IsConfig1Coeff witnessConfig1Coeff := by
  intro k; fin_cases k <;> simp [witnessConfig1Coeff]

/-- `witnessConfig2Coeff` satisfies Configuration 2 (`IsConfig2Coeff`). -/
theorem witnessConfig2Coeff_isConfig2 : IsConfig2Coeff witnessConfig2Coeff := by
  intro k; fin_cases k <;> simp [witnessConfig2Coeff]

private lemma isStableMVAR_of_lower_tri_two_lag {A : MVARCoeffSeq 3 2}
    (h0_diag : ∀ i : Fin 3, A 0 i i = 1 / 2)
    (h0_upper : ∀ i j : Fin 3, i < j → A 0 i j = 0)
    (h1_upper : ∀ i j : Fin 3, i ≤ j → A 1 i j = 0) :
    IsStableMVAR A := by
  intro μ hμ
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  let M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
    (mvarCompanionMatrix A).map ((↑) : ℝ → ℂ)
  have hMv : M *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hrow1 : ∀ i : Fin 3, v (0, i) = μ * v (1, i) := by
    intro i; have hi := congrFun hMv (1, i)
    simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.map_apply, mvarCompanionMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    fin_cases i <;>
      · simp only [Matrix.one_apply] at hi; norm_num at hi
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination hi
  have hstep : ∀ k ≤ 3,
      (∀ i : Fin 3, i.val < k → v (0, i) = 0 ∧ v (1, i) = 0) ∨ ‖μ‖ < 1 := by
    intro k hk
    induction k with
    | zero => exact Or.inl fun i hi ↦ absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hprev | hlt
      · let i₀ : Fin 3 := ⟨k, hk⟩
        have hrow0 : (1 / 2 : ℂ) * v (0, i₀) = μ * v (0, i₀) := by
          have hi := congrFun hMv (0, i₀)
          simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Matrix.map_apply, mvarCompanionMatrix_apply, Pi.smul_apply, smul_eq_mul,
            Fin.val_zero, ↓reduceIte] at hi
          have hsum0 : (∑ j : Fin 3, (A 0 i₀ j : ℂ) * v (0, j)) = (1 / 2 : ℂ) * v (0, i₀) := by
            rw [Finset.sum_eq_single i₀]
            · rw [h0_diag i₀]; norm_num
            · intro j _ hj; rcases lt_trichotomy j i₀ with h | h | h
              · rw [(hprev j h).1, mul_zero]
              · exact absurd h hj
              · rw [h0_upper i₀ j h, Complex.ofReal_zero, zero_mul]
            · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
          have hsum1 : (∑ j : Fin 3, (A 1 i₀ j : ℂ) * v (1, j)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rcases lt_or_ge j i₀ with h | h
              · rw [(hprev j h).2, mul_zero]
              · rw [h1_upper i₀ j h, Complex.ofReal_zero, zero_mul]
          change (∑ j : Fin 3, (A 0 i₀ j : ℂ) * v (0, j)) +
            (∑ j : Fin 3, (A 1 i₀ j : ℂ) * v (1, j)) = μ * v (0, i₀) at hi
          rw [hsum0, hsum1, add_zero] at hi; exact hi
        by_cases hv0 : v (0, i₀) ≠ 0
        · right; have hμ_eq : μ = 1 / 2 :=
            mul_right_cancel₀ hv0 (by linear_combination -hrow0)
          rw [hμ_eq]; norm_num
        · push Not at hv0
          by_cases hv1 : v (1, i₀) ≠ 0
          · right; rw [(mul_eq_zero.mp ((hrow1 i₀).symm.trans hv0)).resolve_right hv1, norm_zero]
            exact zero_lt_one
          · push Not at hv1
            refine Or.inl fun i hi ↦ ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact hprev i h
            · obtain rfl : i = i₀ := Fin.ext h; exact ⟨hv0, hv1⟩
      · exact Or.inr hlt
  rcases hstep 3 le_rfl with hall | hlt
  · exfalso; apply hv_ne; ext ⟨p, i⟩
    fin_cases p <;> [exact (hall i i.isLt).1; exact (hall i i.isLt).2]
  · exact hlt

/-- `witnessConfig1Coeff` is eigenvalue-stable (`IsStableMVAR`). -/
theorem witnessConfig1Coeff_isStable : IsStableMVAR witnessConfig1Coeff := by
  refine isStableMVAR_of_lower_tri_two_lag ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [witnessConfig1Coeff]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [witnessConfig1Coeff]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [witnessConfig1Coeff]

/-- `witnessConfig2Coeff` is eigenvalue-stable (`IsStableMVAR`). -/
theorem witnessConfig2Coeff_isStable : IsStableMVAR witnessConfig2Coeff := by
  refine isStableMVAR_of_lower_tri_two_lag ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [witnessConfig2Coeff]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [witnessConfig2Coeff]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [witnessConfig2Coeff]

/-- Joint non-vacuity witness instantiating the Section 5 MVAR connectivity configurations,
companion-matrix stability, signal energy and $\alpha$-band concentration predicates, exact
LASSO null-solution threshold on `witnessForwardMatrix`, and pairwise Wasserstein $2$-distance
localization error metrics on distinct $3$-D cortical coordinates. -/
theorem witness_validation_nonvacuity :
    (IsConfig1Coeff witnessConfig1Coeff ∧ IsStableMVAR witnessConfig1Coeff) ∧
      (IsConfig2Coeff witnessConfig2Coeff ∧ IsStableMVAR witnessConfig2Coeff) ∧
      (∃ (z : Fin 2 → (Fin 3 → ℝ)) (freq : Fin 2 → ℝ) (S : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ),
        SatisfiesNormBalance z ∧ SatisfiesAlphaBandConcentration freq S) ∧
      (∃ (SY : Matrix (Fin 2) (Fin 2) ℂ) (L : ℝ),
        let b : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :=
          WithLp.toLp 2 (realImagVec SY)
        0 < L ∧ 0 < lassoNullThreshold witnessForwardMatrix b ∧
          ∀ k : ℕ,
            (alg1Seq witnessForwardMatrix SY 0 (lassoNullThreshold witnessForwardMatrix b) L k).s₁ =
              0 ∧
            (alg1Seq witnessForwardMatrix SY 0 (lassoNullThreshold witnessForwardMatrix b) L k).s₂ =
              0) ∧
      (∃ (w v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (trueEdges : Finset (Fin 3 × Fin 3))
        (SHatExact SHatShifted : Matrix (Fin 3) (Fin 3) ℂ),
        SHatExact.IsHermitian ∧ SHatShifted.IsHermitian ∧
          0 < maxStrictUpperAbs (SHatExact.map Complex.re) ∧
          0 < maxStrictUpperAbs (SHatExact.map Complex.im) ∧
          (supraThresholdEdges (SHatExact.map Complex.re)).Nonempty ∧
          (supraThresholdEdges (SHatExact.map Complex.im)).Nonempty ∧
          localizationErrRe w v trueEdges SHatExact = 0 ∧
          localizationErrIm w v trueEdges SHatExact = 0 ∧
          0 < localizationErrRe w v trueEdges SHatShifted) := by
  refine ⟨⟨witnessConfig1Coeff_isConfig1, witnessConfig1Coeff_isStable⟩,
    ⟨witnessConfig2Coeff_isConfig2, witnessConfig2Coeff_isStable⟩, ?_, ?_, ?_⟩
  · let z : Fin 2 → (Fin 3 → ℝ) := fun t i ↦ if t = 0 then (if i = 0 then 2 else 1) else 0
    let freq : Fin 2 → ℝ := fun k ↦ if k = 0 then 10 else 25
    let S : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun k ↦ if k = 0 then 1 else 0
    refine ⟨z, freq, S, fun i j ↦ ?_, ?_⟩
    · have h1 : ∀ a : Fin 3, 1 ≤ l2SignalNorm (fun t ↦ z t a) := fun a ↦ by
        rw [l2SignalNorm_def, Fin.sum_univ_two]; fin_cases a <;> simp [z]
      have h2 : ∀ a : Fin 3, l2SignalNorm (fun t ↦ z t a) ≤ 2 := fun a ↦ by
        rw [l2SignalNorm_def, Fin.sum_univ_two]; fin_cases a <;> simp [z]
      linarith [h2 i, h1 j]
    · have hbins : alphaBandBins freq = {0} := by ext k; fin_cases k <;> simp [freq] <;> norm_num
      refine ⟨⟨0, by simp [hbins]⟩, ?_⟩
      rw [hbins, Finset.card_singleton, Finset.sum_singleton, Fin.sum_univ_two]; simp [S]; norm_num
  · obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, witnessForwardMatrix i₀ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact witnessForwardMatrix_ne_zero (Matrix.ext hall)
    let SY : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = i₀ ∧ j = i₀ then 1 else 0
    let L := oneStepLipschitz witnessForwardMatrix
    let b : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) := WithLp.toLp 2 (realImagVec SY)
    have hthr : 0 < lassoNullThreshold witnessForwardMatrix b := by
      have hj₀ : ((fwdBlockMatrix witnessForwardMatrix)ᵀ *ᵥ b.ofLp) (Sum.inl (j₀, j₀)) =
          (witnessForwardMatrix i₀ j₀) ^ 2 := by
        fin_cases i₀ <;>
          · simp [fwdBlockMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap, b, SY,
              realImagVec_def]; ring
      have hle := abs_le_lInfNorm (WithLp.toLp 2 ((fwdBlockMatrix witnessForwardMatrix)ᵀ *ᵥ b.ofLp))
        (Sum.inl (j₀, j₀))
      rw [WithLp.ofLp_toLp, hj₀, abs_sq] at hle
      have hsq : 0 < (witnessForwardMatrix i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij
      rw [lassoNullThreshold_def]; linarith
    refine ⟨SY, L, witness_oneStepLipschitz_pos, hthr, fun k ↦ ?_⟩
    have hseq := alg1Seq_eq_zero_of_ge_threshold witnessForwardMatrix SY
      witness_oneStepLipschitz_pos le_rfl k
    exact ⟨hseq.1, hseq.2.1⟩
  · let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 5, 0]
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![p₀, p₁, p₂]
    let trueEdges : Finset (Fin 3 × Fin 3) := {(0, 1)}
    let SHatExact : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 1 then 1 + Complex.I else if i = 1 ∧ j = 0 then 1 - Complex.I else 0
    let SHatShifted : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then 1 else 0
    have hpairs : strictUpperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    have hExHerm : SHatExact.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [SHatExact, sub_eq_add_neg]
    have hShHerm : SHatShifted.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [SHatShifted]
    have hmax_re : maxStrictUpperAbs (SHatExact.map Complex.re) = 1 := by
      simp [maxStrictUpperAbs_def, hpairs, SHatExact]
    have hmax_im : maxStrictUpperAbs (SHatExact.map Complex.im) = 1 := by
      simp [maxStrictUpperAbs_def, hpairs, SHatExact]
    have hedges_re : supraThresholdEdges (SHatExact.map Complex.re) = {(0, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [edgeThreshold_def, hmax_re, SHatExact]; norm_num
    have hedges_im : supraThresholdEdges (SHatExact.map Complex.im) = {(0, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [edgeThreshold_def, hmax_im, SHatExact]; norm_num
    have hre_zero : localizationErrRe v v trueEdges SHatExact = 0 :=
      localizationErrRe_zero_of_exact_recovery v v trueEdges SHatExact fun e he ↦
        ⟨(0, 1), Finset.mem_singleton_self _, Or.inl <| by
          rw [hedges_re, Finset.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩⟩
    have him_zero : localizationErrIm v v trueEdges SHatExact = 0 :=
      localizationErrIm_zero_of_exact_recovery v v trueEdges SHatExact fun e he ↦
        ⟨(0, 1), Finset.mem_singleton_self _, Or.inl <| by
          rw [hedges_im, Finset.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩⟩
    have hmax_sh : maxStrictUpperAbs (SHatShifted.map Complex.re) = 1 := by
      simp [maxStrictUpperAbs_def, hpairs, SHatShifted]
    have hedges_sh : supraThresholdEdges (SHatShifted.map Complex.re) = {(0, 2)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [edgeThreshold_def, hmax_sh, SHatShifted]; norm_num
    have hdist_pos : 0 < pairWasserstein2Dist p₀ p₂ p₀ p₁ := by
      rw [pairWasserstein2Dist_def, Real.sqrt_pos, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [p₀, p₁, p₂, Fin.sum_univ_three]
    have hre_shifted : 0 < localizationErrRe v v trueEdges SHatShifted := by
      rw [localizationErrRe_def, localizationErrMatrix_def, hedges_sh, Finset.sum_singleton,
        hmax_sh, minPairWasserstein2Dist_def]
      simpa [trueEdges, v, SHatShifted] using hdist_pos
    exact ⟨v, v, trueEdges, SHatExact, SHatShifted, hExHerm, hShHerm,
      by rw [hmax_re]; norm_num, by rw [hmax_im]; norm_num,
      by rw [hedges_re]; exact Finset.singleton_nonempty _,
      by rw [hedges_im]; exact Finset.singleton_nonempty _,
      hre_zero, him_zero, hre_shifted⟩

end ValidationNonVacuityWitness

end Papers.arxiv_2411_19225
