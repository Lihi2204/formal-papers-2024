module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Chen and Honghu Liu,
   "Minimum Reduced-Order Models via Causal Inference", arXiv:2407.00271 (v2),
   https://arxiv.org/abs/2407.00271v2.
   Original paper copyright (c) 2024 Nan Chen and Honghu Liu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2407_00271.KSEFourierGalerkin
public import Papers.arxiv_2407_00271.PODAndEnKBF

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causation Entropy Matrix and Thresholded Sparse ROM Identification

Formalization of Sections 2.1, 2.2, 3.2, and 3.3 of Nan Chen and Honghu Liu,
*Minimum Reduced-Order Models via Causal Inference* (`arXiv:2407.00271v2`), connecting
`PaperLib.InformationTheory.Entropy.MultivariateGaussian` to the `n × M` causation entropy
matrix, unit conversion between nats and bits, known-drift conditioning, and monotone cutoff
thresholding into `Dynamics.ROM.ActiveTerm`.

## Main declarations

- **Feature-library deletion and joint `(F \ {f_m}, (f_m, adot_i))` covariance blocks**:
  - `Dynamics.ROM.LibraryRestIdx`, `Dynamics.ROM.CausationJointIdx`,
    `Dynamics.ROM.causationJointIdxEquiv`, `Dynamics.ROM.causationFeatureSubcov`: canonical
    `(M - 1) ⊕ (1 ⊕ 1)` block indexing for conditioning on `F \ {f_m}` and extracting the joint
    covariance of `(F \ {f_m}, f_m, adot_i)` from an ambient `(F, adot)` covariance matrix.
- **Causation entropy matrix (`Causation_Entropy`, `Entropy_Gaussians`)**:
  - `Dynamics.ROM.romCausationEntropyNat`, `Dynamics.ROM.romCausationEntropyMatrix`,
    `Dynamics.ROM.romCausationEntropyBit`: natural-base (`nat`), base-`b`, and base-`2` (`bit`)
    `n × M` Gaussian causation entropy matrices `C_{f_m → adot_i | [F \ f_m]}`.
  - `Dynamics.ROM.romCausationEntropyBit_eq_logb_exp_mul_nat`: exact `1 nat = log₂(e) bits`
    scaling law across the `n × M` causation entropy matrix.
  - `Dynamics.ROM.romCausationEntropyNat_eq_diffEntropy_comb`,
    `Dynamics.ROM.romCausationEntropyNat_nonneg`,
    `Dynamics.ROM.romCausationEntropyBit_nonneg`,
    `Dynamics.ROM.romCausationEntropyNat_symm`,
    `Dynamics.ROM.romCausationEntropyBit_eq_zero_iff_schur_offdiag_zero`: exact differential
    entropy chain-rule realization, Koteljanskii nonnegativity, symmetry
    `C_{f_m → adot_i | [F \ f_m]} = C_{adot_i → f_m | [F \ f_m]}`, and conditional-independence
    vanishing criterion.
- **Known-drift conditioning (`RHS_Model`)**:
  - `Dynamics.ROM.KnownDriftRestIdx`, `Dynamics.ROM.knownDriftFeatureSubcov`,
    `Dynamics.ROM.romCausationEntropyWithKnown`: causation entropy
    `C_{f_m → adot_i | ([F \ f_m], Q)}` conditioned jointly on `F \ {f_m}` and the known drift
    vector `Q`, with nonnegativity `romCausationEntropyWithKnown_nonneg`.
- **Uniform and per-equation cutoff thresholding (`Sec_CEM_overview`, `Sec_POD_ROM_results`)**:
  - `Dynamics.ROM.thresholdSupport`, `Dynamics.ROM.uniformThresholdSupport`: per-equation
    (`τ : Fin n → ℝ`) and uniform (`τ : ℝ`) active-term supports `{m : C i m > τ}`, feeding
    directly into `Dynamics.ROM.ActiveTerm` and `Dynamics.ROM.romDesignMatrix`.
  - `Dynamics.ROM.thresholdSupport_antitone`, `Dynamics.ROM.card_activeTerm_threshold_antitone`,
    `Dynamics.ROM.thresholdSupport_invariant_of_pos_scale`: monotone sparsity hierarchy as the
    cutoff threshold increases and exact invariance of the selected ROM support under changing
    logarithm base (e.g., nats versus bits).
- **Exact KSE feature-library embedding and sparsity ratio (`Sec_ROM_eigenbasis`,
  `Sec_POD_ROM_results`)**:
  - `Dynamics.ROM.ksePaperLibrarySize_eq`, `Dynamics.ROM.ksePaperMatrixEntries_eq`,
    `Dynamics.ROM.ksePaperMismatchRate_eq`: exact verification of the `20 × 230 = 4600` causation
    entropy matrix dimensions and the `12 / 4600 = 3 / 1150` mismatch ratio reported for the
    `20`-dimensional KSE Fourier-Galerkin benchmark.

## Source correspondence

From `Chen_Liu24_manuscript_v2.tex` (`arXiv:2407.00271v2`):

- `\label{Sec_CEM}`, `\label{Rmk:ROM_steps}`: `thresholdSupport`,
  `uniformThresholdSupport`, `thresholdSupport_antitone`, `card_activeTerm_threshold_antitone`.
- `\label{Subsec:Causality}`, `\label{Entropy_Gaussians}`:
  `LibraryRestIdx`, `causationFeatureSubcov`, `romCausationEntropyNat`,
  `romCausationEntropyMatrix`, `romCausationEntropyBit`,
  `romCausationEntropyBit_eq_logb_exp_mul_nat`,
  `romCausationEntropyNat_eq_diffEntropy_comb`, `romCausationEntropyNat_nonneg`,
  `romCausationEntropyBit_nonneg`, `romCausationEntropyNat_symm`,
  `romCausationEntropyBit_eq_zero_iff_schur_offdiag_zero`,
  `thresholdSupport_invariant_of_pos_scale`.
- `\label{RHS_Model}`: `KnownDriftRestIdx`, `knownDriftFeatureSubcov`,
  `romCausationEntropyWithKnown`, `romCausationEntropyWithKnown_nonneg`.
- `\label{Sec_ROM_eigenbasis}`,
  `\label{Fig_CEM_coef_POD}`: `ksePaperLibrarySize_eq`, `ksePaperMatrixEntries_eq`,
  `ksePaperMismatchRate_eq`.

## Formalization Notes

None in the causation-entropy and thresholding sections formalized here (see
`Papers.arxiv_2407_00271.KSETripleProducts` and `Papers.arxiv_2407_00271.PODAndEnKBF` for the
two discrepancies in Sections 3.1.1 and 3.4).
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped Matrix

namespace Dynamics.ROM

/-! ### 1. Feature-library conditioning indices and joint covariance extraction -/

/-- Index type of the remaining `M - 1` candidate functions `F \ {f_m}` in a library of size `M`. -/
abbrev LibraryRestIdx (M : ℕ) (m : Fin M) : Type :=
  {k : Fin M // k ≠ m}

/-- Cardinality of `LibraryRestIdx M m`: deleting `f_m` from an `M`-element library leaves `M - 1`
functions. -/
theorem card_libraryRestIdx {M : ℕ} (m : Fin M) :
    Fintype.card (LibraryRestIdx M m) = M - 1 := by
  have h : Fintype.card {k : Fin M // k ≠ m} = (Finset.univ.erase m).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext k
    simp [Finset.mem_erase]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]

/-- Canonical three-block index type `(F \ {f_m}) ⊕ (Unit ⊕ Unit)` representing the conditioning
block `Y = F \ {f_m}`, the tested feature `Z = f_m`, and the target derivative `X = adot_i`. -/
abbrev CausationJointIdx (M : ℕ) (m : Fin M) : Type :=
  LibraryRestIdx M m ⊕ (Unit ⊕ Unit)

/-- Injection embedding `CausationJointIdx M m` into the ambient `(Fin M ⊕ Fin n)` index space of
all `M` library features and `n` state-derivative coordinates, sending `Sum.inl k` to feature `k`,
`Sum.inr (Sum.inl ())` to `f_m`, and `Sum.inr (Sum.inr ())` to `adot_i`. -/
def causationJointEmbed {n M : ℕ} (i : Fin n) (m : Fin M) :
    CausationJointIdx M m → Fin M ⊕ Fin n
  | Sum.inl k => Sum.inl k.1
  | Sum.inr (Sum.inl ()) => Sum.inl m
  | Sum.inr (Sum.inr ()) => Sum.inr i

/-- Definitional unfolding of `causationJointEmbed`. -/
theorem causationJointEmbed_def {n M : ℕ} (i : Fin n) (m : Fin M)
    (u : CausationJointIdx M m) :
    causationJointEmbed i m u =
      match u with
      | Sum.inl k => Sum.inl k.1
      | Sum.inr (Sum.inl ()) => Sum.inl m
      | Sum.inr (Sum.inr ()) => Sum.inr i := rfl

/-- `causationJointEmbed i m` is injective, so positive definiteness of the ambient `(F, adot)`
covariance matrix transfers to every `(i, m)` causation submatrix. -/
theorem causationJointEmbed_injective {n M : ℕ} (i : Fin n) (m : Fin M) :
    Function.Injective (causationJointEmbed i m) := by
  intro u v huv
  rcases u with k | (⟨⟩ | ⟨⟩) <;> rcases v with l | (⟨⟩ | ⟨⟩)
  · simp only [causationJointEmbed_def, Sum.inl.injEq] at huv
    exact congrArg Sum.inl (Subtype.ext huv)
  · simp only [causationJointEmbed_def, Sum.inl.injEq] at huv
    exact False.elim (k.2 huv)
  · simp [causationJointEmbed_def] at huv
  · simp only [causationJointEmbed_def, Sum.inl.injEq] at huv
    exact False.elim (l.2 huv.symm)
  · rfl
  · simp [causationJointEmbed_def] at huv
  · simp [causationJointEmbed_def] at huv
  · simp [causationJointEmbed_def] at huv
  · rfl

/-- Canonical equivalence `(LibraryRestIdx M m ⊕ Unit) ≃ Fin M` identifying `(F \ {f_m}, f_m)` with
the full library `F`. -/
def causationJointIdxEquiv {M : ℕ} (m : Fin M) :
    (LibraryRestIdx M m ⊕ Unit) ≃ Fin M where
  toFun
    | Sum.inl k => k.1
    | Sum.inr () => m
  invFun j := if h : j = m then Sum.inr () else Sum.inl ⟨j, h⟩
  left_inv
    | Sum.inl k => by simp [k.2]
    | Sum.inr () => by simp
  right_inv j := by by_cases h : j = m <;> simp [h]

@[simp, grind =]
theorem causationJointIdxEquiv_inl {M : ℕ} (m : Fin M) (k : LibraryRestIdx M m) :
    causationJointIdxEquiv m (Sum.inl k) = k.1 := rfl

@[simp, grind =]
theorem causationJointIdxEquiv_inr {M : ℕ} (m : Fin M) :
    causationJointIdxEquiv m (Sum.inr ()) = m := rfl

/-- Joint covariance submatrix of `(F \ {f_m}, (f_m, adot_i))` extracted from an ambient joint
covariance matrix `R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ` of `(F, adot)`. -/
def causationFeatureSubcov {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (i : Fin n) (m : Fin M) :
    Matrix (CausationJointIdx M m) (CausationJointIdx M m) ℝ :=
  R.submatrix (causationJointEmbed i m) (causationJointEmbed i m)

/-- Definitional unfolding of `causationFeatureSubcov`. -/
theorem causationFeatureSubcov_def {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (i : Fin n) (m : Fin M) :
    causationFeatureSubcov R i m =
      R.submatrix (causationJointEmbed i m) (causationJointEmbed i m) := rfl

/-- Positive definiteness of the ambient `(F, adot)` covariance matrix implies positive
definiteness of `causationFeatureSubcov R i m` for every equation `i` and library feature `m`. -/
theorem posDef_causationFeatureSubcov {n M : ℕ}
    {R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ} (hR : R.PosDef)
    (i : Fin n) (m : Fin M) :
    (causationFeatureSubcov R i m).PosDef :=
  hR.submatrix (causationJointEmbed_injective i m)

/-! ### 2. Causation entropy matrix, unit conversion, chain rule, symmetry, and vanishing -/

/-- Natural-base (`nat`) `n × M` Gaussian causation entropy matrix
`C_{f_m → adot_i | [F \ f_m]}` computed from an ambient `(F, adot)` covariance matrix `R`. -/
noncomputable def romCausationEntropyNat {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) : Matrix (Fin n) (Fin M) ℝ :=
  fun i m ↦ gaussianCondMutualInfo (causationFeatureSubcov R i m)

/-- Definitional unfolding of `romCausationEntropyNat`. -/
theorem romCausationEntropyNat_def {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) :
    romCausationEntropyNat R =
      fun i m ↦ gaussianCondMutualInfo (causationFeatureSubcov R i m) := rfl

@[simp, grind =]
theorem romCausationEntropyNat_apply {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (i : Fin n) (m : Fin M) :
    romCausationEntropyNat R i m =
      gaussianCondMutualInfo (causationFeatureSubcov R i m) := rfl

/-- Base-`b` `n × M` Gaussian causation entropy matrix `C_{f_m → adot_i | [F \ f_m]}`. -/
noncomputable def romCausationEntropyMatrix {n M : ℕ} (b : ℝ)
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) : Matrix (Fin n) (Fin M) ℝ :=
  fun i m ↦ gaussianCondMutualInfoBase b (causationFeatureSubcov R i m)

/-- Definitional unfolding of `romCausationEntropyMatrix`. -/
theorem romCausationEntropyMatrix_def {n M : ℕ} (b : ℝ)
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) :
    romCausationEntropyMatrix b R =
      fun i m ↦ gaussianCondMutualInfoBase b (causationFeatureSubcov R i m) := rfl

@[simp, grind =]
theorem romCausationEntropyMatrix_apply {n M : ℕ} (b : ℝ)
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (i : Fin n) (m : Fin M) :
    romCausationEntropyMatrix b R i m =
      gaussianCondMutualInfoBase b (causationFeatureSubcov R i m) := rfl

/-- Base-`2` (`bit`) `n × M` Gaussian causation entropy matrix. -/
noncomputable def romCausationEntropyBit {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) : Matrix (Fin n) (Fin M) ℝ :=
  romCausationEntropyMatrix 2 R

/-- Definitional unfolding of `romCausationEntropyBit`. -/
theorem romCausationEntropyBit_def {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) :
    romCausationEntropyBit R = romCausationEntropyMatrix 2 R := rfl

@[simp, grind =]
theorem romCausationEntropyBit_apply {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (i : Fin n) (m : Fin M) :
    romCausationEntropyBit R i m =
      gaussianCondMutualInfoBase 2 (causationFeatureSubcov R i m) := rfl

/-- **Nat-to-bit conversion across the `n × M` causation entropy matrix** (`1 nat = log₂(e) bits`):
`romCausationEntropyBit R = log₂(e) • romCausationEntropyNat R`. -/
theorem romCausationEntropyBit_eq_logb_exp_mul_nat {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) :
    romCausationEntropyBit R = Real.logb 2 (Real.exp 1) • romCausationEntropyNat R := by
  ext i m
  rw [romCausationEntropyBit_apply, Matrix.smul_apply, smul_eq_mul,
    romCausationEntropyNat_apply, gaussianCondMutualInfoBase_def]
  simp only [Real.logb, Real.log_exp]
  ring

/-- General base-`a` to base-`b` scaling of the `n × M` causation entropy matrix:
`romCausationEntropyMatrix b R = (log_b a) • romCausationEntropyMatrix a R`. -/
theorem romCausationEntropyMatrix_base_change {n M : ℕ} {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (b : ℝ) (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) :
    romCausationEntropyMatrix b R =
      Real.logb b a • romCausationEntropyMatrix a R := by
  ext i m
  simp only [romCausationEntropyMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  exact gaussianCondMutualInfoBase_eq_mul_logb ha_pos ha_ne b (causationFeatureSubcov R i m)

/-- **Differential-entropy chain-rule realization of `romCausationEntropyNat`**: for
positive-definite `R`, each `(i, m)` entry equals
`(h(F \ {f_m}, f_m) - h(F \ {f_m})) - (h(F \ {f_m}, f_m, adot_i) - h(F \ {f_m}, adot_i))`. -/
theorem romCausationEntropyNat_eq_diffEntropy_comb {n M : ℕ}
    {R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ} (hR : R.PosDef)
    (i : Fin n) (m : Fin M)
    (mRest : EuclideanSpace ℝ (LibraryRestIdx M m))
    (mFullLib : EuclideanSpace ℝ (LibraryRestIdx M m ⊕ Unit))
    (mRestTarget : EuclideanSpace ℝ (LibraryRestIdx M m ⊕ Unit))
    (mJoint : EuclideanSpace ℝ (CausationJointIdx M m)) :
    (multivariateDiffEntropy
          (multivariateGaussian mFullLib (covBlockYX (causationFeatureSubcov R i m))) -
        multivariateDiffEntropy
          (multivariateGaussian mRest (covBlockY (causationFeatureSubcov R i m)))) -
      (multivariateDiffEntropy
          (multivariateGaussian mJoint (causationFeatureSubcov R i m)) -
        multivariateDiffEntropy
          (multivariateGaussian mRestTarget (covBlockYZ (causationFeatureSubcov R i m)))) =
      (romCausationEntropyNat R i m : EReal) :=
  gaussianCondMutualInfo_eq_multivariateDiffEntropy_comb
    (posDef_causationFeatureSubcov hR i m) mRest mFullLib mRestTarget mJoint

/-- Every entry of the natural-base causation entropy matrix is nonnegative when `R.PosDef`. -/
theorem romCausationEntropyNat_nonneg {n M : ℕ}
    {R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ} (hR : R.PosDef)
    (i : Fin n) (m : Fin M) :
    0 ≤ romCausationEntropyNat R i m :=
  gaussianCondMutualInfo_nonneg (posDef_causationFeatureSubcov hR i m)

/-- Every entry of the base-`2` (`bit`) causation entropy matrix is nonnegative when `R.PosDef`. -/
theorem romCausationEntropyBit_nonneg {n M : ℕ}
    {R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ} (hR : R.PosDef)
    (i : Fin n) (m : Fin M) :
    0 ≤ romCausationEntropyBit R i m := by
  rw [romCausationEntropyBit_apply, gaussianCondMutualInfoBase_def]
  exact div_nonneg (romCausationEntropyNat_nonneg hR i m) (Real.log_pos one_lt_two).le

/-- **Symmetry of causation entropy**: swapping the candidate feature `f_m` and the target
derivative `adot_i` leaves the Gaussian causation entropy `C_{f_m → adot_i | [F \ f_m]}`
unchanged. -/
theorem romCausationEntropyNat_symm {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (i : Fin n) (m : Fin M) :
    gaussianCondMutualInfo
        ((causationFeatureSubcov R i m).submatrix
          (Equiv.sumCongr (Equiv.refl (LibraryRestIdx M m)) (Equiv.sumComm Unit Unit))
          (Equiv.sumCongr (Equiv.refl (LibraryRestIdx M m)) (Equiv.sumComm Unit Unit))) =
      romCausationEntropyNat R i m :=
  gaussianCondMutualInfo_symm (causationFeatureSubcov R i m)

/-- **Conditional-independence vanishing characterization in bits**: for positive-definite `R`,
`romCausationEntropyBit R i m = 0` if and only if the conditional covariance cross-block between
`f_m` and `adot_i` given `F \ {f_m}` vanishes. -/
theorem romCausationEntropyBit_eq_zero_iff_schur_offdiag_zero {n M : ℕ}
    {R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ} (hR : R.PosDef)
    (i : Fin n) (m : Fin M) :
    romCausationEntropyBit R i m = 0 ↔
      let S := causationFeatureSubcov R i m
      (S.toBlocks₂₂ - S.toBlocks₂₁ * (covBlockY S)⁻¹ * S.toBlocks₁₂).toBlocks₁₂ = 0 := by
  dsimp only
  rw [romCausationEntropyBit_apply, gaussianCondMutualInfoBase_def,
    div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    gaussianCondMutualInfo_eq_zero_iff_schur_offdiag_zero (posDef_causationFeatureSubcov hR i m)]

/-! ### 3. Known-drift conditioning (`RHS_Model`) -/

/-- Conditioning index type `(F \ {f_m}) ⊕ Fin q` when a known `q`-dimensional drift vector `Q(a)`
is conditioned upon alongside `F \ {f_m}` (`C_{f_m → adot_i | ([F \ f_m], Q)}`). -/
abbrev KnownDriftRestIdx (M q : ℕ) (m : Fin M) : Type :=
  LibraryRestIdx M m ⊕ Fin q

/-- Injection embedding `(KnownDriftRestIdx M q m) ⊕ (Unit ⊕ Unit)` into the ambient
`(Fin M ⊕ Fin q) ⊕ Fin n` covariance index space of `(F, Q, adot)`. -/
def knownDriftJointEmbed {n M : ℕ} (q : ℕ) (i : Fin n) (m : Fin M) :
    KnownDriftRestIdx M q m ⊕ (Unit ⊕ Unit) → (Fin M ⊕ Fin q) ⊕ Fin n
  | Sum.inl (Sum.inl k) => Sum.inl (Sum.inl k.1)
  | Sum.inl (Sum.inr r) => Sum.inl (Sum.inr r)
  | Sum.inr (Sum.inl ()) => Sum.inl (Sum.inl m)
  | Sum.inr (Sum.inr ()) => Sum.inr i

/-- `knownDriftJointEmbed q i m` is injective. -/
theorem knownDriftJointEmbed_injective {n M : ℕ} (q : ℕ) (i : Fin n) (m : Fin M) :
    Function.Injective (knownDriftJointEmbed q i m) := by
  intro u v huv
  rcases u with (k | r) | (⟨⟩ | ⟨⟩) <;> rcases v with (l | s) | (⟨⟩ | ⟨⟩)
  · simp only [knownDriftJointEmbed, Sum.inl.injEq] at huv
    exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext huv)
  · simp [knownDriftJointEmbed] at huv
  · simp only [knownDriftJointEmbed, Sum.inl.injEq] at huv
    exact False.elim (k.2 huv)
  · simp [knownDriftJointEmbed] at huv
  · simp [knownDriftJointEmbed] at huv
  · simp only [knownDriftJointEmbed, Sum.inl.injEq, Sum.inr.injEq] at huv
    exact congrArg (Sum.inl ∘ Sum.inr) huv
  · simp [knownDriftJointEmbed] at huv
  · simp [knownDriftJointEmbed] at huv
  · simp only [knownDriftJointEmbed, Sum.inl.injEq] at huv
    exact False.elim (l.2 huv.symm)
  · simp [knownDriftJointEmbed] at huv
  · rfl
  · simp [knownDriftJointEmbed] at huv
  · simp [knownDriftJointEmbed] at huv
  · simp [knownDriftJointEmbed] at huv
  · simp [knownDriftJointEmbed] at huv
  · rfl

/-- Joint covariance submatrix of `(([F \ f_m], Q), (f_m, adot_i))` extracted from an ambient
`((F, Q), adot)` covariance matrix `RQ`. -/
def knownDriftFeatureSubcov {n M q : ℕ}
    (RQ : Matrix ((Fin M ⊕ Fin q) ⊕ Fin n) ((Fin M ⊕ Fin q) ⊕ Fin n) ℝ)
    (i : Fin n) (m : Fin M) :
    Matrix (KnownDriftRestIdx M q m ⊕ (Unit ⊕ Unit))
      (KnownDriftRestIdx M q m ⊕ (Unit ⊕ Unit)) ℝ :=
  RQ.submatrix (knownDriftJointEmbed q i m) (knownDriftJointEmbed q i m)

/-- Base-`b` `n × M` causation entropy matrix `C_{f_m → adot_i | ([F \ f_m], Q)}` conditioned on
both the complementary library terms `F \ {f_m}` and a known parameter-free drift `Q`. -/
noncomputable def romCausationEntropyWithKnown {n M q : ℕ} (b : ℝ)
    (RQ : Matrix ((Fin M ⊕ Fin q) ⊕ Fin n) ((Fin M ⊕ Fin q) ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin M) ℝ :=
  fun i m ↦ gaussianCondMutualInfoBase b (knownDriftFeatureSubcov RQ i m)

/-- Definitional unfolding of `romCausationEntropyWithKnown`. -/
theorem romCausationEntropyWithKnown_def {n M q : ℕ} (b : ℝ)
    (RQ : Matrix ((Fin M ⊕ Fin q) ⊕ Fin n) ((Fin M ⊕ Fin q) ⊕ Fin n) ℝ) :
    romCausationEntropyWithKnown b RQ =
      fun i m ↦ gaussianCondMutualInfoBase b (knownDriftFeatureSubcov RQ i m) := rfl

/-- Nonnegativity of `romCausationEntropyWithKnown b RQ` for every base `b > 1` and
positive-definite joint `((F, Q), adot)` covariance `RQ`. -/
theorem romCausationEntropyWithKnown_nonneg {n M q : ℕ} {b : ℝ} (hb : 1 < b)
    {RQ : Matrix ((Fin M ⊕ Fin q) ⊕ Fin n) ((Fin M ⊕ Fin q) ⊕ Fin n) ℝ} (hR : RQ.PosDef)
    (i : Fin n) (m : Fin M) :
    0 ≤ romCausationEntropyWithKnown b RQ i m := by
  rw [romCausationEntropyWithKnown_def]
  dsimp only
  rw [gaussianCondMutualInfoBase_def]
  exact div_nonneg
    (gaussianCondMutualInfo_nonneg (hR.submatrix (knownDriftJointEmbed_injective q i m)))
    (Real.log_pos hb).le

/-! ### 4. Cutoff thresholding into `ActiveTerm` and sparsity hierarchy -/

/-- Per-equation thresholded ROM support `S_i(τ) = {m ∈ Fin M | τ i < C i m}`, retaining candidate
functions whose causation entropy strictly exceeds the equation-specific threshold `τ i`. -/
noncomputable def thresholdSupport {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : Fin n → ℝ) (i : Fin n) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ τ i < C i m

/-- Definitional unfolding of `thresholdSupport`. -/
theorem thresholdSupport_def {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : Fin n → ℝ) (i : Fin n) :
    thresholdSupport C τ i = Finset.univ.filter fun m ↦ τ i < C i m := rfl

@[simp, grind =]
theorem mem_thresholdSupport_iff {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : Fin n → ℝ) (i : Fin n) (m : Fin M) :
    m ∈ thresholdSupport C τ i ↔ τ i < C i m := by
  simp [thresholdSupport_def]

/-- Uniform-cutoff ROM support `S_i(τ) = {m ∈ Fin M | τ < C i m}` using a single global cutoff `τ`
across all `n` equations. -/
noncomputable def uniformThresholdSupport {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : ℝ) (i : Fin n) : Finset (Fin M) :=
  thresholdSupport C (fun _ ↦ τ) i

/-- Definitional unfolding of `uniformThresholdSupport`. -/
theorem uniformThresholdSupport_def {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : ℝ) (i : Fin n) :
    uniformThresholdSupport C τ i = thresholdSupport C (fun _ ↦ τ) i := rfl

@[simp, grind =]
theorem mem_uniformThresholdSupport_iff {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : ℝ) (i : Fin n) (m : Fin M) :
    m ∈ uniformThresholdSupport C τ i ↔ τ < C i m := by
  simp [uniformThresholdSupport_def]

/-- Increasing the per-equation cutoff thresholds `τ₁ ≤ τ₂` monotonically shrinks the active
feature support in every equation. -/
theorem thresholdSupport_antitone {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    {τ₁ τ₂ : Fin n → ℝ} (hτ : τ₁ ≤ τ₂) (i : Fin n) :
    thresholdSupport C τ₂ i ⊆ thresholdSupport C τ₁ i := by
  intro m hm
  rw [mem_thresholdSupport_iff] at hm ⊢
  exact lt_of_le_of_lt (hτ i) hm

/-- **Sparsity hierarchy monotonicity**: raising the cutoff threshold `τ₁ ≤ τ₂` monotonically
decreases the total number of active ROM parameters entering `romDesignMatrix`. -/
theorem card_activeTerm_threshold_antitone {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    {τ₁ τ₂ : Fin n → ℝ} (hτ : τ₁ ≤ τ₂) :
    Fintype.card (ActiveTerm (thresholdSupport C τ₂)) ≤
      Fintype.card (ActiveTerm (thresholdSupport C τ₁)) := by
  rw [card_activeTerm_eq_sum, card_activeTerm_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.card_le_card (thresholdSupport_antitone C hτ i)

/-- **Unit-scaling invariance of thresholded ROM model structure**: multiplying the causation
entropy matrix by any positive conversion factor `c > 0` (such as `log₂(e)` when converting from
nats to bits) and scaling the threshold by `c` produces the exact same `ActiveTerm` sparsity
support. -/
theorem thresholdSupport_invariant_of_pos_scale {n M : ℕ} (C : Matrix (Fin n) (Fin M) ℝ)
    (τ : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    thresholdSupport (c • C) (fun i ↦ c * τ i) = thresholdSupport C τ := by
  ext i m
  simp only [mem_thresholdSupport_iff, Matrix.smul_apply, smul_eq_mul]
  exact mul_lt_mul_iff_right₀ hc

/-- Specialization of unit invariance to `romCausationEntropyBit` versus `romCausationEntropyNat`:
thresholding in bits at `log₂(e) * τ` selects the identical ROM support as thresholding in nats
at `τ`. -/
theorem uniformThresholdSupport_bit_eq_nat {n M : ℕ}
    (R : Matrix (Fin M ⊕ Fin n) (Fin M ⊕ Fin n) ℝ) (τ : ℝ) :
    uniformThresholdSupport (romCausationEntropyBit R) (Real.logb 2 (Real.exp 1) * τ) =
      uniformThresholdSupport (romCausationEntropyNat R) τ := by
  have hc : 0 < Real.logb 2 (Real.exp 1) := by
    simp only [Real.logb, Real.log_exp]
    exact one_div_pos.mpr (Real.log_pos one_lt_two)
  ext i m
  rw [romCausationEntropyBit_eq_logb_exp_mul_nat]
  have h := congrFun (thresholdSupport_invariant_of_pos_scale
    (romCausationEntropyNat R) (fun _ ↦ τ) hc) i
  simpa [uniformThresholdSupport_def] using congrArg (fun s ↦ m ∈ s) h

/-! ### 5. Exact KSE benchmark dimensions and sparsity ratios (`Sec_ROM_eigenbasis`) -/

/-- In the 20-dimensional (`N = 10`) KSE benchmark, the linear-plus-quadratic feature library
`Dynamics.KSE.QuadLibIdx (2 * 10)` has `M = 230` candidate functions. -/
theorem ksePaperLibrarySize_eq :
    Fintype.card (Dynamics.KSE.QuadLibIdx (2 * 10)) = 230 :=
  Dynamics.KSE.card_quadLibIdx_20

/-- The causation entropy matrix for the 20-dimensional KSE benchmark has `20 × 230 = 4600`
entries, of which exactly `295` are nonzero in the true Fourier-Galerkin system. -/
theorem ksePaperMatrixEntries_eq :
    Fintype.card (Fin 2 × Fin 10) * Fintype.card (Dynamics.KSE.QuadLibIdx (2 * 10)) = 4600 ∧
      Nat.card {x : (Fin 2 × Fin 10) × Dynamics.KSE.QuadLibIdx (2 * 10) //
          Dynamics.KSE.kseGalerkinLibCoeff Dynamics.KSE.paperKSEParams 10 x.1 x.2 ≠ 0} = 295 := by
  refine ⟨?_, Dynamics.KSE.card_support_kseGalerkinLibCoeff_paper⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ksePaperLibrarySize_eq]

/-- Exact KSE benchmark mismatch ratio and `90%`-sparsity active parameter count expressed directly
on `Dynamics.KSE.kseGalerkinLibCoeff`, `Dynamics.KSE.QuadLibIdx`, and `Dynamics.ROM.ActiveTerm`:
retaining `283` of the nonzero Fourier-Galerkin terms leaves mismatch fraction `3 / 1150`
(within `10⁻⁵` of `0.0026`) out of all equation-feature pairs, and any `20`-equation support `S`
retaining `10%` of the `QuadLibIdx 20` library per equation yields
`Fintype.card (ActiveTerm S) = 460`. -/
theorem ksePaperMismatchRate_eq
    (S : Fin 20 → Finset (Fin (Fintype.card (Dynamics.KSE.QuadLibIdx 20))))
    (hS : ∀ i : Fin 20,
      (S i).card = Fintype.card (Dynamics.KSE.QuadLibIdx 20) -
        Fintype.card (Dynamics.KSE.QuadLibIdx 20) * 90 / 100) :
    let trueTerms := Nat.card {x : (Fin 2 × Fin 10) × Dynamics.KSE.QuadLibIdx (2 * 10) //
        Dynamics.KSE.kseGalerkinLibCoeff Dynamics.KSE.paperKSEParams 10 x.1 x.2 ≠ 0}
    let totalPairs :=
      Fintype.card (Fin 2 × Fin 10) * Fintype.card (Dynamics.KSE.QuadLibIdx (2 * 10))
    (((trueTerms : ℝ) - 283) / (totalPairs : ℝ) = 3 / 1150) ∧
      abs (((trueTerms : ℝ) - 283) / (totalPairs : ℝ) - 0.0026) < 1 / 100000 ∧
      Fintype.card (ActiveTerm S) = 460 := by
  obtain ⟨htot, htrue⟩ := ksePaperMatrixEntries_eq
  dsimp only
  rw [htrue, htot, card_activeTerm_eq_sum]
  have hrow : ∀ i : Fin 20, (S i).card = 23 := fun i ↦ by
    rw [hS i, Dynamics.KSE.card_quadLibIdx_20]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨by norm_num, by norm_num, by decide⟩

end Dynamics.ROM

end
