module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Papers.arxiv_2401_04196.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.IsolatedSpectrum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Symmetric-Conjugate Matrix Splitting and Effective Generators

Evolution operator theory and effective-generator parity analysis for symmetric-conjugate
complex-coefficient operator splitting methods applied to linear evolution equations
$u'(t) = (A + B) u(t)$ governed by real symmetric matrices $A, B \in \mathbb{R}^{M \times M}$,
formalizing the first half of Section 3 of Blanes, Casas, González, and Thalhammer
(`arXiv:2401.04196v1`).

## Main declarations

- **Exact and numerical matrix evolution operators**:
  - `exactRealMatOp`, `exactRealMatOp_pow`, `exactRealMatOp_isSymm`, `exactRealMatOp_posDef`,
    `exactRealMatOp_map_ofReal`.
  - `SplittingScheme.matStepOp`, `SplittingScheme.exists_gram_matStepOp`,
    `SplittingScheme.matStepOp_isHermitian`, `SplittingScheme.matStepOp_posDef`.
  - `exists_isSymmetric_not_isHermitian_matStepOp`: concrete witness of a consistent
    palindromically symmetric complex scheme with positive real parts whose step operator on real
    symmetric matrices fails to be Hermitian and admits no Hermitian effective generator.
- **Effective generator, real symmetric/skew-symmetric decomposition, and parity order laws**:
  - `SplittingScheme.omegaOp`, `SplittingScheme.effectiveGenerator`,
    `SplittingScheme.effectiveSymmError`, `SplittingScheme.effectiveSkewError`.
  - `SplittingScheme.exp_omegaOp`, `SplittingScheme.exp_smul_effectiveGenerator`,
    `SplittingScheme.omegaOp_isHermitian`, `SplittingScheme.effectiveGenerator_isHermitian`,
    `SplittingScheme.map_star_matStepOp_neg`, `SplittingScheme.map_star_omegaOp_neg`,
    `SplittingScheme.map_star_effectiveGenerator_neg`.
  - `SplittingScheme.effectiveGenerator_decomp`, `SplittingScheme.effectiveSymmError_isSymm`,
    `SplittingScheme.effectiveSkewError_transpose`, `SplittingScheme.effectiveSymmError_neg`,
    `SplittingScheme.effectiveSkewError_neg`.
  - `SplittingScheme.analyticAt_omegaOp`, `SplittingScheme.analyticAt_effectiveGenerator`,
    `SplittingScheme.hasClassicalOrderOn_iff_effectiveGenerator_isBigO`,
    `SplittingScheme.effectiveSymmError_and_skewError_isBigO_of_even`,
    `SplittingScheme.effectiveSymmError_and_skewError_isBigO_of_odd`.

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`, Section 3):
  - Real symmetric ODE matrix setting and evolution operators `\label{eq:CACB}`,
    `\label{eq:HSelfAdjoint}` (lines 550–643):
    `exactRealMatOp`, `exactRealMatOp_isSymm`, `exactRealMatOp_posDef`,
    `exactRealMatOp_map_ofReal`, `SplittingScheme.matStepOp`,
    `SplittingScheme.exists_gram_matStepOp`, `SplittingScheme.matStepOp_isHermitian`,
    `SplittingScheme.matStepOp_posDef`, `exists_isSymmetric_not_isHermitian_matStepOp`.
  - Effective generator, real symmetric/skew-symmetric decomposition, and local parity order laws
    `\label{eq:OmegaH}`, `\label{eq:HSymmetric}` (lines 595–685):
    `SplittingScheme.omegaOp`, `SplittingScheme.effectiveGenerator`,
    `SplittingScheme.effectiveSymmError`, `SplittingScheme.effectiveSkewError`,
    `SplittingScheme.exp_omegaOp`, `SplittingScheme.exp_smul_effectiveGenerator`,
    `SplittingScheme.effectiveGenerator_isHermitian`, `SplittingScheme.effectiveGenerator_decomp`,
    `SplittingScheme.analyticAt_effectiveGenerator`,
    `SplittingScheme.hasClassicalOrderOn_iff_effectiveGenerator_isBigO`,
    `SplittingScheme.effectiveSymmError_and_skewError_isBigO_of_even`,
    `SplittingScheme.effectiveSymmError_and_skewError_isBigO_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology BigOperators ContDiff
open Asymptotics Filter

namespace Papers.arxiv_2401_04196

/-! ### 1. Exact and Symmetric-Conjugate Matrix Evolution Operators -/

section RealMatrixBasic

private lemma isHermitian_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal).IsHermitian := by ext i j; simp [← hM.apply j i]

private lemma transpose_map_ofReal {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal)ᵀ = M.map Complex.ofReal := by ext i j; simp [← hM.apply j i]

private lemma map_ofReal_exp {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    (NormedSpace.exp X).map Complex.ofReal = NormedSpace.exp (X.map Complex.ofReal) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hcont : Continuous (RingHom.mapMatrix (m := n) Complex.ofRealHom) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  exact NormedSpace.map_exp (RingHom.mapMatrix (m := n) Complex.ofRealHom) hcont X

private lemma map_star_exp {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    (NormedSpace.exp X).map star = NormedSpace.exp (X.map star) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hcont : Continuous (RingHom.mapMatrix (m := n) (starRingEnd ℂ)) :=
    continuous_matrix fun i j ↦ continuous_star.comp (continuous_apply_apply i j)
  exact NormedSpace.map_exp (RingHom.mapMatrix (m := n) (starRingEnd ℂ)) hcont X

end RealMatrixBasic

section ExactRealMatOp
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact real matrix evolution operator $\mathcal{E}_h = \exp(h (A + B)) \in \mathbb{R}^{n \times
n}$ for the linear ODE system $u'(t) = (A + B) u(t)$. -/
noncomputable def exactRealMatOp (A B : Matrix n n ℝ) (h : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (h • (A + B))

lemma exactRealMatOp_def (A B : Matrix n n ℝ) (h : ℝ) :
    exactRealMatOp A B h = NormedSpace.exp (h • (A + B)) := rfl

@[simp, grind =] lemma exactRealMatOp_zero (A B : Matrix n n ℝ) :
    exactRealMatOp A B 0 = 1 := by simp [exactRealMatOp_def]

/-- Multi-step semigroup law $(\mathcal{E}_h)^k = \mathcal{E}_{k h}$ for `exactRealMatOp`. -/
theorem exactRealMatOp_pow (A B : Matrix n n ℝ) (h : ℝ) (k : ℕ) :
    (exactRealMatOp A B h) ^ k = exactRealMatOp A B ((k : ℝ) * h) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  rw [exactRealMatOp_def, exactRealMatOp_def, ← NormedSpace.exp_nsmul]
  congr 1; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- For real symmetric matrices $A, B$, the exact evolution matrix $\mathcal{E}_h$ is symmetric for
every $h \in \mathbb{R}$. -/
theorem exactRealMatOp_isSymm {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (exactRealMatOp A B h).IsSymm := by
  rw [exactRealMatOp_def]; exact ((hA.add hB).smul h).exp

/-- For real symmetric matrices $A, B$, the exact evolution matrix $\mathcal{E}_h$ is strictly
positive definite for every $h \in \mathbb{R}$. -/
theorem exactRealMatOp_posDef {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (exactRealMatOp A B h).PosDef := by
  rw [exactRealMatOp_def]
  exact (Matrix.isHermitian_iff_isSymm.mpr ((hA.add hB).smul h)).posDef_exp

/-- Complexifying `exactRealMatOp` yields `exactStepOp` on the complexified matrices. -/
theorem exactRealMatOp_map_ofReal (A B : Matrix n n ℝ) (h : ℝ) :
    (exactRealMatOp A B h).map Complex.ofReal =
      exactStepOp (A.map Complex.ofReal) (B.map Complex.ofReal) h := by
  rw [exactRealMatOp_def, exactStepOp_def, exactComplexStepOp_def, map_ofReal_exp]
  congr 1; ext i j; simp [mul_add]

end ExactRealMatOp

namespace SplittingScheme

section MatStepOp
variable {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex matrix step evolution operator $\mathcal{S}_h \in \mathbb{C}^{n \times n}$ associated
with an $s$-stage splitting scheme applied to real matrices $A, B \in \mathbb{R}^{n \times n}$. -/
noncomputable def matStepOp (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    Matrix n n ℂ :=
  S.stepOp (A.map Complex.ofReal) (B.map Complex.ofReal) h

lemma matStepOp_def (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    S.matStepOp A B h = S.stepOp (A.map Complex.ofReal) (B.map Complex.ofReal) h := rfl

@[simp, grind =] lemma matStepOp_zero (S : SplittingScheme s) (A B : Matrix n n ℝ) :
    S.matStepOp A B 0 = 1 := by simp [matStepOp_def]

private noncomputable def stageRangeProd (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ)
    (l : ℕ) : (u : ℕ) → u ≤ s → Matrix n n ℂ
  | 0, _ => 1
  | m + 1, hm => if m < l then 1 else
      NormedSpace.exp ((S.b ⟨m, hm⟩ * (h : ℂ)) • B.map Complex.ofReal) *
        NormedSpace.exp ((S.a ⟨m, hm⟩ * (h : ℂ)) • A.map Complex.ofReal) *
        S.stageRangeProd A B h l m (Nat.le_of_succ_le hm)

private lemma stageRangeProd_congr (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ)
    {l₁ l₂ u₁ u₂ : ℕ} (hl : l₁ = l₂) (hu : u₁ = u₂) (hu₁ : u₁ ≤ s) (hu₂ : u₂ ≤ s) :
    S.stageRangeProd A B h l₁ u₁ hu₁ = S.stageRangeProd A B h l₂ u₂ hu₂ := by
  subst hl; subst hu; rfl

private lemma stageRangeProd_eq_one (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ)
    {l u : ℕ} (hlu : u ≤ l) (hu : u ≤ s) : S.stageRangeProd A B h l u hu = 1 := by
  cases u with
  | zero => rfl
  | succ m =>
    have hlt : m < l := by omega
    change (if m < l then 1 else _) = 1; simp [hlt]

private lemma stageRangeProd_succ_of_le (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ)
    {l m : ℕ} (hlm : l ≤ m) (hm : m + 1 ≤ s) :
    S.stageRangeProd A B h l (m + 1) hm =
      NormedSpace.exp ((S.b ⟨m, hm⟩ * (h : ℂ)) • B.map Complex.ofReal) *
        NormedSpace.exp ((S.a ⟨m, hm⟩ * (h : ℂ)) • A.map Complex.ofReal) *
        S.stageRangeProd A B h l m (Nat.le_of_succ_le hm) := by
  have hnlt : ¬ m < l := by omega
  change (if m < l then _ else _) = _; simp [hnlt]

private lemma stageRangeProd_zero_eq_stagePrefixOp (S : SplittingScheme s) (A B : Matrix n n ℝ)
    (h : ℝ) (k : ℕ) (hk : k ≤ s) :
    S.stageRangeProd A B h 0 k hk =
      S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) k hk := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [stageRangeProd_succ_of_le S A B h (Nat.zero_le m) hk, stagePrefixOp_succ,
      ih (Nat.le_of_succ_le hk)]

private lemma stageRangeProd_split (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ)
    {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u) (hu : u ≤ s) :
    S.stageRangeProd A B h l u hu =
      S.stageRangeProd A B h m u hu * S.stageRangeProd A B h l m (hmu.trans hu) := by
  induction u with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; change (1 : Matrix n n ℂ) = 1 * 1; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hmu with rfl | hmk
    · rw [stageRangeProd_eq_one S A B h le_rfl hu, one_mul]
    · have hk_le : m ≤ k := by omega
      rw [stageRangeProd_succ_of_le S A B h (by omega) hu,
        stageRangeProd_succ_of_le S A B h hk_le hu, ih hk_le (Nat.le_of_succ_le hu)]
      simp only [mul_assoc]

private lemma stageRangeProd_isUnit (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ)
    (l u : ℕ) (hu : u ≤ s) : IsUnit (S.stageRangeProd A B h l u hu) := by
  induction u with
  | zero => simp [stageRangeProd]
  | succ m ih =>
    by_cases hlt : m < l
    · simp [stageRangeProd, hlt]
    · rw [stageRangeProd_succ_of_le S A B h (by omega) hu]
      exact ((Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _)).mul (ih (Nat.le_of_succ_le hu))

private lemma conjTranspose_exp_mul_ofReal {M : Matrix n n ℝ} (hM : M.IsSymm) (c : ℂ) (h : ℝ) :
    (NormedSpace.exp ((c * (h : ℂ)) • M.map Complex.ofReal))ᴴ =
      NormedSpace.exp ((star c * (h : ℂ)) • M.map Complex.ofReal) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, (isHermitian_map_ofReal hM).eq]; simp

private lemma exp_half_conjTranspose_mul_self {M : Matrix n n ℝ} (hM : M.IsSymm) {c : ℂ}
    (hc : star c = c) (h : ℝ) :
    (NormedSpace.exp (((c / 2) * (h : ℂ)) • M.map Complex.ofReal))ᴴ *
        NormedSpace.exp (((c / 2) * (h : ℂ)) • M.map Complex.ofReal) =
      NormedSpace.exp ((c * (h : ℂ)) • M.map Complex.ofReal) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hhalf : star (c / 2) = c / 2 := by simp [hc]
  rw [conjTranspose_exp_mul_ofReal hM (c / 2) h, hhalf,
    ← NormedSpace.exp_add_smul (M.map Complex.ofReal)]
  congr 2; ring

private lemma stageRangeProd_reflect (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    S.stageRangeProd A B h (s - k) s le_rfl = (S.stageRangeProd A B h 0 k hks)ᴴ *
      NormedSpace.exp ((S.a ⟨s - k, by omega⟩ * (h : ℂ)) • A.map Complex.ofReal) := by
  obtain ⟨hs0, ha0, ha_sym, hb_sym⟩ := isSymmetricConjugate_iff S |>.mp hS
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk1
  induction m with
  | zero =>
    have hlhs : S.stageRangeProd A B h (s - 1) s le_rfl =
        NormedSpace.exp ((S.b ⟨s - 1, by omega⟩ * (h : ℂ)) • B.map Complex.ofReal) *
          NormedSpace.exp ((S.a ⟨s - 1, by omega⟩ * (h : ℂ)) • A.map Complex.ofReal) := by
      rcases s with _ | s'
      · omega
      · simp only [Nat.add_sub_cancel]
        rw [stageRangeProd_succ_of_le S A B h le_rfl le_rfl, stageRangeProd_eq_one S A B h le_rfl,
          mul_one]
    have hrhs : S.stageRangeProd A B h 0 1 hks =
        NormedSpace.exp ((S.b ⟨0, hs0⟩ * (h : ℂ)) • B.map Complex.ofReal) := by
      rw [stageRangeProd_succ_of_le S A B h le_rfl hks, stageRangeProd_eq_one S A B h le_rfl,
        ha0 hs0, zero_mul, zero_smul, NormedSpace.exp_zero, mul_one, mul_one]
    have hb0 := hb_sym ⟨0, hs0⟩; simp only [Nat.sub_zero] at hb0
    rw [hlhs, hrhs, conjTranspose_exp_mul_ofReal hB _ h, ← hb0]
  | succ m ih =>
    have hm_le : m + 1 ≤ s := by omega
    have ih_m := ih (Nat.succ_pos m) hm_le
    have hsplit_l := stageRangeProd_split S A B h (l := s - (m + 2)) (m := s - (m + 1)) (u := s)
      (by omega) (by omega) le_rfl
    let q := s - (m + 2)
    have hq_succ : s - (m + 1) = q + 1 := by dsimp [q]; omega
    have hstep_l : S.stageRangeProd A B h (s - (m + 2)) (s - (m + 1)) (by omega) =
        NormedSpace.exp ((S.b ⟨q, by omega⟩ * (h : ℂ)) • B.map Complex.ofReal) *
          NormedSpace.exp ((S.a ⟨q, by omega⟩ * (h : ℂ)) • A.map Complex.ofReal) := by
      rw [stageRangeProd_congr S A B h (rfl : s - (m + 2) = q) hq_succ _ (by omega),
        stageRangeProd_succ_of_le S A B h le_rfl (by omega),
        stageRangeProd_eq_one S A B h le_rfl, mul_one]
    have hstep_r : S.stageRangeProd A B h 0 (m + 2) hks =
        NormedSpace.exp ((S.b ⟨m + 1, hks⟩ * (h : ℂ)) • B.map Complex.ofReal) *
          NormedSpace.exp ((S.a ⟨m + 1, hks⟩ * (h : ℂ)) • A.map Complex.ofReal) *
          S.stageRangeProd A B h 0 (m + 1) hm_le := by
      rw [stageRangeProd_succ_of_le S A B h (Nat.zero_le _) hks]
    have ha_m := ha_sym ⟨m + 1, hks⟩ (Nat.succ_pos m)
    have hb_m := hb_sym ⟨m + 1, hks⟩
    have hb_idx : (⟨s - 1 - (m + 1), by omega⟩ : Fin s) = ⟨q, by omega⟩ := by
      ext; dsimp [q]; omega
    rw [hb_idx] at hb_m
    rw [hsplit_l, ih_m, hstep_l, hstep_r, ha_m, hb_m]
    simp only [q, Matrix.conjTranspose_mul, conjTranspose_exp_mul_ofReal hA,
      conjTranspose_exp_mul_ofReal hB, mul_assoc]

/-- Every symmetric-conjugate splitting scheme applied to real symmetric matrices $A, B$ admits an
invertible Cholesky-type factorization $\mathcal{S}_h = W^{\mathsf{H}} W$ for every step size
$h \in \mathbb{R}$. -/
theorem exists_gram_matStepOp (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    ∃ W : Matrix n n ℂ, IsUnit W ∧ S.matStepOp A B h = Wᴴ * W := by
  obtain ⟨hs0, ha0, ha_sym, hb_sym⟩ := isSymmetricConjugate_iff S |>.mp hS
  have hmat : S.matStepOp A B h = S.stageRangeProd A B h 0 s le_rfl := by
    rw [matStepOp_def, stepOp_def, complexStepOp_def, stageRangeProd_zero_eq_stagePrefixOp]
  rcases Nat.even_or_odd' s with ⟨r, rfl | rfl⟩
  · have hr : 0 < r := by omega
    have hmid_a : star (S.a ⟨r, by omega⟩) = S.a ⟨r, by omega⟩ := by
      have h1 := ha_sym ⟨r, by omega⟩ hr
      have hidx : (⟨2 * r - r, by omega⟩ : Fin (2 * r)) = ⟨r, by omega⟩ := by ext; dsimp; omega
      rw [hidx] at h1; exact h1.symm
    let E_half := NormedSpace.exp (((S.a ⟨r, by omega⟩ / 2) * (h : ℂ)) • A.map Complex.ofReal)
    let P_half := S.stageRangeProd A B h 0 r (by omega)
    refine ⟨E_half * P_half, (Matrix.isUnit_exp _).mul (stageRangeProd_isUnit S A B h 0 r _), ?_⟩
    rw [hmat, stageRangeProd_split S A B h (Nat.zero_le r) (by omega) le_rfl]
    have hrefl := stageRangeProd_reflect S hS hA hB h hr (by omega : r ≤ 2 * r)
    have hidx : (⟨2 * r - r, by omega⟩ : Fin (2 * r)) = ⟨r, by omega⟩ := by ext; dsimp; omega
    have htop : S.stageRangeProd A B h r (2 * r) le_rfl =
        P_halfᴴ * NormedSpace.exp ((S.a ⟨r, by omega⟩ * (h : ℂ)) • A.map Complex.ofReal) := by
      rw [stageRangeProd_congr S A B h (by omega : r = 2 * r - r) rfl le_rfl le_rfl, hrefl, hidx]
    simp only [Matrix.conjTranspose_mul]
    rw [htop, ← exp_half_conjTranspose_mul_self hA hmid_a h]
    simp only [E_half, P_half, mul_assoc]
  · have hmid_b : star (S.b ⟨r, by omega⟩) = S.b ⟨r, by omega⟩ := by
      have h1 := hb_sym ⟨r, by omega⟩
      have hidx : (⟨2 * r + 1 - 1 - r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx] at h1; exact h1.symm
    let EB_half := NormedSpace.exp (((S.b ⟨r, by omega⟩ / 2) * (h : ℂ)) • B.map Complex.ofReal)
    let EA_r := NormedSpace.exp ((S.a ⟨r, by omega⟩ * (h : ℂ)) • A.map Complex.ofReal)
    let P_half := S.stageRangeProd A B h 0 r (by omega)
    refine ⟨EB_half * (EA_r * P_half),
      (Matrix.isUnit_exp _).mul ((Matrix.isUnit_exp _).mul (stageRangeProd_isUnit S A B h 0 r _)),
      ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hp0 : P_half = 1 := rfl
      have ha0_eq : S.a ⟨0, hs0⟩ = 0 := ha0 hs0
      have hfin0 : (0 : Fin (2 * 0 + 1)) = ⟨0, hs0⟩ := rfl
      have hfin2 : (⟨2 * 0, by omega⟩ : Fin (2 * 0 + 1)) = ⟨0, hs0⟩ := rfl
      have hea0 : EA_r = 1 := by
        dsimp [EA_r]; rw [hfin0, ha0_eq, zero_mul, zero_smul, NormedSpace.exp_zero]
      rw [hmat, stageRangeProd_succ_of_le S A B h le_rfl le_rfl,
        stageRangeProd_eq_one S A B h le_rfl, hp0, hea0, hfin2, ha0_eq]
      simp only [zero_mul, zero_smul, NormedSpace.exp_zero, mul_one]
      have hidx_b : (⟨2 * 0, by omega⟩ : Fin (2 * 0 + 1)) = ⟨0, hs0⟩ := rfl
      rw [hidx_b]
      simp only [EB_half]
      exact (exp_half_conjTranspose_mul_self hB hmid_b h).symm
    · rw [hmat, stageRangeProd_split S A B h (Nat.zero_le (r + 1)) (by omega) le_rfl,
        stageRangeProd_succ_of_le S A B h (Nat.zero_le r) (by omega)]
      have hrefl := stageRangeProd_reflect S hS hA hB h hr (by omega : r ≤ 2 * r + 1)
      have ha_r := ha_sym ⟨r, by omega⟩ hr
      have htop : S.stageRangeProd A B h (r + 1) (2 * r + 1) le_rfl = (EA_r * P_half)ᴴ := by
        rw [stageRangeProd_congr S A B h (by omega : r + 1 = 2 * r + 1 - r) rfl le_rfl le_rfl,
          hrefl, ha_r, ← conjTranspose_exp_mul_ofReal hA, ← Matrix.conjTranspose_mul]
      rw [htop, ← exp_half_conjTranspose_mul_self hB hmid_b h]
      simp only [Matrix.conjTranspose_mul, mul_assoc, EB_half, EA_r, P_half]

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$, the numerical
evolution matrix $\mathcal{S}_h$ is Hermitian for every $h \in \mathbb{R}$. -/
theorem matStepOp_isHermitian (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.matStepOp A B h).IsHermitian := by
  obtain ⟨W, _, hW⟩ := S.exists_gram_matStepOp hS hA hB h
  rw [hW]; exact Matrix.isHermitian_conjTranspose_mul_self W

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$, the numerical
evolution matrix $\mathcal{S}_h$ is strictly positive definite for every $h \in \mathbb{R}$. -/
theorem matStepOp_posDef (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.matStepOp A B h).PosDef := by
  obtain ⟨W, hW_unit, hW⟩ := S.exists_gram_matStepOp hS hA hB h
  rw [hW]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_conjTranspose_mul_self W) fun x hx ↦ ?_
  have hWx : W *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    obtain ⟨u, rfl⟩ := hW_unit
    have hmul := congr_arg (fun v ↦ (u⁻¹ : Matrix n n ℂ) *ᵥ v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mulVec_zero] using hmul
  have hquad : star x ⬝ᵥ ((Wᴴ * W) *ᵥ x) = star (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [hquad]
  exact (Matrix.PosDef.one.dotProduct_mulVec_pos hWx).trans_eq (by simp)

end MatStepOp
end SplittingScheme

section SymmetricCounterexample

open scoped Nat in
private lemma exp_smul_idempotent_mat {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  have hpow : ∀ k : ℕ, (c • P) ^ (k + 1) = (c ^ (k + 1)) • P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hsumP := NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • P)
  have hsumC := NormedSpace.expSeries_summable' (𝕂 := ℂ) c
  have hsumC_shift : Summable (fun k : ℕ ↦ ((k + 1)!⁻¹ : ℂ) * c ^ (k + 1)) := by
    simpa [smul_eq_mul] using (summable_nat_add_iff 1).mpr hsumC
  have hexpC : ∑' k : ℕ, ((k + 1)!⁻¹ : ℂ) * c ^ (k + 1) = Complex.exp c - 1 := by
    have h0 := hsumC.tsum_eq_zero_add
    rw [← congr_fun (NormedSpace.exp_eq_tsum ℂ) c, ← Complex.exp_eq_exp_ℂ] at h0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, smul_eq_mul, mul_one] at h0
    linear_combination -h0
  rw [congr_fun (NormedSpace.exp_eq_tsum ℂ) (c • P), hsumP.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  congr 1
  rw [show (fun k : ℕ ↦ ((k + 1)!⁻¹ : ℂ) • (c • P) ^ (k + 1)) =
      fun k : ℕ ↦ (((k + 1)!⁻¹ : ℂ) * c ^ (k + 1)) • P by ext k; rw [hpow k, smul_smul]]
  simpa [hexpC] using (((ContinuousLinearMap.id ℂ ℂ).smulRight P).map_tsum hsumC_shift).symm

/-- Palindromic complex symmetry (`SplittingScheme.IsSymmetric`), even together with consistency
and strictly positive stage real parts (`HasPositiveRealParts`), does not preserve self-adjointness
of the matrix step operator $\mathcal{S}_h$ on real symmetric matrices and therefore admits no
Hermitian effective generator $H_h$ with $\exp(h H_h) = \mathcal{S}_h$. -/
theorem exists_isSymmetric_not_isHermitian_matStepOp :
    ∃ (S : SplittingScheme 3) (A B : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ),
      S.IsConsistent ∧ S.IsSymmetric ∧ S.HasPositiveRealParts ∧
        A.IsSymm ∧ B.IsSymm ∧ 0 < h ∧ ¬ (S.matStepOp A B h).IsHermitian ∧
        ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧
          NormedSpace.exp ((h : ℂ) • H) = S.matStepOp A B h := by
  let β : ℂ := (1 + Complex.I) / 4
  let S : SplittingScheme 3 := ⟨![0, 1 / 2, 1 / 2], ![β, (1 - Complex.I) / 2, β]⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  refine ⟨S, A, B, Real.pi, ?_, ?_, ?_, ?_, ?_, Real.pi_pos, ?_⟩
  · rw [SplittingScheme.isConsistent_iff, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [S, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> ring
  · rw [SplittingScheme.isSymmetric_iff]
    refine ⟨by decide, fun _ ↦ rfl, fun j hj ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j
      · exact absurd hj (Nat.lt_irrefl 0)
      · rfl
      · rfl
    · fin_cases j <;> rfl
  · rw [SplittingScheme.hasPositiveRealParts_iff]
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> simp_all [S]
    · fin_cases j <;> simp [S, β]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hnotHerm : ¬ (S.matStepOp A B Real.pi).IsHermitian := by
      intro hHerm
      let P₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
      let P₂ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • Matrix.of ![![1, 1], ![1, 1]]
      have hP₁ : P₁ * P₁ = P₁ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, Matrix.mul_apply, Fin.sum_univ_two]
      have hP₂ : P₂ * P₂ = P₂ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hA_eq : A.map Complex.ofReal = (2 : ℂ) • P₁ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, P₁]
      have hB_eq : B.map Complex.ofReal = (2 : ℂ) • P₂ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, P₂]
      set r : ℝ := Real.exp (Real.pi / 2)
      have hr_gt : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
      have hexp_b0 : Complex.exp (2 * (β * (Real.pi : ℂ))) = (r : ℂ) * Complex.I := by
        rw [show 2 * (β * (Real.pi : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) +
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by simp [β]; ring,
          Complex.exp_add_mul_I, ← Complex.ofReal_exp]
        simp [r, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      have hexp_b1 : Complex.exp (2 * (((1 - Complex.I) / 2) * (Real.pi : ℂ))) =
          -((r ^ 2 : ℝ) : ℂ) := by
        have hr2 : Real.exp Real.pi = r ^ 2 := by
          dsimp [r]; rw [sq, ← Real.exp_add]; ring_nf
        rw [show 2 * (((1 - Complex.I) / 2) * (Real.pi : ℂ)) =
            (Real.pi : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add_mul_I, ← Complex.ofReal_exp, hr2]
        simp [Complex.cos_neg, Complex.sin_neg]
      have hexp_a1 : Complex.exp (2 * ((1 / 2 : ℂ) * (Real.pi : ℂ))) = ((r ^ 2 : ℝ) : ℂ) := by
        have hr2 : Real.exp Real.pi = r ^ 2 := by
          dsimp [r]; rw [sq, ← Real.exp_add]; ring_nf
        rw [show 2 * ((1 / 2 : ℂ) * (Real.pi : ℂ)) = (Real.pi : ℂ) by ring,
          ← Complex.ofReal_exp, hr2]
      have hdiag_im : (S.matStepOp A B Real.pi 1 1).im = 0 := by
        have h11 := congr_arg Complex.im (congr_fun₂ hHerm.eq 1 1)
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h11
        linarith
      have heval_11 : S.matStepOp A B Real.pi 1 1 =
          (((1 + ((r : ℂ) * Complex.I - 1) • P₂) * (1 + (((r ^ 2 : ℝ) : ℂ) - 1) • P₁) *
              (1 + (-((r ^ 2 : ℝ) : ℂ) - 1) • P₂) * (1 + (((r ^ 2 : ℝ) : ℂ) - 1) • P₁) *
              (1 + ((r : ℂ) * Complex.I - 1) • P₂)) *ᵥ ![0, (1 : ℂ)]) 1 := by
        rw [SplittingScheme.matStepOp_def, SplittingScheme.stepOp_def,
          SplittingScheme.complexStepOp_three, hA_eq, hB_eq]
        simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_mul, zero_smul, NormedSpace.exp_zero, mul_one, smul_smul]
        rw [show β * (Real.pi : ℂ) * 2 = 2 * (β * (Real.pi : ℂ)) by ring,
          show (1 / 2 : ℂ) * (Real.pi : ℂ) * 2 = 2 * ((1 / 2 : ℂ) * (Real.pi : ℂ)) by ring,
          show (1 - Complex.I) / 2 * (Real.pi : ℂ) * 2 =
            2 * (((1 - Complex.I) / 2) * (Real.pi : ℂ)) by ring,
          exp_smul_idempotent_mat hP₂, exp_smul_idempotent_mat hP₁,
          exp_smul_idempotent_mat hP₂, hexp_b0, hexp_a1, hexp_b1]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmul_vec : ∀ (x y : ℂ) (α : ℂ), ((1 + (α - 1) • P₂) *ᵥ ![x, y]) =
          ![((α + 1) * x + (α - 1) * y) / 2, ((α - 1) * x + (α + 1) * y) / 2] := fun x y α ↦ by
        ext i; fin_cases i <;>
          simp [P₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      have hmul_vec1 : ∀ (x y : ℂ) (α : ℂ), ((1 + (α - 1) • P₁) *ᵥ ![x, y]) = ![α * x, y] :=
        fun x y α ↦ by ext i; fin_cases i <;>
          simp [P₁, Matrix.mulVec, dotProduct]
      have heval_step :
          ((1 + (↑r * Complex.I - 1) • P₂) * (1 + (((r ^ 2 : ℝ) : ℂ) - 1) • P₁) *
            (1 + (-((r ^ 2 : ℝ) : ℂ) - 1) • P₂) * (1 + (((r ^ 2 : ℝ) : ℂ) - 1) • P₁) *
            (1 + (↑r * Complex.I - 1) • P₂)) *ᵥ ![0, (1 : ℂ)] =
          ![((r ^ 8 + 2 * r ^ 6 - 2 * r ^ 2 - 1 : ℝ) : ℂ) / 8,
            ((1 + 6 * r ^ 4 + r ^ 8 : ℝ) : ℂ) / 8 +
              (((r : ℝ) * (r ^ 2 - 1) ^ 2 * (r ^ 2 + 1) : ℝ) : ℂ) / 4 * Complex.I] := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
        rw [hmul_vec 0 1 (↑r * Complex.I)]
        rw [hmul_vec1 _ _ ((r ^ 2 : ℝ) : ℂ)]
        rw [hmul_vec _ _ (-((r ^ 2 : ℝ) : ℂ))]
        rw [hmul_vec1 _ _ ((r ^ 2 : ℝ) : ℂ)]
        rw [hmul_vec _ _ (↑r * Complex.I)]
        ext i; fin_cases i
        · dsimp; push_cast; ring_nf; rw [Complex.I_sq]; ring
        · dsimp; push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hdiag_eq : S.matStepOp A B Real.pi 1 1 =
          ((1 + 6 * r ^ 4 + r ^ 8 : ℝ) : ℂ) / 8 +
            (((r : ℝ) * (r ^ 2 - 1) ^ 2 * (r ^ 2 + 1) : ℝ) : ℂ) / 4 * Complex.I := by
        rw [heval_11, heval_step]; rfl
      rw [hdiag_eq] at hdiag_im
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re, mul_zero, mul_one,
        zero_add, add_zero, zero_div] at hdiag_im
      have hr2 : 1 < r ^ 2 := by nlinarith
      have hpos : 0 < r * (r ^ 2 - 1) ^ 2 * (r ^ 2 + 1) := by positivity
      linarith
    refine ⟨hnotHerm, fun ⟨H, hH, hexp⟩ ↦ hnotHerm ?_⟩
    rw [← hexp, Matrix.IsHermitian, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    simp

end SymmetricCounterexample

/-! ### 2. Effective Generator, Real Symmetric/Skew Decomposition, and Parity Order Laws -/

section ParitySuperconvergence

private lemma eq_zero_of_eq_neg_real {E : Type*} [AddCommGroup E] [Module ℝ E] {v : E}
    (hv : v = -v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 1 [hv]; exact neg_add_cancel v
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma iterate_dslope_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AnalyticAt ℝ g 0) (m : ℕ) :
    AnalyticAt ℝ ((Function.swap dslope (0 : ℝ))^[m] g) 0 := by
  obtain ⟨q, hq⟩ := hg; exact ⟨_, hq.has_fpower_series_iterate_dslope_fslope m⟩

private lemma eq_pow_smul_iterate_dslope_of_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : AnalyticAt ℝ g 0) {p : ℕ}
    (hO : g =O[𝓝 0] (fun h : ℝ ↦ h ^ p)) :
    ∀ m ≤ p, ∀ h : ℝ, g h = (h ^ m) • ((Function.swap dslope (0 : ℝ))^[m] g h) := by
  intro m hmp
  induction m with
  | zero => intro h; simp
  | succ m ih =>
    have ih_m := ih (Nat.le_of_lt hmp)
    set dm := (Function.swap dslope (0 : ℝ))^[m] g
    have hdm_cont : ContinuousAt dm 0 := (iterate_dslope_analyticAt hg m).continuousAt
    have hdm0 : dm 0 = 0 := by
      obtain ⟨c, hc⟩ := isBigO_iff.mp hO
      have htend : Tendsto dm (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hpow_tend : Tendsto (fun h : ℝ ↦ c * |h| ^ (p - m)) (𝓝 0) (𝓝 0) := by
          have hp_sub : p - m ≠ 0 := by omega
          have hcont_pow : Continuous (fun h : ℝ ↦ c * |h| ^ (p - m)) :=
            continuous_const.mul (continuous_abs.pow (p - m))
          simpa [zero_pow hp_sub] using hcont_pow.continuousAt (x := (0 : ℝ)) |>.tendsto
        filter_upwards [nhdsWithin_le_nhds hc, nhdsWithin_le_nhds (hpow_tend.eventually
          (Metric.ball_mem_nhds 0 hε)), self_mem_nhdsWithin] with h hbound hlt hne
        have h_abs_pos : 0 < |h| := abs_pos.mpr hne
        rw [ih_m h, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow] at hbound
        have hdiv : ‖dm h‖ ≤ c * |h| ^ (p - m) := by
          have hpow_pos : 0 < |h| ^ m := pow_pos h_abs_pos m
          rw [show |h| ^ p = |h| ^ m * |h| ^ (p - m) by rw [← pow_add]; congr 1; omega] at hbound
          nlinarith
        rw [dist_zero_right]; rw [Real.dist_eq, sub_zero] at hlt
        exact hdiv.trans_lt (lt_of_le_of_lt (le_abs_self _) hlt)
      exact tendsto_nhds_unique (hdm_cont.mono_left nhdsWithin_le_nhds) htend
    intro h
    have hstep : dm h = h • (Function.swap dslope (0 : ℝ)) dm h := by
      have hs := sub_smul_dslope dm 0 h; rw [sub_zero, hdm0, sub_zero] at hs; exact hs.symm
    rw [Function.iterate_succ_apply', ih_m h, hstep, smul_smul, pow_succ]

private lemma isBigO_pow_succ_of_parity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : AnalyticAt ℝ g 0) {p : ℕ}
    (hO : g =O[𝓝 0] (fun h : ℝ ↦ h ^ p))
    (hdp_neg : ∀ h : ℝ, h ≠ 0 →
      (Function.swap dslope (0 : ℝ))^[p] g (-h) = -((Function.swap dslope (0 : ℝ))^[p] g h)) :
    g =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := by
  have hfac := eq_pow_smul_iterate_dslope_of_isBigO hg hO p le_rfl
  set dp := (Function.swap dslope (0 : ℝ))^[p] g
  set dp1 := (Function.swap dslope (0 : ℝ))^[p + 1] g
  have hdp_cont : ContinuousAt dp 0 := (iterate_dslope_analyticAt hg p).continuousAt
  have hdp0 : dp 0 = 0 := by
    have ht1 : Tendsto (fun h : ℝ ↦ dp (-h)) (𝓝[≠] (0 : ℝ)) (𝓝 (dp 0)) := by
      have hneg_cont : ContinuousAt (fun x : ℝ ↦ dp (-x)) 0 := by
        have hcomp : ContinuousAt (dp ∘ fun x : ℝ ↦ -x) 0 :=
          (show ContinuousAt dp (-0) by simpa using hdp_cont).comp continuous_neg.continuousAt
        exact hcomp
      have hsub := hneg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      simpa only [neg_zero] using hsub
    have ht2 : Tendsto (fun h : ℝ ↦ dp (-h)) (𝓝[≠] (0 : ℝ)) (𝓝 (-dp 0)) :=
      ((hdp_cont.tendsto.mono_left nhdsWithin_le_nhds).neg).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun h hne ↦ (hdp_neg h hne).symm)
    exact eq_zero_of_eq_neg_real (tendsto_nhds_unique ht1 ht2)
  have hfac1 : g = fun h : ℝ ↦ (h ^ (p + 1)) • dp1 h := funext fun h ↦ by
    have hs := sub_smul_dslope dp 0 h; rw [sub_zero, hdp0, sub_zero] at hs
    rw [hfac h, ← hs, smul_smul, pow_succ]; simp [dp1, dp, Function.iterate_succ_apply']
  rw [hfac1]
  have hdp1_O : dp1 =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (iterate_dslope_analyticAt hg (p + 1)).continuousAt.isBigO_one ℝ
  have hmul : (fun h : ℝ ↦ (h ^ (p + 1)) • dp1 h) =O[𝓝 0] (fun h : ℝ ↦ (h ^ (p + 1)) • (1 : ℝ)) :=
    (isBigO_refl (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0)).smul hdp1_O
  simpa only [smul_eq_mul, mul_one] using hmul

end ParitySuperconvergence

namespace SplittingScheme

section EffectiveGenerator
variable {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Logarithmic matrix generator $\Omega_h = \log(\mathcal{S}_h)$ defined via the continuous
functional calculus of `matStepOp`. -/
noncomputable def omegaOp (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) : Matrix n n ℂ :=
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  cfc Real.log (S.matStepOp A B h)

lemma omegaOp_def (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    S.omegaOp A B h = cfc Real.log (S.matStepOp A B h) := rfl

@[simp, grind =] lemma omegaOp_zero (S : SplittingScheme s) (A B : Matrix n n ℝ) :
    S.omegaOp A B 0 = 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [omegaOp_def, matStepOp_zero, ← NormedSpace.exp_zero]
  have h0H : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  exact h0H.cfc_log_exp

/-- Effective time-dependent matrix generator $H_h \in \mathbb{C}^{n \times n}$ satisfying
$\mathcal{S}_h = \exp(h H_h)$ and $H_0 = A + B$. -/
noncomputable def effectiveGenerator (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    Matrix n n ℂ :=
  if h = 0 then (A + B).map Complex.ofReal else (h⁻¹ : ℝ) • S.omegaOp A B h

lemma effectiveGenerator_def (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    S.effectiveGenerator A B h =
      if h = 0 then (A + B).map Complex.ofReal else (h⁻¹ : ℝ) • S.omegaOp A B h := rfl

@[simp, grind =] lemma effectiveGenerator_zero (S : SplittingScheme s) (A B : Matrix n n ℝ) :
    S.effectiveGenerator A B 0 = (A + B).map Complex.ofReal := by simp [effectiveGenerator_def]

/-- Real symmetric error part $H_h^{(\mathbb{R}, \mathrm{sym})} = \mathrm{Re}(H_h) - (A + B) \in
\mathbb{R}^{n \times n}$ of the effective generator. -/
noncomputable def effectiveSymmError (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ (S.effectiveGenerator A B h i j).re - (A + B) i j

lemma effectiveSymmError_def (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    S.effectiveSymmError A B h =
      Matrix.of fun i j ↦ (S.effectiveGenerator A B h i j).re - (A + B) i j := rfl

@[simp, grind =] lemma effectiveSymmError_zero (S : SplittingScheme s) (A B : Matrix n n ℝ) :
    S.effectiveSymmError A B 0 = 0 := by ext i j; simp [effectiveSymmError_def]

/-- Real skew-symmetric error part $H_h^{(\mathbb{R}, \mathrm{skew})} = \mathrm{Im}(H_h) \in
\mathbb{R}^{n \times n}$ of the effective generator. -/
noncomputable def effectiveSkewError (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ (S.effectiveGenerator A B h i j).im

lemma effectiveSkewError_def (S : SplittingScheme s) (A B : Matrix n n ℝ) (h : ℝ) :
    S.effectiveSkewError A B h = Matrix.of fun i j ↦ (S.effectiveGenerator A B h i j).im := rfl

@[simp, grind =] lemma effectiveSkewError_zero (S : SplittingScheme s) (A B : Matrix n n ℝ) :
    S.effectiveSkewError A B 0 = 0 := by ext i j; simp [effectiveSkewError_def]

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$,
$\exp(\Omega_h) = \mathcal{S}_h$ holds for every $h \in \mathbb{R}$. -/
theorem exp_omegaOp (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    NormedSpace.exp (S.omegaOp A B h) = S.matStepOp A B h := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  rw [omegaOp_def]; exact (S.matStepOp_posDef hS hA hB h).exp_cfc_log

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$,
$\exp(h H_h) = \mathcal{S}_h$ holds for every $h \in \mathbb{R}$. -/
theorem exp_smul_effectiveGenerator (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    NormedSpace.exp ((h : ℂ) • S.effectiveGenerator A B h) = S.matStepOp A B h := by
  rw [effectiveGenerator_def]
  split_ifs with hh
  · subst hh; simp
  · have heq_mul : (h : ℂ) • (h⁻¹ : ℝ) • S.omegaOp A B h = S.omegaOp A B h := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rw [← mul_assoc]
      push_cast
      field_simp [hh]
      rfl
    rw [heq_mul]
    exact S.exp_omegaOp hS hA hB h

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$, the logarithmic
generator $\Omega_h$ is Hermitian for every $h \in \mathbb{R}$. -/
theorem omegaOp_isHermitian (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.omegaOp A B h).IsHermitian := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have ha : IsSelfAdjoint (S.matStepOp A B h) := (S.matStepOp_isHermitian hS hA hB h).isSelfAdjoint
  have hcont : ContinuousOn Real.log (spectrum ℝ (S.matStepOp A B h)) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  rw [omegaOp_def, Matrix.isHermitian_iff_isSelfAdjoint,
    cfc_apply Real.log (S.matStepOp A B h) ha hcont]
  exact cfcHom_predicate ha _

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$, the effective
generator $H_h$ is Hermitian for every $h \in \mathbb{R}$. -/
theorem effectiveGenerator_isHermitian (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.effectiveGenerator A B h).IsHermitian := by
  rw [effectiveGenerator_def]
  split_ifs
  · exact isHermitian_map_ofReal (hA.add hB)
  · rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    ext i j
    have hω := congr_fun₂ (S.omegaOp_isHermitian hS hA hB h).eq i j
    simp only [Matrix.conjTranspose_apply] at hω ⊢; simp [hω]

private lemma transpose_stagePrefixOp_neg_mul (S : SplittingScheme s)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) (k : ℕ) (hk : k ≤ s) :
    (S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) ((-h : ℝ) : ℂ) k hk)ᵀ *
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) k hk = 1 ∧
      S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) k hk *
        (S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) ((-h : ℝ) : ℂ) k hk)ᵀ =
        1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have htr_exp : ∀ (c : ℂ) {M : Matrix n n ℝ}, M.IsSymm →
      (NormedSpace.exp ((c * ((-h : ℝ) : ℂ)) • M.map Complex.ofReal))ᵀ =
        NormedSpace.exp ((-(c * (h : ℂ))) • M.map Complex.ofReal) := fun c {M} hM ↦ by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, transpose_map_ofReal hM]
    congr 2; push_cast; ring
  have hcancel : ∀ (w : ℂ) (X : Matrix n n ℂ),
      NormedSpace.exp ((-w) • X) * NormedSpace.exp (w • X) = 1 ∧
        NormedSpace.exp (w • X) * NormedSpace.exp ((-w) • X) = 1 := fun w X ↦ by
    constructor <;> rw [← NormedSpace.exp_add_smul] <;> simp
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
    rw [stagePrefixOp_succ, stagePrefixOp_succ]
    simp only [Matrix.transpose_mul, htr_exp _ hA, htr_exp _ hB]
    set Pm_neg := (S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) ((-h : ℝ) : ℂ) m
      (Nat.le_of_succ_le hk))ᵀ
    set Pm := S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) m
      (Nat.le_of_succ_le hk)
    set EAn := NormedSpace.exp ((-(S.a ⟨m, hk⟩ * (h : ℂ))) • A.map Complex.ofReal)
    set EAp := NormedSpace.exp ((S.a ⟨m, hk⟩ * (h : ℂ)) • A.map Complex.ofReal)
    set EBn := NormedSpace.exp ((-(S.b ⟨m, hk⟩ * (h : ℂ))) • B.map Complex.ofReal)
    set EBp := NormedSpace.exp ((S.b ⟨m, hk⟩ * (h : ℂ)) • B.map Complex.ofReal)
    have hEA := hcancel (S.a ⟨m, hk⟩ * (h : ℂ)) (A.map Complex.ofReal)
    have hEB := hcancel (S.b ⟨m, hk⟩ * (h : ℂ)) (B.map Complex.ofReal)
    constructor
    · calc Pm_neg * (EAn * EBn) * (EBp * EAp * Pm)
          = Pm_neg * (EAn * (EBn * EBp) * EAp) * Pm := by simp only [mul_assoc]
        _ = Pm_neg * (EAn * EAp) * Pm := by rw [hEB.1, mul_one]
        _ = Pm_neg * Pm := by rw [hEA.1, mul_one]
        _ = 1 := ih1
    · calc EBp * EAp * Pm * (Pm_neg * (EAn * EBn))
          = EBp * (EAp * (Pm * Pm_neg) * EAn) * EBn := by simp only [mul_assoc]
        _ = EBp * (EAp * EAn) * EBn := by rw [ih2, mul_one]
        _ = EBp * EBn := by rw [hEA.2, mul_one]
        _ = 1 := hEB.2

/-- Conjugate time-reversal symmetry $\overline{\mathcal{S}_{-h}} = (\mathcal{S}_h)^{-1}$ for
symmetric-conjugate splitting schemes on real symmetric matrices. -/
theorem map_star_matStepOp_neg (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.matStepOp A B (-h)).map star = (S.matStepOp A B h)⁻¹ := by
  have hHerm := S.matStepOp_isHermitian hS hA hB (-h)
  have hmap_eq_tr : (S.matStepOp A B (-h)).map star = (S.matStepOp A B (-h))ᵀ := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun₂ hHerm.eq j i
  have hleft : (S.matStepOp A B (-h))ᵀ * S.matStepOp A B h = 1 := by
    rw [matStepOp_def, stepOp_def, complexStepOp_def, matStepOp_def, stepOp_def, complexStepOp_def]
    exact (S.transpose_stagePrefixOp_neg_mul hA hB h s le_rfl).1
  rw [hmap_eq_tr]; exact (Matrix.inv_eq_left_inv hleft).symm

/-- Conjugate odd symmetry $\overline{\Omega_{-h}} = -\Omega_h$ of the logarithmic generator. -/
theorem map_star_omegaOp_neg (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.omegaOp A B (-h)).map star = -S.omegaOp A B h := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  set Y := (S.omegaOp A B (-h)).map star
  have hY_herm : (-Y).IsHermitian := by
    ext i j
    have hω := congr_fun₂ (S.omegaOp_isHermitian hS hA hB (-h)).eq j i
    simp only [Y, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply] at hω ⊢
    rw [star_neg, star_star, ← hω]
  have hexp_Y : NormedSpace.exp Y * S.matStepOp A B h = 1 := by
    have h1 : NormedSpace.exp Y = (S.matStepOp A B (-h)).map star := by
      rw [← map_star_exp, S.exp_omegaOp hS hA hB (-h)]
    have hHerm := S.matStepOp_isHermitian hS hA hB (-h)
    have hmap_eq_tr : (S.matStepOp A B (-h)).map star = (S.matStepOp A B (-h))ᵀ := by
      ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun₂ hHerm.eq j i
    rw [h1, hmap_eq_tr, matStepOp_def, stepOp_def, complexStepOp_def, matStepOp_def, stepOp_def,
      complexStepOp_def]
    exact (S.transpose_stagePrefixOp_neg_mul hA hB h s le_rfl).1
  have hexp_negY : NormedSpace.exp (-Y) = S.matStepOp A B h := by
    have hcancel : NormedSpace.exp (-Y) * NormedSpace.exp Y = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl Y)), neg_add_cancel,
        NormedSpace.exp_zero]
    calc NormedSpace.exp (-Y)
        = NormedSpace.exp (-Y) * (NormedSpace.exp Y * S.matStepOp A B h) := by rw [hexp_Y, mul_one]
      _ = (NormedSpace.exp (-Y) * NormedSpace.exp Y) * S.matStepOp A B h := by rw [mul_assoc]
      _ = S.matStepOp A B h := by rw [hcancel, one_mul]
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hlog := hY_herm.cfc_log_exp
  rw [hexp_negY, ← omegaOp_def] at hlog
  exact neg_eq_iff_eq_neg.mp hlog.symm

/-- Conjugate reflection symmetry $\overline{H_{-h}} = H_h$ of the effective generator. -/
theorem map_star_effectiveGenerator_neg (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.effectiveGenerator A B (-h)).map star = S.effectiveGenerator A B h := by
  by_cases hh : h = 0
  · subst hh; ext i j; simp
  · have hneg : -h ≠ 0 := neg_ne_zero.mpr hh
    have hlhs : S.effectiveGenerator A B (-h) = ((-h)⁻¹ : ℝ) • S.omegaOp A B (-h) := by
      rw [effectiveGenerator_def]; simp [hneg]
    have hrhs : S.effectiveGenerator A B h = (h⁻¹ : ℝ) • S.omegaOp A B h := by
      rw [effectiveGenerator_def]; simp [hh]
    rw [hlhs, hrhs]
    have hω := S.map_star_omegaOp_neg hS hA hB h
    ext i j
    have hij := congr_fun₂ hω i j
    simp only [Matrix.map_apply, Matrix.neg_apply] at hij
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    change star (((-h)⁻¹ : ℝ) • S.omegaOp A B (-h) i j) = (h⁻¹ : ℝ) • S.omegaOp A B h i j
    rw [star_smul, star_trivial, hij, smul_neg, ← neg_smul, inv_neg, neg_neg]

/-- Canonical decomposition $H_h = (A + B) + H_h^{(\mathbb{R}, \mathrm{sym})} + \mathrm{i}
H_h^{(\mathbb{R}, \mathrm{skew})}$ and exponential generator relation $\exp(h H_h) = \mathcal{S}_h$
for symmetric-conjugate schemes on real symmetric matrices. -/
theorem effectiveGenerator_decomp (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    S.effectiveGenerator A B h =
      (A + B).map Complex.ofReal + (S.effectiveSymmError A B h).map Complex.ofReal +
        Complex.I • (S.effectiveSkewError A B h).map Complex.ofReal ∧
    NormedSpace.exp ((h : ℂ) • S.effectiveGenerator A B h) = S.matStepOp A B h := by
  refine ⟨?_, S.exp_smul_effectiveGenerator hS hA hB h⟩
  ext i j
  simp only [effectiveSymmError_def, effectiveSkewError_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.of_apply, Complex.ofReal_sub, smul_eq_mul]
  calc S.effectiveGenerator A B h i j
      = ((S.effectiveGenerator A B h i j).re : ℂ) +
          ((S.effectiveGenerator A B h i j).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
    _ = (((A + B) i j : ℝ) : ℂ) +
          (((S.effectiveGenerator A B h i j).re : ℂ) - (((A + B) i j : ℝ) : ℂ)) +
          Complex.I * ((S.effectiveGenerator A B h i j).im : ℂ) := by ring

/-- For a symmetric-conjugate splitting scheme and real symmetric $A, B$, the real error part
$H_h^{(\mathbb{R}, \mathrm{sym})}$ is symmetric. -/
theorem effectiveSymmError_isSymm (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.effectiveSymmError A B h).IsSymm := by
  ext i j
  have hH := congr_arg Complex.re (congr_fun₂ (S.effectiveGenerator_isHermitian hS hA hB h).eq i j)
  have hAB := (hA.add hB).apply i j
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at hH
  simp only [effectiveSymmError_def, Matrix.transpose_apply, Matrix.of_apply]; linarith

/-- For a symmetric-conjugate splitting scheme and real symmetric $A, B$, the real error part
$H_h^{(\mathbb{R}, \mathrm{skew})}$ is skew-symmetric. -/
theorem effectiveSkewError_transpose (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    (S.effectiveSkewError A B h)ᵀ = -S.effectiveSkewError A B h := by
  ext i j
  have hH := congr_arg Complex.im (congr_fun₂ (S.effectiveGenerator_isHermitian hS hA hB h).eq i j)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hH
  simp only [effectiveSkewError_def, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  linarith

/-- Even time-parity $H_{-h}^{(\mathbb{R}, \mathrm{sym})} = H_h^{(\mathbb{R}, \mathrm{sym})}$ for
symmetric-conjugate schemes on real symmetric matrices. -/
theorem effectiveSymmError_neg (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    S.effectiveSymmError A B (-h) = S.effectiveSymmError A B h := by
  ext i j
  have hH := congr_arg Complex.re (congr_fun₂ (S.map_star_effectiveGenerator_neg hS hA hB h) i j)
  simp only [Matrix.map_apply, Complex.star_def, Complex.conj_re] at hH
  simp [effectiveSymmError_def, hH]

/-- Odd time-parity $H_{-h}^{(\mathbb{R}, \mathrm{skew})} = -H_h^{(\mathbb{R}, \mathrm{skew})}$ for
symmetric-conjugate schemes on real symmetric matrices. -/
theorem effectiveSkewError_neg (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : ℝ) :
    S.effectiveSkewError A B (-h) = -S.effectiveSkewError A B h := by
  ext i j
  have hH := congr_arg Complex.im (congr_fun₂ (S.map_star_effectiveGenerator_neg hS hA hB h) i j)
  simp only [Matrix.map_apply, Complex.star_def, Complex.conj_im] at hH
  simp only [effectiveSkewError_def, Matrix.neg_apply, Matrix.of_apply]; linarith

private lemma expFDeriv_zero_apply (Y : Matrix n n ℂ) :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    TauCeti.expFDeriv ℝ (0 : Matrix n n ℂ) Y = Y := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hdiagC := Matrix.expFDeriv_diagonal (𝕜 := ℂ) (n := n) (fun _ ↦ 0) Y
  have h0 : Matrix.diagonal (fun _ : n ↦ ((0 : ℝ) : ℂ)) = 0 := by ext i j; simp
  change (TauCeti.expFDeriv ℂ (Matrix.diagonal (fun _ : n ↦ ((0 : ℝ) : ℂ)))) Y = _ at hdiagC
  rw [h0] at hdiagC
  have hdslope0 : dslope Real.exp 0 0 = 1 := by simp [Real.deriv_exp]
  have hC : TauCeti.expFDeriv ℂ (0 : Matrix n n ℂ) Y = Y := by
    ext i j
    have hij := congr_fun₂ hdiagC i j
    rw [hij, hdslope0]
    simp
  have hexpR : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (TauCeti.expFDeriv ℝ (0 : Matrix n n ℂ)) 0 := TauCeti.hasFDerivAt_exp 0
  have hfC : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      ((TauCeti.expFDeriv ℂ (0 : Matrix n n ℂ)).restrictScalars ℝ) 0 :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (0 : Matrix n n ℂ)).restrictScalars ℝ
  have huniq := congr_arg (fun T : Matrix n n ℂ →L[ℝ] Matrix n n ℂ ↦ T Y) (hexpR.unique hfC)
  exact huniq.trans hC

private lemma analyticAt_stagePrefixOp (S : SplittingScheme s) (A B : Matrix n n ℝ)
    (k : ℕ) (hk : k ≤ s) (h₀ : ℝ) :
    AnalyticAt ℝ (fun h : ℝ ↦
      S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) k hk) h₀ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp_lin : ∀ (c : ℂ) (M : Matrix n n ℂ),
      AnalyticAt ℝ (fun h : ℝ ↦ NormedSpace.exp ((c * (h : ℂ)) • M)) h₀ := fun c M ↦ by
    let L : ℝ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (c • M)
    have heq : (fun h : ℝ ↦ NormedSpace.exp ((c * (h : ℂ)) • M)) = NormedSpace.exp ∘ L := by
      funext h; simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
    rw [heq]; exact (NormedSpace.exp_analytic (L h₀)).comp (L.analyticAt h₀)
  induction k with
  | zero => simpa [stagePrefixOp_zero] using analyticAt_const (𝕜 := ℝ) (v := (1 : Matrix n n ℂ))
  | succ m ih =>
    have h1 := hexp_lin (S.b ⟨m, hk⟩) (B.map Complex.ofReal)
    have h2 := hexp_lin (S.a ⟨m, hk⟩) (A.map Complex.ofReal)
    have h12 : AnalyticAt ℝ (fun h : ℝ ↦
        NormedSpace.exp ((S.b ⟨m, hk⟩ * (h : ℂ)) • B.map Complex.ofReal) *
          NormedSpace.exp ((S.a ⟨m, hk⟩ * (h : ℂ)) • A.map Complex.ofReal)) h₀ :=
      AnalyticAt.mul h1 h2
    have h123 : AnalyticAt ℝ (fun h : ℝ ↦
        NormedSpace.exp ((S.b ⟨m, hk⟩ * (h : ℂ)) • B.map Complex.ofReal) *
          NormedSpace.exp ((S.a ⟨m, hk⟩ * (h : ℂ)) • A.map Complex.ofReal) *
          S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) m
            (Nat.le_of_succ_le hk)) h₀ :=
      AnalyticAt.mul h12 (ih (Nat.le_of_succ_le hk))
    simpa only [stagePrefixOp_succ] using h123

private lemma analyticAt_matStepOp (S : SplittingScheme s) (A B : Matrix n n ℝ) (h₀ : ℝ) :
    AnalyticAt ℝ (S.matStepOp A B) h₀ := by
  have heq : S.matStepOp A B = fun h : ℝ ↦
      S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) s le_rfl :=
    funext fun h ↦ by rw [matStepOp_def, stepOp_def, complexStepOp_def]
  rw [heq]; exact S.analyticAt_stagePrefixOp A B s le_rfl h₀

private lemma hasDerivAt_stagePrefixOp_zero (S : SplittingScheme s) (A B : Matrix n n ℝ)
    (k : ℕ) (hk : k ≤ s) :
    HasDerivAt (fun h : ℝ ↦
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) k hk)
      ((∑ j : Fin k, S.a ⟨j.val, by omega⟩) • A.map Complex.ofReal +
        (∑ j : Fin k, S.b ⟨j.val, by omega⟩) • B.map Complex.ofReal) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp_d0 : ∀ (c : ℂ) (M : Matrix n n ℂ),
      HasDerivAt (fun h : ℝ ↦ NormedSpace.exp ((c * (h : ℂ)) • M)) (c • M) 0 := fun c M ↦ by
    let L : ℝ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (c • M)
    have heq : (fun h : ℝ ↦ NormedSpace.exp ((c * (h : ℂ)) • M)) = NormedSpace.exp ∘ L := by
      funext h; simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
    have hexp0 : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
        (TauCeti.expFDeriv ℝ (0 : Matrix n n ℂ)) (L 0) := by
      rw [map_zero L]; exact TauCeti.hasFDerivAt_exp 0
    have hL : HasDerivAt L (c • M) 0 := by simpa [L] using L.hasDerivAt (x := (0 : ℝ))
    rw [heq]; have hcomp := hexp0.comp_hasDerivAt (0 : ℝ) hL
    rwa [expFDeriv_zero_apply] at hcomp
  induction k with
  | zero => simpa [stagePrefixOp_zero] using hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)
  | succ m ih =>
    have hab := (hexp_d0 (S.b ⟨m, hk⟩) (B.map Complex.ofReal)).mul
      (hexp_d0 (S.a ⟨m, hk⟩) (A.map Complex.ofReal))
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one,
      one_mul] at hab
    have hprod := hab.mul (ih (Nat.le_of_succ_le hk))
    have h0 : S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) ((0 : ℝ) : ℂ) m
        (Nat.le_of_succ_le hk) = 1 := by
      rw [Complex.ofReal_zero]; exact stagePrefixOp_at_zero _ _ _ _ _
    have h1_0 : ((fun h : ℝ ↦ NormedSpace.exp ((S.b ⟨m, hk⟩ * (h : ℂ)) • B.map Complex.ofReal)) *
        fun h : ℝ ↦ NormedSpace.exp ((S.a ⟨m, hk⟩ * (h : ℂ)) • A.map Complex.ofReal)) 0 = 1 := by
      simp
    rw [h0, h1_0, mul_one, one_mul] at hprod
    refine hprod.congr_deriv ?_
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_smul]; abel

private lemma exists_local_analytic_log_inverse :
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    ∃ g : Matrix n n ℂ → Matrix n n ℂ, ContDiffAt ℝ ω g 1 ∧ g 1 = 0 ∧
      (∀ᶠ X in 𝓝 (0 : Matrix n n ℂ), g (NormedSpace.exp X) = X) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have h0H : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  obtain ⟨e, he⟩ := h0H.isUnit_expFDeriv (𝕜 := ℂ)
  let eC : Matrix n n ℂ ≃L[ℂ] Matrix n n ℂ := ContinuousLinearEquiv.unitsEquiv ℂ _ e
  let eR : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ := eC.restrictScalars ℝ
  have hcoe : (eR : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) =
      (TauCeti.expFDeriv ℂ (0 : Matrix n n ℂ)).restrictScalars ℝ := by
    ext X i j
    have h1 : eC X = (e : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X :=
      ContinuousLinearEquiv.unitsEquiv_apply ℂ _ e X
    change (eC X) i j = (TauCeti.expFDeriv ℂ (0 : Matrix n n ℂ) X) i j
    rw [h1, ← he]
  have hderiv : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (eR : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 0 :=
    hcoe ▸ (TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (0 : Matrix n n ℂ)).restrictScalars ℝ
  have hexp : ContDiffAt ℝ ω (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : Matrix n n ℂ)).contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let g := hexp.localInverse hderiv hω
  have hg : ContDiffAt ℝ ω g (NormedSpace.exp 0) := hexp.to_localInverse hderiv hω
  have hg1 : g (NormedSpace.exp 0) = 0 := hexp.localInverse_apply_image hderiv hω
  have hleft : ∀ᶠ X in 𝓝 (0 : Matrix n n ℂ), g (NormedSpace.exp X) = X :=
    (hexp.hasStrictFDerivAt hderiv hω).eventually_left_inverse
  rw [NormedSpace.exp_zero] at hg hg1
  exact ⟨g, hg, hg1, hleft⟩

private lemma continuousAt_omegaOp_zero (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ContinuousAt (S.omegaOp A B) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcont_log : ContinuousOn (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ)
      {P | P.PosDef} := (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := 0)).continuousOn
  have hcont_step : Continuous (S.matStepOp A B) :=
    continuous_iff_continuousAt.mpr fun h₀ ↦ (S.analyticAt_matStepOp A B h₀).continuousAt
  have hcomp : Continuous (fun h ↦ cfc Real.log (S.matStepOp A B h)) :=
    hcont_log.comp_continuous hcont_step fun h ↦ S.matStepOp_posDef hS hA hB h
  have heq : S.omegaOp A B = fun h ↦ cfc Real.log (S.matStepOp A B h) :=
    funext fun h ↦ S.omegaOp_def A B h
  rw [heq]; exact hcomp.continuousAt

/-- For a symmetric-conjugate splitting scheme and real symmetric matrices $A, B$, the logarithmic
generator $h \mapsto \Omega_h$ is real-analytic at $h = 0$. -/
theorem analyticAt_omegaOp (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    AnalyticAt ℝ (S.omegaOp A B) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨g, hg_diff, _, hleft⟩ := exists_local_analytic_log_inverse (n := n)
  have hg_an : AnalyticAt ℝ g (S.matStepOp A B 0) := by
    rw [matStepOp_zero]; exact hg_diff.analyticAt
  have hcomp_an : AnalyticAt ℝ (g ∘ S.matStepOp A B) 0 := hg_an.comp (S.analyticAt_matStepOp A B 0)
  have htend : Tendsto (S.omegaOp A B) (𝓝 0) (𝓝 0) := by
    simpa [omegaOp_zero] using (S.continuousAt_omegaOp_zero hS hA hB).tendsto
  refine hcomp_an.congr ?_
  filter_upwards [htend.eventually hleft] with h hh
  dsimp [Function.comp]; rw [← S.exp_omegaOp hS hA hB h, hh]

/-- For a consistent symmetric-conjugate splitting scheme and real symmetric matrices $A, B$, the
effective generator $h \mapsto H_h$ is real-analytic at $h = 0$. -/
theorem analyticAt_effectiveGenerator (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    AnalyticAt ℝ (S.effectiveGenerator A B) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨q, hq⟩ := S.analyticAt_omegaOp hS hA hB
  have hd_step : HasDerivAt (S.matStepOp A B) ((A + B).map Complex.ofReal) 0 := by
    obtain ⟨ha, hb⟩ := isConsistent_iff S |>.mp hcons
    have hd := S.hasDerivAt_stagePrefixOp_zero A B s le_rfl
    have heq_a : (∑ j : Fin s, S.a ⟨j.val, j.isLt⟩) = 1 := ha
    have heq_b : (∑ j : Fin s, S.b ⟨j.val, j.isLt⟩) = 1 := hb
    rw [heq_a, heq_b, one_smul, one_smul] at hd
    have hmap_add : A.map Complex.ofReal + B.map Complex.ofReal = (A + B).map Complex.ofReal := by
      ext i j; simp
    rw [hmap_add] at hd
    have heq : S.matStepOp A B = fun h : ℝ ↦
        S.stagePrefixOp (A.map Complex.ofReal) (B.map Complex.ofReal) (h : ℂ) s le_rfl :=
      funext fun h ↦ by rw [matStepOp_def, stepOp_def, complexStepOp_def]
    rwa [← heq] at hd
  have hd_omega : HasDerivAt (S.omegaOp A B) (deriv (S.omegaOp A B) 0) 0 :=
    hq.analyticAt.differentiableAt.hasDerivAt
  have hexp0 : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (TauCeti.expFDeriv ℝ (0 : Matrix n n ℂ)) (S.omegaOp A B 0) := by
    rw [omegaOp_zero]; exact TauCeti.hasFDerivAt_exp 0
  have hd_comp : HasDerivAt (NormedSpace.exp ∘ S.omegaOp A B) (deriv (S.omegaOp A B) 0) 0 := by
    have hc := hexp0.comp_hasDerivAt (0 : ℝ) hd_omega; rwa [expFDeriv_zero_apply] at hc
  have hd_eq : deriv (S.omegaOp A B) 0 = (A + B).map Complex.ofReal := by
    have hfun : NormedSpace.exp ∘ S.omegaOp A B = S.matStepOp A B :=
      funext fun h ↦ S.exp_omegaOp hS hA hB h
    rw [hfun] at hd_comp; exact hd_comp.unique hd_step
  have hdslope_eq : dslope (S.omegaOp A B) 0 = S.effectiveGenerator A B := by
    funext h
    by_cases hh : h = 0
    · subst hh; simp [dslope_same, hd_eq]
    · rw [dslope_of_ne _ hh, slope_def_module, sub_zero, omegaOp_zero, sub_zero,
        effectiveGenerator_def]; simp [hh]
  rw [← hdslope_eq]; exact ⟨_, hq.dslope_fslope⟩

/-- Equivalence between classical splitting order $p$ ($\mathcal{S}_h - \mathcal{E}_h =
\mathcal{O}(h^{p+1})$) and effective-generator accuracy $H_h - (A + B) = \mathcal{O}(h^p)$ for
symmetric-conjugate schemes on real symmetric matrices. -/
theorem hasClassicalOrderOn_iff_effectiveGenerator_isBigO (S : SplittingScheme s)
    (hS : S.IsSymmetricConjugate) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (p : ℕ) :
    S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p ↔
      (fun h : ℝ ↦ S.effectiveGenerator A B h - (A + B).map Complex.ofReal) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ p) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  set AB_C : Matrix n n ℂ := (A + B).map Complex.ofReal
  have hAB_eq : A.map Complex.ofReal + B.map Complex.ofReal = AB_C := by ext i j; simp [AB_C]
  constructor
  · intro hord
    obtain ⟨g, hg_diff, _, hleft⟩ := exists_local_analytic_log_inverse (n := n)
    obtain ⟨K, U, hU, hlip⟩ := (hg_diff.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).exists_lipschitzOnWith
    have htend_ω : Tendsto (S.omegaOp A B) (𝓝 0) (𝓝 0) := by
      simpa [omegaOp_zero] using (S.continuousAt_omegaOp_zero hS hA hB).tendsto
    have htend_lin : Tendsto (fun h : ℝ ↦ (h : ℂ) • AB_C) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ (h : ℂ) • AB_C) :=
        Complex.continuous_ofReal.smul continuous_const
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    have htend_S : Tendsto (S.matStepOp A B) (𝓝 0) (𝓝 1) := by
      simpa [matStepOp_zero] using (S.analyticAt_matStepOp A B 0).continuousAt.tendsto
    have htend_E : Tendsto (fun h : ℝ ↦ exactStepOp (A.map Complex.ofReal)
        (B.map Complex.ofReal) h) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun h : ℝ ↦ NormedSpace.exp ((h : ℂ) • AB_C)) :=
        (NormedSpace.contDiff_exp ℂ (k := 0)).continuous.comp
          (Complex.continuous_ofReal.smul continuous_const)
      have ht0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero] at ht0
      have heq : (fun h : ℝ ↦ exactStepOp (A.map Complex.ofReal) (B.map Complex.ofReal) h) =
          fun h : ℝ ↦ NormedSpace.exp ((h : ℂ) • AB_C) :=
        funext fun h ↦ by rw [exactStepOp_def, exactComplexStepOp_def, hAB_eq]
      rwa [heq]
    obtain ⟨c, hc⟩ := isBigO_iff.mp (hasClassicalOrderOn_iff _ _ _ _ |>.mp hord)
    set c' := max c 0
    rw [isBigO_iff]; refine ⟨(K : ℝ) * c', ?_⟩
    filter_upwards [htend_ω.eventually hleft, htend_lin.eventually hleft,
      htend_S.eventually hU, htend_E.eventually hU, hc]
      with h hω_inv hlin_inv hS_mem hE_mem hL_bound
    by_cases hh : h = 0
    · subst hh; simp only [effectiveGenerator_zero, AB_C, sub_self, norm_zero]; positivity
    · have hgS : g (S.matStepOp A B h) = S.omegaOp A B h := by
        simpa only [S.exp_omegaOp hS hA hB h] using hω_inv
      have hgE : g (exactStepOp (A.map Complex.ofReal) (B.map Complex.ofReal) h) =
          (h : ℂ) • AB_C := by
        simpa only [exactStepOp_def, exactComplexStepOp_def, hAB_eq] using hlin_inv
      have hdiff_ω : ‖S.omegaOp A B h - (h : ℂ) • AB_C‖ ≤
          (K : ℝ) * ‖S.localErrorOp (A.map Complex.ofReal) (B.map Complex.ofReal) h‖ := by
        rw [← hgS, ← hgE, localErrorOp_def, ← matStepOp_def]; exact hlip.norm_sub_le hS_mem hE_mem
      have hH_sub : S.effectiveGenerator A B h - AB_C =
          (h⁻¹ : ℝ) • (S.omegaOp A B h - (h : ℂ) • AB_C) := by
        have hgen : S.effectiveGenerator A B h = (h⁻¹ : ℝ) • S.omegaOp A B h := by
          rw [effectiveGenerator_def]; simp [hh]
        have hinv_smul : (h⁻¹ : ℝ) • ((h : ℂ) • AB_C) = AB_C := by
          ext i j
          simp only [Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
          rw [← mul_assoc]
          push_cast
          field_simp [hh]
          rfl
        rw [hgen, smul_sub, hinv_smul]
      rw [hH_sub, norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, abs_pow]
      rw [Real.norm_eq_abs, abs_pow, pow_succ'] at hL_bound
      have hL' : ‖S.localErrorOp (A.map Complex.ofReal) (B.map Complex.ofReal) h‖ ≤
          c' * (|h| * |h| ^ p) :=
        hL_bound.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
      calc |h|⁻¹ * ‖S.omegaOp A B h - (h : ℂ) • AB_C‖
          ≤ |h|⁻¹ * ((K : ℝ) * (c' * (|h| * |h| ^ p))) :=
            mul_le_mul_of_nonneg_left
              (hdiff_ω.trans (mul_le_mul_of_nonneg_left hL' (NNReal.coe_nonneg K))) (by positivity)
        _ = (K : ℝ) * c' * (|h|⁻¹ * |h|) * |h| ^ p := by ring
        _ = (K : ℝ) * c' * |h| ^ p := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh), mul_one]
  · intro hH_O
    rw [hasClassicalOrderOn_iff, isBigO_iff]
    obtain ⟨c, hc⟩ := isBigO_iff.mp hH_O
    set c' := max c 0; let M : ℝ := Real.exp (‖AB_C‖ + c')
    refine ⟨M * c', ?_⟩
    filter_upwards [hc, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hbound hball1
    have hh1 : |h| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball1; exact hball1.le
    rw [Real.norm_eq_abs, abs_pow] at hbound ⊢
    have hE_le : ‖S.effectiveGenerator A B h - AB_C‖ ≤ c' * |h| ^ p :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
    have hc'_nonneg : 0 ≤ c' := le_max_right c 0
    have hp1 : |h| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg h) hh1
    have hE_bdd : ‖S.effectiveGenerator A B h - AB_C‖ ≤ c' :=
      hE_le.trans (mul_le_of_le_one_right hc'_nonneg hp1)
    have hlocal : S.localErrorOp (A.map Complex.ofReal) (B.map Complex.ofReal) h =
        NormedSpace.exp ((h : ℂ) • (AB_C + (S.effectiveGenerator A B h - AB_C))) -
          NormedSpace.exp ((h : ℂ) • AB_C) := by
      rw [localErrorOp_def, ← matStepOp_def, ← S.exp_smul_effectiveGenerator hS hA hB h,
        exactStepOp_def, exactComplexStepOp_def, hAB_eq, add_sub_cancel]
    rw [hlocal]
    have hexp_pert := NormedSpace.norm_exp_smul_add_sub_exp_smul_le (h : ℂ) AB_C
      (S.effectiveGenerator A B h - AB_C)
    rw [Complex.norm_real, Real.norm_eq_abs] at hexp_pert
    have hexp_le : Real.exp (|h| * (‖AB_C‖ + ‖S.effectiveGenerator A B h - AB_C‖)) ≤ M :=
      Real.exp_le_exp.mpr ((mul_le_mul hh1 (add_le_add_right hE_bdd ‖AB_C‖)
        (by positivity) zero_le_one).trans_eq (one_mul _))
    calc ‖NormedSpace.exp ((h : ℂ) • (AB_C + (S.effectiveGenerator A B h - AB_C))) -
            NormedSpace.exp ((h : ℂ) • AB_C)‖
        ≤ |h| * Real.exp (|h| * (‖AB_C‖ + ‖S.effectiveGenerator A B h - AB_C‖)) *
            ‖S.effectiveGenerator A B h - AB_C‖ := hexp_pert
      _ ≤ |h| * M * (c' * |h| ^ p) := by gcongr
      _ = M * c' * |h| ^ (p + 1) := by rw [pow_succ']; ring

private lemma norm_matrix_le_sum_norm_entry {𝕜 : Type*} [RCLike 𝕜] (M : Matrix n n 𝕜) :
    ‖M‖ ≤ ∑ i : n, ∑ j : n, ‖M i j‖ := by
  have hsingle : ∀ (i j : n) (c : 𝕜), ‖Matrix.single i j c‖ ≤ ‖c‖ := fun i j c ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ ?_
    rw [← WithLp.toLp_ofLp (p := 2) x, Matrix.toEuclideanCLM_toLp]
    have hmv : Matrix.single i j c *ᵥ x.ofLp = Pi.single i (c * x.ofLp j) := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.single, Pi.single_apply, Matrix.of_apply]
      by_cases hki : i = k
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    rw [hmv, PiLp.toLp_single, PiLp.norm_single, norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg c)
  have hM : M = ∑ i : n, ∑ j : n, Matrix.single i j (M i j) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by
        change (if a = i ∧ b = j then M a b else 0) = 0
        split_ifs with h
        · exact absurd h.1 hai
        · rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hM]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hsingle i j (M i j)))

/-- For a consistent symmetric-conjugate splitting scheme on real symmetric matrices, the real
symmetric error $h \mapsto H_h^{(\mathbb{R}, \mathrm{sym})}$ is real-analytic at $h = 0$. -/
theorem analyticAt_effectiveSymmError (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    AnalyticAt ℝ (S.effectiveSymmError A B) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let projRe : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun M ↦ Matrix.of fun i j ↦ (M i j).re
      map_add' := fun X Y ↦ by ext i j; simp
      map_smul' := fun r X ↦ by ext i j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℝ := projRe.toContinuousLinearMap
  have heq : S.effectiveSymmError A B = fun h : ℝ ↦ L (S.effectiveGenerator A B h) - (A + B) := by
    funext h; ext i j; simp [effectiveSymmError_def, L, projRe]
  rw [heq]
  have hcomp : AnalyticAt ℝ (L ∘ S.effectiveGenerator A B) 0 :=
    (L.analyticAt _).comp (S.analyticAt_effectiveGenerator hS hcons hA hB)
  exact hcomp.sub analyticAt_const

/-- For a consistent symmetric-conjugate splitting scheme on real symmetric matrices, the real
skew-symmetric error $h \mapsto H_h^{(\mathbb{R}, \mathrm{skew})}$ is real-analytic at $h = 0$. -/
theorem analyticAt_effectiveSkewError (S : SplittingScheme s) (hS : S.IsSymmetricConjugate)
    (hcons : S.IsConsistent) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    AnalyticAt ℝ (S.effectiveSkewError A B) 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let projIm : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun M ↦ Matrix.of fun i j ↦ (M i j).im
      map_add' := fun X Y ↦ by ext i j; simp
      map_smul' := fun r X ↦ by ext i j; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℝ := projIm.toContinuousLinearMap
  have heq : S.effectiveSkewError A B = L ∘ S.effectiveGenerator A B := by
    funext h; ext i j; simp [effectiveSkewError_def, L, projIm]
  rw [heq]
  exact (L.analyticAt _).comp (S.analyticAt_effectiveGenerator hS hcons hA hB)

/-- Baseline $\mathcal{O}(h^p)$ accuracy of both $H_h^{(\mathbb{R}, \mathrm{sym})}$ and
$H_h^{(\mathbb{R}, \mathrm{skew})}$ for any symmetric-conjugate scheme of classical order $p$ on
real symmetric matrices. -/
theorem effectiveSymmError_and_skewError_base_isBigO (S : SplittingScheme s)
    (hS : S.IsSymmetricConjugate) {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {p : ℕ} (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    (fun h : ℝ ↦ S.effectiveSymmError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) ∧
      (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
  have hH := (S.hasClassicalOrderOn_iff_effectiveGenerator_isBigO hS hA hB p).mp hord
  have hbound : ∀ (f : ℝ → Matrix n n ℝ)
      (hf : ∀ h i j, ‖f h i j‖ ≤ ‖S.effectiveGenerator A B h - (A + B).map Complex.ofReal‖),
      f =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := fun f hf ↦ by
    refine (IsBigO.of_bound ((Fintype.card n : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun h ↦ ?_)).trans hH
    refine (norm_matrix_le_sum_norm_entry _).trans ?_
    calc ∑ i : n, ∑ j : n, ‖f h i j‖
        ≤ ∑ _i : n, ∑ _j : n, ‖S.effectiveGenerator A B h - (A + B).map Complex.ofReal‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf h i j
      _ = ((Fintype.card n : ℝ) ^ 2) *
            ‖S.effectiveGenerator A B h - (A + B).map Complex.ofReal‖ := by simp [sq, mul_assoc]
  refine ⟨hbound _ fun h i j ↦ ?_, hbound _ fun h i j ↦ ?_⟩
  · have hre : S.effectiveSymmError A B h i j =
        ((S.effectiveGenerator A B h - (A + B).map Complex.ofReal) i j).re := by
      simp [effectiveSymmError_def]
    rw [hre, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm _ i j)
  · have him : S.effectiveSkewError A B h i j =
        ((S.effectiveGenerator A B h - (A + B).map Complex.ofReal) i j).im := by
      simp [effectiveSkewError_def]
    rw [him, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm _ i j)

/-- For an even-order consistent symmetric-conjugate scheme on real symmetric matrices,
$H_h^{(\mathbb{R}, \mathrm{sym})} = \mathcal{O}(h^p)$ and $H_h^{(\mathbb{R}, \mathrm{skew})} =
\mathcal{O}(h^{p+1})$ (superconvergence by one order of the skew-symmetric imaginary error). -/
theorem effectiveSymmError_and_skewError_isBigO_of_even (S : SplittingScheme s)
    (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {p : ℕ} (hp : Even p)
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    (fun h : ℝ ↦ S.effectiveSymmError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) ∧
      (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) := by
  obtain ⟨hsymm, hskew⟩ := S.effectiveSymmError_and_skewError_base_isBigO hS hA hB hord
  have han := S.analyticAt_effectiveSkewError hS hcons hA hB
  have hfac := eq_pow_smul_iterate_dslope_of_isBigO han hskew p le_rfl
  refine ⟨hsymm, isBigO_pow_succ_of_parity han hskew fun h hne ↦ ?_⟩
  have h1 := S.effectiveSkewError_neg hS hA hB h
  rw [hfac (-h), hfac h, hp.neg_pow, ← smul_neg] at h1
  exact smul_right_injective _ (pow_ne_zero p hne) h1

/-- For an odd-order consistent symmetric-conjugate scheme on real symmetric matrices,
$H_h^{(\mathbb{R}, \mathrm{sym})} = \mathcal{O}(h^{p+1})$ and $H_h^{(\mathbb{R}, \mathrm{skew})} =
\mathcal{O}(h^p)$. -/
theorem effectiveSymmError_and_skewError_isBigO_of_odd (S : SplittingScheme s)
    (hS : S.IsSymmetricConjugate) (hcons : S.IsConsistent)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {p : ℕ} (hp : Odd p)
    (hord : S.HasClassicalOrderOn (A.map Complex.ofReal) (B.map Complex.ofReal) p) :
    (fun h : ℝ ↦ S.effectiveSymmError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ (p + 1)) ∧
      (fun h : ℝ ↦ S.effectiveSkewError A B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ p) := by
  obtain ⟨hsymm, hskew⟩ := S.effectiveSymmError_and_skewError_base_isBigO hS hA hB hord
  have han := S.analyticAt_effectiveSymmError hS hcons hA hB
  have hfac := eq_pow_smul_iterate_dslope_of_isBigO han hsymm p le_rfl
  refine ⟨isBigO_pow_succ_of_parity han hsymm fun h hne ↦ ?_, hskew⟩
  have h1 := S.effectiveSymmError_neg hS hA hB h
  rw [hfac (-h), hfac h, hp.neg_pow, neg_smul, ← smul_neg] at h1
  exact neg_eq_iff_eq_neg.mp (smul_right_injective _ (pow_ne_zero p hne) h1)

end EffectiveGenerator
end SplittingScheme

end Papers.arxiv_2401_04196
