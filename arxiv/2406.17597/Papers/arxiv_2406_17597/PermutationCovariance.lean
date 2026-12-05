module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2406_17597.Defs
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Probability.Moments.Covariance
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Explicit Covariance Matrices for Permutation-Invariant Tensors (`arXiv:2406.17597v1`)

This module formalizes Section 4 (Definition 4.1, Lemmas 4.2–4.4, Theorem 4.5, Lemmas 4.6–4.11,
and Algorithm 4.1) of Kim Batselier, *Constructing structured tensor priors for Bayesian inverse
problems*, `arXiv:2406.17597v1` (`ex_article.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_17597.even_permOrder_permMatrix_iff_exists_isSkewPermInvariant_ne_zero`,
  `Papers.arxiv_2406_17597.threeCycleFinFourMatrix`,
  `Papers.arxiv_2406_17597.pow_eq_pow_permOrder_add`,
  `Papers.arxiv_2406_17597.pow_permOrder_sub_eq_transpose_pow`: permutation matrix
  orthogonality, skew-$\boldsymbol{P}$-invariant order parity, $3$-cycle witness, and power
  identities.
* `Papers.arxiv_2406_17597.permCovMatrix_diag_pos`,
  `Papers.arxiv_2406_17597.isSymm_permCovMatrix`,
  `Papers.arxiv_2406_17597.permCovMatrix_sq`,
  `Papers.arxiv_2406_17597.psdSqrt_permCovMatrix`,
  `Papers.arxiv_2406_17597.permInvariant_gaussian_support_iff`,
  `Papers.arxiv_2406_17597.pinv_permCovMatrix`,
  `Papers.arxiv_2406_17597.covariancePseudoInverse_permCovMatrix`,
  `Papers.arxiv_2406_17597.fastSamplePerm`: explicit power-averaged covariance matrix
  $\boldsymbol{P}_0 = \frac{1}{K}\sum_{k=1}^K \boldsymbol{P}^k$ and matrix-free sampling.

## Source correspondence

* Section 4 preliminaries (`\label{lemma:skewPeven}`, `ex_article.tex:497-527`):
  `transpose_mul_self_of_isPermutationMatrix`, `mul_transpose_self_of_isPermutationMatrix`,
  `even_permOrder_of_exists_isSkewPermInvariant_ne_zero`,
  `even_permOrder_permMatrix_iff_exists_isSkewPermInvariant_ne_zero`, `threeCycleFinFourMatrix`,
  `not_even_permOrder_threeCycleFinFourMatrix`, `pow_eq_pow_permOrder_add`,
  `pow_permOrder_sub_eq_transpose_pow`.
* Theorem 4.5, Lemmas 4.6–4.11 & Algorithm 4.1 (`\label{theo:covar1}`, `ex_article.tex:528-653`):
  `permCovMatrix_diag_pos`, `isSymm_permCovMatrix`, `permCovMatrix_sq`,
  `eigenvalue_permCovMatrix_eq_zero_or_one`, `posSemidef_permCovMatrix`,
  `psdSqrt_permCovMatrix`, `range_permCovMatrix_eq_permInvariant`,
  `ae_isPermInvariant_multivariateGaussian`, `permInvariant_gaussian_support_iff`,
  `isMoorePenroseInverse_permCovMatrix`, `pinv_permCovMatrix`,
  `covariancePseudoInverse_permCovMatrix`, `fastSampleStep`, `fastSamplePerm`,
  `fastSamplePerm_eq`, `map_stdGaussian_fastSamplePerm`.

## Formalization Notes

* Lemma 4.2 (`\label{lemma:skewPeven}`, `ex_article.tex:504-511`): deducing $(-1)^K = 1$ from
  $\boldsymbol{P}^K \boldsymbol{w} = (-1)^K \boldsymbol{w}$ requires $\boldsymbol{w} \neq 0$,
  witnessed on $2 \times 2$ tensors by `threeCycleFinFourMatrix` ($K = 3$).
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators MatrixOrder

/-! ### 1. Permutation matrix orthogonality, order parity, and power identities -/

private lemma permMatrix_apply_ite {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma exists_mem_even_of_even_lcm :
    ∀ {m : Multiset ℕ}, Even m.lcm → ∃ n ∈ m, Even n := by
  intro m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.lcm_cons, even_iff_two_dvd]
    intro hdvd
    rcases Nat.prime_two.dvd_mul.mp (dvd_trans hdvd (Nat.lcm_dvd_mul a s.lcm)) with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, even_iff_two_dvd.mpr ha⟩
    · obtain ⟨n, hn, hneven⟩ := ih (even_iff_two_dvd.mpr hs)
      exact ⟨n, Multiset.mem_cons_of_mem hn, hneven⟩

private lemma sum_Icc_compl {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 K, f (if k = K then K else K - k) = ∑ k ∈ Finset.Icc 1 K, f k := by
  refine Finset.sum_nbij (fun k ↦ if k = K then K else K - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega
  · intro k₁ hk₁ k₂ hk₂ hfeq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    by_cases h1 : k₁ = K <;> by_cases h2 : k₂ = K <;>
      simp only [h1, h2, ↓reduceIte] at hfeq <;> omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm; rw [Set.mem_image]
    refine ⟨if m = K then K else K - m, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Icc]; split_ifs <;> omega
    · by_cases hmK : m = K
      · simp [hmK]
      · have hne : K - m ≠ K := by omega
        simp only [hmK, hne, ↓reduceIte]; omega

private lemma sum_Icc_rot {M : Type*} [AddCommMonoid M] {K : ℕ} (hK : 1 ≤ K) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 K, f (if k = K then 1 else k + 1) = ∑ k ∈ Finset.Icc 1 K, f k := by
  refine Finset.sum_nbij (fun k ↦ if k = K then 1 else k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega
  · intro k₁ hk₁ k₂ hk₂ hfeq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    by_cases h1 : k₁ = K <;> by_cases h2 : k₂ = K <;>
      simp only [h1, h2, ↓reduceIte] at hfeq <;> omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm; rw [Set.mem_image]
    refine ⟨if m = 1 then K else m - 1, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Icc]; split_ifs <;> omega
    · by_cases hm1 : m = 1
      · simp [hm1]
      · have hne : m - 1 ≠ K := by omega
        simp only [hm1, hne, ↓reduceIte]; omega

section PermMatrixGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every real permutation matrix `P` satisfies `Pᵀ * P = 1`. -/
theorem transpose_mul_self_of_isPermutationMatrix {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) :
    Pᵀ * P = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Every real permutation matrix `P` satisfies `P * Pᵀ = 1`. -/
theorem mul_transpose_self_of_isPermutationMatrix {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) :
    P * Pᵀ = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

private lemma isPermutationMatrix_pow {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) (k : ℕ) :
    (P ^ k).IsPermutationMatrix := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  exact (Matrix.isPermutationMatrix_def _).mpr ⟨σ ^ k, permMatrix_pow σ k⟩

private lemma pow_mulVec_of_isPermInvariant {P : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : IsPermInvariant P w) (k : ℕ) :
    (P ^ k) *ᵥ w = w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, isPermInvariant_iff.mp hw]

private lemma pow_mulVec_of_isSkewPermInvariant {P : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : IsSkewPermInvariant P w) (k : ℕ) :
    (P ^ k) *ᵥ w = (-1 : ℝ) ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, isSkewPermInvariant_iff.mp hw, Matrix.mulVec_neg, ih,
      pow_succ (-1 : ℝ) k, mul_comm ((-1 : ℝ) ^ k) (-1), mul_smul, neg_one_smul]

/-- Any permutation matrix admitting a nonzero skew-$\boldsymbol{P}$-invariant vector has even
multiplicative order `permOrder P`. -/
theorem even_permOrder_of_exists_isSkewPermInvariant_ne_zero {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) (hw : ∃ w : ι → ℝ, w ≠ 0 ∧ IsSkewPermInvariant P w) :
    Even (permOrder P) := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  obtain ⟨w, hw0, hskew⟩ := hw
  have hpow := pow_mulVec_of_isSkewPermInvariant hskew (orderOf σ)
  rw [permMatrix_pow, pow_orderOf_eq_one, Matrix.permMatrix_one, Matrix.one_mulVec] at hpow
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
  have hi_eq := congr_fun hpow i; simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
  rw [permOrder_permMatrix]
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
    (mul_right_cancel₀ hi (by rw [one_mul, ← hi_eq]))

/-- Every permutation `σ` of even order contains an element `i` lying in a nontrivial cycle of
even length. -/
theorem exists_cycleOf_even_support_of_even_permOrder {σ : Equiv.Perm ι}
    (hEven : Even (permOrder (σ.permMatrix ℝ))) :
    ∃ i : ι, σ i ≠ i ∧ Even (σ.cycleOf i).support.card := by
  rw [permOrder_permMatrix, ← Equiv.Perm.lcm_cycleType] at hEven
  obtain ⟨n, hn_mem, hn_even⟩ := exists_mem_even_of_even_lcm hEven
  obtain ⟨c, τ, hστ, hdisj, hc, hc_card⟩ := Equiv.Perm.mem_cycleType_iff.mp hn_mem
  have hc_mem : c ∈ σ.cycleFactorsFinset := Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
    ⟨hc, fun a ha ↦ by
      rw [hστ, Equiv.Perm.mul_apply, (hdisj a).resolve_left (Equiv.Perm.mem_support.mp ha)]⟩
  obtain ⟨i, hi_ne, -⟩ := hc
  have hi_supp : i ∈ c.support := Equiv.Perm.mem_support.mpr hi_ne
  have hcycle_eq : c = σ.cycleOf i := Equiv.Perm.cycle_is_cycleOf hi_supp hc_mem
  have hσi : σ i ≠ i := by rwa [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 i hi_supp]
  exact ⟨i, hσi, hcycle_eq ▸ hc_card ▸ hn_even⟩

private lemma neg_one_zpow_eq_of_emod_two_eq {a b : ℤ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨qa, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    obtain ⟨qb, rfl⟩ := Int.dvd_of_emod_eq_zero (h.symm.trans h0)
    rw [_root_.zpow_mul, _root_.zpow_mul]; norm_num
  · have hb1 : b % 2 = 1 := h.symm.trans h1
    have ha' : a = 2 * (a / 2) + 1 := by omega
    have hb' : b = 2 * (b / 2) + 1 := by omega
    rw [ha', hb', zpow_add_one₀ (by norm_num), zpow_add_one₀ (by norm_num),
      _root_.zpow_mul, _root_.zpow_mul]; norm_num

/-- A permutation matrix `σ.permMatrix ℝ` has even order if and only if it admits a nonzero
skew-invariant vector `w ≠ 0` satisfying `(σ.permMatrix ℝ) *ᵥ w = -w`. -/
theorem even_permOrder_permMatrix_iff_exists_isSkewPermInvariant_ne_zero (σ : Equiv.Perm ι) :
    Even (permOrder (σ.permMatrix ℝ)) ↔
      ∃ w : ι → ℝ, w ≠ 0 ∧ IsSkewPermInvariant (σ.permMatrix ℝ) w := by
  refine ⟨fun hEven ↦ ?_, even_permOrder_of_exists_isSkewPermInvariant_ne_zero
    ((Matrix.isPermutationMatrix_def (σ.permMatrix ℝ)).mpr ⟨σ, rfl⟩)⟩
  obtain ⟨i, hσi, hsupp_even⟩ := exists_cycleOf_even_support_of_even_permOrder hEven
  have hL_even : (2 : ℤ) ∣ ((σ.cycleOf i).support.card : ℤ) :=
    Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hsupp_even)
  let w : ι → ℝ := fun j ↦ if h : σ.SameCycle i j then (-1 : ℝ) ^ Classical.choose h else 0
  have hw_zpow : ∀ k : ℤ, w ((σ ^ k) i) = (-1 : ℝ) ^ k := fun k ↦ by
    have hk : σ.SameCycle i ((σ ^ k) i) := ⟨k, rfl⟩
    simp only [w, hk, ↓reduceDIte]
    have hmod := (Equiv.Perm.zpow_eq_zpow_on_iff σ hσi).mp (Classical.choose_spec hk)
    refine neg_one_zpow_eq_of_emod_two_eq ?_
    rw [← Int.emod_emod_of_dvd (Classical.choose hk) hL_even, hmod,
      Int.emod_emod_of_dvd k hL_even]
  have hw_ne : w ≠ 0 :=
    fun hw0 ↦ zero_ne_one ((congr_fun hw0 i).symm.trans (by simpa using hw_zpow 0))
  refine ⟨w, hw_ne, isSkewPermInvariant_iff.mpr ?_⟩
  ext j; rw [Matrix.permMatrix_mulVec, Function.comp_apply, Pi.neg_apply]
  by_cases hij : σ.SameCycle i j
  · obtain ⟨k, rfl⟩ := hij
    have hstep : σ ((σ ^ k) i) = (σ ^ (k + 1)) i := by
      rw [add_comm k 1, _root_.zpow_one_add, Equiv.Perm.mul_apply]
    rw [hstep, hw_zpow (k + 1), hw_zpow k, zpow_add_one₀ (by norm_num)]; ring
  · have hij' : ¬ σ.SameCycle i (σ j) := fun hσj ↦ hij hσj.of_apply_right
    simp [w, hij, hij']

/-- Periodicity of matrix powers by `permOrder P`: `P ^ k = P ^ (permOrder P + k)`. -/
theorem pow_eq_pow_permOrder_add (P : Matrix ι ι ℝ) (k : ℕ) :
    P ^ k = P ^ (permOrder P + k) := by
  rw [pow_add, pow_permOrder_eq_one, one_mul]

/-- Complementary powers of a permutation matrix are transposes: for `k ≤ permOrder P`,
`P ^ (permOrder P - k) = (P ^ k)ᵀ`. -/
theorem pow_permOrder_sub_eq_transpose_pow {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    {k : ℕ} (hk : k ≤ permOrder P) :
    P ^ (permOrder P - k) = (P ^ k)ᵀ := by
  have horth : (P ^ k)ᵀ * P ^ k = 1 :=
    transpose_mul_self_of_isPermutationMatrix (isPermutationMatrix_pow hP k)
  calc
    P ^ (permOrder P - k) = ((P ^ k)ᵀ * P ^ k) * P ^ (permOrder P - k) := by rw [horth, one_mul]
    _ = (P ^ k)ᵀ * P ^ (k + (permOrder P - k)) := by rw [Matrix.mul_assoc, ← pow_add]
    _ = (P ^ k)ᵀ := by rw [Nat.add_sub_of_le hk, pow_permOrder_eq_one, Matrix.mul_one]

end PermMatrixGeneral

/-- Order-$3$ permutation on `Fin 2 × Fin 2` cycling `(0, 0) ↦ (0, 1) ↦ (1, 0) ↦ (0, 0)` and
fixing `(1, 1)`. -/
def threeCycleFinFourPerm : Equiv.Perm (Fin 2 × Fin 2) :=
  Equiv.swap (0, 0) (0, 1) * Equiv.swap (0, 1) (1, 0)

theorem threeCycleFinFourPerm_def :
    threeCycleFinFourPerm = Equiv.swap (0, 0) (0, 1) * Equiv.swap (0, 1) (1, 0) := by rfl

/-- Concrete $4 \times 4$ permutation matrix on $2 \times 2$ tensor indices (`Fin 2 × Fin 2`)
associated with `threeCycleFinFourPerm`. -/
def threeCycleFinFourMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  threeCycleFinFourPerm.permMatrix ℝ

theorem threeCycleFinFourMatrix_def :
    threeCycleFinFourMatrix = threeCycleFinFourPerm.permMatrix ℝ := by rfl

@[simp, grind =]
theorem threeCycleFinFourMatrix_apply (i j : Fin 2 × Fin 2) :
    threeCycleFinFourMatrix i j = if threeCycleFinFourPerm i = j then 1 else 0 := by
  rw [threeCycleFinFourMatrix_def, permMatrix_apply_ite]

/-- `threeCycleFinFourMatrix` is a genuine permutation matrix on `Fin 2 × Fin 2`. -/
theorem isPermutationMatrix_threeCycleFinFourMatrix :
    threeCycleFinFourMatrix.IsPermutationMatrix :=
  (Matrix.isPermutationMatrix_def _).mpr ⟨threeCycleFinFourPerm, threeCycleFinFourMatrix_def⟩

/-- The zero vector on `Fin 2 × Fin 2` is skew-invariant under `threeCycleFinFourMatrix`. -/
theorem isSkewPermInvariant_threeCycleFinFourMatrix_zero :
    IsSkewPermInvariant threeCycleFinFourMatrix 0 := by
  rw [isSkewPermInvariant_iff, Matrix.mulVec_zero, neg_zero]

/-- `threeCycleFinFourMatrix` has odd multiplicative order $K = 3$. -/
theorem permOrder_threeCycleFinFourMatrix :
    permOrder threeCycleFinFourMatrix = 3 := by
  rw [threeCycleFinFourMatrix_def, permOrder_permMatrix]
  exact orderOf_eq_prime (by decide : threeCycleFinFourPerm ^ 3 = 1)
    (by decide : threeCycleFinFourPerm ≠ 1)

/-- `threeCycleFinFourMatrix` does not have even multiplicative order, witnessing that
nontriviality (`w ≠ 0`) is essential for skew-$\boldsymbol{P}$-invariant parity. -/
theorem not_even_permOrder_threeCycleFinFourMatrix :
    ¬ Even (permOrder threeCycleFinFourMatrix) := by
  rw [permOrder_threeCycleFinFourMatrix]; decide

/-! ### 2. Explicit power-averaged covariance matrix for `P`-invariant tensors -/

private lemma nonneg_of_isPermutationMatrix {ι : Type*} [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) (i j : ι) :
    0 ≤ P i j := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
  rw [permMatrix_apply_ite]; split_ifs <;> norm_num

section PermCov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every symmetric idempotent real matrix `M` (`M * M = M`) is positive semidefinite, equals its
canonical square root `psdSqrt M`, satisfies the Moore–Penrose axioms with itself, and equals
both `M.pinv` and `M.covariancePseudoInverse`. -/
theorem posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent {M : Matrix ι ι ℝ}
    (hsymm : M.IsSymm) (hidem : M * M = M) :
    M.PosSemidef ∧ psdSqrt M = M ∧ Matrix.IsMoorePenroseInverse M M ∧
      M.pinv = M ∧ M.covariancePseudoInverse = M := by
  have hpsd : M.PosSemidef :=
    posSemidef_of_isCovSqrtFactor (isCovSqrtFactor_self_of_isSymm_of_idempotent hsymm hidem)
  have h0le : (0 : Matrix ι ι ℝ) ≤ M := Matrix.nonneg_iff_posSemidef.mpr hpsd
  have hsqrt : psdSqrt M = M := by rwa [psdSqrt_def, CFC.sqrt_eq_iff _ _ h0le h0le]
  have hmp : Matrix.IsMoorePenroseInverse M M :=
    Matrix.isMoorePenroseInverse_iff.mpr
      ⟨by rw [hidem, hidem], by rw [hidem, hidem], by rwa [hidem], by rwa [hidem]⟩
  refine ⟨hpsd, hsqrt, hmp, hmp.eq_pinv.symm, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := Matrix.isMoorePenroseInverse_iff.mp hmp
  exact (Matrix.eq_covariancePseudoInverse_of_penrose hpsd h1 h2 h3 h4).symm

/-- Every entry of `permCovMatrix P` is nonnegative when `P` is a permutation matrix. -/
theorem permCovMatrix_nonneg {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) (i j : ι) :
    0 ≤ permCovMatrix P i j := by
  rw [permCovMatrix_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ ↦
      nonneg_of_isPermutationMatrix (isPermutationMatrix_pow hP k) i j)

/-- Every diagonal entry of `permCovMatrix P` is strictly positive when `P` is a permutation
matrix. -/
theorem permCovMatrix_diag_pos {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) (i : ι) :
    0 < permCovMatrix P i i := by
  rw [permCovMatrix_apply]
  have hK1 : 1 ≤ permOrder P := one_le_permOrder hP
  apply mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)))
  have hle : (P ^ permOrder P) i i ≤ ∑ k ∈ Finset.Icc 1 (permOrder P), (P ^ k) i i :=
    Finset.single_le_sum
      (fun k _ ↦ nonneg_of_isPermutationMatrix (isPermutationMatrix_pow hP k) i i)
      (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
  rw [pow_permOrder_eq_one, Matrix.one_apply_eq] at hle
  exact lt_of_lt_of_le zero_lt_one hle

/-- `permCovMatrix P` is symmetric for any permutation matrix `P`. -/
theorem isSymm_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    (permCovMatrix P).IsSymm := by
  rw [Matrix.IsSymm, permCovMatrix_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  rw [← sum_Icc_compl (permOrder P) (fun k ↦ P ^ k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← pow_permOrder_sub_eq_transpose_pow hP hk.2]
  split_ifs with hkK
  · rw [hkK, Nat.sub_self, pow_zero, pow_permOrder_eq_one]
  · rfl

private lemma mul_sum_pow_permOrder {P : Matrix ι ι ℝ} (hK1 : 1 ≤ permOrder P) :
    P * ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k =
      ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k := by
  rw [Finset.mul_sum, ← sum_Icc_rot hK1 (fun k ↦ P ^ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_succ']
  split_ifs with hkK
  · rw [hkK, ← pow_eq_pow_permOrder_add P 1, pow_one]
  · rfl

/-- Left shift invariance `P * permCovMatrix P = permCovMatrix P`. -/
theorem mul_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    P * permCovMatrix P = permCovMatrix P := by
  rw [permCovMatrix_def, Matrix.mul_smul, mul_sum_pow_permOrder (one_le_permOrder hP)]

/-- Right shift invariance `permCovMatrix P * P = permCovMatrix P`. -/
theorem permCovMatrix_mul {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    permCovMatrix P * P = permCovMatrix P := by
  rw [permCovMatrix_def, Matrix.smul_mul, Finset.sum_mul]
  have hcomm : ∑ x ∈ Finset.Icc 1 (permOrder P), P ^ x * P =
      P * ∑ x ∈ Finset.Icc 1 (permOrder P), P ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_succ, ← pow_succ']
  rw [hcomm, mul_sum_pow_permOrder (one_le_permOrder hP)]

/-- Unscaled power-sum square identity:
`(∑ k ∈ Finset.Icc 1 K, P ^ k) ^ 2 = K • ∑ k ∈ Finset.Icc 1 K, P ^ k`. -/
theorem sum_pow_permOrder_sq {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    (∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k) ^ 2 =
      permOrder P • ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k := by
  have hK1 : 1 ≤ permOrder P := one_le_permOrder hP
  set S := ∑ k ∈ Finset.Icc 1 (permOrder P), P ^ k
  have hpow : ∀ j : ℕ, P ^ j * S = S := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_assoc, mul_sum_pow_permOrder hK1, ih]
  rw [sq, Finset.sum_mul, Finset.sum_congr rfl (fun j _ ↦ hpow j), Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel]

/-- `permCovMatrix P` is idempotent: `permCovMatrix P ^ 2 = permCovMatrix P`. -/
theorem permCovMatrix_sq {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    permCovMatrix P ^ 2 = permCovMatrix P := by
  have hKne : (permOrder P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_permOrder hP))
  rw [permCovMatrix_def, smul_pow, sum_pow_permOrder_sq hP, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  congr 1; field_simp [hKne]

/-- `permCovMatrix P` is an idempotent matrix element (`IsIdempotentElem`). -/
theorem isIdempotentElem_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    IsIdempotentElem (permCovMatrix P) := by
  rw [IsIdempotentElem, ← sq]; exact permCovMatrix_sq hP

/-- Every eigenvalue of `permCovMatrix P` is either `0` or `1`. -/
theorem eigenvalue_permCovMatrix_eq_zero_or_one {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    {v : ι → ℝ} {μ : ℝ} (heig : permCovMatrix P *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ = 0 ∨ μ = 1 := by
  have hsq : (permCovMatrix P ^ 2) *ᵥ v = (μ ^ 2) • v := by
    rw [sq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
  rw [permCovMatrix_sq hP, heig] at hsq
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi_eq := congr_fun hsq i; simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
  have h0 : μ ^ 2 - μ = 0 :=
    (mul_eq_zero.mp (by linarith : (μ ^ 2 - μ) * v i = 0)).resolve_right hi
  exact (mul_eq_zero.mp (by linarith : μ * (μ - 1) = 0)).imp id sub_eq_zero.mp

/-- `permCovMatrix P` is positive semidefinite for every permutation matrix `P`. -/
theorem posSemidef_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    (permCovMatrix P).PosSemidef :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_permCovMatrix hP)
    (isIdempotentElem_permCovMatrix hP)).1

/-- `permCovMatrix P` equals its own canonical positive semidefinite square root `psdSqrt`. -/
@[simp]
theorem psdSqrt_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    psdSqrt (permCovMatrix P) = permCovMatrix P :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_permCovMatrix hP)
    (isIdempotentElem_permCovMatrix hP)).2.1

/-- `permCovMatrix P` is its own Moore–Penrose pseudoinverse. -/
theorem isMoorePenroseInverse_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    Matrix.IsMoorePenroseInverse (permCovMatrix P) (permCovMatrix P) :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_permCovMatrix hP)
    (isIdempotentElem_permCovMatrix hP)).2.2.1

/-- The Moore–Penrose pseudoinverse `(permCovMatrix P).pinv` equals `permCovMatrix P`. -/
@[simp]
theorem pinv_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    (permCovMatrix P).pinv = permCovMatrix P :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_permCovMatrix hP)
    (isIdempotentElem_permCovMatrix hP)).2.2.2.1

/-- The positive-semidefinite covariance pseudoinverse
`(permCovMatrix P).covariancePseudoInverse` equals `permCovMatrix P`. -/
@[simp]
theorem covariancePseudoInverse_permCovMatrix {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    (permCovMatrix P).covariancePseudoInverse = permCovMatrix P :=
  (posSemidef_psdSqrt_pinv_of_isSymm_of_idempotent (isSymm_permCovMatrix hP)
    (isIdempotentElem_permCovMatrix hP)).2.2.2.2

/-- For any $\boldsymbol{P}$-invariant mean `w₀` and any `x : ι → ℝ`,
`w₀ + permCovMatrix P *ᵥ x` is $\boldsymbol{P}$-invariant. -/
theorem isPermInvariant_add_permCovMatrix_mulVec {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    {w₀ : ι → ℝ} (hw₀ : IsPermInvariant P w₀) (x : ι → ℝ) :
    IsPermInvariant P (w₀ + permCovMatrix P *ᵥ x) := by
  rw [isPermInvariant_iff, Matrix.mulVec_add, isPermInvariant_iff.mp hw₀, Matrix.mulVec_mulVec,
    mul_permCovMatrix hP]

/-- For any $\boldsymbol{P}$-invariant mean `w₀` and any `x : ι → ℝ`, the affine sample
`w₀ + psdSqrt (permCovMatrix P) *ᵥ x` is $\boldsymbol{P}$-invariant. -/
theorem isPermInvariant_add_psdSqrt_permCovMatrix_mulVec {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) {w₀ : ι → ℝ} (hw₀ : IsPermInvariant P w₀) (x : ι → ℝ) :
    IsPermInvariant P (w₀ + psdSqrt (permCovMatrix P) *ᵥ x) := by
  rw [psdSqrt_permCovMatrix hP]; exact isPermInvariant_add_permCovMatrix_mulVec hP hw₀ x

/-- General subspace support and almost-sure invariance characterization for a positive
semidefinite covariance matrix `M` whose column space equals a linear subspace `V`. -/
theorem ae_and_support_multivariateGaussian_of_subspace {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {V : Submodule ℝ (ι → ℝ)}
    (hrange : (LinearMap.range M.mulVecLin : Set (ι → ℝ)) = (V : Set (ι → ℝ))) :
    (∀ w₀ : EuclideanSpace ℝ ι, w₀.ofLp ∈ V → ∀ᵐ w ∂multivariateGaussian w₀ M, w.ofLp ∈ V) ∧
      (∀ w₀ : EuclideanSpace ℝ ι,
        (multivariateGaussian w₀ M).support = {w | w.ofLp ∈ V} ↔ w₀.ofLp ∈ V) := by
  have hlin : ∀ u : EuclideanSpace ℝ ι,
      u ∈ LinearMap.range (Matrix.toEuclideanLin M) ↔ u.ofLp ∈ V := fun u ↦ by
    simp only [LinearMap.mem_range]
    have hu : (∃ x : ι → ℝ, M.mulVecLin x = u.ofLp) ↔ u.ofLp ∈ V := by
      rw [← LinearMap.mem_range, ← SetLike.mem_coe, hrange, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ hu.mp ⟨x.ofLp, congr_arg WithLp.ofLp hx⟩,
      fun hv ↦ let ⟨x, hx⟩ := hu.mpr hv; ⟨WithLp.toLp 2 x, WithLp.ofLp_injective 2 hx⟩⟩
  refine ⟨fun w₀ hw₀ ↦ ?_, fun w₀ ↦ ?_⟩
  · filter_upwards [TauCeti.Probability.ae_mem_affineRange_multivariateGaussian hM w₀] with w hw
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hlin] at hw
    simpa [sub_add_cancel] using V.add_mem hw hw₀
  · rw [TauCeti.Probability.support_multivariateGaussian hM w₀]
    refine ⟨fun hsupp ↦ ?_, fun hw₀ ↦ ?_⟩
    · have h0 : w₀ ∈ (AffineSubspace.mk' w₀ (LinearMap.range (Matrix.toEuclideanLin M)) :
          Set (EuclideanSpace ℝ ι)) := AffineSubspace.self_mem_mk' _ _
      rwa [hsupp] at h0
    · ext w; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, hlin, Set.mem_ofPred_eq]
      exact V.sub_mem_iff_left hw₀

/-- The column space (range) of `permCovMatrix P` equals the subspace of
$\boldsymbol{P}$-invariant vectors. -/
theorem range_permCovMatrix_eq_permInvariant {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix) :
    (LinearMap.range (permCovMatrix P).mulVecLin : Set (ι → ℝ)) =
      {w | IsPermInvariant P w} := by
  ext w
  simp only [SetLike.mem_coe, LinearMap.mem_range, Matrix.mulVecLin_apply, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ by
      simpa using isPermInvariant_add_permCovMatrix_mulVec hP
        (isPermInvariant_iff.mpr (Matrix.mulVec_zero P)) x, fun hw ↦ ⟨w, ?_⟩⟩
  have hKne : (permOrder P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_permOrder hP))
  rw [permCovMatrix_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Finset.sum_congr rfl (fun k _ ↦ pow_mulVec_of_isPermInvariant hw k), Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hKne, one_smul]

private lemma mem_ker_one_sub_iff (P : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ∈ LinearMap.ker (1 - P).mulVecLin ↔ IsPermInvariant P u := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, one_sub_mulVec_eq_zero_iff_isPermInvariant]

/-- Samples drawn from `multivariateGaussian w₀ (permCovMatrix P)` are almost surely
$\boldsymbol{P}$-invariant whenever `w₀.ofLp` is $\boldsymbol{P}$-invariant. -/
theorem ae_isPermInvariant_multivariateGaussian {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    {w₀ : EuclideanSpace ℝ ι} (hw₀ : IsPermInvariant P w₀.ofLp) :
    ∀ᵐ w ∂multivariateGaussian w₀ (permCovMatrix P), IsPermInvariant P w.ofLp := by
  simp_rw [← mem_ker_one_sub_iff]
  exact (ae_and_support_multivariateGaussian_of_subspace (posSemidef_permCovMatrix hP)
    ((range_permCovMatrix_eq_permInvariant hP).trans
      (Set.ext (mem_ker_one_sub_iff P)).symm)).1 w₀ ((mem_ker_one_sub_iff P _).mpr hw₀)

/-- Support, mean, and covariance characterization of
`multivariateGaussian w₀ (permCovMatrix P)` on $\boldsymbol{P}$-invariant vectors. -/
theorem permInvariant_gaussian_support_iff {P : Matrix ι ι ℝ} (hP : P.IsPermutationMatrix)
    (w₀ : EuclideanSpace ℝ ι) :
    ((multivariateGaussian w₀ (permCovMatrix P)).support = {w | IsPermInvariant P w.ofLp} ↔
        IsPermInvariant P w₀.ofLp) ∧
      ∫ w, w ∂multivariateGaussian w₀ (permCovMatrix P) = w₀ ∧
      TauCeti.covMatrix (multivariateGaussian w₀ (permCovMatrix P)) = permCovMatrix P := by
  have hiff := (ae_and_support_multivariateGaussian_of_subspace (posSemidef_permCovMatrix hP)
    ((range_permCovMatrix_eq_permInvariant hP).trans
      (Set.ext (mem_ker_one_sub_iff P)).symm)).2 w₀
  simp_rw [mem_ker_one_sub_iff] at hiff
  exact ⟨hiff, integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian w₀ (posSemidef_permCovMatrix hP)⟩

end PermCov

/-! ### 3. Matrix-free iterative sampling of `P`-invariant Gaussian priors -/

/-- Single loop step `(w, x) ↦ (w + x, x ∘ σ)` of the matrix-free permutation-invariant
sampler. -/
def fastSampleStep {ι : Type*} (σ : Equiv.Perm ι)
    (s : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (s.1 + s.2, s.2 ∘ σ)

theorem fastSampleStep_def {ι : Type*} (σ : Equiv.Perm ι) (s : (ι → ℝ) × (ι → ℝ)) :
    fastSampleStep σ s = (s.1 + s.2, s.2 ∘ σ) := by rfl

private lemma fastSampleStep_iterate {ι : Type*} (σ : Equiv.Perm ι) (w x₀ : ι → ℝ) (m : ℕ) :
    (fastSampleStep σ)^[m] (w, x₀) =
      (w + ∑ k ∈ Finset.range m, x₀ ∘ (σ ^ k), x₀ ∘ (σ ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, fastSampleStep_def, Finset.sum_range_succ, add_assoc]
    exact Prod.ext rfl (by ext i; simp [pow_succ])

section FastSample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-free iterative sampler computing `(w, x) ↦ (w + x, x ∘ σ)` for
`K = permOrder (σ.permMatrix ℝ)` iterations starting from `(K • w₀, x₀)` and dividing by `K`. -/
noncomputable def fastSamplePerm (w₀ : ι → ℝ) (σ : Equiv.Perm ι) (x₀ : ι → ℝ) : ι → ℝ :=
  let K := permOrder (σ.permMatrix ℝ)
  (K : ℝ)⁻¹ • ((fastSampleStep σ)^[K] ((K : ℝ) • w₀, x₀)).1

theorem fastSamplePerm_def (w₀ : ι → ℝ) (σ : Equiv.Perm ι) (x₀ : ι → ℝ) :
    fastSamplePerm w₀ σ x₀ =
      (permOrder (σ.permMatrix ℝ) : ℝ)⁻¹ •
        ((fastSampleStep σ)^[permOrder (σ.permMatrix ℝ)]
          ((permOrder (σ.permMatrix ℝ) : ℝ) • w₀, x₀)).1 := by rfl

/-- The matrix-free loop `fastSamplePerm w₀ σ x₀` computes the exact affine projection
`w₀ + permCovMatrix (σ.permMatrix ℝ) *ᵥ x₀`. -/
theorem fastSamplePerm_eq (w₀ : ι → ℝ) (σ : Equiv.Perm ι) (x₀ : ι → ℝ) :
    fastSamplePerm w₀ σ x₀ = w₀ + permCovMatrix (σ.permMatrix ℝ) *ᵥ x₀ := by
  set P := σ.permMatrix ℝ
  set K := permOrder P
  have hP : P.IsPermutationMatrix := (Matrix.isPermutationMatrix_def P).mpr ⟨σ, rfl⟩
  have hK1 : 1 ≤ K := one_le_permOrder hP
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK1)
  rw [fastSamplePerm_def, fastSampleStep_iterate]
  have hrange : ∑ k ∈ Finset.range K, x₀ ∘ (σ ^ k) =
      ∑ k ∈ Finset.Icc 1 K, (P ^ k) *ᵥ x₀ := by
    refine Finset.sum_nbij (fun k ↦ if k = 0 then K else k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; split_ifs <;> omega
    · intro k₁ hk₁ k₂ hk₂ hfeq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0 <;>
        simp only [h1, h2, ↓reduceIte] at hfeq <;> omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm; rw [Set.mem_image]
      refine ⟨if m = K then 0 else m, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]; split_ifs <;> omega
      · by_cases hmK : m = K
        · simp [hmK]
        · have hne : m ≠ 0 := by omega
          simp [hmK, hne]
    · intro k _
      split_ifs with hk0
      · rw [hk0, pow_zero, Equiv.Perm.coe_one, Function.comp_id, pow_permOrder_eq_one,
          Matrix.one_mulVec]
      · rw [permMatrix_pow, Matrix.permMatrix_mulVec]
  rw [hrange, smul_add, smul_smul, inv_mul_cancel₀ hKne, one_smul, permCovMatrix_def,
    Matrix.smul_mulVec, Matrix.sum_mulVec]

/-- Pushing forward `stdGaussian (EuclideanSpace ℝ ι)` along `fastSamplePerm` yields
`multivariateGaussian w₀ (permCovMatrix (σ.permMatrix ℝ))`. -/
theorem map_stdGaussian_fastSamplePerm (w₀ : EuclideanSpace ℝ ι) (σ : Equiv.Perm ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun x ↦ WithLp.toLp 2 (fastSamplePerm w₀.ofLp σ x.ofLp)) =
      multivariateGaussian w₀ (permCovMatrix (σ.permMatrix ℝ)) := by
  set P := σ.permMatrix ℝ
  have hP : P.IsPermutationMatrix := (Matrix.isPermutationMatrix_def P).mpr ⟨σ, rfl⟩
  have hfactor : IsCovSqrtFactor (permCovMatrix P) (permCovMatrix P) :=
    isCovSqrtFactor_self_of_isSymm_of_idempotent (isSymm_permCovMatrix hP)
      (isIdempotentElem_permCovMatrix hP)
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fastSamplePerm w₀.ofLp σ x.ofLp)) =
      (fun x : EuclideanSpace ℝ ι ↦ w₀ + (permCovMatrix P).toEuclideanLin x) := by
    ext x i
    change fastSamplePerm w₀.ofLp σ x.ofLp i = (w₀.ofLp + permCovMatrix P *ᵥ x.ofLp) i
    rw [fastSamplePerm_eq]
  rw [hfun]
  exact map_stdGaussian_of_isCovSqrtFactor w₀ hfactor

end FastSample

end Papers.arxiv_2406_17597
