module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.MeansDefs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Multi-Variable Operator Power Means (`\mathcal{A}`, `\mathcal{H}`, `\mathrm{LE}`, `Q_p`)

Definitions and algebraic invariance APIs for the multi-variable means in `arXiv:2407.07438v1`:
1. Positive probability vectors `IsPosProbVec` (`\Delta_n`, `main.tex:445`) and block replication
   `replicateProbVec`, `replicateTuple` (`main.tex:618-620`).
2. Weighted arithmetic mean `arithMean` (`\mathcal{A}`), harmonic mean `harmMean` (`\mathcal{H}`),
   log-Euclidean mean `logEuclidMean` (`\mathrm{LE}`), and quasi-arithmetic mean `quasiArithMean`
   (`Q_p`, `main.tex:445-462`).
3. Strict positivity, `Q_1 = \mathcal{A}`, `Q_{-1} = \mathcal{H}`, duality `\eqref{E:quasi-dual}`
   (`quasiArithMean_neg`), idempotence on constant tuples, scaling homogeneity, unitary
   congruence invariance, permutation invariance, block-replication invariance, and Loewner
   monotonicity of `arithMean` and `harmMean`.

## Main declarations

* Probability simplex & tuple transforms: `IsPosProbVec`, `isPosProbVec_iff`,
  `IsPosProbVec.nonempty`, `IsPosProbVec.perm`, `replicateProbVec`, `replicateTuple`,
  `IsPosProbVec.replicate`.
* Multi-variable means: `arithMean`, `arithMean_def`, `harmMean`, `harmMean_def`,
  `logEuclidMean`, `logEuclidMean_def`, `quasiArithMean`, `quasiArithMean_def`.
* Identities & invariances: `quasiArithMean_one`, `quasiArithMean_neg_one`,
  `quasiArithMean_neg`, `arithMean_smul`, `harmMean_smul`, `logEuclidMean_smul`,
  `quasiArithMean_smul`, `arithMean_unitary_conj`, `harmMean_unitary_conj`,
  `logEuclidMean_unitary_conj`, `quasiArithMean_unitary_conj`, `arithMean_perm`, `harmMean_perm`,
  `logEuclidMean_perm`, `quasiArithMean_perm`, `arithMean_replicate`, `harmMean_replicate`,
  `logEuclidMean_replicate`, `quasiArithMean_replicate`, `arithMean_mono`, `harmMean_mono`.
-/

public section

namespace Papers.arxiv_2407_07438

open Finset Ring Set
open scoped CStarAlgebra

section PosProbVec

/-- Positive probability vector $\omega = (w_1, \dots, w_n) \in \Delta_n$ (`main.tex:445`):
strictly positive weights summing to `1`. -/
def IsPosProbVec {n : ℕ} (ω : Fin n → ℝ) : Prop :=
  (∀ j, 0 < ω j) ∧ ∑ j, ω j = 1

/-- Definitional unfolding of `IsPosProbVec`. -/
theorem isPosProbVec_def {n : ℕ} (ω : Fin n → ℝ) :
    IsPosProbVec ω ↔ (∀ j, 0 < ω j) ∧ ∑ j, ω j = 1 := Iff.rfl

@[simp]
theorem isPosProbVec_iff {n : ℕ} (ω : Fin n → ℝ) :
    IsPosProbVec ω ↔ (∀ j, 0 < ω j) ∧ ∑ j, ω j = 1 := Iff.rfl

theorem IsPosProbVec.pos {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) (j : Fin n) :
    0 < ω j := hω.1 j

theorem IsPosProbVec.nonneg {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) (j : Fin n) :
    0 ≤ ω j := (hω.1 j).le

theorem IsPosProbVec.sum_eq_one {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) :
    ∑ j, ω j = 1 := hω.2

theorem IsPosProbVec.nonempty {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) :
    Nonempty (Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hω.sum_eq_one
  simp [Finset.univ_eq_empty] at hsum

theorem IsPosProbVec.perm {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    (σ : Equiv.Perm (Fin n)) : IsPosProbVec (fun j ↦ ω (σ j)) :=
  ⟨fun j ↦ hω.pos (σ j), by rw [Equiv.sum_comp σ ω, hω.sum_eq_one]⟩

/-- Block-replicated weight vector
$\omega^{(k)} = \frac{1}{k}(\omega, \dots, \omega) \in \Delta_{kn}$ (`main.tex:619`). -/
@[expose] noncomputable def replicateProbVec {n : ℕ} (k : ℕ) (ω : Fin n → ℝ) :
    Fin (k * n) → ℝ :=
  fun p ↦ (k : ℝ)⁻¹ * ω (finProdFinEquiv.symm p).2

/-- Block-replicated operator tuple $\mathbb{A}^{(k)}$ on `Fin (k * n)` (`main.tex:618`). -/
@[expose] def replicateTuple {A : Type*} {n : ℕ} (k : ℕ) (a : Fin n → A) :
    Fin (k * n) → A :=
  fun p ↦ a (finProdFinEquiv.symm p).2

theorem IsPosProbVec.replicate {n k : ℕ} (hk : 0 < k) {ω : Fin n → ℝ} (hω : IsPosProbVec ω) :
    IsPosProbVec (replicateProbVec k ω) := by
  refine ⟨fun p ↦ mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)) (hω.pos _), ?_⟩
  change ∑ p : Fin (k * n), (k : ℝ)⁻¹ * ω (finProdFinEquiv.symm p).2 = 1
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin k × Fin n ↦ (k : ℝ)⁻¹ * ω q.2), Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hω.sum_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0)]

end PosProbVec

section MultiVarMeans

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma isSelfAdjoint_sum {n : ℕ} (f : Fin n → A) (hf : ∀ j, IsSelfAdjoint (f j)) :
    IsSelfAdjoint (∑ j, f j) := by
  rw [isSelfAdjoint_iff, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (hf j).star_eq

/-- Weighted arithmetic mean $\mathcal{A}(\omega; \mathbb{A}) = \sum_{j=1}^n w_j A_j$
(`main.tex:452`). -/
@[expose] noncomputable def arithMean {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) : A :=
  ∑ j, ω j • a j

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `arithMean`. -/
theorem arithMean_def {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    arithMean ω a = ∑ j, ω j • a j := rfl

omit [PartialOrder A] [StarOrderedRing A] in
@[grind =]
lemma arithMean_apply {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    arithMean ω a = ∑ j, ω j • a j := rfl

/-- Weighted harmonic mean
$\mathcal{H}(\omega; \mathbb{A}) = (\sum_{j=1}^n w_j A_j^{-1})^{-1}$ (`main.tex:452`). -/
@[expose] noncomputable def harmMean {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) : A :=
  (∑ j, ω j • (a j)⁻¹ʳ)⁻¹ʳ

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `harmMean`. -/
theorem harmMean_def {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    harmMean ω a = (∑ j, ω j • (a j)⁻¹ʳ)⁻¹ʳ := rfl

omit [PartialOrder A] [StarOrderedRing A] in
@[grind =]
lemma harmMean_apply {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    harmMean ω a = (∑ j, ω j • (a j)⁻¹ʳ)⁻¹ʳ := rfl

/-- Weighted log-Euclidean mean
$\mathrm{LE}(\omega; \mathbb{A}) = \exp(\sum_{j=1}^n w_j \log A_j)$ (`main.tex:457`). -/
@[expose] noncomputable def logEuclidMean {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) : A :=
  NormedSpace.exp (∑ j, ω j • CFC.log (a j))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `logEuclidMean`. -/
theorem logEuclidMean_def {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    logEuclidMean ω a = NormedSpace.exp (∑ j, ω j • CFC.log (a j)) := rfl

omit [PartialOrder A] [StarOrderedRing A] in
@[grind =]
lemma logEuclidMean_apply {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    logEuclidMean ω a = NormedSpace.exp (∑ j, ω j • CFC.log (a j)) := rfl

/-- Weighted quasi-arithmetic (Hölder) mean of order `p ≠ 0`:
$Q_p(\omega; \mathbb{A}) = (\sum_{j=1}^n w_j A_j^p)^{1/p}$ (`main.tex:447`). -/
@[expose] noncomputable def quasiArithMean (p : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) : A :=
  (∑ j, ω j • (a j) ^ p) ^ (1 / p)

/-- Definitional unfolding of `quasiArithMean`. -/
theorem quasiArithMean_def (p : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    quasiArithMean p ω a = (∑ j, ω j • (a j) ^ p) ^ (1 / p) := rfl

@[grind =]
lemma quasiArithMean_apply (p : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    quasiArithMean p ω a = (∑ j, ω j • (a j) ^ p) ^ (1 / p) := rfl

theorem isStrictlyPositive_arithMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    IsStrictlyPositive (arithMean ω a) :=
  isStrictlyPositive_sum hω.pos hω.sum_eq_one ha

theorem isStrictlyPositive_harmMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    IsStrictlyPositive (harmMean ω a) :=
  (isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse).ringInverse

omit [PartialOrder A] [StarOrderedRing A] in
private lemma isSelfAdjoint_smul_real (r : ℝ) {x : A} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (r • x) := by
  rw [isSelfAdjoint_iff, star_smul, star_trivial, hx.star_eq]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma isSelfAdjoint_cfc_log (x : A) : IsSelfAdjoint (CFC.log x) := by
  by_cases hx : IsSelfAdjoint x
  · rw [CFC.log]; exact cfc_predicate Real.log x
  · simp [CFC.log, cfc_apply_of_not_predicate x hx]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exp_smul_one_eq {r : ℝ} :
    NormedSpace.exp (r • (1 : A)) = Real.exp r • (1 : A) := by
  have hsa : IsSelfAdjoint (r • (1 : A)) :=
    isSelfAdjoint_smul_real r (isSelfAdjoint_iff.mpr (star_one A))
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, ← Algebra.algebraMap_eq_smul_one,
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

theorem isStrictlyPositive_logEuclidMean {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) :
    IsStrictlyPositive (logEuclidMean ω a) :=
  isStrictlyPositive_exp (isSelfAdjoint_sum _ fun j ↦
    isSelfAdjoint_smul_real (ω j) (isSelfAdjoint_cfc_log (a j)))

theorem isStrictlyPositive_quasiArithMean (p : ℝ) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    IsStrictlyPositive (quasiArithMean p ω a) :=
  (isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p).rpow _ (1 / p)

theorem log_pos_smul {c : ℝ} (hc : 0 < c) {x : A} (hx : IsStrictlyPositive x) :
    CFC.log (c • x) = Real.log c • (1 : A) + CFC.log x := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hexp_eq : NormedSpace.exp (Real.log c • (1 : A) + CFC.log x) = c • x := by
    have hcomm : Commute (Real.log c • (1 : A)) (CFC.log x) := by
      change (Real.log c • (1 : A)) * CFC.log x = CFC.log x * (Real.log c • (1 : A))
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [NormedSpace.exp_add_of_commute hcomm, exp_smul_one_eq, Real.exp_log hc,
      CFC.exp_log x hx, smul_mul_assoc, one_mul]
  have hsa : IsSelfAdjoint (Real.log c • (1 : A) + CFC.log x) :=
    (isSelfAdjoint_smul_real _ (isSelfAdjoint_iff.mpr (star_one A))).add (isSelfAdjoint_cfc_log x)
  rw [← hexp_eq, CFC.log_exp _ hsa]

private lemma rpow_neg_one_eq_ringInverse {x : A} (hx : IsStrictlyPositive x) :
    x ^ (-1 : ℝ) = x⁻¹ʳ :=
  (CFC.inverse_eq_rpow_neg_one hx).symm

theorem quasiArithMean_one {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean 1 ω a = arithMean ω a := by
  have hsum_sp := isStrictlyPositive_arithMean hω ha
  have hj (j : Fin n) : (a j) ^ (1 : ℝ) = a j := CFC.rpow_one (a j) (ha j).nonneg
  rw [quasiArithMean_def, div_one]
  simp_rw [hj]
  exact CFC.rpow_one _ hsum_sp.nonneg

theorem quasiArithMean_neg_one {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean (-1) ω a = harmMean ω a := by
  have hsum_sp := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  have hj (j : Fin n) : (a j) ^ (-1 : ℝ) = (a j)⁻¹ʳ := rpow_neg_one_eq_ringInverse (ha j)
  rw [quasiArithMean_def, show (1 / (-1 : ℝ)) = -1 by norm_num]
  simp_rw [hj]
  exact rpow_neg_one_eq_ringInverse hsum_sp

/-- Duality `\eqref{E:quasi-dual}` (`main.tex:461`):
$Q_p(\omega; \mathbb{A}) = Q_{-p}(\omega; \mathbb{A}^{-1})^{-1}$ for `p ≠ 0`. -/
theorem quasiArithMean_neg {p : ℝ} (_hp : p ≠ 0) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean p ω a = (quasiArithMean (-p) ω (fun j ↦ (a j)⁻¹ʳ))⁻¹ʳ := by
  have hinv_rpow {x : A} (hx : IsStrictlyPositive x) (q : ℝ) : x ^ q = (x⁻¹ʳ) ^ (-q) := by
    calc x ^ q = (hx.isUnit.unit : A) ^ (-(-q)) := by rw [neg_neg, IsUnit.unit_spec]
      _ = ((hx.isUnit.unit⁻¹ : Aˣ) : A) ^ (-q) :=
          CFC.rpow_neg hx.isUnit.unit (-q) (by simpa [IsUnit.unit_spec] using hx.nonneg)
      _ = (x⁻¹ʳ) ^ (-q) := by rw [← Ring.inverse_unit, IsUnit.unit_spec]
  have hsum_eq : ∑ j, ω j • (a j) ^ p = ∑ j, ω j • ((a j)⁻¹ʳ) ^ (-p) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinv_rpow (ha j) p]
  have hs := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse.rpow _ (-p)
  rw [quasiArithMean_def, quasiArithMean_def, hsum_eq, show 1 / -p = -(1 / p) by ring]
  have hpow : (((∑ j, ω j • (a j)⁻¹ʳ ^ (-p)) ^ (1 / p)) ^ (-1 : ℝ)) =
      (∑ j, ω j • (a j)⁻¹ʳ ^ (-p)) ^ (-(1 / p)) := by
    rw [CFC.rpow_rpow _ (1 / p) (-1) hs, mul_neg_one]
  calc (∑ j, ω j • (a j)⁻¹ʳ ^ (-p)) ^ (1 / p)
      = (((∑ j, ω j • (a j)⁻¹ʳ ^ (-p)) ^ (1 / p))⁻¹ʳ)⁻¹ʳ :=
          (Ring.inverse_inverse (hs.rpow _ (1 / p)).isUnit).symm
    _ = (((∑ j, ω j • (a j)⁻¹ʳ ^ (-p)) ^ (1 / p)) ^ (-1 : ℝ))⁻¹ʳ := by
          rw [rpow_neg_one_eq_ringInverse (hs.rpow _ (1 / p))]
    _ = ((∑ j, ω j • (a j)⁻¹ʳ ^ (-p)) ^ (-(1 / p)))⁻¹ʳ := by rw [hpow]

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean_const {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) (x : A) :
    arithMean ω (fun _ ↦ x) = x := by
  rw [arithMean_def, ← Finset.sum_smul, hω.sum_eq_one, one_smul]

omit [StarOrderedRing A] in
theorem harmMean_const {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {x : A} (hx : IsStrictlyPositive x) :
    harmMean ω (fun _ ↦ x) = x := by
  rw [harmMean_def, ← Finset.sum_smul, hω.sum_eq_one, one_smul, Ring.inverse_inverse hx.isUnit]

theorem logEuclidMean_const {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {x : A} (hx : IsStrictlyPositive x) :
    logEuclidMean ω (fun _ ↦ x) = x := by
  rw [logEuclidMean_def, ← Finset.sum_smul, hω.sum_eq_one, one_smul, CFC.exp_log x hx]

theorem quasiArithMean_const {p : ℝ} (hp : p ≠ 0) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {x : A} (hx : IsStrictlyPositive x) :
    quasiArithMean p ω (fun _ ↦ x) = x := by
  rw [quasiArithMean_def, ← Finset.sum_smul, hω.sum_eq_one, one_smul, CFC.rpow_rpow x p (1 / p) hx,
    mul_one_div_cancel hp, CFC.rpow_one x hx.nonneg]

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean_smul {n : ℕ} (ω : Fin n → ℝ) (c : ℝ) (a : Fin n → A) :
    arithMean ω (fun j ↦ c • a j) = c • arithMean ω a := by
  simp only [arithMean_def, Finset.smul_sum, smul_comm c]

theorem harmMean_smul {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {c : ℝ} (hc : 0 < c)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    harmMean ω (fun j ↦ c • a j) = c • harmMean ω a := by
  have hs := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  have hj (j : Fin n) : (c • a j)⁻¹ʳ = c⁻¹ • (a j)⁻¹ʳ := ringInverse_pos_smul hc (ha j).isUnit
  rw [harmMean_def, harmMean_def]
  simp_rw [hj, smul_comm (ω _), ← Finset.smul_sum, ringInverse_pos_smul (inv_pos.mpr hc) hs.isUnit,
    inv_inv]

theorem logEuclidMean_smul {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {c : ℝ} (hc : 0 < c)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    logEuclidMean ω (fun j ↦ c • a j) = c • logEuclidMean ω a := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hj (j : Fin n) : CFC.log (c • a j) = Real.log c • (1 : A) + CFC.log (a j) :=
    log_pos_smul hc (ha j)
  rw [logEuclidMean_def, logEuclidMean_def]
  simp_rw [hj, smul_add, Finset.sum_add_distrib, smul_smul,
    ← Finset.sum_smul, show ∑ j, ω j * Real.log c = Real.log c by
      rw [← Finset.sum_mul, hω.sum_eq_one, one_mul]]
  have hcomm : Commute (Real.log c • (1 : A)) (∑ j, ω j • CFC.log (a j)) := by
    change (Real.log c • (1 : A)) * _ = _ * (Real.log c • (1 : A))
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [NormedSpace.exp_add_of_commute hcomm, exp_smul_one_eq, Real.exp_log hc, smul_mul_assoc,
    one_mul]

theorem quasiArithMean_smul {p : ℝ} (hp : p ≠ 0) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {c : ℝ} (hc : 0 < c) {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean p ω (fun j ↦ c • a j) = c • quasiArithMean p ω a := by
  have hs := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p
  have hj (j : Fin n) : (c • a j) ^ p = c ^ p • (a j) ^ p :=
    CStarAlgebra.smul_rpow_of_isStrictlyPositive hc (ha j) p
  rw [quasiArithMean_def, quasiArithMean_def]
  simp_rw [hj, smul_comm (ω _), ← Finset.smul_sum,
    CStarAlgebra.smul_rpow_of_isStrictlyPositive (Real.rpow_pos_of_pos hc p) hs (1 / p),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp, Real.rpow_one]

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean_unitary_conj {n : ℕ} (ω : Fin n → ℝ) {u : A} (a : Fin n → A) :
    arithMean ω (fun j ↦ u * a j * star u) = u * arithMean ω a * star u := by
  simp only [arithMean_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem harmMean_unitary_conj {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {u : A}
    (hu : u ∈ unitary A) {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    harmMean ω (fun j ↦ u * a j * star u) = u * harmMean ω a * star u := by
  have hu_unit := isUnit_of_mem_unitary hu
  have hstar_inv : (↑hu_unit.unit⁻¹ : A) = star u :=
    IsUnit.mul_left_cancel hu_unit (by rw [hu_unit.mul_val_inv, Unitary.mul_star_self_of_mem hu])
  have hconj_inv {x : A} (hx : IsUnit x) : (u * x * star u)⁻¹ʳ = u * x⁻¹ʳ * star u := by
    have h := ringInverse_conj_of_isUnit hu_unit hx
    rwa [hstar_inv, star_star] at h
  have hs := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  have hj (j : Fin n) :
      ω j • (u * a j * star u)⁻¹ʳ = u * (ω j • (a j)⁻¹ʳ) * star u := by
    rw [hconj_inv (ha j).isUnit, ← smul_mul_assoc, ← mul_smul_comm]
  rw [harmMean_def, harmMean_def]
  simp_rw [hj, ← Finset.sum_mul, ← Finset.mul_sum]
  exact hconj_inv hs.isUnit

omit [PartialOrder A] [StarOrderedRing A] in
private lemma exp_unitary_conj {u x : A} (hu : u ∈ unitary A) (hx : IsSelfAdjoint x) :
    NormedSpace.exp (u * x * star u) = u * NormedSpace.exp x * star u := by
  have hU1 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
  have hU2 : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have hux : IsSelfAdjoint (u * x * star u) := by
    rw [isSelfAdjoint_iff, star_mul, star_mul, star_star, hx.star_eq, mul_assoc]
  rw [← CFC.real_exp_eq_normedSpace_exp hux, ← CFC.real_exp_eq_normedSpace_exp hx]
  have hinter := cfc_mul_eq_mul_cfc_of_intertwine hux hx
    (by rw [mul_assoc, mul_assoc u x, hU2, mul_one] : (u * x * star u) * u = u * x) Real.exp
    Real.continuous_exp.continuousOn Real.continuous_exp.continuousOn
  calc cfc Real.exp (u * x * star u)
      = cfc Real.exp (u * x * star u) * (u * star u) := by rw [hU1, mul_one]
    _ = (cfc Real.exp (u * x * star u) * u) * star u := by simp only [mul_assoc]
    _ = u * cfc Real.exp x * star u := by rw [hinter]

theorem logEuclidMean_unitary_conj {n : ℕ} (ω : Fin n → ℝ) {u : A} (hu : u ∈ unitary A)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    logEuclidMean ω (fun j ↦ u * a j * star u) = u * logEuclidMean ω a * star u := by
  have hsa : IsSelfAdjoint (∑ j, ω j • CFC.log (a j)) :=
    isSelfAdjoint_sum _ fun j ↦ isSelfAdjoint_smul_real (ω j) (isSelfAdjoint_cfc_log (a j))
  have hj (j : Fin n) :
      ω j • CFC.log (u * a j * star u) = u * (ω j • CFC.log (a j)) * star u := by
    rw [log_unitary_conj hu (ha j), ← smul_mul_assoc, ← mul_smul_comm]
  rw [logEuclidMean_def, logEuclidMean_def]
  simp_rw [hj, ← Finset.sum_mul, ← Finset.mul_sum]
  exact exp_unitary_conj hu hsa

theorem quasiArithMean_unitary_conj (p : ℝ) {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {u : A} (hu : u ∈ unitary A) {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    quasiArithMean p ω (fun j ↦ u * a j * star u) = u * quasiArithMean p ω a * star u := by
  have hs := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow (a j) p
  have hj (j : Fin n) :
      ω j • (u * a j * star u) ^ p = u * (ω j • (a j) ^ p) * star u := by
    rw [rpow_unitary_conj hu (ha j) p, ← smul_mul_assoc, ← mul_smul_comm]
  rw [quasiArithMean_def, quasiArithMean_def]
  simp_rw [hj, ← Finset.sum_mul, ← Finset.mul_sum]
  exact rpow_unitary_conj hu hs (1 / p)

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean_perm {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    arithMean (fun j ↦ ω (σ j)) (fun j ↦ a (σ j)) = arithMean ω a := by
  simpa only [arithMean_def] using Equiv.sum_comp σ (fun j ↦ ω j • a j)

omit [PartialOrder A] [StarOrderedRing A] in
theorem harmMean_perm {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    harmMean (fun j ↦ ω (σ j)) (fun j ↦ a (σ j)) = harmMean ω a := by
  simp only [harmMean_def, Equiv.sum_comp σ (fun j ↦ ω j • (a j)⁻¹ʳ)]

omit [PartialOrder A] [StarOrderedRing A] in
theorem logEuclidMean_perm {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    logEuclidMean (fun j ↦ ω (σ j)) (fun j ↦ a (σ j)) = logEuclidMean ω a := by
  simp only [logEuclidMean_def, Equiv.sum_comp σ (fun j ↦ ω j • CFC.log (a j))]

theorem quasiArithMean_perm (p : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A)
    (σ : Equiv.Perm (Fin n)) :
    quasiArithMean p (fun j ↦ ω (σ j)) (fun j ↦ a (σ j)) = quasiArithMean p ω a := by
  simp only [quasiArithMean_def, Equiv.sum_comp σ (fun j ↦ ω j • (a j) ^ p)]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma sum_replicate_eq {n k : ℕ} (hk : 0 < k) (ω : Fin n → ℝ) (f : Fin n → A) :
    ∑ p : Fin (k * n), replicateProbVec k ω p • f (finProdFinEquiv.symm p).2 =
      ∑ j : Fin n, ω j • f j := by
  dsimp only [replicateProbVec]
  rw [Equiv.sum_comp finProdFinEquiv.symm
      (fun q : Fin k × Fin n ↦ ((k : ℝ)⁻¹ * ω q.2) • f q.2), Fintype.sum_prod_type]
  simp_rw [← smul_smul, ← Finset.smul_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ k,
    smul_smul, inv_mul_cancel₀ (by positivity : (k : ℝ) ≠ 0), one_smul]

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean_replicate {n k : ℕ} (hk : 0 < k) (ω : Fin n → ℝ) (a : Fin n → A) :
    arithMean (replicateProbVec k ω) (replicateTuple k a) = arithMean ω a := by
  rw [arithMean_def, arithMean_def]
  dsimp only [replicateTuple]
  exact sum_replicate_eq hk ω a

omit [PartialOrder A] [StarOrderedRing A] in
theorem harmMean_replicate {n k : ℕ} (hk : 0 < k) (ω : Fin n → ℝ) (a : Fin n → A) :
    harmMean (replicateProbVec k ω) (replicateTuple k a) = harmMean ω a := by
  rw [harmMean_def, harmMean_def]
  dsimp only [replicateTuple]
  rw [sum_replicate_eq hk ω (fun j ↦ (a j)⁻¹ʳ)]

omit [PartialOrder A] [StarOrderedRing A] in
theorem logEuclidMean_replicate {n k : ℕ} (hk : 0 < k) (ω : Fin n → ℝ) (a : Fin n → A) :
    logEuclidMean (replicateProbVec k ω) (replicateTuple k a) = logEuclidMean ω a := by
  rw [logEuclidMean_def, logEuclidMean_def]
  dsimp only [replicateTuple]
  rw [sum_replicate_eq hk ω (fun j ↦ CFC.log (a j))]

theorem quasiArithMean_replicate (p : ℝ) {n k : ℕ} (hk : 0 < k) (ω : Fin n → ℝ) (a : Fin n → A) :
    quasiArithMean p (replicateProbVec k ω) (replicateTuple k a) = quasiArithMean p ω a := by
  rw [quasiArithMean_def, quasiArithMean_def]
  dsimp only [replicateTuple]
  rw [sum_replicate_eq hk ω (fun j ↦ (a j) ^ p)]

theorem arithMean_mono {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a b : Fin n → A}
    (hab : ∀ j, a j ≤ b j) :
    arithMean ω a ≤ arithMean ω b :=
  Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left (hab j) (hω.nonneg j)

theorem harmMean_mono {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {a b : Fin n → A}
    (ha : ∀ j, IsStrictlyPositive (a j)) (hb : ∀ j, IsStrictlyPositive (b j))
    (hab : ∀ j, a j ≤ b j) :
    harmMean ω a ≤ harmMean ω b := by
  have hSa := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  have hSb := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (hb j).ringInverse
  rw [harmMean_def, harmMean_def, ringInverse_le_ringInverse_iff hSa hSb]
  exact Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left
    ((ringInverse_le_ringInverse_iff (hb j) (ha j)).mpr (hab j)) (hω.nonneg j)

end MultiVarMeans

end Papers.arxiv_2407_07438
