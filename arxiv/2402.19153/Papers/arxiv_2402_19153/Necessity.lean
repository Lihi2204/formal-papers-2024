module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, H. Render, "Asympotic bounds
   for Bombieri's inequality on products of homogeneous polynomials", arXiv:2402.19153 (v1),
   https://arxiv.org/abs/2402.19153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19153.Background

import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Necessity Bounds via Powers of Hermitian Linear Forms

This module formalizes Section 4 (the necessity direction) and the repaired upper-bound statements
from Section 1 of J. M. Aldaz and H. Render, *Asympotic bounds for Bombieri's inequality on
products of homogeneous polynomials* (`arXiv:2402.19153v1`), proved under standard Lean axioms:

1. **Hermitian linear form $\langle z, c \rangle_2$ and its apolar norm**: `hermitianLinearForm`
   ($z \mapsto \sum_{j=1}^d z_j \overline{c_j}$), homogeneity, conjugation, partial derivatives,
   and $\|\langle z, c \rangle_2^m\|_a = \sqrt{m!} \, \|c\|^m$.
2. **Differential action on $\langle z, c \rangle_2^m$ and Newman–Shapiro expansion**: exact action
   of `partialDeriv α` and `MvPolynomial.diffOp P` on `hermitianLinearForm c ^ m`, apolar norm of
   $P(D)(\langle z, c \rangle_2^m)$, and the exact multi-index expansion of
   $\|P(z) \langle z, c \rangle_2^m\|_a^2$.
3. **Downward propagation of common zeros and rank-deficient linear derivatives**: Euler-identity
   descent from common zeros of $\{\partial^\alpha P : |\alpha| = r\}$ to $|\alpha| \le r$,
   equality in Bombieri's inequality along $\langle z, c \rangle_2^m$ when order-$(k-1)$
   derivatives vanish, the linear-derivative subspace `linearDerivSubmodule` ($V_{k-1}(P)$), and
   vanishing of the Khavinson–Shapiro exponent $l(P) = 0$ when $\dim V_{k-1}(P) \le d - 1$.
4. **Asymptotic upper bounds, $I_m^a(P)$, and real-coefficient polynomials**: asymptotic
   $O(m^{k-\rho-1})$ upper bounds on $\|P(z) \langle z, c \rangle_2^m\|_a^2$, the explicit constant
   `ksUpperConstant` ($C_2$), the upper bound $l(P) \le k - \rho - 1$, the infimum upper bound
   $I_m^a(P) \le C_2 \sqrt{m^{k-\rho-1}}$, and existence of nonzero real homogeneous degree-$m$
   polynomials $q_m$ witnessing $\|P \cdot q_m\|_a^2 \le C \|q_m\|_a^2 m^{k-\rho-1}$.

## Main declarations

- `Papers.«arxiv-2402.19153».hermitianLinearForm`,
  `Papers.«arxiv-2402.19153».eval_hermitianLinearForm`,
  `Papers.«arxiv-2402.19153».eval_hermitianLinearForm_eq_inner`,
  `Papers.«arxiv-2402.19153».fischerNorm_hermitianLinearForm_pow`
- `Papers.«arxiv-2402.19153».partialDeriv_hermitianLinearForm_pow`,
  `Papers.«arxiv-2402.19153».diffOp_hermitianLinearForm_pow`,
  `Papers.«arxiv-2402.19153».fischerNorm_diffOp_hermitianLinearForm_pow`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_hermitianLinearForm_pow_sq`
- `Papers.«arxiv-2402.19153».eval_partialDeriv_eq_zero_of_le`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_hermitianLinearForm_pow_sq_eq_of_partialDeriv_eq_zero`,
  `Papers.«arxiv-2402.19153».linearDerivVec`, `Papers.«arxiv-2402.19153».linearDerivSubmodule`,
  `Papers.«arxiv-2402.19153».finrank_linearDerivSubmodule_eq_finrank_span_partialDeriv`,
  `Papers.«arxiv-2402.19153».exists_hermitianLinearForm_eq_and_khavinsonShapiroExponent_eq_zero`
- `Papers.«arxiv-2402.19153».exists_fischerNorm_mul_hermitianLinearForm_pow_sq_le`,
  `Papers.«arxiv-2402.19153».ksUpperConstant`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_hermitianLinearForm_conjVec_pow_le_of_conjCoeff_eq`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent_le_of_common_zero`,
  `Papers.«arxiv-2402.19153».exists_apolarInfProduct_le_of_common_zero`,
  `Papers.«arxiv-2402.19153».exists_real_homogeneous_fischerNorm_mul_sq_le`

## Source correspondence

- `main.tex`, Section 4 (lines 561–973):
  - Proposition 5 (`\label{Prop1}`, lines 574–606): `hermitianLinearForm`,
    `fischerNorm_hermitianLinearForm_pow`.
  - Proposition 6 (`\label{Prop2}`, lines 610–671): `partialDeriv_hermitianLinearForm_pow`,
    `diffOp_hermitianLinearForm_pow`, `fischerNorm_diffOp_hermitianLinearForm_pow`.
  - Theorem 7 (`\label{Thm3}`, lines 673–713): `fischerNorm_mul_hermitianLinearForm_pow_sq`.
  - Lemma 8 (`\label{Lem1}`, lines 715–752): `eval_partialDeriv_eq_zero_of_le`.
  - Corollary 9 (unlabelled, lines 755–796):
    `fischerNorm_mul_hermitianLinearForm_pow_sq_eq_of_partialDeriv_eq_zero`.
  - Corollary 10 (`\label{ell0}`, lines 798–827): `linearDerivVec`, `linearDerivSubmodule`,
    `finrank_linearDerivSubmodule_eq_finrank_span_partialDeriv`,
    `finrank_linearDerivSubmodule_le_iff_exists_common_zero`,
    `exists_hermitianLinearForm_eq_and_khavinsonShapiroExponent_eq_zero`.
  - Theorem 11 (unlabelled, lines 831–880): `exists_fischerNorm_mul_hermitianLinearForm_pow_sq_le`.
  - Corollary 12 (unlabelled, lines 891–972): `exists_real_homogeneous_fischerNorm_mul_sq_le`.
- `main.tex`, Section 1:
  - Theorem 1 (`\label{ThmMain1}`) eq. `\label{KSupper}` (lines 142–167): `ksUpperConstant`,
    `fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant`,
    `fischerNorm_mul_hermitianLinearForm_conjVec_pow_le_of_conjCoeff_eq`,
    `khavinsonShapiroExponent_le_of_common_zero`.
  - Corollary 2 (`\label{cor1}`) eq. `\label{sup}` (lines 271–285):
    `exists_apolarInfProduct_le_of_common_zero`.
See `README.md#formalization-notes` for details on the Section 1 statement repairs.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2402_19153

/-! ### 1. Hermitian Linear Form $\langle z, c \rangle_2$ and Apolar Norm of Powers -/

section HermitianLinearForm
variable {d : ℕ}

/-- Polynomial representation of the Hermitian linear form
$z \mapsto \langle z, c \rangle_2 = \sum_{j=1}^d z_j \overline{c_j}$ on
`EuclideanSpace ℂ (Fin d)`, linear in $z$ and conjugate-linear in $c$. -/
noncomputable def hermitianLinearForm (c : EuclideanSpace ℂ (Fin d)) : MvPolynomial (Fin d) ℂ :=
  ∑ j : Fin d, MvPolynomial.C (star (c j)) * MvPolynomial.X j

/-- Definitional expansion of `hermitianLinearForm`. -/
theorem hermitianLinearForm_def (c : EuclideanSpace ℂ (Fin d)) :
    hermitianLinearForm c = ∑ j : Fin d, MvPolynomial.C (star (c j)) * MvPolynomial.X j := rfl

/-- `hermitianLinearForm` maps `0` to `0`. -/
@[simp, grind =] theorem hermitianLinearForm_zero :
    hermitianLinearForm (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  simp [hermitianLinearForm_def]

/-- `hermitianLinearForm` is additive in the vector parameter `c`. -/
theorem hermitianLinearForm_add (c₁ c₂ : EuclideanSpace ℂ (Fin d)) :
    hermitianLinearForm (c₁ + c₂) = hermitianLinearForm c₁ + hermitianLinearForm c₂ := by
  rw [hermitianLinearForm_def, hermitianLinearForm_def, hermitianLinearForm_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change MvPolynomial.C (star (c₁ j + c₂ j)) * MvPolynomial.X j = _
  rw [star_add, map_add, add_mul]

/-- `hermitianLinearForm` is conjugate-linear under complex scalar multiplication. -/
theorem hermitianLinearForm_smul (a : ℂ) (c : EuclideanSpace ℂ (Fin d)) :
    hermitianLinearForm (a • c) = star a • hermitianLinearForm c := by
  rw [hermitianLinearForm_def, hermitianLinearForm_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change MvPolynomial.C (star (a * c j)) * MvPolynomial.X j = _
  rw [star_mul', map_mul, MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Evaluating `hermitianLinearForm c` at `z` yields $\sum_j z_j \overline{c_j}$. -/
@[simp, grind =] theorem eval_hermitianLinearForm (z c : EuclideanSpace ℂ (Fin d)) :
    MvPolynomial.eval (z : Fin d → ℂ) (hermitianLinearForm c) = ∑ j : Fin d, z j * star (c j) := by
  rw [hermitianLinearForm_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Evaluating `hermitianLinearForm c` at `z` agrees with Mathlib's `inner ℂ c z` (which is
conjugate-linear in `c` and linear in `z`). -/
theorem eval_hermitianLinearForm_eq_inner (z c : EuclideanSpace ℂ (Fin d)) :
    MvPolynomial.eval (z : Fin d → ℂ) (hermitianLinearForm c) = inner ℂ c z := by
  rw [eval_hermitianLinearForm, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, RCLike.star_def, mul_comm]

/-- `hermitianLinearForm c` is homogeneous of degree `1`. -/
theorem isHomogeneous_hermitianLinearForm (c : EuclideanSpace ℂ (Fin d)) :
    (hermitianLinearForm c).IsHomogeneous 1 := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, hermitianLinearForm_def]
  refine Submodule.sum_mem _ fun j _ ↦ (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr ?_
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin d) (star (c j))).mul (MvPolynomial.isHomogeneous_X ℂ j)

/-- The `m`-th power `hermitianLinearForm c ^ m` is homogeneous of degree `m`. -/
theorem isHomogeneous_hermitianLinearForm_pow (c : EuclideanSpace ℂ (Fin d)) (m : ℕ) :
    (hermitianLinearForm c ^ m).IsHomogeneous m := by
  simpa only [one_mul] using (isHomogeneous_hermitianLinearForm c).pow m

/-- Coefficient conjugation transforms `hermitianLinearForm c` into
`hermitianLinearForm (conjVec c)`. -/
@[simp, grind =] theorem conjCoeff_hermitianLinearForm (c : EuclideanSpace ℂ (Fin d)) :
    conjCoeff (hermitianLinearForm c) = hermitianLinearForm (conjVec c) := by
  rw [hermitianLinearForm_def, hermitianLinearForm_def, conjCoeff_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Formal partial derivative of `hermitianLinearForm c` with respect to $z_j$ equals the constant
polynomial $\overline{c_j}$. -/
@[simp, grind =] theorem pderiv_hermitianLinearForm (c : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    MvPolynomial.pderiv j (hermitianLinearForm c) = MvPolynomial.C (star (c j)) := by
  rw [hermitianLinearForm_def, map_sum]
  have hterm : ∀ i : Fin d,
      MvPolynomial.pderiv j (MvPolynomial.C (star (c i)) * MvPolynomial.X i) =
        if i = j then MvPolynomial.C (star (c j)) else 0 := fun i ↦ by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, MvPolynomial.pderiv_X,
      Pi.single_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  simp_rw [hterm]
  simp

/-- Formal partial derivative of `hermitianLinearForm c ^ m` with respect to $z_j$:
$\partial_j (\langle z, c \rangle_2^m) = m \overline{c_j} \langle z, c \rangle_2^{m-1}$. -/
theorem pderiv_hermitianLinearForm_pow (c : EuclideanSpace ℂ (Fin d)) (m : ℕ) (j : Fin d) :
    MvPolynomial.pderiv j (hermitianLinearForm c ^ m) =
      ((m : ℂ) * star (c j)) • (hermitianLinearForm c ^ (m - 1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, pderiv_hermitianLinearForm, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp [MvPolynomial.smul_eq_C_mul]
    · rw [Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_eq_C_mul]
      push_cast; simp only [map_add, map_mul, map_one]
      ring

/-- Apolar norm of powers of a Hermitian linear form:
$\|\langle z, c \rangle_2^m\|_a = \sqrt{m!} \, \|c\|^m$. -/
theorem fischerNorm_hermitianLinearForm_pow (m : ℕ) (c : EuclideanSpace ℂ (Fin d)) :
    MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) =
      Real.sqrt (m.factorial : ℝ) * ‖c‖ ^ m := by
  have hker : hermitianLinearForm c ^ m =
      (m.factorial : ℂ) • MvPolynomial.fischerKernel (c : Fin d → ℂ) m := by
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [MvPolynomial.fischerKernel_def, ← hermitianLinearForm_def, smul_smul,
      mul_inv_cancel₀ hfac, one_smul]
  have hsq : MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 =
      (Real.sqrt (m.factorial : ℝ) * ‖c‖ ^ m) ^ 2 := by
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hker, MvPolynomial.fischerNorm_smul, Complex.norm_natCast, mul_pow,
      MvPolynomial.fischerNorm_fischerKernel_sq, ← EuclideanSpace.norm_sq_eq c,
      mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm 2 m]
    field_simp [hfac_ne]
  rw [← Real.sqrt_sq (MvPolynomial.fischerNorm_nonneg _), hsq,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (norm_nonneg c) m))]

/-- `hermitianLinearForm c` vanishes if and only if `c = 0`. -/
@[simp, grind =] theorem hermitianLinearForm_eq_zero_iff {c : EuclideanSpace ℂ (Fin d)} :
    hermitianLinearForm c = 0 ↔ c = 0 := by
  rw [← MvPolynomial.fischerNorm_eq_zero_iff, ← pow_one (hermitianLinearForm c),
    fischerNorm_hermitianLinearForm_pow 1 c]
  simp

/-- `hermitianLinearForm` is injective on `EuclideanSpace ℂ (Fin d)`. -/
theorem hermitianLinearForm_injective :
    Function.Injective (hermitianLinearForm (d := d)) := fun c₁ c₂ h ↦ by
  have hsub : hermitianLinearForm (c₁ + (-1 : ℂ) • c₂) = 0 := by
    rw [hermitianLinearForm_add, hermitianLinearForm_smul, star_neg, star_one, neg_one_smul, h,
      add_neg_cancel]
  have h0 := hermitianLinearForm_eq_zero_iff.mp hsub
  rw [neg_one_smul, ← sub_eq_add_neg] at h0
  exact sub_eq_zero.mp h0

/-- For `c ≠ 0`, every power `hermitianLinearForm c ^ m` is nonzero. -/
theorem hermitianLinearForm_pow_ne_zero {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0) (m : ℕ) :
    hermitianLinearForm c ^ m ≠ 0 := by
  rw [ne_eq, ← MvPolynomial.fischerNorm_eq_zero_iff, fischerNorm_hermitianLinearForm_pow]
  have hfac : 0 < Real.sqrt (m.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hc_pos : 0 < ‖c‖ ^ m := pow_pos (norm_pos_iff.mpr hc) m
  exact (mul_pos hfac hc_pos).ne'

end HermitianLinearForm

/-! ### 2. Differential Action on $\langle z, c \rangle_2^m$ and Newman–Shapiro Expansion -/

section DiffOpLinearFormPow
variable {d : ℕ}

/-- Multi-index partial derivative of `hermitianLinearForm c ^ m` when $|\alpha| = k \le m$:
$\partial^\alpha \langle z, c \rangle_2^m = \frac{m!}{(m - k)!} \overline{c}^\alpha
\langle z, c \rangle_2^{m - k}$. -/
theorem partialDeriv_hermitianLinearForm_pow {k m : ℕ} (c : EuclideanSpace ℂ (Fin d))
    {α : Fin d →₀ ℕ} (hα : α.degree = k) (hm : k ≤ m) :
    partialDeriv α (hermitianLinearForm c ^ m) =
      (((m.factorial : ℂ) / ((m - k).factorial : ℂ)) *
        MvPolynomial.eval (conjVec c : Fin d → ℂ) (MvPolynomial.monomial α 1)) •
        (hermitianLinearForm c ^ (m - k)) := by
  induction k generalizing α m with
  | zero =>
    have hα0 : α = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by by_contra! h; exact hne (Finsupp.ext h)
      have hpos : 0 < α.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finsupp.mem_support_iff.mpr hj,
          Nat.pos_of_ne_zero hj⟩
      omega
    subst hα0
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp [div_self hfac]
  | succ k ih =>
    have hα_ne : α ≠ 0 := by rintro rfl; simp at hα
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by by_contra! h; exact hα_ne (Finsupp.ext h)
    have hle_single : Finsupp.single j 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hj)
    set β := α - Finsupp.single j 1
    have hα_split : α = Finsupp.single j 1 + β := (add_tsub_cancel_of_le hle_single).symm
    have hβ_deg : β.degree = k := by
      have hd_eq : α.degree = (Finsupp.single j 1).degree + β.degree := by
        rw [hα_split, map_add]
      have hsingle_deg : (Finsupp.single j 1).degree = 1 := by simp [Finsupp.degree_apply]
      omega
    rw [hα_split, partialDeriv_add_index, partialDeriv_single_one, ih hβ_deg (by omega),
      Derivation.map_smul, pderiv_hermitianLinearForm_pow, smul_smul]
    have hsub_pow : m - k - 1 = m - (k + 1) := by omega
    rw [hsub_pow]
    congr 1
    have hmk_pos : m - k = (m - (k + 1)) + 1 := by omega
    have hfac_eq : ((m - k).factorial : ℂ) =
        ((m - k : ℕ) : ℂ) * ((m - (k + 1)).factorial : ℂ) := by
      conv_lhs => rw [hmk_pos, Nat.factorial_succ]
      rw [← hmk_pos]; push_cast; rfl
    have hmk_ne : ((m - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmk1_ne : ((m - (k + 1)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have heval : MvPolynomial.eval (conjVec c : Fin d → ℂ)
        (MvPolynomial.monomial (Finsupp.single j 1 + β) 1) =
        star (c j) * MvPolynomial.eval (conjVec c : Fin d → ℂ) (MvPolynomial.monomial β 1) := by
      rw [← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul_monomial, map_mul, ← MvPolynomial.X,
        MvPolynomial.eval_X, conjVec_apply]
      simp
    rw [heval, hfac_eq]
    field_simp [hmk_ne, hmk1_ne]

/-- Multi-index partial derivative of `hermitianLinearForm c ^ m` vanishes when $m < |\alpha|$. -/
theorem partialDeriv_hermitianLinearForm_pow_eq_zero_of_lt {k m : ℕ}
    (c : EuclideanSpace ℂ (Fin d)) {α : Fin d →₀ ℕ} (hα : α.degree = k) (hm : m < k) :
    partialDeriv α (hermitianLinearForm c ^ m) = 0 :=
  partialDeriv_eq_zero_of_isHomogeneous_of_lt (isHomogeneous_hermitianLinearForm_pow c m)
    (hα ▸ hm)

/-- For a homogeneous polynomial `P` of degree `k` and $k \le m$,
$P(D)(\langle z, c \rangle_2^m) = \frac{m!}{(m - k)!} P(\overline{c})
\langle z, c \rangle_2^{m - k}$. -/
theorem diffOp_hermitianLinearForm_pow {k m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (c : EuclideanSpace ℂ (Fin d)) (hm : k ≤ m) :
    MvPolynomial.diffOp P (hermitianLinearForm c ^ m) =
      (((m.factorial : ℂ) / ((m - k).factorial : ℂ)) *
        MvPolynomial.eval (conjVec c : Fin d → ℂ) P) •
        (hermitianLinearForm c ^ (m - k)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  have hterm : ∀ α ∈ P.support,
      MvPolynomial.diffOp (MvPolynomial.monomial α (P.coeff α)) (hermitianLinearForm c ^ m) =
        (P.coeff α * (((m.factorial : ℂ) / ((m - k).factorial : ℂ)) *
          MvPolynomial.eval (conjVec c : Fin d → ℂ) (MvPolynomial.monomial α 1))) •
          (hermitianLinearForm c ^ (m - k)) := by
    intro α hα
    have hdeg : α.degree = k := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hα)
    have hmon : MvPolynomial.monomial α (P.coeff α) =
        P.coeff α • (MvPolynomial.monomial α 1 : MvPolynomial (Fin d) ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, LinearMap.smul_apply, ← partialDeriv_def,
      partialDeriv_hermitianLinearForm_pow c hdeg hm, smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmon : MvPolynomial.monomial α (P.coeff α) =
      MvPolynomial.C (P.coeff α) * MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, MvPolynomial.eval_C]
  ring

/-- For a homogeneous polynomial `P` of degree `k` and $m < k$,
$P(D)(\langle z, c \rangle_2^m) = 0$. -/
theorem diffOp_hermitianLinearForm_pow_eq_zero_of_lt {k m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (c : EuclideanSpace ℂ (Fin d)) (hm : m < k) :
    MvPolynomial.diffOp P (hermitianLinearForm c ^ m) = 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hdeg : α.degree = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hα)
  have hmon : MvPolynomial.monomial α (P.coeff α) =
      P.coeff α • (MvPolynomial.monomial α 1 : MvPolynomial (Fin d) ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, LinearMap.smul_apply, ← partialDeriv_def,
    partialDeriv_hermitianLinearForm_pow_eq_zero_of_lt c hdeg hm, smul_zero]

/-- Apolar norm of $P(D)(\langle z, c \rangle_2^m)$ for homogeneous degree-`k` `P`, $c \ne 0$, and
$k \le m$:
$\|P(D)(\langle z, c \rangle_2^m)\|_a = \|c\|^{-k} \sqrt{m! / (m - k)!} \,
\|\langle z, c \rangle_2^m\|_a \, |P(\overline{c})|$. -/
theorem fischerNorm_diffOp_hermitianLinearForm_pow {k m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0) (hm : k ≤ m) :
    MvPolynomial.fischerNorm (MvPolynomial.diffOp P (hermitianLinearForm c ^ m)) =
      ‖c‖ ^ (-(k : ℤ)) * Real.sqrt ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) *
        MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) *
        ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) P‖ := by
  have hc_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hm_sqrt_ne : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hmk_sqrt_ne : Real.sqrt ((m - k).factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (m - k)))
  rw [diffOp_hermitianLinearForm_pow hP c hm, MvPolynomial.fischerNorm_smul, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_natCast, fischerNorm_hermitianLinearForm_pow (m - k) c,
    fischerNorm_hermitianLinearForm_pow m c, Real.sqrt_div (Nat.cast_nonneg _)]
  have hpow : ‖c‖ ^ (-(k : ℤ)) * ‖c‖ ^ m = ‖c‖ ^ (m - k) := by
    rw [← zpow_natCast ‖c‖ m, ← zpow_add₀ hc_ne,
      show -(k : ℤ) + (m : ℤ) = ((m - k : ℕ) : ℤ) by omega, zpow_natCast]
  calc (m.factorial : ℝ) / ((m - k).factorial : ℝ) *
        ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) P‖ *
        (Real.sqrt ((m - k).factorial : ℝ) * ‖c‖ ^ (m - k))
      = ((m.factorial : ℝ) / ((m - k).factorial : ℝ) * Real.sqrt ((m - k).factorial : ℝ)) *
          ‖c‖ ^ (m - k) * ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) P‖ := by ring
    _ = (Real.sqrt (m.factorial : ℝ) / Real.sqrt ((m - k).factorial : ℝ) *
          Real.sqrt (m.factorial : ℝ)) * (‖c‖ ^ (-(k : ℤ)) * ‖c‖ ^ m) *
          ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) P‖ := by
        rw [hpow]
        congr 2
        field_simp [hm_sqrt_ne, hmk_sqrt_ne]
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
    _ = ‖c‖ ^ (-(k : ℤ)) * (Real.sqrt (m.factorial : ℝ) / Real.sqrt ((m - k).factorial : ℝ)) *
          (Real.sqrt (m.factorial : ℝ) * ‖c‖ ^ m) *
          ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) P‖ := by ring

/-- Exact multi-index expansion of $\|P(z) \langle z, c \rangle_2^m\|_a^2$ for homogeneous
degree-`k` `P`, $c \ne 0$, and $k \le m$. -/
theorem fischerNorm_mul_hermitianLinearForm_pow_sq {k m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0) (hm : k ≤ m) :
    MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 =
      MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
        ∑ α ∈ (Finset.range (k + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
          ((m.factorial : ℝ) *
            ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2) /
          ((MvPolynomial.multiFactorial α : ℝ) *
            ((m - (k - α.degree)).factorial : ℝ)) *
          (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k)) := by
  have hc_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [fischerNorm_mul_sq_eq_sum_antidiag (hermitianLinearForm c ^ m) hP.totalDegree_le,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rcases Finset.mem_biUnion.mp hα with ⟨r, hr, hαr⟩
  have hdeg_r : α.degree = r := by
    rw [Finsupp.degree_eq_sum]; exact (Finset.mem_finsuppAntidiag.mp hαr).1
  have hα_le : α.degree ≤ k := by rw [Finset.mem_range] at hr; omega
  have hkm : k - α.degree ≤ m := by omega
  have hhom : (partialDeriv α (conjCoeff P)).IsHomogeneous (k - α.degree) :=
    IsHomogeneous.partialDeriv (isHomogeneous_conjCoeff_iff.mpr hP) α
  rw [fischerNorm_diffOp_hermitianLinearForm_pow hhom hc hkm, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  have hzpow : (‖c‖ ^ (-((k - α.degree : ℕ) : ℤ))) ^ 2 =
      ‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k) := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm (k - α.degree) 2]
    have hk_add : 2 * k = 2 * (k - α.degree) + 2 * α.degree := by omega
    rw [hk_add, pow_add]
    field_simp [pow_ne_zero _ hc_ne]
  have hfac_ne : (MvPolynomial.multiFactorial α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero α)
  have hsub_ne : ((m - (k - α.degree)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hzpow]
  field_simp [hfac_ne, hsub_ne, pow_ne_zero _ hc_ne]

end DiffOpLinearFormPow

/-! ### 3. Euler-Identity Descent, Equality Along $\langle z, c \rangle_2^m$, and $V_{k-1}(P)$ -/

section CommonZerosAndRank
variable {d : ℕ}

/-- Evaluating `partialDeriv α (conjCoeff P)` at `conjVec c` conjugates
`eval c (partialDeriv α P)`. -/
theorem eval_conjVec_partialDeriv_conjCoeff (c : EuclideanSpace ℂ (Fin d))
    (α : Fin d →₀ ℕ) (P : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) =
      star (MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P)) := by
  rw [partialDeriv_conjCoeff, ofLp_conjVec, eval_star_conjCoeff]

/-- `partialDeriv α (conjCoeff P)` vanishes at `conjVec c` if and only if `partialDeriv α P`
vanishes at `c`. -/
@[simp, grind =] theorem eval_conjVec_partialDeriv_conjCoeff_eq_zero_iff
    (c : EuclideanSpace ℂ (Fin d)) (α : Fin d →₀ ℕ) (P : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0 ↔
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0 := by
  rw [eval_conjVec_partialDeriv_conjCoeff, star_eq_zero]

/-- Downward propagation of common zeros via Euler's homogeneous identity: if `P` is homogeneous of
degree `k`, $r \le k$, and $(\partial^\alpha P)(c) = 0$ for all $|\alpha| = r$, then
$(\partial^\alpha P)(c) = 0$ for all $|\alpha| \le r$. -/
theorem eval_partialDeriv_eq_zero_of_le {k r : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (hr : r ≤ k) (c : EuclideanSpace ℂ (Fin d))
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = r →
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0)
    {α : Fin d →₀ ℕ} (hα : α.degree ≤ r) :
    MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0 := by
  suffices ∀ s : ℕ, ∀ β : Fin d →₀ ℕ, β.degree ≤ r → r - β.degree = s →
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv β P) = 0 from
    this (r - α.degree) α hα rfl
  intro s
  induction s with
  | zero =>
    intro β hβ hs
    exact hzero β (by omega)
  | succ s ih =>
    intro β hβ hs
    have heuler := congrArg (MvPolynomial.eval (c : Fin d → ℂ))
      (IsHomogeneous.partialDeriv hP β).sum_X_mul_pderiv
    rw [map_sum, map_nsmul, nsmul_eq_mul] at heuler
    have hsum_zero : (∑ j : Fin d, MvPolynomial.eval (c : Fin d → ℂ)
        (MvPolynomial.X j * MvPolynomial.pderiv j (partialDeriv β P))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_X, ← partialDeriv_single_one, ← partialDeriv_add_index]
      have hdeg_step : (Finsupp.single j 1 + β).degree = 1 + β.degree := by
        rw [map_add]
        have h1 : (Finsupp.single j 1).degree = 1 := by simp [Finsupp.degree_apply]
        rw [h1]
      rw [ih (Finsupp.single j 1 + β) (by omega) (by omega), mul_zero]
    rw [hsum_zero] at heuler
    have hkβ_ne : ((k - β.degree : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp heuler.symm).resolve_left hkβ_ne

private lemma support_subset_finsuppAntidiag {k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) :
    P.support ⊆ (Finset.univ : Finset (Fin d)).finsuppAntidiag k := by
  intro α hα
  refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact hP (MvPolynomial.mem_support_iff.mp hα)

private lemma sum_finsuppAntidiag_norm_eval_partialDeriv_sq_div {k : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (w : Fin d → ℂ) :
    ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
        ‖MvPolynomial.eval w (partialDeriv α P)‖ ^ 2 / (MvPolynomial.multiFactorial α : ℝ) =
      MvPolynomial.fischerNorm P ^ 2 := by
  have hterm : ∀ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
      ‖MvPolynomial.eval w (partialDeriv α P)‖ ^ 2 / (MvPolynomial.multiFactorial α : ℝ) =
        (MvPolynomial.multiFactorial α : ℝ) * ‖P.coeff α‖ ^ 2 := by
    intro α hα
    have hdeg : α.degree = k := by
      rw [Finsupp.degree_eq_sum]; exact (Finset.mem_finsuppAntidiag.mp hα).1
    have hfac_ne : (MvPolynomial.multiFactorial α : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero α)
    rw [partialDeriv_eq_C_of_isHomogeneous_of_degree_eq hP hdeg, MvPolynomial.eval_C, norm_mul,
      Complex.norm_natCast, mul_pow]
    field_simp [hfac_ne]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_subset (support_subset_finsuppAntidiag hP)
      (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα]; simp),
    MvPolynomial.fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- If `P` is homogeneous of degree $k \ge 1$ and $(\partial^\alpha P^*)(\overline{c}) = 0$ for all
$|\alpha| = k - 1$, then Bombieri's inequality is an equality along $\langle z, c \rangle_2^m$ for
every $m \in \mathbb{N}$:
$\|P(z) \langle z, c \rangle_2^m\|_a^2 = \|P\|_a^2 \|\langle z, c \rangle_2^m\|_a^2$. -/
theorem fischerNorm_mul_hermitianLinearForm_pow_sq_eq_of_partialDeriv_eq_zero {k : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hk : 1 ≤ k)
    (c : EuclideanSpace ℂ (Fin d))
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = k - 1 →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0)
    (m : ℕ) :
    MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 =
      MvPolynomial.fischerNorm P ^ 2 *
        MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 := by
  have hPstar : (conjCoeff P).IsHomogeneous k := isHomogeneous_conjCoeff_iff.mpr hP
  rw [fischerNorm_mul_sq_eq_sum_antidiag (hermitianLinearForm c ^ m) hP.totalDegree_le]
  have hk_range : Finset.range (k + 1) = insert k (Finset.range (k - 1 + 1)) := by
    rw [Nat.sub_add_cancel hk, Finset.range_add_one]
  have hk_notMem : k ∉ Finset.range (k - 1 + 1) := by
    rw [Nat.sub_add_cancel hk, Finset.mem_range]; omega
  have hdisj : Disjoint ((Finset.univ : Finset (Fin d)).finsuppAntidiag k)
      ((Finset.range (k - 1 + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·)) := by
    refine Finset.disjoint_left.mpr fun α hα₁ hα₂ ↦ ?_
    rcases Finset.mem_biUnion.mp hα₂ with ⟨r, hr, hαr⟩
    have h1 : Finset.univ.sum α = k := (Finset.mem_finsuppAntidiag.mp hα₁).1
    have h2 : Finset.univ.sum α = r := (Finset.mem_finsuppAntidiag.mp hαr).1
    exact hk_notMem (h1.symm.trans h2 ▸ hr)
  rw [hk_range, Finset.biUnion_insert, Finset.sum_union hdisj]
  have hlow_zero : (∑ γ ∈ (Finset.range (k - 1 + 1)).biUnion
        ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
      ((MvPolynomial.multiFactorial γ : ℝ)⁻¹) *
        MvPolynomial.fischerNorm
          (MvPolynomial.diffOp (partialDeriv γ (conjCoeff P))
            (hermitianLinearForm c ^ m)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rcases Finset.mem_biUnion.mp hγ with ⟨r, hr, hγr⟩
    have hdeg_le : γ.degree ≤ k - 1 := by
      rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.mp hγr).1]
      rw [Finset.mem_range] at hr; omega
    have heval0 : MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv γ (conjCoeff P)) = 0 :=
      eval_partialDeriv_eq_zero_of_le hPstar (Nat.sub_le k 1) (conjVec c) hzero hdeg_le
    have hhom_γ : (partialDeriv γ (conjCoeff P)).IsHomogeneous (k - γ.degree) :=
      IsHomogeneous.partialDeriv hPstar γ
    have hdiff0 : MvPolynomial.diffOp (partialDeriv γ (conjCoeff P))
        (hermitianLinearForm c ^ m) = 0 := by
      rcases le_or_gt (k - γ.degree) m with hle | hlt
      · rw [diffOp_hermitianLinearForm_pow hhom_γ c hle, heval0, mul_zero, zero_smul]
      · exact diffOp_hermitianLinearForm_pow_eq_zero_of_lt hhom_γ c hlt
    simp [hdiff0]
  rw [hlow_zero, add_zero]
  have htop : ∀ γ ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag k,
      ((MvPolynomial.multiFactorial γ : ℝ)⁻¹) *
        MvPolynomial.fischerNorm
          (MvPolynomial.diffOp (partialDeriv γ (conjCoeff P))
            (hermitianLinearForm c ^ m)) ^ 2 =
      ((MvPolynomial.multiFactorial γ : ℝ) * ‖P.coeff γ‖ ^ 2) *
        MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 := by
    intro γ hγ
    have hdeg : γ.degree = k := by
      rw [Finsupp.degree_eq_sum]; exact (Finset.mem_finsuppAntidiag.mp hγ).1
    have hfac_ne : (MvPolynomial.multiFactorial γ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero γ)
    rw [partialDeriv_eq_C_of_isHomogeneous_of_degree_eq hPstar hdeg, MvPolynomial.diffOp_C,
      LinearMap.smul_apply,
      show (1 : Module.End ℂ (MvPolynomial (Fin d) ℂ)) (hermitianLinearForm c ^ m) =
        hermitianLinearForm c ^ m from rfl,
      MvPolynomial.fischerNorm_smul, coeff_conjCoeff, norm_mul, Complex.norm_natCast, norm_star,
      mul_pow, mul_pow]
    field_simp [hfac_ne]
  rw [Finset.sum_congr rfl htop, ← Finset.sum_mul,
    ← Finset.sum_subset (support_subset_finsuppAntidiag hP)
      (fun γ _ hγ ↦ by rw [MvPolynomial.notMem_support_iff.mp hγ]; simp),
    MvPolynomial.fischerNorm_def P, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Vector $\sigma_\alpha \in \mathbb{C}^d$ representing the linear part of
$\partial^\alpha P^*$ via $(\partial^\alpha P^*)(z) = \langle z, \sigma_\alpha \rangle_2$ when
$|\alpha| = k - 1$. -/
noncomputable def linearDerivVec (P : MvPolynomial (Fin d) ℂ) (α : Fin d →₀ ℕ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ star ((partialDeriv α (conjCoeff P)).coeff (Finsupp.single j 1)))

/-- Definitional expansion of `linearDerivVec`. -/
theorem linearDerivVec_def (P : MvPolynomial (Fin d) ℂ) (α : Fin d →₀ ℕ) :
    linearDerivVec P α =
      WithLp.toLp 2 (fun j ↦ star ((partialDeriv α (conjCoeff P)).coeff (Finsupp.single j 1))) :=
  rfl

/-- Coordinate evaluation of `linearDerivVec P α` at `j`. -/
@[simp, grind =] theorem linearDerivVec_apply (P : MvPolynomial (Fin d) ℂ) (α : Fin d →₀ ℕ)
    (j : Fin d) :
    linearDerivVec P α j = star ((partialDeriv α (conjCoeff P)).coeff (Finsupp.single j 1)) := rfl

private lemma eq_sum_C_mul_X_of_isHomogeneous_one {Q : MvPolynomial (Fin d) ℂ}
    (hQ : Q.IsHomogeneous 1) :
    Q = ∑ j : Fin d, MvPolynomial.C (Q.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin d,
      (MvPolynomial.C (Q.coeff (Finsupp.single j 1)) * MvPolynomial.X j).coeff β =
        if Finsupp.single j 1 = β then Q.coeff (Finsupp.single j 1) else 0 := fun j ↦ by
    rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul, MvPolynomial.X,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hdeg : β.degree = 1
  · have hβ_ne : β ≠ 0 := by rintro rfl; simp at hdeg
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, β j₀ ≠ 0 := by by_contra! h; exact hβ_ne (Finsupp.ext h)
    have hsingle_eq : Finsupp.single j₀ 1 = β := by
      have hj₀_mem : j₀ ∈ β.support := Finsupp.mem_support_iff.mpr hj₀
      have hrest : ∑ j ∈ β.support.erase j₀, β j = 0 := by
        have hsum := Finsupp.degree_apply β ▸ hdeg
        rw [← Finset.add_sum_erase _ _ hj₀_mem] at hsum
        omega
      have hall_zero : ∀ j ∈ β.support.erase j₀, β j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hrest
      ext j
      by_cases hj : j = j₀
      · subst hj
        have hsum := Finsupp.degree_apply β ▸ hdeg
        rw [← Finset.add_sum_erase _ _ hj₀_mem, hrest, add_zero] at hsum
        simp [hsum]
      · rw [Finsupp.single_eq_of_ne hj]
        by_cases hmem : j ∈ β.support
        · exact (hall_zero j (Finset.mem_erase.mpr ⟨hj, hmem⟩)).symm
        · exact (Finsupp.notMem_support_iff.mp hmem).symm
    subst hsingle_eq
    have hinj : ∀ j : Fin d, Finsupp.single j 1 = Finsupp.single j₀ 1 ↔ j = j₀ := fun j ↦
      ⟨fun h ↦ by
        by_contra hne
        have := DFunLike.congr_fun h j
        simp [hne] at this,
      fun h ↦ h ▸ rfl⟩
    simp [hinj]
  · have hQβ : Q.coeff β = 0 := by
      by_contra hne
      exact hdeg (by rw [Finsupp.degree_eq_weight_one]; exact hQ hne)
    rw [hQβ, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
    rintro rfl
    exact hdeg (by simp [Finsupp.degree_apply])

/-- For `P` homogeneous of degree $k \ge 1$ and $|\alpha| = k - 1$, `hermitianLinearForm` applied
to `linearDerivVec P α` equals $\partial^\alpha P^*$. -/
theorem hermitianLinearForm_linearDerivVec {k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (hk : 1 ≤ k) {α : Fin d →₀ ℕ} (hα : α.degree = k - 1) :
    hermitianLinearForm (linearDerivVec P α) = partialDeriv α (conjCoeff P) := by
  have hQ : (partialDeriv α (conjCoeff P)).IsHomogeneous 1 := by
    simpa [show k - α.degree = 1 by omega] using
      IsHomogeneous.partialDeriv (isHomogeneous_conjCoeff_iff.mpr hP) α
  rw [hermitianLinearForm_def]
  conv_rhs => rw [eq_sum_C_mul_X_of_isHomogeneous_one hQ]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- For `P` homogeneous of degree $k \ge 1$ and $|\alpha| = k - 1$, evaluating
$\partial^\alpha P^*$ at `z` equals `inner ℂ (linearDerivVec P α) z`. -/
theorem eval_partialDeriv_conjCoeff_eq_inner_linearDerivVec {k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (hk : 1 ≤ k) {α : Fin d →₀ ℕ} (hα : α.degree = k - 1)
    (z : EuclideanSpace ℂ (Fin d)) :
    MvPolynomial.eval (z : Fin d → ℂ) (partialDeriv α (conjCoeff P)) =
      inner ℂ (linearDerivVec P α) z := by
  rw [← hermitianLinearForm_linearDerivVec hP hk hα, eval_hermitianLinearForm_eq_inner]

/-- Subspace $V_{k-1}(P) \subseteq \mathbb{C}^d$ spanned by the linear-derivative vectors
$\sigma_\alpha$ (`linearDerivVec P α`) over all multi-indices $|\alpha| = k - 1$. -/
noncomputable def linearDerivSubmodule (P : MvPolynomial (Fin d) ℂ) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
  Submodule.span ℂ { v | ∃ α : Fin d →₀ ℕ, α.degree = k - 1 ∧ v = linearDerivVec P α }

/-- Definitional expansion of `linearDerivSubmodule`. -/
theorem linearDerivSubmodule_def (P : MvPolynomial (Fin d) ℂ) (k : ℕ) :
    linearDerivSubmodule P k =
      Submodule.span ℂ { v | ∃ α : Fin d →₀ ℕ, α.degree = k - 1 ∧ v = linearDerivVec P α } := rfl

/-- Every vector `linearDerivVec P α` with $|\alpha| = k - 1$ belongs to
`linearDerivSubmodule P k`. -/
theorem linearDerivVec_mem_linearDerivSubmodule (P : MvPolynomial (Fin d) ℂ) {k : ℕ}
    {α : Fin d →₀ ℕ} (hα : α.degree = k - 1) :
    linearDerivVec P α ∈ linearDerivSubmodule P k :=
  Submodule.subset_span ⟨α, hα, rfl⟩

/-- The dimension of `linearDerivSubmodule P k` equals the rank (dimension of the complex span) of
the system of linear polynomials $\{\partial^\alpha P^* : |\alpha| = k - 1\}$. -/
theorem finrank_linearDerivSubmodule_eq_finrank_span_partialDeriv {k : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hk : 1 ≤ k) :
    Module.finrank ℂ (linearDerivSubmodule P k) =
      Module.finrank ℂ (Submodule.span ℂ
        { q : MvPolynomial (Fin d) ℂ |
          ∃ α : Fin d →₀ ℕ, α.degree = k - 1 ∧ q = partialDeriv α (conjCoeff P) }) := by
  set V := linearDerivSubmodule P k
  set W := Submodule.span ℂ
    { q : MvPolynomial (Fin d) ℂ |
      ∃ α : Fin d →₀ ℕ, α.degree = k - 1 ∧ q = partialDeriv α (conjCoeff P) }
  have hmem_W : ∀ v ∈ V, hermitianLinearForm v ∈ W := fun v hv ↦ by
    refine Submodule.span_induction
      (p := fun v _ ↦ hermitianLinearForm v ∈ W)
      (fun _ hv_gen ↦ by
        rcases hv_gen with ⟨α, hα, rfl⟩
        rw [hermitianLinearForm_linearDerivVec hP hk hα]
        exact Submodule.subset_span ⟨α, hα, rfl⟩)
      (by simp [W.zero_mem])
      (fun x y _ _ hx hy ↦ by rw [hermitianLinearForm_add]; exact W.add_mem hx hy)
      (fun a x _ hx ↦ by rw [hermitianLinearForm_smul]; exact W.smul_mem (star a) hx) hv
  have hsurj : ∀ q ∈ W, ∃ v ∈ V, hermitianLinearForm v = q := fun q hq ↦ by
    refine Submodule.span_induction
      (p := fun q _ ↦ ∃ v ∈ V, hermitianLinearForm v = q)
      (fun _ hq_gen ↦ by
        rcases hq_gen with ⟨α, hα, rfl⟩
        exact ⟨linearDerivVec P α, linearDerivVec_mem_linearDerivSubmodule P hα,
          hermitianLinearForm_linearDerivVec hP hk hα⟩)
      ⟨0, V.zero_mem, hermitianLinearForm_zero⟩
      (fun q₁ q₂ _ _ ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦
        ⟨v₁ + v₂, V.add_mem hv₁ hv₂, by rw [hermitianLinearForm_add, h₁, h₂]⟩)
      (fun a q₀ _ ⟨v₀, hv₀, h₀⟩ ↦
        ⟨star a • v₀, V.smul_mem (star a) hv₀,
          by rw [hermitianLinearForm_smul, star_star, h₀]⟩) hq
  let f : V → W := fun x ↦ ⟨hermitianLinearForm x.1, hmem_W x.1 x.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x₁ x₂ h ↦ Subtype.ext (hermitianLinearForm_injective (congrArg Subtype.val h)),
      fun y ↦ by obtain ⟨v, hv, hfv⟩ := hsurj y.1 y.2; exact ⟨⟨v, hv⟩, Subtype.ext hfv⟩⟩
  let e : V ≃+ W := AddEquiv.mk' (Equiv.ofBijective f hf_bij) fun x₁ x₂ ↦
    Subtype.ext (hermitianLinearForm_add x₁.1 x₂.1)
  have hrank : Module.rank ℂ W = (Module.finrank ℂ V : Cardinal) :=
    (rank_eq_of_equiv_equiv (star : ℂ → ℂ) e star_involutive.bijective
      (fun r x ↦ Subtype.ext (hermitianLinearForm_smul r x.1))).symm.trans
      (Module.finrank_eq_rank ℂ V).symm
  exact (Module.finrank_eq_of_rank_eq hrank).symm

/-- For $1 \le d$ and homogeneous `P` of degree $k \ge 1$, the subspace `linearDerivSubmodule P k`
has dimension $\le d - 1$ if and only if there exists $c \in \mathbb{C}^d \setminus \{0\}$ such that
$(\partial^\alpha P^*)(\overline{c}) = 0$ for all $|\alpha| = k - 1$. -/
theorem finrank_linearDerivSubmodule_le_iff_exists_common_zero (hd : 1 ≤ d) {k : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hk : 1 ≤ k) :
    Module.finrank ℂ (linearDerivSubmodule P k) ≤ d - 1 ↔
      ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = k - 1 →
          MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0 := by
  set V := linearDerivSubmodule P k
  have hsum : Module.finrank ℂ V + Module.finrank ℂ Vᗮ = d := by
    simpa using Submodule.finrank_add_finrank_orthogonal V
  constructor
  · intro hrank
    have horth_pos : 0 < Module.finrank ℂ Vᗮ := by omega
    have hne_bot : Vᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at horth_pos; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff Vᗮ).mp hne_bot
    refine ⟨conjVec u, conjVec_eq_zero_iff.not.mpr hu_ne, fun α hα ↦ ?_⟩
    rw [conjVec_conjVec, eval_partialDeriv_conjCoeff_eq_inner_linearDerivVec hP hk hα u]
    exact (V.mem_orthogonal u).mp hu_mem _ (linearDerivVec_mem_linearDerivSubmodule P hα)
  · rintro ⟨c, hc_ne, hzero⟩
    have hu_mem : conjVec c ∈ Vᗮ := by
      rw [V.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction
        (p := fun v _ ↦ inner ℂ v (conjVec c) = 0)
        (fun _ hv_gen ↦ by
          rcases hv_gen with ⟨α, hα, rfl⟩
          rw [← eval_partialDeriv_conjCoeff_eq_inner_linearDerivVec hP hk hα (conjVec c)]
          exact hzero α hα)
        (inner_zero_left _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
    have : Nontrivial Vᗮ := ⟨⟨0, ⟨conjVec c, hu_mem⟩, fun h ↦
      (conjVec_eq_zero_iff.not.mpr hc_ne) (congrArg Subtype.val h).symm⟩⟩
    have horth_pos : 0 < Module.finrank ℂ Vᗮ := Module.finrank_pos
    omega

/-- If $1 \le d$, `P` is homogeneous of degree $k \ge 1$, and `linearDerivSubmodule P k` has
dimension $\le d - 1$, then there exists $c \ne 0$ attaining Bombieri equality along
$\langle z, c \rangle_2^m$ for all $m$, and consequently `khavinsonShapiroExponent P = 0`. -/
theorem exists_hermitianLinearForm_eq_and_khavinsonShapiroExponent_eq_zero (hd : 1 ≤ d) {k : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hk : 1 ≤ k)
    (hrank : Module.finrank ℂ (linearDerivSubmodule P k) ≤ d - 1) :
    (∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ m : ℕ, MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 =
        MvPolynomial.fischerNorm P ^ 2 *
          MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2) ∧
    khavinsonShapiroExponent P = 0 := by
  obtain ⟨c, hc_ne, hzero⟩ :=
    (finrank_linearDerivSubmodule_le_iff_exists_common_zero hd hP hk).mp hrank
  have heq : ∀ m : ℕ, MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 =
      MvPolynomial.fischerNorm P ^ 2 *
        MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 :=
    fischerNorm_mul_hermitianLinearForm_pow_sq_eq_of_partialDeriv_eq_zero hP hk c hzero
  refine ⟨⟨c, hc_ne, heq⟩, ?_⟩
  rcases eq_or_ne P 0 with rfl | hP0
  · exact khavinsonShapiroExponent_zero hd
  · by_contra hexp
    have h1 : IsKhavinsonShapiroExponent P 1 :=
      (le_khavinsonShapiroExponent_iff hd hP hP0).mp (Nat.one_le_iff_ne_zero.mpr hexp)
    obtain ⟨C, hC_pos, hbound⟩ := h1
    let m : ℕ := Nat.ceil ((MvPolynomial.fischerNorm P / C + 1) ^ 2) + 1
    let q := hermitianLinearForm c ^ m
    have hq_pos : 0 < MvPolynomial.fischerNorm q :=
      (MvPolynomial.fischerNorm_nonneg q).lt_of_ne'
        (mt MvPolynomial.fischerNorm_eq_zero_iff.mp (hermitianLinearForm_pow_ne_zero hc_ne m))
    have hprod_eq : MvPolynomial.fischerNorm (P * q) =
        MvPolynomial.fischerNorm P * MvPolynomial.fischerNorm q := by
      rw [← Real.sqrt_sq (MvPolynomial.fischerNorm_nonneg (P * q)), heq m, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (MvPolynomial.fischerNorm_nonneg P) hq_pos.le)]
    have hbm := hbound m q (isHomogeneous_hermitianLinearForm_pow c m)
    rw [hprod_eq, Nat.cast_one, ← Real.sqrt_eq_rpow] at hbm
    have hle_div : Real.sqrt (m : ℝ) ≤ MvPolynomial.fischerNorm P / C :=
      (le_div_iff₀' hC_pos).mpr (le_of_mul_le_mul_right hbm hq_pos)
    have hceil : (MvPolynomial.fischerNorm P / C + 1) ^ 2 < (m : ℝ) := by
      have hc1 : (MvPolynomial.fischerNorm P / C + 1) ^ 2 ≤
          (Nat.ceil ((MvPolynomial.fischerNorm P / C + 1) ^ 2) : ℝ) := Nat.le_ceil _
      have hm_cast : (m : ℝ) =
          (Nat.ceil ((MvPolynomial.fischerNorm P / C + 1) ^ 2) : ℝ) + 1 := by simp [m]
      linarith
    have hgt : MvPolynomial.fischerNorm P / C + 1 < Real.sqrt (m : ℝ) := by
      have hnn : 0 ≤ MvPolynomial.fischerNorm P / C + 1 :=
        add_nonneg (div_nonneg (MvPolynomial.fischerNorm_nonneg P) hC_pos.le) zero_le_one
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hceil
    linarith

end CommonZerosAndRank

/-! ### 4. Necessity Upper Bounds, Repaired Section 1 Bounds, and Real-Coefficient Corollary -/

section NecessityBounds

private lemma factorial_div_le_pow {m s : ℕ} (hs : s ≤ m) :
    (m.factorial : ℝ) / ((m - s).factorial : ℝ) ≤ (m : ℝ) ^ s := by
  have hnat : m.factorial ≤ m ^ s * (m - s).factorial := by
    have hadd : ∀ a b M : ℕ, a + b ≤ M → (a + b).factorial ≤ M ^ a * b.factorial := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        intro b M hM
        rw [Nat.succ_add, Nat.factorial_succ, pow_succ', mul_assoc]
        exact Nat.mul_le_mul (by omega) (ih b M (by omega))
    simpa [Nat.add_sub_of_le hs] using hadd s (m - s) m (by omega)
  have hpos : 0 < ((m - s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hpos]
  exact_mod_cast hnat

private lemma factorial_div_le_pow_exponent {k ρ m s : ℕ} (hρ : ρ < k) (hm : k ≤ m)
    (hs_le : s ≤ k - 1 - ρ) :
    (m.factorial : ℝ) / ((m - s).factorial : ℝ) ≤ (m : ℝ) ^ (k - 1 - ρ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  exact (factorial_div_le_pow (by omega)).trans (pow_le_pow_right₀ hm1 hs_le)

private lemma biUnion_finsuppAntidiag_range_eq_union {d k ρ : ℕ} (hρ : ρ < k) :
    (Finset.range (k + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·) =
      (Finset.range (ρ + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·) ∪
        (Finset.Ioc ρ k).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·) := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨r, hr, hαr⟩
    rcases le_or_gt r ρ with hle | hgt
    · exact Or.inl ⟨r, by omega, hαr⟩
    · exact Or.inr ⟨r, ⟨hgt, by omega⟩, hαr⟩
  · rintro (⟨r, hr, hαr⟩ | ⟨r, ⟨hgt, hle⟩, hαr⟩)
    · exact ⟨r, by omega, hαr⟩
    · exact ⟨r, by omega, hαr⟩

private lemma fischerNorm_mul_hermitianLinearForm_pow_sq_le_sum {d k ρ m : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0)
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0)
    (hm : k ≤ m) :
    MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 ≤
      MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
        ((m : ℝ) ^ (k - 1 - ρ) *
          ∑ α ∈ (Finset.Ioc ρ k).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
            (‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2 /
              (MvPolynomial.multiFactorial α : ℝ)) *
            (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k))) := by
  let S_hi := (Finset.Ioc ρ k).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·)
  rw [fischerNorm_mul_hermitianLinearForm_pow_sq hP hc hm,
    biUnion_finsuppAntidiag_range_eq_union hρ]
  have hPstar : (conjCoeff P).IsHomogeneous k := isHomogeneous_conjCoeff_iff.mpr hP
  have hsub_eq : (∑ α ∈ (Finset.range (ρ + 1)).biUnion
          ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·) ∪ S_hi,
        ((m.factorial : ℝ) *
          ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2) /
        ((MvPolynomial.multiFactorial α : ℝ) * ((m - (k - α.degree)).factorial : ℝ)) *
        (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k))) =
      ∑ α ∈ S_hi,
        ((m.factorial : ℝ) *
          ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2) /
        ((MvPolynomial.multiFactorial α : ℝ) * ((m - (k - α.degree)).factorial : ℝ)) *
        (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k)) := by
    refine (Finset.sum_subset Finset.subset_union_right fun α hα hnot ↦ ?_).symm
    rcases Finset.mem_union.mp hα with hlow | hhi
    · rcases Finset.mem_biUnion.mp hlow with ⟨r, hr, hαr⟩
      have hdeg_le : α.degree ≤ ρ := by
        rw [Finsupp.degree_eq_sum, (Finset.mem_finsuppAntidiag.mp hαr).1]
        rw [Finset.mem_range] at hr; omega
      rw [eval_partialDeriv_eq_zero_of_le hPstar hρ.le (conjVec c) hzero hdeg_le]
      simp
    · exact False.elim (hnot hhi)
  rw [hsub_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rcases Finset.mem_biUnion.mp hα with ⟨r, hr, hαr⟩
  have hdeg_r : α.degree = r := by
    rw [Finsupp.degree_eq_sum]; exact (Finset.mem_finsuppAntidiag.mp hαr).1
  rcases Finset.mem_Ioc.mp hr with ⟨hgt, hle⟩
  have hfac_le := factorial_div_le_pow_exponent hρ hm (s := k - α.degree) (by omega)
  have hrew : ((m.factorial : ℝ) *
        ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2) /
      ((MvPolynomial.multiFactorial α : ℝ) * ((m - (k - α.degree)).factorial : ℝ)) *
      (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k)) =
    ((m.factorial : ℝ) / ((m - (k - α.degree)).factorial : ℝ)) *
      ((‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2 /
        (MvPolynomial.multiFactorial α : ℝ)) *
        (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k))) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hfac_le (by positivity)

/-- If `P` is homogeneous of degree `k`, $\rho < k$, $c \ne 0$, and
$(\partial^\alpha P^*)(\overline{c}) = 0$ for all $|\alpha| = \rho$, then there exists $C > 0$ such
that
$\|P(z) \langle z, c \rangle_2^m\|_a^2 \le C \|\langle z, c \rangle_2^m\|_a^2 \, m^{k - 1 - \rho}$
for all $m \ge k$. -/
theorem exists_fischerNorm_mul_hermitianLinearForm_pow_sq_le {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0)
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0) :
    ∃ C > 0, ∀ m ≥ k,
      MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 ≤
        C * MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
          (m : ℝ) ^ (k - 1 - ρ) := by
  let C₀ : ℝ := ∑ α ∈ (Finset.Ioc ρ k).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
    (‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2 /
      (MvPolynomial.multiFactorial α : ℝ)) * (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k))
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C₀ + 1, by linarith, fun m hm ↦ ?_⟩
  calc MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2
      ≤ MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
          ((m : ℝ) ^ (k - 1 - ρ) * C₀) :=
        fischerNorm_mul_hermitianLinearForm_pow_sq_le_sum hP hρ hc hzero hm
    _ = C₀ * MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
          (m : ℝ) ^ (k - 1 - ρ) := by ring
    _ ≤ (C₀ + 1) * MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
          (m : ℝ) ^ (k - 1 - ρ) := by gcongr; linarith

/-- Explicit upper-bound constant
$C_2(P, c, k, \rho) = \left(\sum_{\rho < |\alpha| \le k}
\frac{|(\partial^\alpha P^*)(\overline{c})|^2}{\alpha!}\right)^{1/2}$
for unit common zeros $c$ of $\{\partial^\alpha P : |\alpha| = \rho\}$. -/
noncomputable def ksUpperConstant {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (c : EuclideanSpace ℂ (Fin d)) (k ρ : ℕ) : ℝ :=
  Real.sqrt (∑ α ∈ (Finset.Ioc ρ k).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
    ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2 /
      (MvPolynomial.multiFactorial α : ℝ))

/-- Definitional expansion of `ksUpperConstant`. -/
theorem ksUpperConstant_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (c : EuclideanSpace ℂ (Fin d)) (k ρ : ℕ) :
    ksUpperConstant P c k ρ =
      Real.sqrt (∑ α ∈ (Finset.Ioc ρ k).biUnion
          ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
        ‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2 /
          (MvPolynomial.multiFactorial α : ℝ)) := rfl

/-- `ksUpperConstant` is nonnegative. -/
theorem ksUpperConstant_nonneg {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (c : EuclideanSpace ℂ (Fin d)) (k ρ : ℕ) : 0 ≤ ksUpperConstant P c k ρ :=
  Real.sqrt_nonneg _

/-- Equivalent expression for `ksUpperConstant` directly in terms of `partialDeriv α P` evaluated
at `c`:
$C_2 = \left(\sum_{\rho < |\alpha| \le k} |(\partial^\alpha P)(c)|^2 / \alpha!\right)^{1/2}$. -/
theorem ksUpperConstant_eq_sqrt_sum_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (c : EuclideanSpace ℂ (Fin d)) (k ρ : ℕ) :
    ksUpperConstant P c k ρ =
      Real.sqrt (∑ α ∈ (Finset.Ioc ρ k).biUnion
          ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
        ‖MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P)‖ ^ 2 /
          (MvPolynomial.multiFactorial α : ℝ)) := by
  rw [ksUpperConstant_def]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [eval_conjVec_partialDeriv_conjCoeff, norm_star]

/-- For a nonzero homogeneous polynomial `P` of degree `k` and $\rho < k$, `ksUpperConstant P c k ρ`
is strictly positive for every $c \in \mathbb{C}^d$. -/
theorem ksUpperConstant_pos {d k ρ : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (hP0 : P ≠ 0) (hρ : ρ < k) (c : EuclideanSpace ℂ (Fin d)) :
    0 < ksUpperConstant P c k ρ := by
  rw [ksUpperConstant_eq_sqrt_sum_eval, Real.sqrt_pos]
  have hsub : (Finset.univ : Finset (Fin d)).finsuppAntidiag k ⊆
      (Finset.Ioc ρ k).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·) :=
    Finset.subset_biUnion_of_mem ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·)
      (Finset.mem_Ioc.mpr ⟨hρ, le_rfl⟩)
  have hPpos : 0 < MvPolynomial.fischerNorm P ^ 2 :=
    sq_pos_of_pos ((MvPolynomial.fischerNorm_nonneg P).lt_of_ne'
      (mt MvPolynomial.fischerNorm_eq_zero_iff.mp hP0))
  refine hPpos.trans_le ?_
  rw [← sum_finsuppAntidiag_norm_eval_partialDeriv_sq_div hP (c : Fin d → ℂ)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

/-- Explicit asymptotic upper bound for a unit common zero $c$ ($\|c\| = 1$) of
$\{\partial^\alpha P : |\alpha| = \rho\}$ ($\rho < k \le m$):
$\|P(z) \langle z, c \rangle_2^m\|_a \le C_2 \, m^{(k - \rho - 1)/2} \,
\|\langle z, c \rangle_2^m\|_a$. -/
theorem fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant {d k ρ m : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    {c : EuclideanSpace ℂ (Fin d)} (hc : ‖c‖ = 1)
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0)
    (hm : k ≤ m) :
    MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ≤
      ksUpperConstant P c k ρ * (m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2) *
        MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) := by
  have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hrhs_nn : 0 ≤ ksUpperConstant P c k ρ * (m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2) *
      MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) :=
    mul_nonneg (mul_nonneg (ksUpperConstant_nonneg P c k ρ)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (MvPolynomial.fischerNorm_nonneg _)
  have hzero' : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0 :=
    fun α hα ↦ (eval_conjVec_partialDeriv_conjCoeff_eq_zero_iff c α P).mpr (hzero α hα)
  have hsq : MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2 ≤
      (ksUpperConstant P c k ρ * (m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2) *
        MvPolynomial.fischerNorm (hermitianLinearForm c ^ m)) ^ 2 := by
    have hsum_unit : (∑ α ∈ (Finset.Ioc ρ k).biUnion
          ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·),
        (‖MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P))‖ ^ 2 /
          (MvPolynomial.multiFactorial α : ℝ)) * (‖c‖ ^ (2 * α.degree) / ‖c‖ ^ (2 * k))) =
        ksUpperConstant P c k ρ ^ 2 := by
      rw [ksUpperConstant_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [hc]
    have hrpow_sq : ((m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2)) ^ 2 = (m : ℝ) ^ (k - 1 - ρ) := by
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp : k - ρ - 1 = k - 1 - ρ := by omega
      rw [sq, ← Real.rpow_add hm_pos, add_halves, Real.rpow_natCast, hexp]
    calc MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ^ 2
        ≤ MvPolynomial.fischerNorm (hermitianLinearForm c ^ m) ^ 2 *
            ((m : ℝ) ^ (k - 1 - ρ) * ksUpperConstant P c k ρ ^ 2) :=
          hsum_unit ▸ fischerNorm_mul_hermitianLinearForm_pow_sq_le_sum hP hρ hc_ne hzero' hm
      _ = (ksUpperConstant P c k ρ * (m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2) *
            MvPolynomial.fischerNorm (hermitianLinearForm c ^ m)) ^ 2 := by
          rw [mul_pow, mul_pow, hrpow_sq]; ring
  exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2

/-- When $P^* = P$ (in particular when `P` has real coefficients), a unit common zero `c` of
$\{\partial^\alpha P : |\alpha| = \rho\}$ implies that $\overline{c}$ (`conjVec c`) is also a unit
common zero, so the upper bound holds along `hermitianLinearForm (conjVec c) ^ m` as well. -/
theorem fischerNorm_mul_hermitianLinearForm_conjVec_pow_le_of_conjCoeff_eq {d k ρ m : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hreal : conjCoeff P = P)
    (hρ : ρ < k) {c : EuclideanSpace ℂ (Fin d)} (hc : ‖c‖ = 1)
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0)
    (hm : k ≤ m) :
    MvPolynomial.fischerNorm (P * hermitianLinearForm (conjVec c) ^ m) ≤
      ksUpperConstant P (conjVec c) k ρ * (m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2) *
        MvPolynomial.fischerNorm (hermitianLinearForm (conjVec c) ^ m) := by
  have hc' : ‖conjVec c‖ = 1 := by rw [norm_conjVec, hc]
  have hzero' : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α P) = 0 := fun α hα ↦ by
    rw [← hreal, eval_conjVec_partialDeriv_conjCoeff, hzero α hα, star_zero]
  exact fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant hP hρ hc' hzero' hm

private lemma one_le_dim_of_ne_zero {d : ℕ} {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0) :
    1 ≤ d := by
  by_contra! hd
  interval_cases d
  exact hc (Subsingleton.elim c 0)

/-- If $\{\partial^\alpha P : |\alpha| = \rho\}$ ($\rho < k$) has a nonzero common zero
$c \in \mathbb{C}^d \setminus \{0\}$, then the Khavinson–Shapiro exponent satisfies
$l(P) \le k - \rho - 1$. -/
theorem khavinsonShapiroExponent_le_of_common_zero {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    {c : EuclideanSpace ℂ (Fin d)} (hc : c ≠ 0)
    (hzero : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) :
    khavinsonShapiroExponent P ≤ k - ρ - 1 := by
  have hd : 1 ≤ d := one_le_dim_of_ne_zero hc
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [khavinsonShapiroExponent_zero hd]
  · by_contra! hlt
    set l₀ := (k - ρ - 1) + 1
    have hl₀ : IsKhavinsonShapiroExponent P l₀ :=
      (le_khavinsonShapiroExponent_iff hd hP hP0).mp (by omega)
    obtain ⟨C₁, hC₁, hlow⟩ := hl₀
    have hzero' : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0 :=
      fun α hα ↦ (eval_conjVec_partialDeriv_conjCoeff_eq_zero_iff c α P).mpr (hzero α hα)
    obtain ⟨C₂, hC₂, hupp⟩ := exists_fischerNorm_mul_hermitianLinearForm_pow_sq_le hP hρ hc hzero'
    let m : ℕ := max k (Nat.ceil (C₂ / C₁ ^ 2) + 1)
    have hm_ge_k : k ≤ m := le_max_left _ _
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let q := hermitianLinearForm c ^ m
    have hq_sq_pos : 0 < MvPolynomial.fischerNorm q ^ 2 :=
      sq_pos_of_pos ((MvPolynomial.fischerNorm_nonneg q).lt_of_ne'
        (mt MvPolynomial.fischerNorm_eq_zero_iff.mp (hermitianLinearForm_pow_ne_zero hc m)))
    have hlow_m := hlow m q (isHomogeneous_hermitianLinearForm_pow c m)
    have hlow_sq : (C₁ * (m : ℝ) ^ ((l₀ : ℝ) / 2) * MvPolynomial.fischerNorm q) ^ 2 ≤
        MvPolynomial.fischerNorm (P * q) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hm_pos.le _))
          (MvPolynomial.fischerNorm_nonneg q)) hlow_m 2
    have hupp_m := hupp m hm_ge_k
    have hrpow_l₀ : ((m : ℝ) ^ ((l₀ : ℝ) / 2)) ^ 2 = (m : ℝ) ^ (k - 1 - ρ) * (m : ℝ) := by
      have hexp : l₀ = (k - 1 - ρ) + 1 := by omega
      rw [sq, ← Real.rpow_add hm_pos, add_halves, Real.rpow_natCast, hexp, pow_succ]
    rw [mul_pow, mul_pow, hrpow_l₀] at hlow_sq
    have hcomb := hlow_sq.trans hupp_m
    have hpow_pos : 0 < MvPolynomial.fischerNorm q ^ 2 * (m : ℝ) ^ (k - 1 - ρ) :=
      mul_pos hq_sq_pos (pow_pos hm_pos _)
    have hm_le : C₁ ^ 2 * (m : ℝ) ≤ C₂ :=
      le_of_mul_le_mul_right (by linarith) hpow_pos
    have hm_le_div : (m : ℝ) ≤ C₂ / C₁ ^ 2 := (le_div_iff₀' (sq_pos_of_pos hC₁)).mpr hm_le
    have hm_gt_div : C₂ / C₁ ^ 2 < (m : ℝ) := by
      have hceil : C₂ / C₁ ^ 2 ≤ (Nat.ceil (C₂ / C₁ ^ 2) : ℝ) := Nat.le_ceil _
      have hm_ge : (Nat.ceil (C₂ / C₁ ^ 2) + 1 : ℕ) ≤ m := le_max_right _ _
      have hm_cast : (Nat.ceil (C₂ / C₁ ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    linarith

/-- If $\{\partial^\alpha P : |\alpha| = \rho\}$ ($\rho < k$) has a nonzero common zero
$c \in \mathbb{C}^d \setminus \{0\}$, then there exists $C_2 > 0$ such that
$I_m^a(P) \le C_2 \sqrt{m^{k - \rho - 1}}$ for all $m \ge 1$. -/
theorem exists_apolarInfProduct_le_of_common_zero {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    (hzero : ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) :
    ∃ C₂ > 0, ∀ m ≥ 1, apolarInfProduct m P ≤ C₂ * Real.sqrt ((m : ℝ) ^ (k - ρ - 1)) := by
  obtain ⟨c, hc, hzero_c⟩ := hzero
  have hzero' : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0 :=
    fun α hα ↦ (eval_conjVec_partialDeriv_conjCoeff_eq_zero_iff c α P).mpr (hzero_c α hα)
  obtain ⟨C, hC_pos, hbound⟩ :=
    exists_fischerNorm_mul_hermitianLinearForm_pow_sq_le hP hρ hc hzero'
  let B : ℝ := ∑ j ∈ Finset.Ico 1 k, max (apolarInfProduct j P) 0
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  let C₂ : ℝ := Real.sqrt C + B
  have hC₂_pos : 0 < C₂ := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hC_pos) hB_nn
  refine ⟨C₂, hC₂_pos, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) ^ (k - ρ - 1)) :=
    Real.one_le_sqrt.mpr (one_le_pow₀ hm1)
  rcases lt_or_ge m k with hlt | hge
  · have hm_mem : m ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hm, hlt⟩
    have hle_B : apolarInfProduct m P ≤ B :=
      (le_max_left (apolarInfProduct m P) 0).trans
        (Finset.single_le_sum (f := fun j ↦ max (apolarInfProduct j P) 0)
          (fun _ _ ↦ le_max_right _ _) hm_mem)
    calc apolarInfProduct m P ≤ B * 1 := by linarith
      _ ≤ C₂ * Real.sqrt ((m : ℝ) ^ (k - ρ - 1)) :=
        mul_le_mul (by dsimp [C₂]; linarith [Real.sqrt_nonneg C]) hsqrt_ge1 zero_le_one hC₂_pos.le
  · let q := hermitianLinearForm c ^ m
    have hq_pos : 0 < MvPolynomial.fischerNorm q :=
      (MvPolynomial.fischerNorm_nonneg q).lt_of_ne'
        (mt MvPolynomial.fischerNorm_eq_zero_iff.mp (hermitianLinearForm_pow_ne_zero hc m))
    have hinf := apolarInfProduct_mul_fischerNorm_le P (isHomogeneous_hermitianLinearForm_pow c m)
    have hbm := hbound m hge
    have hsub_eq : k - 1 - ρ = k - ρ - 1 := by omega
    rw [hsub_eq] at hbm
    have hprod_le : MvPolynomial.fischerNorm (P * q) ≤
        (Real.sqrt C * Real.sqrt ((m : ℝ) ^ (k - ρ - 1))) * MvPolynomial.fischerNorm q := by
      have hrhs_nn : 0 ≤ (Real.sqrt C * Real.sqrt ((m : ℝ) ^ (k - ρ - 1))) *
          MvPolynomial.fischerNorm q := by positivity
      have hsq : MvPolynomial.fischerNorm (P * q) ^ 2 ≤
          ((Real.sqrt C * Real.sqrt ((m : ℝ) ^ (k - ρ - 1))) *
            MvPolynomial.fischerNorm q) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt (by positivity)]
        linarith
      exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2
    have hinf_le : apolarInfProduct m P ≤ Real.sqrt C * Real.sqrt ((m : ℝ) ^ (k - ρ - 1)) :=
      le_of_mul_le_mul_right (hinf.trans hprod_le) hq_pos
    exact hinf_le.trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (Real.sqrt_nonneg _))

/-! ### 5. Real-Coefficient Homogeneous Polynomials -/

section RealCoefficients

private noncomputable def rePoly {σ : Type*} (f : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ α ∈ f.support, MvPolynomial.monomial α (f.coeff α).re

private noncomputable def imPoly {σ : Type*} (f : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ α ∈ f.support, MvPolynomial.monomial α (f.coeff α).im

@[simp] private lemma coeff_rePoly {σ : Type*} (f : MvPolynomial σ ℂ) (β : σ →₀ ℕ) :
    (rePoly f).coeff β = (f.coeff β).re := by
  classical
  rw [rePoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hβ : β ∈ f.support
  · simp [hβ]
  · rw [Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun (h : α = β) ↦ False.elim (hβ (h ▸ hα)),
      MvPolynomial.notMem_support_iff.mp hβ, Complex.zero_re]

@[simp] private lemma coeff_imPoly {σ : Type*} (f : MvPolynomial σ ℂ) (β : σ →₀ ℕ) :
    (imPoly f).coeff β = (f.coeff β).im := by
  classical
  rw [imPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hβ : β ∈ f.support
  · simp [hβ]
  · rw [Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun (h : α = β) ↦ False.elim (hβ (h ▸ hα)),
      MvPolynomial.notMem_support_iff.mp hβ, Complex.zero_im]

private lemma isHomogeneous_rePoly {σ : Type*} {f : MvPolynomial σ ℂ} {m : ℕ}
    (hf : f.IsHomogeneous m) : (rePoly f).IsHomogeneous m := by
  intro β hβ
  rw [coeff_rePoly] at hβ
  exact hf fun hc ↦ hβ (by simp [hc])

private lemma isHomogeneous_imPoly {σ : Type*} {f : MvPolynomial σ ℂ} {m : ℕ}
    (hf : f.IsHomogeneous m) : (imPoly f).IsHomogeneous m := by
  intro β hβ
  rw [coeff_imPoly] at hβ
  exact hf fun hc ↦ hβ (by simp [hc])

private lemma rePoly_map_real_mul {σ : Type*} (P : MvPolynomial σ ℝ) (f : MvPolynomial σ ℂ) :
    rePoly (MvPolynomial.map (algebraMap ℝ ℂ) P * f) = P * rePoly f := by
  classical
  refine MvPolynomial.ext _ _ fun γ ↦ ?_
  rw [coeff_rePoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPolynomial.coeff_map, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_eq_complex_ofReal,
    Complex.re_ofReal_mul, coeff_rePoly]

private lemma imPoly_map_real_mul {σ : Type*} (P : MvPolynomial σ ℝ) (f : MvPolynomial σ ℂ) :
    imPoly (MvPolynomial.map (algebraMap ℝ ℂ) P * f) = P * imPoly f := by
  classical
  refine MvPolynomial.ext _ _ fun γ ↦ ?_
  rw [coeff_imPoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPolynomial.coeff_map, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_eq_complex_ofReal,
    Complex.im_ofReal_mul, coeff_imPoly]

private lemma fischerNorm_sq_eq_rePoly_add_imPoly {σ : Type*} (g : MvPolynomial σ ℂ) :
    MvPolynomial.fischerNorm g ^ 2 =
      MvPolynomial.fischerNorm (rePoly g) ^ 2 + MvPolynomial.fischerNorm (imPoly g) ^ 2 := by
  have hsub_re : (rePoly g).support ⊆ g.support := fun α hα ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_rePoly] at hα
    exact MvPolynomial.mem_support_iff.mpr fun hc ↦ hα (by simp [hc])
  have hsub_im : (imPoly g).support ⊆ g.support := fun α hα ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_imPoly] at hα
    exact MvPolynomial.mem_support_iff.mpr fun hc ↦ hα (by simp [hc])
  rw [MvPolynomial.fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    MvPolynomial.fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    MvPolynomial.fischerNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_subset hsub_re (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα]; simp),
    Finset.sum_subset hsub_im (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα]; simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeff_rePoly, coeff_imPoly, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    sq ((g.coeff α).re), sq ((g.coeff α).im), ← mul_add, ← Complex.normSq_apply,
    Complex.normSq_eq_norm_sq]

/-- For a homogeneous polynomial `P` of degree `k` with real coefficients and $\rho < k$, if
$\{\partial^\alpha P : |\alpha| = \rho\}$ has a nonzero complex common zero
$c \in \mathbb{C}^d \setminus \{0\}$, then there exists $C > 0$ such that for every $m \ge k$ there
is a nonzero real homogeneous degree-`m` polynomial `q` satisfying
$\|P \cdot q\|_a^2 \le C \|q\|_a^2 \, m^{k - \rho - 1}$. -/
theorem exists_real_homogeneous_fischerNorm_mul_sq_le {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    (hzero : ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ)
          (partialDeriv α (MvPolynomial.map (algebraMap ℝ ℂ) P)) = 0) :
    ∃ C > 0, ∀ m ≥ k, ∃ q : MvPolynomial (Fin d) ℝ,
      q.IsHomogeneous m ∧ q ≠ 0 ∧
        MvPolynomial.fischerNorm (P * q) ^ 2 ≤
          C * MvPolynomial.fischerNorm q ^ 2 * (m : ℝ) ^ (k - ρ - 1) := by
  obtain ⟨c, hc, hzero_c⟩ := hzero
  set Pℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  have hPℂ : Pℂ.IsHomogeneous k := hP.map (algebraMap ℝ ℂ)
  have hzero' : ∀ α : Fin d →₀ ℕ, α.degree = ρ →
      MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff Pℂ)) = 0 :=
    fun α hα ↦ (eval_conjVec_partialDeriv_conjCoeff_eq_zero_iff c α Pℂ).mpr (hzero_c α hα)
  obtain ⟨C, hC_pos, hbound⟩ :=
    exists_fischerNorm_mul_hermitianLinearForm_pow_sq_le hPℂ hρ hc hzero'
  refine ⟨C, hC_pos, fun m hm ↦ ?_⟩
  let f := hermitianLinearForm c ^ m
  have hf_hom : f.IsHomogeneous m := isHomogeneous_hermitianLinearForm_pow c m
  have hf_sq_pos : 0 < MvPolynomial.fischerNorm f ^ 2 :=
    sq_pos_of_pos ((MvPolynomial.fischerNorm_nonneg f).lt_of_ne'
      (mt MvPolynomial.fischerNorm_eq_zero_iff.mp (hermitianLinearForm_pow_ne_zero hc m)))
  have hbm := hbound m hm
  have hsub_eq : k - 1 - ρ = k - ρ - 1 := by omega
  rw [hsub_eq, fischerNorm_sq_eq_rePoly_add_imPoly (Pℂ * f), rePoly_map_real_mul,
    imPoly_map_real_mul, fischerNorm_sq_eq_rePoly_add_imPoly f] at hbm
  rw [fischerNorm_sq_eq_rePoly_add_imPoly f] at hf_sq_pos
  by_contra! hall
  have hre : C * MvPolynomial.fischerNorm (rePoly f) ^ 2 * (m : ℝ) ^ (k - ρ - 1) ≤
      MvPolynomial.fischerNorm (P * rePoly f) ^ 2 := by
    by_cases h0 : rePoly f = 0
    · simp [h0]
    · exact (hall (rePoly f) (isHomogeneous_rePoly hf_hom) h0).le
  have him : C * MvPolynomial.fischerNorm (imPoly f) ^ 2 * (m : ℝ) ^ (k - ρ - 1) ≤
      MvPolynomial.fischerNorm (P * imPoly f) ^ 2 := by
    by_cases h0 : imPoly f = 0
    · simp [h0]
    · exact (hall (imPoly f) (isHomogeneous_imPoly hf_hom) h0).le
  rcases ne_or_eq (rePoly f) 0 with hre_ne | hre_eq
  · have hstrict := hall (rePoly f) (isHomogeneous_rePoly hf_hom) hre_ne
    linarith
  · rcases ne_or_eq (imPoly f) 0 with him_ne | him_eq
    · have hstrict := hall (imPoly f) (isHomogeneous_imPoly hf_hom) him_ne
      linarith
    · simp [hre_eq, him_eq] at hf_sq_pos

end RealCoefficients
end NecessityBounds

end Papers.arxiv_2402_19153
