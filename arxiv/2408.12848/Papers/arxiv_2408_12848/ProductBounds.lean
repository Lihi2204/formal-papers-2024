module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Raj Kumar Nayak, "Numerical
   Radius Inequalities via Orlicz function", arXiv:2408.12848v1, https://arxiv.org/abs/2408.12848.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2408_12848.OrliczPrelims

/-!
# Orlicz Buzano, Kittaneh, and Operator-Product Numerical Radius Inequalities

This module formalizes Propositions 2.7 and 2.8, Kittaneh's norm-and-square bound, Dragomir's
product bound, Theorem 2.9, and Corollaries 2.10–2.13 of Pintu Bhunia and Raj Kumar Nayak,
*Numerical Radius Inequalities via Orlicz function* (`arXiv:2408.12848v1`), proving all results
under standard Lean axioms on canonical `Mathlib` and `PaperLib` inner product space carriers.

## Main declarations

- `Papers.arxiv_2408_12848.orlicz_buzano`, `Papers.arxiv_2408_12848.exp_buzano`,
  `Papers.arxiv_2408_12848.exp_sq_buzano`: Orlicz extension of Buzano's inequality and its
  exponential refinements of the Cauchy–Schwarz inequality.
- `Papers.arxiv_2408_12848.kittaneh_numericalRadius_le_half_opNorm_add_sqrt_sq`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_le_half_opNorm_add_sqrt_sq`,
  `Papers.arxiv_2408_12848.exp_numericalRadius_le`: Kittaneh's numerical radius bound
  $w(T) \le \frac{1}{2}(\|T\| + \|T^2\|^{1/2})$ and its Orlicz and exponential refinements.
- `Papers.arxiv_2408_12848.dragomir_product_numericalRadius_le`,
  `Papers.arxiv_2408_12848.orlicz_numericalRadius_adjoint_comp_sq_le`,
  `Papers.arxiv_2408_12848.rpow_numericalRadius_adjoint_comp_sq_le`,
  `Papers.arxiv_2408_12848.numericalRadius_adjoint_comp_sq_le_third`,
  `Papers.arxiv_2408_12848.numericalRadius_adjoint_comp_sq_le_param`,
  `Papers.arxiv_2408_12848.rpow_numericalRadius_adjoint_comp_sq_le_param`: Dragomir's product
  inequality and Orlicz/power numerical radius bounds for operator products $T^* S$.

## Source correspondence

Read against `main.tex` (`arXiv:2408.12848v1`):
- Proposition 2.7, Eqs. (2.1)–(2.2): `orlicz_buzano`,
  `exp_buzano`, `exp_sq_buzano`.
- Kittaneh's bound & Proposition 2.8, Eq. (2.3):
  `kittaneh_numericalRadius_le_half_opNorm_add_sqrt_sq`,
  `orlicz_numericalRadius_le_half_opNorm_add_sqrt_sq`, `exp_numericalRadius_le`.
- Eq. (1.1): `dragomir_product_numericalRadius_le`.
- Theorem 2.9: `orlicz_numericalRadius_adjoint_comp_sq_le`.
- Corollaries 2.10–2.13:
  `rpow_numericalRadius_adjoint_comp_sq_le`, `numericalRadius_adjoint_comp_sq_le_third`,
  `numericalRadius_adjoint_comp_sq_le_param`, `rpow_numericalRadius_adjoint_comp_sq_le_param`.

## Formalization Notes

None.
-/

public section

open Filter Topology Set
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule NNReal

namespace Papers.arxiv_2408_12848

section OrliczBuzano

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Proposition 2.7 (Orlicz–Buzano inequality)**: for all `x, y, e : E` with `‖e‖ = 1` and
every Orlicz function `φ`,
`φ (‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖) ≤ (φ (‖x‖ * ‖y‖) + φ ‖⟪x, y⟫_ℂ‖) / 2`. -/
theorem orlicz_buzano (x y e : E) (he : ‖e‖ = 1) (φ : OrliczFunction) :
    φ (‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖) ≤ (φ (‖x‖ * ‖y‖) + φ ‖⟪x, y⟫_ℂ‖) / 2 := by
  have hbuz : ‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤ (‖x‖ * ‖y‖ + ‖⟪x, y⟫_ℂ‖) / 2 :=
    buzano_unit_vector x y e he
  exact (φ.le_of_le (norm_nonneg _) hbuz).trans
    (φ.map_midpoint_le (by positivity) (norm_nonneg _))

/-- **Proposition 2.7, Eq. (2.1) (Exponential Buzano refinement of Cauchy–Schwarz)**:
for all `x, y, e : E` with `‖e‖ = 1`,
`‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤ Real.log ((1 / 2) * Real.exp (‖x‖ * ‖y‖) + (1 / 2) * Real.exp ‖⟪x, y⟫_ℂ‖)`
and this upper bound is at most `‖x‖ * ‖y‖`. -/
theorem exp_buzano (x y e : E) (he : ‖e‖ = 1) :
    ‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤
      Real.log ((1 / 2) * Real.exp (‖x‖ * ‖y‖) + (1 / 2) * Real.exp ‖⟪x, y⟫_ℂ‖) ∧
    Real.log ((1 / 2) * Real.exp (‖x‖ * ‖y‖) + (1 / 2) * Real.exp ‖⟪x, y⟫_ℂ‖) ≤ ‖x‖ * ‖y‖ := by
  have horl := orlicz_buzano x y e he OrliczFunction.expSubOne
  simp only [OrliczFunction.expSubOne_apply] at horl
  have hexp_le : Real.exp ‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤
      (1 / 2) * Real.exp (‖x‖ * ‖y‖) + (1 / 2) * Real.exp ‖⟪x, y⟫_ℂ‖ := by linarith
  have hrhs_pos : 0 < (1 / 2) * Real.exp (‖x‖ * ‖y‖) + (1 / 2) * Real.exp ‖⟪x, y⟫_ℂ‖ := by
    positivity
  refine ⟨(Real.le_log_iff_exp_le hrhs_pos).mpr hexp_le, ?_⟩
  have hcs : Real.exp ‖⟪x, y⟫_ℂ‖ ≤ Real.exp (‖x‖ * ‖y‖) :=
    Real.exp_le_exp.mpr (norm_inner_le_norm x y)
  have hsum_le : (1 / 2) * Real.exp (‖x‖ * ‖y‖) + (1 / 2) * Real.exp ‖⟪x, y⟫_ℂ‖ ≤
      Real.exp (‖x‖ * ‖y‖) := by linarith
  exact (Real.log_le_log hrhs_pos hsum_le).trans_eq (Real.log_exp _)

/-- **Proposition 2.7, Eq. (2.2) (Quadratic-exponential Buzano refinement of Cauchy–Schwarz)**:
for all `x, y, e : E` with `‖e‖ = 1`,
`‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖` is at most
`√(Real.log ((1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) + (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2)))`,
and this upper bound is at most `‖x‖ * ‖y‖`. -/
theorem exp_sq_buzano (x y e : E) (he : ‖e‖ = 1) :
    ‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ≤
      √(Real.log ((1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) +
        (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2))) ∧
    √(Real.log ((1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) +
      (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2))) ≤ ‖x‖ * ‖y‖ := by
  have horl := orlicz_buzano x y e he OrliczFunction.expSqSubOne
  simp only [OrliczFunction.expSqSubOne_apply] at horl
  have hexp_le : Real.exp (‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ^ 2) ≤
      (1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) + (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2) := by linarith
  have hrhs_pos : 0 < (1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) +
      (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2) := by positivity
  have hlog_ge : ‖⟪x, e⟫_ℂ * ⟪e, y⟫_ℂ‖ ^ 2 ≤
      Real.log ((1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) + (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2)) :=
    (Real.le_log_iff_exp_le hrhs_pos).mpr hexp_le
  refine ⟨Real.le_sqrt_of_sq_le hlog_ge, ?_⟩
  have hcs_sq : ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) 2
  have hsum_le : (1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) + (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2) ≤
      Real.exp ((‖x‖ * ‖y‖) ^ 2) := by linarith [Real.exp_le_exp.mpr hcs_sq]
  have hlog_le :
      Real.log ((1 / 2) * Real.exp ((‖x‖ * ‖y‖) ^ 2) + (1 / 2) * Real.exp (‖⟪x, y⟫_ℂ‖ ^ 2)) ≤
        (‖x‖ * ‖y‖) ^ 2 :=
    (Real.log_le_log hrhs_pos hsum_le).trans_eq (Real.log_exp _)
  exact Real.sqrt_le_left (by positivity) |>.mpr hlog_le

end OrliczBuzano

section KittanehBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma nonneg_pow_of_nonneg {A : E →L[ℂ] E} (hA : 0 ≤ A) (n : ℕ) : 0 ≤ A ^ n := by
  rw [← CFC.rpow_natCast A n hA]
  exact CFC.rpow_nonneg

omit [CompleteSpace E] in
private lemma inner_self_eq_ofReal_re_of_nonneg {P : E →L[ℂ] E} (hP : 0 ≤ P) (x : E) :
    ⟪x, P x⟫_ℂ = ((RCLike.re ⟪x, P x⟫_ℂ : ℝ) : ℂ) := by
  have hsym : (P : E →ₗ[ℂ] E).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSymmetric
  have hconj : starRingEnd ℂ ⟪x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by
    rw [inner_conj_symm]
    exact hsym x x
  have him : (⟪x, P x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext (by simp) (by simp [him])

omit [CompleteSpace E] in
private lemma opNorm_pow_le_of_pos (X : E →L[ℂ] E) {k : ℕ} (hk : 1 ≤ k) :
    ‖X ^ k‖ ≤ ‖X‖ ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (X : E →L[ℂ] E), ContinuousLinearMap.mul_def, pow_succ (‖X‖)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.succ_pos m)) (norm_nonneg X))

private lemma modulus_sq_eq_adjoint_comp_self (T : E →L[ℂ] E) :
    T.modulus ^ 2 = T† ∘L T := by
  have h := ContinuousLinearMap.eq_modulus_iff.mp (rfl : T.modulus = T.modulus)
  rw [sq, ContinuousLinearMap.mul_def]
  exact h.2

private lemma opNorm_adjoint_modulus_comp_modulus (T : E →L[ℂ] E) :
    ‖(T†).modulus ∘L T.modulus‖ = ‖T ^ 2‖ := by
  set A : E →L[ℂ] E := T.modulus
  set B : E →L[ℂ] E := (T†).modulus
  have hB_sq : B ∘L B = T ∘L T† := by
    have h := modulus_sq_eq_adjoint_comp_self (T†)
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_adjoint] at h
    exact h
  have hA_sq : A ∘L A = T† ∘L T := by
    have h := modulus_sq_eq_adjoint_comp_self T
    rw [sq, ContinuousLinearMap.mul_def] at h
    exact h
  have hBA_sq : ‖B ∘L A‖ ^ 2 = ‖T ^ 2‖ ^ 2 := by
    have h1 : ‖B ∘L A‖ ^ 2 = ‖(B ∘L A)† ∘L (B ∘L A)‖ := by
      rw [sq, ContinuousLinearMap.norm_adjoint_comp_self]
    have h2 : (B ∘L A)† ∘L (B ∘L A) = (T† ∘L A)† ∘L (T† ∘L A) := by
      ext x
      have hBB : B (B (A x)) = T ((T†) (A x)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrFun (congrArg DFunLike.coe hB_sq) (A x)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        T.isSelfAdjoint_modulus.adjoint_eq, (T†).isSelfAdjoint_modulus.adjoint_eq,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hBB]
    have h3 : ‖(T† ∘L A)† ∘L (T† ∘L A)‖ = ‖(T† ∘L A) ∘L (T† ∘L A)†‖ := by
      have h := ContinuousLinearMap.norm_adjoint_comp_self ((T† ∘L A)†)
      rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at h
      rw [ContinuousLinearMap.norm_adjoint_comp_self, h]
    have h4 : (T† ∘L A) ∘L (T† ∘L A)† = (T ^ 2)† ∘L (T ^ 2) := by
      ext x
      have hAA : A (A (T x)) = (T†) (T (T x)) := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrFun (congrArg DFunLike.coe hA_sq) (T x)
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, T.isSelfAdjoint_modulus.adjoint_eq,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hAA]
    have h5 : ‖(T ^ 2)† ∘L (T ^ 2)‖ = ‖T ^ 2‖ ^ 2 := by
      rw [sq (‖T ^ 2‖), ContinuousLinearMap.norm_adjoint_comp_self]
    rw [h1, h2, h3, h4, h5]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hBA_sq

private lemma opNorm_rpow_half_modulus_comp_le (T : E →L[ℂ] E) :
    ‖((T†).modulus ^ (1 / 2 : ℝ)) ∘L (T.modulus ^ (1 / 2 : ℝ))‖ ≤ √‖T ^ 2‖ := by
  set A : E →L[ℂ] E := T.modulus
  set B : E →L[ℂ] E := (T†).modulus
  set A₁ : E →L[ℂ] E := A ^ (1 / 2 : ℝ)
  set B₁ : E →L[ℂ] E := B ^ (1 / 2 : ℝ)
  set P : E →L[ℂ] E := A₁ ∘L B ∘L A₁
  have hA₁_sa : IsSelfAdjoint A₁ := (CFC.rpow_nonneg (a := A) (y := 1 / 2)).isSelfAdjoint
  have hB₁_sa : IsSelfAdjoint B₁ := (CFC.rpow_nonneg (a := B) (y := 1 / 2)).isSelfAdjoint
  have hA₁_sq : A₁ ∘L A₁ = A := by
    rw [← ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num, CFC.rpow_one A T.modulus_nonneg]
  have hB₁_sq : B₁ ∘L B₁ = B := by
    rw [← ContinuousLinearMap.rpow_add_of_nonneg (T†).modulus_nonneg (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num, CFC.rpow_one B (T†).modulus_nonneg]
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, hA₁_sa.adjoint_eq,
      (T†).isSelfAdjoint_modulus.adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hBA₁_sq : ‖B₁ ∘L A₁‖ ^ 2 = ‖P‖ := by
    rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.adjoint_comp,
      hB₁_sa.adjoint_eq, hA₁_sa.adjoint_eq, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc B₁ B₁ A₁, hB₁_sq]
  have hP_pow2 : ∀ n : ℕ, ‖P‖ ^ (2 ^ n) = ‖P ^ (2 ^ n)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hPn_sa : IsSelfAdjoint (P ^ (2 ^ n)) := hP_sa.pow (2 ^ n)
      have hsq_norm : ‖P ^ (2 ^ n)‖ ^ 2 = ‖(P ^ (2 ^ n)) ^ 2‖ := by
        rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self,
          hPn_sa.adjoint_eq, ← ContinuousLinearMap.mul_def, ← sq]
      rw [pow_succ, pow_mul, ih, hsq_norm, ← pow_mul, ← pow_succ]
  have hP_succ : ∀ k : ℕ, P ^ (k + 1) = A₁ ∘L ((B ∘L A) ^ k) ∘L B ∘L A₁ := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    | succ k ih =>
      have hBA_step : ((B ∘L A) ^ k) ∘L (B ∘L A) = (B ∘L A) ^ (k + 1) := by
        rw [pow_succ, ContinuousLinearMap.mul_def]
      calc P ^ (k + 1 + 1)
          = (P ^ (k + 1)) ∘L P := by rw [pow_succ, ContinuousLinearMap.mul_def]
        _ = (A₁ ∘L ((B ∘L A) ^ k) ∘L B ∘L A₁) ∘L (A₁ ∘L B ∘L A₁) := by rw [ih]
        _ = A₁ ∘L ((B ∘L A) ^ k) ∘L B ∘L (A₁ ∘L A₁) ∘L B ∘L A₁ := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = A₁ ∘L (((B ∘L A) ^ k) ∘L (B ∘L A)) ∘L B ∘L A₁ := by
            rw [hA₁_sq]; simp only [ContinuousLinearMap.comp_assoc]
        _ = A₁ ∘L ((B ∘L A) ^ (k + 1)) ∘L B ∘L A₁ := by rw [hBA_step]
  set C : ℝ := ‖A₁‖ * (‖B‖ * ‖A₁‖)
  have hC_nonneg : 0 ≤ C := by positivity
  have hP_bound : ∀ n : ℕ, ‖P‖ ^ (2 ^ n) ≤ C * ‖B ∘L A‖ ^ (2 ^ n - 1) := by
    intro n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [hP_pow2 n, ← Nat.sub_add_cancel hpos, hP_succ]
    have h1 : ‖(B ∘L A) ^ (2 ^ n - 1)‖ ≤ ‖B ∘L A‖ ^ (2 ^ n - 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le (2 ^ n - 1)) with h0 | hk
      · rw [← h0, pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      · exact opNorm_pow_le_of_pos (B ∘L A) hk
    have h2 : ‖B ∘L A₁‖ ≤ ‖B‖ * ‖A₁‖ := ContinuousLinearMap.opNorm_comp_le B A₁
    calc ‖A₁ ∘L ((B ∘L A) ^ (2 ^ n - 1)) ∘L B ∘L A₁‖
        ≤ ‖A₁‖ * ‖((B ∘L A) ^ (2 ^ n - 1)) ∘L B ∘L A₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A₁‖ * (‖(B ∘L A) ^ (2 ^ n - 1)‖ * ‖B ∘L A₁‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖A₁‖ * (‖B ∘L A‖ ^ (2 ^ n - 1) * (‖B‖ * ‖A₁‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (norm_nonneg (B ∘L A)) _))
            (norm_nonneg _)
      _ = C * ‖B ∘L A‖ ^ (2 ^ n - 1) := by dsimp only [C]; ring
  have hP_le_BA : ‖P‖ ≤ ‖B ∘L A‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (B ∘L A)) with h0 | hpos
    · have h1 := hP_bound 1
      rw [← h0] at h1
      norm_num at h1
      rw [h1, norm_zero]
      exact norm_nonneg (B ∘L A)
    · by_contra! hgt
      set r : ℝ := ‖P‖ / ‖B ∘L A‖
      have hr : 1 < r := (one_lt_div hpos).mpr hgt
      have hpow_le : ∀ n : ℕ, r ^ (2 ^ n) ≤ C / ‖B ∘L A‖ := by
        intro n
        have hpos_pow : 0 < ‖B ∘L A‖ ^ (2 ^ n) := pow_pos hpos _
        rw [div_pow, div_le_div_iff₀ hpos_pow hpos]
        have hmul := mul_le_mul_of_nonneg_right (hP_bound n) hpos.le
        have hpow_eq : ‖B ∘L A‖ ^ (2 ^ n - 1) * ‖B ∘L A‖ = ‖B ∘L A‖ ^ (2 ^ n) := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))]
        linarith [show C * ‖B ∘L A‖ ^ (2 ^ n - 1) * ‖B ∘L A‖ = C * ‖B ∘L A‖ ^ (2 ^ n) by
          rw [mul_assoc, hpow_eq]]
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop (C / ‖B ∘L A‖))
      have hN' := hN (2 ^ N) (Nat.le_of_lt Nat.lt_two_pow_self)
      linarith [hpow_le N]
  refine Real.le_sqrt_of_sq_le ?_
  rw [hBA₁_sq, ← opNorm_adjoint_modulus_comp_modulus T]
  exact hP_le_BA

/-- **Kittaneh's 2003 numerical radius bound**: for every bounded linear operator `T : E →L[ℂ] E`
on a complete complex Hilbert space,
`T.numericalRadius ≤ (1 / 2) * (‖T‖ + √‖T ^ 2‖)`. -/
theorem kittaneh_numericalRadius_le_half_opNorm_add_sqrt_sq (T : E →L[ℂ] E) :
    T.numericalRadius ≤ (1 / 2) * (‖T‖ + √‖T ^ 2‖) := by
  set A : E →L[ℂ] E := T.modulus
  set B : E →L[ℂ] E := (T†).modulus
  set A₁ : E →L[ℂ] E := A ^ (1 / 2 : ℝ)
  set B₁ : E →L[ℂ] E := B ^ (1 / 2 : ℝ)
  have hA₁_sq : A₁ ∘L A₁ = A := by
    rw [← ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num, CFC.rpow_one A T.modulus_nonneg]
  have hB₁_sq : B₁ ∘L B₁ = B := by
    rw [← ContinuousLinearMap.rpow_add_of_nonneg (T†).modulus_nonneg (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num, CFC.rpow_one B (T†).modulus_nonneg]
  have hA_norm : ‖A‖ = ‖T‖ := T.norm_modulus
  have hB_norm : ‖B‖ = ‖T‖ := by
    rw [show B = (T†).modulus from rfl, (T†).norm_modulus, LinearIsometryEquiv.norm_map]
  have hA₁_norm_sq : ‖A₁‖ ^ 2 ≤ ‖T‖ := by
    have h := ContinuousLinearMap.norm_rpow_le T.modulus_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc ‖A₁‖ ^ 2 ≤ (‖A‖ ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖A‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
          norm_num
      _ = ‖T‖ := hA_norm
  have hB₁_norm_sq : ‖B₁‖ ^ 2 ≤ ‖T‖ := by
    have h := ContinuousLinearMap.norm_rpow_le (T†).modulus_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc ‖B₁‖ ^ 2 ≤ (‖B‖ ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖B‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
          norm_num
      _ = ‖T‖ := hB_norm
  have hcross : ‖B₁ ∘L A₁‖ ≤ √‖T ^ 2‖ := opNorm_rpow_half_modulus_comp_le T
  have hsum_norm : ‖A + B‖ ≤ ‖T‖ + √‖T ^ 2‖ := by
    have hAB_sa : IsSelfAdjoint (A + B) := T.isSelfAdjoint_modulus.add (T†).isSelfAdjoint_modulus
    rw [← hAB_sa.numericalRadius_eq_opNorm,
      ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
    intro x hx
    have hAB_nn : 0 ≤ A + B := add_nonneg T.modulus_nonneg (T†).modulus_nonneg
    have hre_eq : ‖⟪x, (A + B) x⟫_ℂ‖ = RCLike.re ⟪x, (A + B) x⟫_ℂ := by
      rw [inner_self_eq_ofReal_re_of_nonneg hAB_nn x, Complex.norm_real,
        Real.norm_of_nonneg
          ((ContinuousLinearMap.nonneg_iff_isPositive.mp hAB_nn).re_inner_nonneg_right x)]
      simp
    rw [hre_eq]
    set u : E := A₁ x
    set v : E := B₁ x
    set z : E := (A + B) x
    have hz_eq : z = A₁ u + B₁ v := by
      simp only [z, u, v, A₁, B₁, add_apply, ← ContinuousLinearMap.comp_apply,
        hA₁_sq, hB₁_sq]
    have huv_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = RCLike.re ⟪x, z⟫_ℂ := by
      have hu_sq : ‖u‖ ^ 2 = RCLike.re ⟪x, A x⟫_ℂ := by
        have h := ContinuousLinearMap.norm_rpow_apply_sq T.modulus_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2) x
        rw [show (2 : ℝ) * (1 / 2 : ℝ) = (1 : ℝ) by norm_num, CFC.rpow_one A T.modulus_nonneg,
          T.isSelfAdjoint_modulus.isSymmetric.apply_clm] at h
        exact h
      have hv_sq : ‖v‖ ^ 2 = RCLike.re ⟪x, B x⟫_ℂ := by
        have h := ContinuousLinearMap.norm_rpow_apply_sq (T†).modulus_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2) x
        rw [show (2 : ℝ) * (1 / 2 : ℝ) = (1 : ℝ) by norm_num,
          CFC.rpow_one B (T†).modulus_nonneg,
          (T†).isSelfAdjoint_modulus.isSymmetric.apply_clm] at h
        exact h
      rw [hu_sq, hv_sq, ← map_add, ← inner_add_right, ← add_apply]
    have hre_le_z : RCLike.re ⟪x, z⟫_ℂ ≤ ‖z‖ := by
      refine (RCLike.re_le_norm _).trans ?_
      simpa [hx] using norm_inner_le_norm x z
    have hz_sq_le : ‖z‖ ^ 2 ≤ (‖T‖ + √‖T ^ 2‖) * ‖z‖ := by
      have hB₁_sa : IsSelfAdjoint B₁ := (CFC.rpow_nonneg (a := B) (y := 1 / 2)).isSelfAdjoint
      have hexp : ‖z‖ ^ 2 = ‖A₁ u‖ ^ 2 + ‖B₁ v‖ ^ 2 + 2 * RCLike.re ⟪(B₁ ∘L A₁) u, v⟫_ℂ := by
        rw [hz_eq, norm_add_sq (𝕜 := ℂ), ContinuousLinearMap.comp_apply,
          hB₁_sa.isSymmetric.apply_clm]
        ring
      have h1 : ‖A₁ u‖ ^ 2 ≤ ‖T‖ * ‖u‖ ^ 2 := by
        calc ‖A₁ u‖ ^ 2 ≤ (‖A₁‖ * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (A₁.le_opNorm u) 2
          _ = ‖A₁‖ ^ 2 * ‖u‖ ^ 2 := by ring
          _ ≤ ‖T‖ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hA₁_norm_sq (sq_nonneg _)
      have h2 : ‖B₁ v‖ ^ 2 ≤ ‖T‖ * ‖v‖ ^ 2 := by
        calc ‖B₁ v‖ ^ 2 ≤ (‖B₁‖ * ‖v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (B₁.le_opNorm v) 2
          _ = ‖B₁‖ ^ 2 * ‖v‖ ^ 2 := by ring
          _ ≤ ‖T‖ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hB₁_norm_sq (sq_nonneg _)
      have h3 : 2 * RCLike.re ⟪(B₁ ∘L A₁) u, v⟫_ℂ ≤ √‖T ^ 2‖ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have hre_uv : RCLike.re ⟪(B₁ ∘L A₁) u, v⟫_ℂ ≤ √‖T ^ 2‖ * (‖u‖ * ‖v‖) := by
          refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
          calc ‖(B₁ ∘L A₁) u‖ * ‖v‖ ≤ (‖B₁ ∘L A₁‖ * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right ((B₁ ∘L A₁).le_opNorm u) (norm_nonneg _)
            _ ≤ (√‖T ^ 2‖ * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcross (norm_nonneg _)) (norm_nonneg _)
            _ = √‖T ^ 2‖ * (‖u‖ * ‖v‖) := by ring
        have ham : 2 * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
        calc 2 * RCLike.re ⟪(B₁ ∘L A₁) u, v⟫_ℂ
            ≤ 2 * (√‖T ^ 2‖ * (‖u‖ * ‖v‖)) := by linarith
          _ = √‖T ^ 2‖ * (2 * (‖u‖ * ‖v‖)) := by ring
          _ ≤ √‖T ^ 2‖ * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ham (Real.sqrt_nonneg _)
      calc ‖z‖ ^ 2
          = ‖A₁ u‖ ^ 2 + ‖B₁ v‖ ^ 2 + 2 * RCLike.re ⟪(B₁ ∘L A₁) u, v⟫_ℂ := hexp
        _ ≤ (‖T‖ + √‖T ^ 2‖) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by linarith
        _ = (‖T‖ + √‖T ^ 2‖) * RCLike.re ⟪x, z⟫_ℂ := by rw [huv_sq]
        _ ≤ (‖T‖ + √‖T ^ 2‖) * ‖z‖ := mul_le_mul_of_nonneg_left hre_le_z (by positivity)
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · rw [← hz0] at hre_le_z; exact hre_le_z.trans (by positivity)
    · have hz_le : ‖z‖ ≤ ‖T‖ + √‖T ^ 2‖ := by
        nlinarith [show ‖z‖ ^ 2 = ‖z‖ * ‖z‖ by ring]
      exact hre_le_z.trans hz_le
  exact T.numericalRadius_le_half_norm_modulus_add.trans
    (mul_le_mul_of_nonneg_left hsum_norm (by norm_num))

/-- **Proposition 2.8 (Orlicz–Kittaneh numerical radius bound)**: for every bounded linear
operator `T : E →L[ℂ] E` on a complete complex Hilbert space and every Orlicz function `φ`,
`φ T.numericalRadius ≤ (φ ‖T‖ + φ (√‖T ^ 2‖)) / 2`. -/
theorem orlicz_numericalRadius_le_half_opNorm_add_sqrt_sq (T : E →L[ℂ] E) (φ : OrliczFunction) :
    φ T.numericalRadius ≤ (φ ‖T‖ + φ (√‖T ^ 2‖)) / 2 := by
  have hkit : T.numericalRadius ≤ (‖T‖ + √‖T ^ 2‖) / 2 := by
    linarith [kittaneh_numericalRadius_le_half_opNorm_add_sqrt_sq T]
  exact (φ.le_of_le T.numericalRadius_nonneg hkit).trans
    (φ.map_midpoint_le (norm_nonneg _) (Real.sqrt_nonneg _))

/-- **Proposition 2.8, Eq. (2.3) (Exponential Kittaneh refinement)**: for every bounded linear
operator `T : E →L[ℂ] E` on a complete complex Hilbert space,
`T.numericalRadius ≤ Real.log ((1 / 2) * Real.exp ‖T‖ + (1 / 2) * Real.exp (√‖T ^ 2‖))`
and this upper bound is at most `‖T‖`. -/
theorem exp_numericalRadius_le (T : E →L[ℂ] E) :
    T.numericalRadius ≤ Real.log ((1 / 2) * Real.exp ‖T‖ + (1 / 2) * Real.exp (√‖T ^ 2‖)) ∧
    Real.log ((1 / 2) * Real.exp ‖T‖ + (1 / 2) * Real.exp (√‖T ^ 2‖)) ≤ ‖T‖ := by
  have horl := orlicz_numericalRadius_le_half_opNorm_add_sqrt_sq T OrliczFunction.expSubOne
  simp only [OrliczFunction.expSubOne_apply] at horl
  have hexp_le : Real.exp T.numericalRadius ≤
      (1 / 2) * Real.exp ‖T‖ + (1 / 2) * Real.exp (√‖T ^ 2‖) := by linarith
  have hrhs_pos : 0 < (1 / 2) * Real.exp ‖T‖ + (1 / 2) * Real.exp (√‖T ^ 2‖) := by positivity
  refine ⟨(Real.le_log_iff_exp_le hrhs_pos).mpr hexp_le, ?_⟩
  have hsq_le : √‖T ^ 2‖ ≤ ‖T‖ :=
    Real.sqrt_le_left (norm_nonneg T) |>.mpr (opNorm_pow_le_of_pos T (by norm_num))
  have hsum_le : (1 / 2) * Real.exp ‖T‖ + (1 / 2) * Real.exp (√‖T ^ 2‖) ≤ Real.exp ‖T‖ := by
    linarith [Real.exp_le_exp.mpr hsq_le]
  exact (Real.log_le_log hrhs_pos hsum_le).trans_eq (Real.log_exp _)

end KittanehBounds

section ProductBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma rpow_rpow_of_nonneg {A : E →L[ℂ] E} (hA : 0 ≤ A) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) :
    (A ^ s) ^ r = A ^ (s * r) := by
  have hAs : 0 ≤ A ^ s := CFC.rpow_nonneg (a := A) (y := s)
  rw [CFC.rpow_eq_cfc_real hAs, CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real hA]
  rw [← cfc_comp (fun t : ℝ ↦ t ^ r) (fun t : ℝ ↦ t ^ s) A]
  exact cfc_congr fun t ht ↦
    (Real.rpow_mul (spectrum_nonneg_of_nonneg hA ht) s r).symm

private lemma natPow_rpow_of_nonneg {A : E →L[ℂ] E} (hA : 0 ≤ A) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (A ^ n) ^ r = A ^ ((n : ℝ) * r) := by
  rw [← CFC.rpow_natCast A n hA]
  exact rpow_rpow_of_nonneg hA (Nat.cast_nonneg n) hr

/-- **Dragomir's product numerical radius inequality, Eq. (1.1)**: for all `T, S : E →L[ℂ] E` on
a complete complex Hilbert space and `1 ≤ r`,
`((S† ∘L T).numericalRadius) ^ r ≤ (1 / 2) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖`. -/
theorem dragomir_product_numericalRadius_le (T S : E →L[ℂ] E) {r : ℝ} (hr : 1 ≤ r) :
    ((S† ∘L T).numericalRadius) ^ r ≤ (1 / 2) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set C : ℝ := (1 / 2) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖
  have hC : 0 ≤ C := by positivity
  have hunit : ∀ x : E, ‖x‖ = 1 → ‖⟪x, (S† ∘L T) x⟫_ℂ‖ ^ r ≤ C := by
    intro x hx
    have hinner : ‖⟪x, (S† ∘L T) x⟫_ℂ‖ ≤ ‖T x‖ * ‖S x‖ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, mul_comm]
      exact norm_inner_le_norm (S x) (T x)
    have hpow1 : ‖⟪x, (S† ∘L T) x⟫_ℂ‖ ^ r ≤ (‖T x‖ * ‖S x‖) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) hinner hr_pos.le
    have ham : (‖T x‖ * ‖S x‖) ^ r ≤ (1 / 2) * ((‖T x‖ ^ 2) ^ r + (‖S x‖ ^ 2) ^ r) := by
      have ha : (‖T x‖ ^ r) ^ 2 = (‖T x‖ ^ 2) ^ r := by
        rw [← Real.rpow_natCast (‖T x‖ ^ r) 2, ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_natCast ‖T x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm]
      have hb : (‖S x‖ ^ r) ^ 2 = (‖S x‖ ^ 2) ^ r := by
        rw [← Real.rpow_natCast (‖S x‖ ^ r) 2, ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_natCast ‖S x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm]
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      nlinarith [sq_nonneg (‖T x‖ ^ r - ‖S x‖ ^ r)]
    have hmT : (‖T x‖ ^ 2) ^ r ≤ RCLike.re ⟪x, (T.modulus ^ (2 * r)) x⟫_ℂ := by
      rw [← re_inner_modulus_sq_eq_norm_sq T x]
      have hmc := mccarthy_unit_vector (nonneg_pow_of_nonneg T.modulus_nonneg 2) hr hx
      rw [natPow_rpow_of_nonneg T.modulus_nonneg 2 hr_pos.le, Nat.cast_ofNat] at hmc
      exact hmc
    have hmS : (‖S x‖ ^ 2) ^ r ≤ RCLike.re ⟪x, (S.modulus ^ (2 * r)) x⟫_ℂ := by
      rw [← re_inner_modulus_sq_eq_norm_sq S x]
      have hmc := mccarthy_unit_vector (nonneg_pow_of_nonneg S.modulus_nonneg 2) hr hx
      rw [natPow_rpow_of_nonneg S.modulus_nonneg 2 hr_pos.le, Nat.cast_ofNat] at hmc
      exact hmc
    have hsum_op :
        RCLike.re ⟪x, (T.modulus ^ (2 * r)) x⟫_ℂ + RCLike.re ⟪x, (S.modulus ^ (2 * r)) x⟫_ℂ ≤
          ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ := by
      rw [← map_add, ← inner_add_right, ← add_apply]
      exact re_inner_le_opNorm_of_unit _ hx
    dsimp only [C]
    linarith
  have hw_le : (S† ∘L T).numericalRadius ≤ C ^ (1 / r) := by
    rw [ContinuousLinearMap.numericalRadius_le_iff (Real.rpow_nonneg hC _), one_div]
    intro x hx
    exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hC hr_pos).mpr (hunit x hx)
  calc ((S† ∘L T).numericalRadius) ^ r
      ≤ (C ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow (ContinuousLinearMap.numericalRadius_nonneg _) hw_le hr_pos.le
    _ = C := by rw [← Real.rpow_mul hC, one_div_mul_cancel hr_pos.ne', Real.rpow_one]

/-- **Theorem 2.9 (Orlicz numerical radius bound for operator products)**: for all
`T, S : E →L[ℂ] E` on a complete complex Hilbert space, any function `f : ℝ → ℝ` taking
non-negative values on `(0, 1)`, any `t ∈ (0, 1)`, and any sub-multiplicative Orlicz function `φ`,
```lean
φ ((T† ∘L S).numericalRadius ^ 2) ≤
  (1 / (2 * (1 + f t))) * φ ((T† ∘L S).numericalRadius) *
    ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ +
  (f t / (2 * (1 + f t))) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) +
  (f t / (4 * (1 + f t))) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖
```
-/
theorem orlicz_numericalRadius_adjoint_comp_sq_le (T S : E →L[ℂ] E) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ f s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {φ : OrliczFunction} (hφ : φ.IsSubmultiplicative) :
    φ ((T† ∘L S).numericalRadius ^ 2) ≤
      (1 / (2 * (1 + f t))) * φ ((T† ∘L S).numericalRadius) *
        ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ +
      (f t / (2 * (1 + f t))) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) +
      (f t / (4 * (1 + f t))) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ := by
  have hft : 0 ≤ f t := hf t ht
  have hden : 0 < 1 + f t := by linarith
  set a : ℝ := 1 / (1 + f t)
  set b : ℝ := f t / (1 + f t)
  have ha : 0 ≤ a := div_nonneg zero_le_one hden.le
  have hb : 0 ≤ b := div_nonneg hft hden.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, add_comm, div_self (by linarith)]
  have hφT2_nn : 0 ≤ cfc φ (T.modulus ^ 2) :=
    cfc_orlicz_nonneg φ (nonneg_pow_of_nonneg T.modulus_nonneg 2)
  have hφS2_nn : 0 ≤ cfc φ (S.modulus ^ 2) :=
    cfc_orlicz_nonneg φ (nonneg_pow_of_nonneg S.modulus_nonneg 2)
  have hφT4_nn : 0 ≤ cfc φ (T.modulus ^ 4) :=
    cfc_orlicz_nonneg φ (nonneg_pow_of_nonneg T.modulus_nonneg 4)
  have hφS4_nn : 0 ≤ cfc φ (S.modulus ^ 4) :=
    cfc_orlicz_nonneg φ (nonneg_pow_of_nonneg S.modulus_nonneg 4)
  have hrhs_nn : 0 ≤
      (1 / (2 * (1 + f t))) * φ ((T† ∘L S).numericalRadius) *
        ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ +
      (f t / (2 * (1 + f t))) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) +
      (f t / (4 * (1 + f t))) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ := by
    have h1 := φ.nonneg ((T† ∘L S).numericalRadius_nonneg)
    have h2 := φ.nonneg (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius_nonneg)
    positivity
  refine phi_numericalRadius_pow_le_of_forall φ (T† ∘L S) (k := 2) (by norm_num) hrhs_nn ?_
  intro x hx
  have hinner_eq : ⟪x, (T† ∘L S) x⟫_ℂ = ⟪T x, S x⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hcs := (refined_cauchy_schwarz hf ht (T x) (S x)).1
  have hstep1 : φ (‖⟪x, (T† ∘L S) x⟫_ℂ‖ ^ 2) ≤
      a * φ (‖T x‖ * ‖S x‖ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖) + b * φ (‖T x‖ ^ 2 * ‖S x‖ ^ 2) := by
    have harg : ‖⟪x, (T† ∘L S) x⟫_ℂ‖ ^ 2 ≤
        a * (‖T x‖ * ‖S x‖ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖) + b * (‖T x‖ ^ 2 * ‖S x‖ ^ 2) := by
      rw [hinner_eq]; dsimp only [a, b]; linarith
    refine (φ.le_of_le (sq_nonneg _) harg).trans ?_
    exact φ.map_convex_le (by positivity) (by positivity) ha hb hab
  -- First term bound
  have hterm1 : φ (‖T x‖ * ‖S x‖ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖) ≤
      (1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ *
        φ ((T† ∘L S).numericalRadius) := by
    set M₂ : E →L[ℂ] E := (1 / 2 : ℝ) • (T.modulus ^ 2 + S.modulus ^ 2)
    have hM₂_nn : 0 ≤ M₂ :=
      smul_nonneg (by norm_num)
        (add_nonneg (nonneg_pow_of_nonneg T.modulus_nonneg 2)
          (nonneg_pow_of_nonneg S.modulus_nonneg 2))
    have hre_M₂ : RCLike.re ⟪x, M₂ x⟫_ℂ = (‖T x‖ ^ 2 + ‖S x‖ ^ 2) / 2 := by
      dsimp only [M₂]
      rw [← Complex.coe_smul, smul_apply, inner_smul_right,
        RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
        add_apply, inner_add_right, map_add,
        re_inner_modulus_sq_eq_norm_sq, re_inner_modulus_sq_eq_norm_sq]
      ring
    have ham_M₂ : ‖T x‖ * ‖S x‖ ≤ RCLike.re ⟪x, M₂ x⟫_ℂ := by
      rw [hre_M₂]; nlinarith [sq_nonneg (‖T x‖ - ‖S x‖)]
    have hM₂_re_nn : 0 ≤ RCLike.re ⟪x, M₂ x⟫_ℂ :=
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans ham_M₂
    have hmul_le : ‖T x‖ * ‖S x‖ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖ ≤
        RCLike.re ⟪x, M₂ x⟫_ℂ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_right ham_M₂ (norm_nonneg _)
    have hsubm : φ (‖T x‖ * ‖S x‖ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖) ≤
        φ (RCLike.re ⟪x, M₂ x⟫_ℂ) * φ ‖⟪x, (T† ∘L S) x⟫_ℂ‖ :=
      (φ.le_of_le (by positivity) hmul_le).trans (hφ hM₂_re_nn (norm_nonneg _))
    have hjen1 : φ (RCLike.re ⟪x, M₂ x⟫_ℂ) ≤
        (1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ := by
      calc φ (RCLike.re ⟪x, M₂ x⟫_ℂ)
          ≤ RCLike.re ⟪x, cfc φ M₂ x⟫_ℂ :=
            operator_jensen_nonneg hM₂_nn φ.convexOn φ.continuousOn hx
        _ ≤ ‖cfc φ M₂‖ := re_inner_le_opNorm_of_unit _ hx
        _ ≤ ‖(1 / 2 : ℝ) • (cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2))‖ :=
            norm_cfc_half_add_le (fun s hs ↦ φ.nonneg hs) φ.convexOn φ.continuousOn
              (nonneg_pow_of_nonneg T.modulus_nonneg 2)
              (nonneg_pow_of_nonneg S.modulus_nonneg 2)
        _ = (1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hw1 : φ ‖⟪x, (T† ∘L S) x⟫_ℂ‖ ≤ φ ((T† ∘L S).numericalRadius) :=
      φ.le_of_le (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit _ hx)
    exact hsubm.trans (mul_le_mul hjen1 hw1 (φ.nonneg (norm_nonneg _)) (by positivity))
  -- Second term bound via Orlicz–Buzano
  have hterm2 : φ (‖T x‖ ^ 2 * ‖S x‖ ^ 2) ≤
      (1 / 4) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ +
        (1 / 2) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) := by
    have hT2_sa : IsSelfAdjoint (T.modulus ^ 2) := T.isSelfAdjoint_modulus.pow 2
    have hS2_sa : IsSelfAdjoint (S.modulus ^ 2) := S.isSelfAdjoint_modulus.pow 2
    have hprod_eq : ‖T x‖ ^ 2 * ‖S x‖ ^ 2 =
        ‖⟪(T.modulus ^ 2) x, x⟫_ℂ * ⟪x, (S.modulus ^ 2) x⟫_ℂ‖ := by
      have h1 : ⟪(T.modulus ^ 2) x, x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
        rw [hT2_sa.isSymmetric.apply_clm,
          inner_self_eq_ofReal_re_of_nonneg (nonneg_pow_of_nonneg T.modulus_nonneg 2) x,
          re_inner_modulus_sq_eq_norm_sq]
      have h2 : ⟪x, (S.modulus ^ 2) x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_ofReal_re_of_nonneg (nonneg_pow_of_nonneg S.modulus_nonneg 2) x,
          re_inner_modulus_sq_eq_norm_sq]
      rw [h1, h2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbuz := orlicz_buzano ((T.modulus ^ 2) x) ((S.modulus ^ 2) x) x hx φ
    rw [← hprod_eq] at hbuz
    set M₄ : E →L[ℂ] E := (1 / 2 : ℝ) • (T.modulus ^ 4 + S.modulus ^ 4)
    have hM₄_nn : 0 ≤ M₄ :=
      smul_nonneg (by norm_num)
        (add_nonneg (nonneg_pow_of_nonneg T.modulus_nonneg 4)
          (nonneg_pow_of_nonneg S.modulus_nonneg 4))
    have hre_M₄ : RCLike.re ⟪x, M₄ x⟫_ℂ =
        (‖(T.modulus ^ 2) x‖ ^ 2 + ‖(S.modulus ^ 2) x‖ ^ 2) / 2 := by
      have hT4_sq : (T.modulus ^ 2) ^ 2 = T.modulus ^ 4 := by rw [← pow_mul]
      have hS4_sq : (S.modulus ^ 2) ^ 2 = S.modulus ^ 4 := by rw [← pow_mul]
      dsimp only [M₄]
      rw [← Complex.coe_smul, smul_apply, inner_smul_right,
        RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
        add_apply, inner_add_right, map_add,
        ← hT4_sq, ← hS4_sq, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        ← hT2_sa.isSymmetric.apply_clm, ← hS2_sa.isSymmetric.apply_clm,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← sq, ← sq,
        ← (hT2_sa.pow 2).isSymmetric.apply_clm, ← (hS2_sa.pow 2).isSymmetric.apply_clm]
      ring
    have ham_M₄ : ‖(T.modulus ^ 2) x‖ * ‖(S.modulus ^ 2) x‖ ≤ RCLike.re ⟪x, M₄ x⟫_ℂ := by
      rw [hre_M₄]; nlinarith [sq_nonneg (‖(T.modulus ^ 2) x‖ - ‖(S.modulus ^ 2) x‖)]
    have hjen2 : φ (‖(T.modulus ^ 2) x‖ * ‖(S.modulus ^ 2) x‖) ≤
        (1 / 2) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ := by
      calc φ (‖(T.modulus ^ 2) x‖ * ‖(S.modulus ^ 2) x‖)
          ≤ φ (RCLike.re ⟪x, M₄ x⟫_ℂ) := φ.le_of_le (by positivity) ham_M₄
        _ ≤ RCLike.re ⟪x, cfc φ M₄ x⟫_ℂ :=
            operator_jensen_nonneg hM₄_nn φ.convexOn φ.continuousOn hx
        _ ≤ ‖cfc φ M₄‖ := re_inner_le_opNorm_of_unit _ hx
        _ ≤ ‖(1 / 2 : ℝ) • (cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4))‖ :=
            norm_cfc_half_add_le (fun s hs ↦ φ.nonneg hs) φ.convexOn φ.continuousOn
              (nonneg_pow_of_nonneg T.modulus_nonneg 4)
              (nonneg_pow_of_nonneg S.modulus_nonneg 4)
        _ = (1 / 2) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hw2 : φ ‖⟪(T.modulus ^ 2) x, (S.modulus ^ 2) x⟫_ℂ‖ ≤
        φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) := by
      have hinner_st : ‖⟪(T.modulus ^ 2) x, (S.modulus ^ 2) x⟫_ℂ‖ =
          ‖⟪x, ((S.modulus ^ 2) ∘L (T.modulus ^ 2)) x⟫_ℂ‖ := by
        rw [ContinuousLinearMap.comp_apply, ← hS2_sa.isSymmetric.apply_clm, norm_inner_symm]
      rw [hinner_st]
      exact φ.le_of_le (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit _ hx)
    linarith
  have ha_mul : a * ((1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ *
      φ ((T† ∘L S).numericalRadius)) =
      (1 / (2 * (1 + f t))) * φ ((T† ∘L S).numericalRadius) *
        ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ := by
    dsimp only [a]
    field_simp
  have hb_mul : b * ((1 / 4) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ +
      (1 / 2) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius)) =
      (f t / (2 * (1 + f t))) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) +
        (f t / (4 * (1 + f t))) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ := by
    dsimp only [b]
    field_simp
    ring
  calc φ (‖⟪x, (T† ∘L S) x⟫_ℂ‖ ^ 2)
      ≤ a * φ (‖T x‖ * ‖S x‖ * ‖⟪x, (T† ∘L S) x⟫_ℂ‖) + b * φ (‖T x‖ ^ 2 * ‖S x‖ ^ 2) := hstep1
    _ ≤ a * ((1 / 2) * ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ *
          φ ((T† ∘L S).numericalRadius)) +
        b * ((1 / 4) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ +
          (1 / 2) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius)) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 ha) (mul_le_mul_of_nonneg_left hterm2 hb)
    _ = (1 / (2 * (1 + f t))) * φ ((T† ∘L S).numericalRadius) *
          ‖cfc φ (T.modulus ^ 2) + cfc φ (S.modulus ^ 2)‖ +
        (f t / (2 * (1 + f t))) * φ (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius) +
        (f t / (4 * (1 + f t))) * ‖cfc φ (T.modulus ^ 4) + cfc φ (S.modulus ^ 4)‖ := by
        rw [ha_mul, hb_mul, add_assoc]

private lemma dragomir_modulus_sq_numericalRadius_le (T S : E →L[ℂ] E) {r : ℝ} (hr : 1 ≤ r) :
    ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r ≤
      (1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by
  have hS2_sa : IsSelfAdjoint (S.modulus ^ 2) := S.isSelfAdjoint_modulus.pow 2
  have hT2_pos : (T.modulus ^ 2).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_pow_of_nonneg T.modulus_nonneg 2)
  have hS2_pos : (S.modulus ^ 2).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (nonneg_pow_of_nonneg S.modulus_nonneg 2)
  have h := dragomir_product_numericalRadius_le (T.modulus ^ 2) (S.modulus ^ 2) hr
  rw [hS2_sa.adjoint_eq, hT2_pos.modulus_eq, hS2_pos.modulus_eq,
    natPow_rpow_of_nonneg T.modulus_nonneg 2 (r := 2 * r) (by positivity),
    natPow_rpow_of_nonneg S.modulus_nonneg 2 (r := 2 * r) (by positivity), Nat.cast_ofNat,
    show 2 * (2 * r) = 4 * r by ring] at h
  exact h

private lemma dragomir_modulus_sq_numericalRadius_le_one (T S : E →L[ℂ] E) :
    ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ≤
      (1 / 2) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ := by
  have h := dragomir_modulus_sq_numericalRadius_le T S le_rfl
  rw [Real.rpow_one, mul_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    CFC.rpow_natCast _ 4 T.modulus_nonneg,
    CFC.rpow_natCast _ 4 S.modulus_nonneg] at h
  exact h

/-- **Corollary 2.10 (Power numerical radius inequality for operator products)**: for all
`T, S : E →L[ℂ] E` on a complete complex Hilbert space, `f : ℝ → ℝ` non-negative on `(0, 1)`,
`t ∈ (0, 1)`, and `1 ≤ r`,
```lean
(T† ∘L S).numericalRadius ^ (2 * r) ≤
  (1 / (2 * (1 + f t))) * ((T† ∘L S).numericalRadius ^ r) *
    ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ +
  (f t / (2 * (1 + f t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r) +
  (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖
```
and this bound is at most `(1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖`. -/
theorem rpow_numericalRadius_adjoint_comp_sq_le (T S : E →L[ℂ] E) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ f s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : 1 ≤ r) :
    (T† ∘L S).numericalRadius ^ (2 * r) ≤
      (1 / (2 * (1 + f t))) * ((T† ∘L S).numericalRadius ^ r) *
        ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ +
      (f t / (2 * (1 + f t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r) +
      (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ ∧
    (1 / (2 * (1 + f t))) * ((T† ∘L S).numericalRadius ^ r) *
        ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ +
      (f t / (2 * (1 + f t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r) +
      (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ ≤
      (1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have horl := orlicz_numericalRadius_adjoint_comp_sq_le T S hf ht
    (OrliczFunction.isSubmultiplicative_rpow r hr)
  simp only [OrliczFunction.rpow_apply] at horl
  have hlhs : ((T† ∘L S).numericalRadius ^ 2) ^ r = (T† ∘L S).numericalRadius ^ (2 * r) := by
    rw [← Real.rpow_natCast ((T† ∘L S).numericalRadius) 2,
      ← Real.rpow_mul (ContinuousLinearMap.numericalRadius_nonneg _), Nat.cast_ofNat]
  have hcfcT2 : cfc (fun s : ℝ ↦ s ^ r) (T.modulus ^ 2) = T.modulus ^ (2 * r) := by
    rw [← CFC.rpow_eq_cfc_real (nonneg_pow_of_nonneg T.modulus_nonneg 2),
      natPow_rpow_of_nonneg T.modulus_nonneg 2 hr_pos.le, Nat.cast_ofNat]
  have hcfcS2 : cfc (fun s : ℝ ↦ s ^ r) (S.modulus ^ 2) = S.modulus ^ (2 * r) := by
    rw [← CFC.rpow_eq_cfc_real (nonneg_pow_of_nonneg S.modulus_nonneg 2),
      natPow_rpow_of_nonneg S.modulus_nonneg 2 hr_pos.le, Nat.cast_ofNat]
  have hcfcT4 : cfc (fun s : ℝ ↦ s ^ r) (T.modulus ^ 4) = T.modulus ^ (4 * r) := by
    rw [← CFC.rpow_eq_cfc_real (nonneg_pow_of_nonneg T.modulus_nonneg 4),
      natPow_rpow_of_nonneg T.modulus_nonneg 4 hr_pos.le, Nat.cast_ofNat]
  have hcfcS4 : cfc (fun s : ℝ ↦ s ^ r) (S.modulus ^ 4) = S.modulus ^ (4 * r) := by
    rw [← CFC.rpow_eq_cfc_real (nonneg_pow_of_nonneg S.modulus_nonneg 4),
      natPow_rpow_of_nonneg S.modulus_nonneg 4 hr_pos.le, Nat.cast_ofNat]
  rw [hlhs, hcfcT2, hcfcS2, hcfcT4, hcfcS4] at horl
  refine ⟨horl, ?_⟩
  have hft : 0 ≤ f t := hf t ht
  have hden : 0 < 1 + f t := by linarith
  -- Bound first term via Dragomir and Lemma 2.2 (rpow 2)
  have hdrag1 :
      (T† ∘L S).numericalRadius ^ r ≤ (1 / 2) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ := by
    have hadj : (T† ∘L S).numericalRadius = (S† ∘L T).numericalRadius := by
      have h : (S† ∘L T)† = T† ∘L S := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [← h, ContinuousLinearMap.numericalRadius_adjoint]
    rw [hadj]
    exact dragomir_product_numericalRadius_le T S hr
  have hA2_nn : 0 ≤ T.modulus ^ (2 * r) := CFC.rpow_nonneg
  have hB2_nn : 0 ≤ S.modulus ^ (2 * r) := CFC.rpow_nonneg
  have hhalf_sa : IsSelfAdjoint ((1 / 2 : ℝ) • (T.modulus ^ (2 * r) + S.modulus ^ (2 * r))) :=
    (smul_nonneg (by norm_num) (add_nonneg hA2_nn hB2_nn)).isSelfAdjoint
  have hconv2 := norm_rpow_half_add_le hA2_nn hB2_nn (r := 2) (by norm_num)
  have hlhs_conv2 :
      ‖((1 / 2 : ℝ) • (T.modulus ^ (2 * r) + S.modulus ^ (2 * r))) ^ (2 : ℝ)‖ =
        (1 / 4) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ ^ 2 := by
    have h2 :
        ((1 / 2 : ℝ) • (T.modulus ^ (2 * r) + S.modulus ^ (2 * r))) ^ (2 : ℝ) =
          ((1 / 2 : ℝ) • (T.modulus ^ (2 * r) + S.modulus ^ (2 * r))) ^ (2 : ℕ) := by
      exact_mod_cast CFC.rpow_natCast ((1 / 2 : ℝ) • (T.modulus ^ (2 * r) + S.modulus ^ (2 * r))) 2
        (smul_nonneg (by norm_num) (add_nonneg hA2_nn hB2_nn))
    rw [h2, sq, ContinuousLinearMap.mul_def]
    nth_rw 1 [← hhalf_sa.adjoint_eq]
    rw [ContinuousLinearMap.norm_adjoint_comp_self, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hrhs_conv2 :
      ‖(1 / 2 : ℝ) • ((T.modulus ^ (2 * r)) ^ (2 : ℝ) + (S.modulus ^ (2 * r)) ^ (2 : ℝ))‖ =
        (1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by
    rw [rpow_rpow_of_nonneg T.modulus_nonneg (by positivity) (by norm_num),
      rpow_rpow_of_nonneg S.modulus_nonneg (by positivity) (by norm_num),
      show 2 * r * 2 = 4 * r by ring, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [hlhs_conv2, hrhs_conv2] at hconv2
  have hb1 : (T† ∘L S).numericalRadius ^ r * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ ≤
      ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by
    calc (T† ∘L S).numericalRadius ^ r * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖
        ≤ ((1 / 2) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖) *
            ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ :=
          mul_le_mul_of_nonneg_right hdrag1 (norm_nonneg _)
      _ = 2 * ((1 / 4) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ ^ 2) := by ring
      _ ≤ 2 * ((1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖) := by linarith
      _ = ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by ring
  have hdrag2 := dragomir_modulus_sq_numericalRadius_le T S hr
  have hc1 : 0 ≤ 1 / (2 * (1 + f t)) := by positivity
  have hc2 : 0 ≤ f t / (2 * (1 + f t)) := by positivity
  have hcomb :
      (1 / (2 * (1 + f t))) * ((T† ∘L S).numericalRadius ^ r) *
          ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ +
        (f t / (2 * (1 + f t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r) +
        (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ ≤
      (1 / (2 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ +
        (f t / (2 * (1 + f t))) * ((1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖) +
        (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by
    rw [mul_assoc (1 / (2 * (1 + f t)))]
    exact add_le_add_left
      (add_le_add (mul_le_mul_of_nonneg_left hb1 hc1) (mul_le_mul_of_nonneg_left hdrag2 hc2)) _
  have hcoeff :
      (1 / (2 * (1 + f t))) + (f t / (2 * (1 + f t))) * (1 / 2) + (f t / (4 * (1 + f t))) =
        1 / 2 := by
    field_simp
    ring
  calc (1 / (2 * (1 + f t))) * ((T† ∘L S).numericalRadius ^ r) *
          ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ +
        (f t / (2 * (1 + f t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r) +
        (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖
      ≤ (1 / (2 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ +
          (f t / (2 * (1 + f t))) * ((1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖) +
          (f t / (4 * (1 + f t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := hcomb
    _ = ((1 / (2 * (1 + f t))) + (f t / (2 * (1 + f t))) * (1 / 2) +
          (f t / (4 * (1 + f t)))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by ring
    _ = (1 / 2) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ := by rw [hcoeff]

/-- **Corollary 2.11 (Kittaneh–Moradi refinement)**: for all `T, S : E →L[ℂ] E` on a complete
complex Hilbert space,
```lean
(S† ∘L T).numericalRadius ^ 2 ≤
  (1 / 3) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
    (1 / 12) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
    (1 / 6) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius
```
and this bound is at most
`(1 / 3) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +`
`(1 / 6) * ‖T.modulus ^ 4 + S.modulus ^ 4‖`. -/
theorem numericalRadius_adjoint_comp_sq_le_third (T S : E →L[ℂ] E) :
    (S† ∘L T).numericalRadius ^ 2 ≤
      (1 / 3) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (1 / 12) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
        (1 / 6) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ∧
    (1 / 3) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (1 / 12) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
        (1 / 6) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ≤
      (1 / 3) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (1 / 6) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ := by
  have horl := orlicz_numericalRadius_adjoint_comp_sq_le T S (f := fun _ ↦ 1 / 2)
    (fun _ _ ↦ by norm_num) (t := 1 / 2) (by norm_num) OrliczFunction.isSubmultiplicative_id
  have hcfcT2 : cfc OrliczFunction.id (T.modulus ^ 2) = T.modulus ^ 2 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (T.modulus ^ 2) (T.isSelfAdjoint_modulus.pow 2)
  have hcfcS2 : cfc OrliczFunction.id (S.modulus ^ 2) = S.modulus ^ 2 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (S.modulus ^ 2) (S.isSelfAdjoint_modulus.pow 2)
  have hcfcT4 : cfc OrliczFunction.id (T.modulus ^ 4) = T.modulus ^ 4 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (T.modulus ^ 4) (T.isSelfAdjoint_modulus.pow 4)
  have hcfcS4 : cfc OrliczFunction.id (S.modulus ^ 4) = S.modulus ^ 4 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (S.modulus ^ 4) (S.isSelfAdjoint_modulus.pow 4)
  rw [hcfcT2, hcfcS2, hcfcT4, hcfcS4] at horl
  simp only [OrliczFunction.id_apply] at horl
  have hadj : (S† ∘L T).numericalRadius = (T† ∘L S).numericalRadius := by
    have h : (S† ∘L T)† = T† ∘L S := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [← h, ContinuousLinearMap.numericalRadius_adjoint]
  have h1 : (S† ∘L T).numericalRadius ^ 2 ≤
      (1 / 3) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (1 / 12) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
        (1 / 6) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius := by
    rw [hadj]; linarith
  have hdrag2 := dragomir_modulus_sq_numericalRadius_le_one T S
  exact ⟨h1, by linarith⟩

/-- **Corollary 2.12 (One-parameter refinement of Al-Dolat et al.)**: for all `T, S : E →L[ℂ] E`
on a complete complex Hilbert space and `t ∈ (0, 1)`,
```lean
(T† ∘L S).numericalRadius ^ 2 ≤
  (1 / (2 * (1 + t))) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
    (t / (4 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
    (t / (2 * (1 + t))) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius
```
and this bound is at most
`(1 / (2 * (1 + t))) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +`
`(t / (2 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖`. -/
theorem numericalRadius_adjoint_comp_sq_le_param (T S : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (T† ∘L S).numericalRadius ^ 2 ≤
      (1 / (2 * (1 + t))) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (t / (4 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
        (t / (2 * (1 + t))) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ∧
    (1 / (2 * (1 + t))) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (t / (4 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
        (t / (2 * (1 + t))) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ≤
      (1 / (2 * (1 + t))) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (t / (2 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ := by
  have horl := orlicz_numericalRadius_adjoint_comp_sq_le T S (f := fun s ↦ s)
    (fun _ hs ↦ hs.1.le) ht OrliczFunction.isSubmultiplicative_id
  have hcfcT2 : cfc OrliczFunction.id (T.modulus ^ 2) = T.modulus ^ 2 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (T.modulus ^ 2) (T.isSelfAdjoint_modulus.pow 2)
  have hcfcS2 : cfc OrliczFunction.id (S.modulus ^ 2) = S.modulus ^ 2 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (S.modulus ^ 2) (S.isSelfAdjoint_modulus.pow 2)
  have hcfcT4 : cfc OrliczFunction.id (T.modulus ^ 4) = T.modulus ^ 4 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (T.modulus ^ 4) (T.isSelfAdjoint_modulus.pow 4)
  have hcfcS4 : cfc OrliczFunction.id (S.modulus ^ 4) = S.modulus ^ 4 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (S.modulus ^ 4) (S.isSelfAdjoint_modulus.pow 4)
  rw [hcfcT2, hcfcS2, hcfcT4, hcfcS4] at horl
  simp only [OrliczFunction.id_apply] at horl
  have h1 : (T† ∘L S).numericalRadius ^ 2 ≤
      (1 / (2 * (1 + t))) * ‖T.modulus ^ 2 + S.modulus ^ 2‖ * (T† ∘L S).numericalRadius +
        (t / (4 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
        (t / (2 * (1 + t))) * ((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius := by
    linarith
  have hdrag2 := dragomir_modulus_sq_numericalRadius_le_one T S
  have ht0 : 0 ≤ t := ht.1.le
  have hden : 0 < 1 + t := by linarith
  have hc : 0 ≤ t / (2 * (1 + t)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdrag2 hc
  have hcoeff : (t / (4 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ +
      (t / (2 * (1 + t))) * ((1 / 2) * ‖T.modulus ^ 4 + S.modulus ^ 4‖) =
      (t / (2 * (1 + t))) * ‖T.modulus ^ 4 + S.modulus ^ 4‖ := by
    field_simp
    ring
  exact ⟨h1, by linarith⟩

/-- **Corollary 2.13 (One-parameter power inequality for operator products)**: for all
`T, S : E →L[ℂ] E` on a complete complex Hilbert space, `t ∈ (0, 1)`, and `1 ≤ r`,
```lean
(T† ∘L S).numericalRadius ^ (2 * r) ≤
  (1 / (2 * (1 + t))) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ *
      ((T† ∘L S).numericalRadius ^ r) +
    (t / (4 * (1 + t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ +
    (t / (2 * (1 + t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r)
```
-/
theorem rpow_numericalRadius_adjoint_comp_sq_le_param (T S : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) :
    (T† ∘L S).numericalRadius ^ (2 * r) ≤
      (1 / (2 * (1 + t))) * ‖T.modulus ^ (2 * r) + S.modulus ^ (2 * r)‖ *
          ((T† ∘L S).numericalRadius ^ r) +
        (t / (4 * (1 + t))) * ‖T.modulus ^ (4 * r) + S.modulus ^ (4 * r)‖ +
        (t / (2 * (1 + t))) * (((S.modulus ^ 2) ∘L (T.modulus ^ 2)).numericalRadius ^ r) := by
  have h := (rpow_numericalRadius_adjoint_comp_sq_le T S (f := fun s ↦ s)
    (fun _ hs ↦ hs.1.le) ht hr).1
  linarith

end ProductBounds

end Papers.arxiv_2408_12848
