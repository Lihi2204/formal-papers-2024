module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Cyclic, Analytic, $2$-Isometric, and Completely Hyperexpansive Operators

Formalizes the operator-theoretic definitions and identities from Section 1 of Joshi and
Sholapurkar (`arXiv:2405.14694`): cyclic and analytic bounded operators on a complex Hilbert
space, the defect operator $\Delta_T = T^* T - I$, $2$-isometries, $k$-hyperexpansive and
completely hyperexpansive operators, and the binomial telescoping identities relating higher
hyperexpansivity forms to $\Delta_T$.

## Main declarations

* `Papers.«arxiv-2405.14694».IsCyclicOperator`: cyclicity
  $\bigvee \{T^n f : n \ge 0\} = \mathcal{H}$.
* `Papers.«arxiv-2405.14694».IsAnalyticOperator`: analyticity
  $\bigcap_{n \ge 0} T^n \mathcal{H} = \{0\}$.
* `Papers.«arxiv-2405.14694».defectOperator`: defect operator $\Delta_T = T^* T - I$.
* `Papers.«arxiv-2405.14694».IsTwoIsometry`: $2$-isometry condition $I - 2 T^* T + T^{*2} T^2 = 0$.
* `Papers.«arxiv-2405.14694».hyperexpansiveForm`,
  `Papers.«arxiv-2405.14694».IsKHyperexpansive`,
  `Papers.«arxiv-2405.14694».IsCompletelyHyperexpansive`: $k$-hyperexpansive and completely
  hyperexpansive operators.
* `Papers.«arxiv-2405.14694».hyperexpansiveForm_succ`,
  `Papers.«arxiv-2405.14694».inner_hyperexpansiveForm_succ_eq_defect`,
  `Papers.«arxiv-2405.14694».isCompletelyHyperexpansive_of_hyperexpansiveForm_two_and_ratio`:
  binomial telescoping identities and geometric-ratio criterion for complete hyperexpansivity.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, lines 203–208):
  - Cyclic and analytic operators: `IsCyclicOperator`, `IsAnalyticOperator`.
  - Defect operator $\Delta_T = T^* T - I$: `defectOperator`.
  - $2$-isometries: `IsTwoIsometry`, `isTwoIsometry_iff_norm_sq`,
    `isTwoIsometry_iff_defectOperator`.
  - $k$-hyperexpansive and completely hyperexpansive operators: `hyperexpansiveForm`,
    `IsKHyperexpansive`, `IsCompletelyHyperexpansive`,
    `IsCompletelyHyperexpansive.isKHyperexpansive`, `IsTwoIsometry.isTwoHyperexpansive`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2405_14694

section BasicDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `T` on a complex Hilbert space is *cyclic* if there exists `f : H`
whose orbit `{T^n f : n ≥ 0}` spans a dense subspace of `H`. -/
@[expose] def IsCyclicOperator (T : H →L[ℂ] H) : Prop :=
  ∃ f : H, (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) f)).topologicalClosure = ⊤

/-- Definitional unfolding of `IsCyclicOperator`. -/
theorem isCyclicOperator_def (T : H →L[ℂ] H) :
    IsCyclicOperator T =
      ∃ f : H, (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) f)).topologicalClosure = ⊤ :=
  rfl

/-- A bounded linear operator `T` on a complex Hilbert space is *analytic* if
`⋂_{n ≥ 0} T^n H = {0}`. -/
@[expose] def IsAnalyticOperator (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, (∀ n : ℕ, x ∈ LinearMap.range ((T ^ n).toLinearMap)) → x = 0

/-- Definitional unfolding of `IsAnalyticOperator`. -/
theorem isAnalyticOperator_def (T : H →L[ℂ] H) :
    IsAnalyticOperator T =
      ∀ x : H, (∀ n : ℕ, x ∈ LinearMap.range ((T ^ n).toLinearMap)) → x = 0 :=
  rfl

/-- Equivalence between `IsAnalyticOperator T` and `⨅ n : ℕ, LinearMap.range (T ^ n) = ⊥`. -/
theorem isAnalyticOperator_iff_iInf_range_eq_bot (T : H →L[ℂ] H) :
    IsAnalyticOperator T ↔ (⨅ n : ℕ, LinearMap.range ((T ^ n).toLinearMap)) = ⊥ := by
  rw [eq_bot_iff]
  constructor
  · intro h x hx
    rw [Submodule.mem_iInf] at hx
    exact (Submodule.mem_bot ℂ).mpr (h x hx)
  · intro h x hx
    exact (Submodule.mem_bot ℂ).mp (h ((Submodule.mem_iInf _).mpr hx))

end BasicDefinitions

section DefectAndHyperexpansive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma im_inner_eq_zero_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x : H) :
    RCLike.im ⟪x, A x⟫_ℂ = 0 := by
  have hconj : starRingEnd ℂ ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm]
    exact hA.isSymmetric.apply_clm x x
  exact Complex.conj_eq_iff_im.mp hconj

private lemma eq_zero_of_isSelfAdjoint_of_inner_eq_zero {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (h : ∀ x : H, RCLike.re ⟪x, A x⟫_ℂ = 0) : A = 0 := by
  refine ContinuousLinearMap.coe_inj.mp (hA.isSymmetric.inner_map_self_eq_zero.mp fun x ↦ ?_)
  change ⟪A x, x⟫_ℂ = 0
  rw [hA.isSymmetric.apply_clm x x]
  exact Complex.ext (by simpa using h x) (by simpa using im_inner_eq_zero_of_isSelfAdjoint hA x)

/-- The defect operator `Δ_T = T^* T - I` of a bounded linear operator `T` on a Hilbert space. -/
@[expose] def defectOperator (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint T ∘L T - ContinuousLinearMap.id ℂ H

/-- Definitional unfolding of `defectOperator`. -/
theorem defectOperator_def (T : H →L[ℂ] H) :
    defectOperator T = ContinuousLinearMap.adjoint T ∘L T - ContinuousLinearMap.id ℂ H :=
  rfl

/-- `defectOperator T` is self-adjoint. -/
theorem isSelfAdjoint_defectOperator (T : H →L[ℂ] H) : IsSelfAdjoint (defectOperator T) := by
  rw [IsSelfAdjoint, defectOperator_def, star_sub]
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T ∘L T) -
      ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) =
    ContinuousLinearMap.adjoint T ∘L T - ContinuousLinearMap.id ℂ H
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_id]

/-- Quadratic form of the defect operator: `⟪x, Δ_T x⟫_ℂ = ‖T x‖^2 - ‖x‖^2`. -/
@[simp]
theorem inner_defectOperator_self (T : H →L[ℂ] H) (x : H) :
    ⟪x, defectOperator T x⟫_ℂ = ((‖T x‖ ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [defectOperator_def, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Real part of the quadratic form of `Δ_T`. -/
theorem re_inner_defectOperator_self (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪x, defectOperator T x⟫_ℂ = ‖T x‖ ^ 2 - ‖x‖ ^ 2 := by
  rw [inner_defectOperator_self, RCLike.re_to_complex, Complex.ofReal_re]

/-- Polarization identity for `Δ_T`: `⟪x, Δ_T y⟫_ℂ = ⟪T x, T y⟫_ℂ - ⟪x, y⟫_ℂ`. -/
theorem inner_defectOperator (T : H →L[ℂ] H) (x y : H) :
    ⟪x, defectOperator T y⟫_ℂ = ⟪T x, T y⟫_ℂ - ⟪x, y⟫_ℂ := by
  rw [defectOperator_def, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]

/-- A bounded linear operator `T` is a *`2`-isometry* if `I - 2 T^* T + T^{*2} T^2 = 0`. -/
@[expose] def IsTwoIsometry (T : H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.id ℂ H - (2 : ℂ) • (ContinuousLinearMap.adjoint T ∘L T) +
    (ContinuousLinearMap.adjoint (T ^ 2) ∘L (T ^ 2)) = 0

/-- Definitional unfolding of `IsTwoIsometry`. -/
theorem isTwoIsometry_def (T : H →L[ℂ] H) :
    IsTwoIsometry T =
      (ContinuousLinearMap.id ℂ H - (2 : ℂ) • (ContinuousLinearMap.adjoint T ∘L T) +
        (ContinuousLinearMap.adjoint (T ^ 2) ∘L (T ^ 2)) = 0) :=
  rfl

/-- `T` is a `2`-isometry if and only if `T^* Δ_T T = Δ_T`. -/
theorem isTwoIsometry_iff_defectOperator (T : H →L[ℂ] H) :
    IsTwoIsometry T ↔
      ContinuousLinearMap.adjoint T ∘L defectOperator T ∘L T = defectOperator T := by
  rw [isTwoIsometry_def, defectOperator_def, pow_two, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp]
  have h2 : (2 : ℂ) • (ContinuousLinearMap.adjoint T ∘L T) =
      ContinuousLinearMap.adjoint T ∘L T + ContinuousLinearMap.adjoint T ∘L T := two_smul ℂ _
  rw [h2, ContinuousLinearMap.comp_assoc]
  constructor
  · intro h
    ext x
    have hx := congrArg (fun A : H →L[ℂ] H ↦ A x) h
    simp only [add_apply, sub_apply, zero_apply, ContinuousLinearMap.comp_assoc] at hx ⊢
    rw [← sub_eq_zero] at hx ⊢
    convert hx using 1
    abel_nf
  · intro h
    ext x
    have hx := congrArg (fun A : H →L[ℂ] H ↦ A x) h
    simp only [add_apply, sub_apply, zero_apply, ContinuousLinearMap.comp_assoc] at hx ⊢
    rw [← sub_eq_zero] at hx
    convert hx using 1
    abel_nf

/-- The `n`-th hyperexpansivity operator `∑_{i=0}^n (-1)^i \binom{n}{i} T^{*i} T^i`. -/
@[expose] def hyperexpansiveForm (n : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range (n + 1),
    ((-1 : ℂ) ^ i * (Nat.choose n i : ℂ)) • (ContinuousLinearMap.adjoint (T ^ i) ∘L (T ^ i))

/-- Definitional unfolding of `hyperexpansiveForm`. -/
theorem hyperexpansiveForm_def (n : ℕ) (T : H →L[ℂ] H) :
    hyperexpansiveForm n T = ∑ i ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ i * (Nat.choose n i : ℂ)) • (ContinuousLinearMap.adjoint (T ^ i) ∘L (T ^ i)) :=
  rfl

/-- At `n = 0`, `hyperexpansiveForm 0 T = I`. -/
@[simp]
theorem hyperexpansiveForm_zero (T : H →L[ℂ] H) :
    hyperexpansiveForm 0 T = ContinuousLinearMap.id ℂ H := by
  rw [hyperexpansiveForm_def, Finset.sum_range_one]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
    ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]

/-- At `n = 1`, `hyperexpansiveForm 1 T = -Δ_T`. -/
@[simp]
theorem hyperexpansiveForm_one (T : H →L[ℂ] H) :
    hyperexpansiveForm 1 T = -defectOperator T := by
  rw [hyperexpansiveForm_def, Finset.sum_range_succ, Finset.sum_range_one, defectOperator_def]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
    ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
    pow_one, Nat.choose_self, neg_smul, neg_sub]
  abel

/-- At `n = 2`, `hyperexpansiveForm 2 T = I - 2 T^* T + T^{*2} T^2`. -/
theorem hyperexpansiveForm_two (T : H →L[ℂ] H) :
    hyperexpansiveForm 2 T =
      ContinuousLinearMap.id ℂ H - (2 : ℂ) • (ContinuousLinearMap.adjoint T ∘L T) +
        (ContinuousLinearMap.adjoint (T ^ 2) ∘L (T ^ 2)) := by
  rw [hyperexpansiveForm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc21 : (Nat.choose 2 1 : ℂ) = 2 := by norm_num
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
    ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
    pow_one, hc21, neg_one_mul, neg_smul, even_two, Even.neg_pow, one_pow, Nat.choose_self]
  abel

/-- `hyperexpansiveForm n T` is self-adjoint for every `n : ℕ`. -/
theorem isSelfAdjoint_hyperexpansiveForm (n : ℕ) (T : H →L[ℂ] H) :
    IsSelfAdjoint (hyperexpansiveForm n T) := by
  rw [IsSelfAdjoint, hyperexpansiveForm_def, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconj : star ((-1 : ℂ) ^ i * (Nat.choose n i : ℂ)) =
      (-1 : ℂ) ^ i * (Nat.choose n i : ℂ) := by
    simp [star_pow, star_neg, star_one]
  rw [star_smul, hconj]
  congr 1
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (T ^ i) ∘L (T ^ i)) =
    ContinuousLinearMap.adjoint (T ^ i) ∘L (T ^ i)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form of `hyperexpansiveForm n T`:
`⟪x, B_n(T) x⟫_ℂ = ∑_{i=0}^n (-1)^i \binom{n}{i} ‖T^i x‖^2`. -/
theorem inner_hyperexpansiveForm_self (n : ℕ) (T : H →L[ℂ] H) (x : H) :
    ⟪x, hyperexpansiveForm n T x⟫_ℂ =
      ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ i * (Nat.choose n i : ℂ)) * (‖(T ^ i) x‖ ^ 2 : ℂ) := by
  rw [hyperexpansiveForm_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  rfl

/-- Real quadratic form of `hyperexpansiveForm n T`. -/
theorem re_inner_hyperexpansiveForm_self (n : ℕ) (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪x, hyperexpansiveForm n T x⟫_ℂ =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (Nat.choose n i : ℝ) * ‖(T ^ i) x‖ ^ 2 := by
  rw [inner_hyperexpansiveForm_self, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : ((-1 : ℂ) ^ i * (Nat.choose n i : ℂ)) * (‖(T ^ i) x‖ ^ 2 : ℂ) =
      (((-1 : ℝ) ^ i * (Nat.choose n i : ℝ) * ‖(T ^ i) x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc, RCLike.re_to_complex, Complex.ofReal_re]

/-- `T` is a `2`-isometry if and only if `‖x‖^2 - 2‖T x‖^2 + ‖T^2 x‖^2 = 0` for all `x : H`. -/
theorem isTwoIsometry_iff_norm_sq (T : H →L[ℂ] H) :
    IsTwoIsometry T ↔ ∀ x : H, ‖x‖ ^ 2 - 2 * ‖T x‖ ^ 2 + ‖(T ^ 2) x‖ ^ 2 = 0 := by
  rw [isTwoIsometry_def, ← hyperexpansiveForm_two]
  constructor
  · intro h x
    have hx := congrArg (fun A : H →L[ℂ] H ↦ RCLike.re ⟪x, A x⟫_ℂ) h
    rw [re_inner_hyperexpansiveForm_self, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hx
    simp only [zero_apply, inner_zero_right, map_zero,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self] at hx
    norm_num at hx
    linarith
  · intro h
    refine eq_zero_of_isSelfAdjoint_of_inner_eq_zero
      (isSelfAdjoint_hyperexpansiveForm 2 T) fun x ↦ ?_
    rw [re_inner_hyperexpansiveForm_self, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
    norm_num
    linarith [h x]

/-- A bounded linear operator `T` is *`k`-hyperexpansive* if
`∑_{i=0}^n (-1)^i \binom{n}{i} T^{*i} T^i ≤ 0` for all `1 ≤ n ≤ k`. -/
@[expose] def IsKHyperexpansive (k : ℕ) (T : H →L[ℂ] H) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ k → ∀ x : H, RCLike.re ⟪x, hyperexpansiveForm n T x⟫_ℂ ≤ 0

/-- Definitional unfolding of `IsKHyperexpansive`. -/
theorem isKHyperexpansive_def (k : ℕ) (T : H →L[ℂ] H) :
    IsKHyperexpansive k T =
      ∀ n : ℕ, 1 ≤ n → n ≤ k → ∀ x : H, RCLike.re ⟪x, hyperexpansiveForm n T x⟫_ℂ ≤ 0 :=
  rfl

/-- A bounded linear operator `T` is *completely hyperexpansive* if
`∑_{i=0}^n (-1)^i \binom{n}{i} T^{*i} T^i ≤ 0` for all `n ≥ 1`. -/
@[expose] def IsCompletelyHyperexpansive (T : H →L[ℂ] H) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : H, RCLike.re ⟪x, hyperexpansiveForm n T x⟫_ℂ ≤ 0

/-- Definitional unfolding of `IsCompletelyHyperexpansive`. -/
theorem isCompletelyHyperexpansive_def (T : H →L[ℂ] H) :
    IsCompletelyHyperexpansive T =
      ∀ n : ℕ, 1 ≤ n → ∀ x : H, RCLike.re ⟪x, hyperexpansiveForm n T x⟫_ℂ ≤ 0 :=
  rfl

/-- Every completely hyperexpansive operator is `k`-hyperexpansive for every `k : ℕ`. -/
theorem IsCompletelyHyperexpansive.isKHyperexpansive {T : H →L[ℂ] H}
    (hT : IsCompletelyHyperexpansive T) (k : ℕ) : IsKHyperexpansive k T :=
  fun n hn _ x ↦ hT n hn x

/-- Every `2`-isometry is `2`-hyperexpansive (concave). -/
theorem IsTwoIsometry.isTwoHyperexpansive {T : H →L[ℂ] H} (hT : IsTwoIsometry T) :
    IsKHyperexpansive 2 T := by
  intro n hn1 hn2 x
  interval_cases n
  · have hstep : ∀ k : ℕ, ‖(T ^ (k + 1)) x‖ ^ 2 - ‖(T ^ k) x‖ ^ 2 = ‖T x‖ ^ 2 - ‖x‖ ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 := (isTwoIsometry_iff_norm_sq T).mp hT ((T ^ k) x)
        have ht1 : T ((T ^ k) x) = (T ^ (k + 1)) x := by
          rw [pow_succ', mul_apply_eq_comp]
        have ht2 : (T ^ 2) ((T ^ k) x) = (T ^ (k + 2)) x := by
          rw [← mul_apply_eq_comp, ← pow_add, add_comm 2 k]
        rw [ht1, ht2] at h2
        linarith
    have hlin : ∀ k : ℕ, ‖(T ^ k) x‖ ^ 2 = ‖x‖ ^ 2 + (k : ℝ) * (‖T x‖ ^ 2 - ‖x‖ ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := hstep k
        push_cast
        linarith
    have hd : 0 ≤ ‖T x‖ ^ 2 - ‖x‖ ^ 2 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ ^ 2 / (‖x‖ ^ 2 - ‖T x‖ ^ 2))
      have hpos : 0 < ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by linarith
      rw [div_lt_iff₀ hpos] at hN
      have hNsq := hlin N
      have hnonneg : 0 ≤ ‖(T ^ N) x‖ ^ 2 := sq_nonneg _
      nlinarith
    rw [hyperexpansiveForm_one, neg_apply, inner_neg_right, map_neg,
      re_inner_defectOperator_self]
    linarith
  · rw [hyperexpansiveForm_two, hT, zero_apply, inner_zero_right, map_zero]

/-- For a `1`-hyperexpansive (in particular `2`-hyperexpansive or completely hyperexpansive)
operator `T`, `‖x‖ ≤ ‖T x‖` and `0 ≤ Re ⟪x, Δ_T x⟫_ℂ` for all `x : H`. -/
theorem IsKHyperexpansive.nonneg_defectOperator {k : ℕ} {T : H →L[ℂ] H}
    (hk : 1 ≤ k) (hT : IsKHyperexpansive k T) (x : H) :
    0 ≤ RCLike.re ⟪x, defectOperator T x⟫_ℂ := by
  have h1 := hT 1 le_rfl hk x
  rw [hyperexpansiveForm_one, neg_apply, inner_neg_right, map_neg] at h1
  linarith

/-- For a `2`-hyperexpansive operator `T`, `Re ⟪T x, Δ_T (T x)⟫_ℂ ≤ Re ⟪x, Δ_T x⟫_ℂ`. -/
theorem IsKHyperexpansive.re_inner_defectOperator_comp_le {k : ℕ} {T : H →L[ℂ] H}
    (hk : 2 ≤ k) (hT : IsKHyperexpansive k T) (x : H) :
    RCLike.re ⟪T x, defectOperator T (T x)⟫_ℂ ≤ RCLike.re ⟪x, defectOperator T x⟫_ℂ := by
  have h2 := hT 2 (by norm_num) hk x
  have ht0 : (T ^ 0) x = x := one_apply_eq_self x
  have ht1 : (T ^ 1) x = T x := by rw [pow_one]
  have ht2 : (T ^ 2) x = T (T x) := by rw [pow_two, mul_apply_eq_comp]
  rw [re_inner_hyperexpansiveForm_self, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ht0, ht1, ht2] at h2
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self] at h2
  norm_num at h2
  rw [re_inner_defectOperator_self, re_inner_defectOperator_self]
  linarith

/-- For a `2`-hyperexpansive operator `T`, `ker Δ_T` is `T`-invariant. -/
theorem IsKHyperexpansive.ker_defectOperator_invariant {k : ℕ} {T : H →L[ℂ] H}
    (hk : 2 ≤ k) (hT : IsKHyperexpansive k T) {x : H} (hx : defectOperator T x = 0) :
    defectOperator T (T x) = 0 := by
  have hle := hT.re_inner_defectOperator_comp_le hk x
  rw [hx, inner_zero_right, map_zero, re_inner_defectOperator_self] at hle
  have hge := hT.nonneg_defectOperator (by omega : 1 ≤ k) (T x)
  rw [re_inner_defectOperator_self] at hge
  have hnorm : ‖T (T x)‖ = ‖T x‖ := by
    nlinarith [norm_nonneg (T (T x)), norm_nonneg (T x)]
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [inner_zero_right]
  have hself : RCLike.re ⟪T x, defectOperator T (T x)⟫_ℂ = 0 := by
    rw [re_inner_defectOperator_self, hnorm, sub_self]
  have hcross : ⟪T x, defectOperator T y⟫_ℂ = 0 := by
    by_contra hne
    set c : ℂ := ⟪T x, defectOperator T y⟫_ℂ
    have hc_pos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hne
    have hcs' (t : ℝ) :
        0 ≤ RCLike.re ⟪((t : ℂ) * c) • T x + y, defectOperator T (((t : ℂ) * c) • T x + y)⟫_ℂ :=
      hT.nonneg_defectOperator (by omega : 1 ≤ k) _
    have hexp (t : ℝ) :
        RCLike.re ⟪((t : ℂ) * c) • T x + y, defectOperator T (((t : ℂ) * c) • T x + y)⟫_ℂ =
          2 * t * Complex.normSq c + RCLike.re ⟪y, defectOperator T y⟫_ℂ := by
      have hsym : ⟪y, defectOperator T (T x)⟫_ℂ = star ⟪T x, defectOperator T y⟫_ℂ := by
        rw [← inner_conj_symm, (isSelfAdjoint_defectOperator T).isSymmetric.apply_clm]
        rfl
      have hself_c : ⟪T x, defectOperator T (T x)⟫_ℂ = 0 :=
        Complex.ext (by simpa using hself)
          (by simpa using im_inner_eq_zero_of_isSelfAdjoint (isSelfAdjoint_defectOperator T) (T x))
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hsym, hself_c]
      simp only [mul_zero, zero_add]
      have h1 : star ((t : ℂ) * c) * c = (((t * Complex.normSq c : ℝ)) : ℂ) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_right_comm, mul_comm _ (t : ℂ),
          Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]
      have h2 : (t : ℂ) * c * star c = (((t * Complex.normSq c : ℝ)) : ℂ) := by
        rw [mul_assoc, Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq,
          Complex.ofReal_mul, Complex.ofReal_pow]
      change RCLike.re (star ((t : ℂ) * c) * c + ((t : ℂ) * c * star c +
        ⟪y, defectOperator T y⟫_ℂ)) = 2 * t * Complex.normSq c + RCLike.re ⟪y, defectOperator T y⟫_ℂ
      rw [h1, h2, map_add, map_add]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      ring
    have hbad := hcs' (-(RCLike.re ⟪y, defectOperator T y⟫_ℂ + 1) / (2 * Complex.normSq c))
    rw [hexp] at hbad
    have h2c : 2 * Complex.normSq c ≠ 0 := by positivity
    field_simp [h2c] at hbad
    linarith
  have hsym : ⟪y, defectOperator T (T x)⟫_ℂ = star ⟪T x, defectOperator T y⟫_ℂ := by
    rw [← inner_conj_symm, (isSelfAdjoint_defectOperator T).isSymmetric.apply_clm]
    rfl
  rw [hsym, hcross, star_zero]

/-- Quadratic-form recurrence `⟪x, B_{n+1}(T) x⟫_ℂ = ⟪x, B_n(T) x⟫_ℂ - ⟪T x, B_n(T) (T x)⟫_ℂ`. -/
theorem inner_hyperexpansiveForm_succ (n : ℕ) (T : H →L[ℂ] H) (x : H) :
    ⟪x, hyperexpansiveForm (n + 1) T x⟫_ℂ =
      ⟪x, hyperexpansiveForm n T x⟫_ℂ - ⟪T x, hyperexpansiveForm n T (T x)⟫_ℂ := by
  rw [inner_hyperexpansiveForm_self, inner_hyperexpansiveForm_self, inner_hyperexpansiveForm_self,
    Finset.sum_range_succ' (n := n + 1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℂ)) * (‖(T ^ (j + 1)) x‖ ^ 2 : ℂ) =
        ((-1 : ℂ) ^ (j + 1) * (Nat.choose n (j + 1) : ℂ)) * (‖(T ^ (j + 1)) x‖ ^ 2 : ℂ) -
          ((-1 : ℂ) ^ j * (Nat.choose n j : ℂ)) * (‖(T ^ j) (T x)‖ ^ 2 : ℂ) := by
    intro j _
    have hp : (T ^ (j + 1)) x = (T ^ j) (T x) := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ', hp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_add_eq_add_sub, add_comm]
  congr 1
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
    mul_zero, zero_mul, add_zero, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, add_comm]

/-- Pascal's rule recurrence for `hyperexpansiveForm`:
`B_{n+1}(T) = B_n(T) - T^* B_n(T) T`. -/
theorem hyperexpansiveForm_succ (n : ℕ) (T : H →L[ℂ] H) :
    hyperexpansiveForm (n + 1) T =
      hyperexpansiveForm n T - ContinuousLinearMap.adjoint T ∘L hyperexpansiveForm n T ∘L T := by
  have hsa : IsSelfAdjoint
      (hyperexpansiveForm n T - ContinuousLinearMap.adjoint T ∘L hyperexpansiveForm n T ∘L T) := by
    rw [IsSelfAdjoint, star_sub]
    change ContinuousLinearMap.adjoint (hyperexpansiveForm n T) -
        ContinuousLinearMap.adjoint
          (ContinuousLinearMap.adjoint T ∘L hyperexpansiveForm n T ∘L T) =
      hyperexpansiveForm n T - ContinuousLinearMap.adjoint T ∘L hyperexpansiveForm n T ∘L T
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, (isSelfAdjoint_hyperexpansiveForm n T).adjoint_eq,
      ContinuousLinearMap.comp_assoc]
  refine sub_eq_zero.mp (eq_zero_of_isSelfAdjoint_of_inner_eq_zero
    ((isSelfAdjoint_hyperexpansiveForm (n + 1) T).sub hsa) fun x ↦ ?_)
  rw [sub_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    inner_hyperexpansiveForm_succ]
  simp

/-- Telescoping expression for `⟪x, B_{n+1}(T) x⟫_ℂ` in terms of the defect operator `Δ_T`:
`⟪x, B_{n+1}(T) x⟫_ℂ = - ∑_{i=0}^n (-1)^i \binom{n}{i} ⟪T^i x, Δ_T (T^i x)⟫_ℂ`. -/
theorem inner_hyperexpansiveForm_succ_eq_defect (n : ℕ) (T : H →L[ℂ] H) (x : H) :
    ⟪x, hyperexpansiveForm (n + 1) T x⟫_ℂ =
      -∑ i ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ i * (Nat.choose n i : ℂ)) * ⟪(T ^ i) x, defectOperator T ((T ^ i) x)⟫_ℂ := by
  induction n generalizing x with
  | zero =>
    simp [hyperexpansiveForm_one]
  | succ m ih =>
    rw [inner_hyperexpansiveForm_succ (m + 1) T x, ih x, ih (T x), Finset.sum_range_succ',
      Finset.sum_range_succ, Finset.sum_range_succ' (n := m + 1)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
    rw [Finset.sum_range_succ]
    have hterm : ∀ j ∈ Finset.range m,
        ((-1 : ℂ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℂ)) *
            ⟪(T ^ (j + 1)) x, defectOperator T ((T ^ (j + 1)) x)⟫_ℂ =
          ((-1 : ℂ) ^ (j + 1) * (Nat.choose m (j + 1) : ℂ)) *
              ⟪(T ^ (j + 1)) x, defectOperator T ((T ^ (j + 1)) x)⟫_ℂ -
            ((-1 : ℂ) ^ j * (Nat.choose m j : ℂ)) *
              ⟪(T ^ j) (T x), defectOperator T ((T ^ j) (T x))⟫_ℂ := by
      intro j _
      have hp : (T ^ (j + 1)) x = (T ^ j) (T x) := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ', hp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have htop : (T ^ (m + 1)) x = (T ^ m) (T x) := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [Nat.choose_self, Nat.cast_one, htop]
    ring

/-- Geometric-ratio criterion for complete hyperexpansivity (used in Section 3): if `T` is
`2`-hyperexpansive and there exists `r ≥ 0` such that
`Re ⟪x, B_n(T) x⟫_ℂ = r^(n - 2) * Re ⟪x, B_2(T) x⟫_ℂ` for all `n ≥ 2` and `x : H`,
then `T` is completely hyperexpansive. -/
theorem isCompletelyHyperexpansive_of_hyperexpansiveForm_two_and_ratio {T : H →L[ℂ] H}
    (h2 : IsKHyperexpansive 2 T) {r : ℝ} (hr : 0 ≤ r)
    (hrec : ∀ n : ℕ, 2 ≤ n → ∀ x : H,
      RCLike.re ⟪x, hyperexpansiveForm n T x⟫_ℂ =
        r ^ (n - 2) * RCLike.re ⟪x, hyperexpansiveForm 2 T x⟫_ℂ) :
    IsCompletelyHyperexpansive T := by
  intro n hn x
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact h2 1 le_rfl (by norm_num) x
  · rw [hrec n hgt x]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr _) (h2 2 (by norm_num) le_rfl x)

end DefectAndHyperexpansive

end Papers.arxiv_2405_14694
