module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Moments

import Mathlib.Probability.Independence.Integration


/-!
# U-Statistic Kernel, Hájek Projection, and Closed-Form Projections for `T_{n,2}`

Formalizes the second-order U-statistic representation of `U` via the symmetric kernel `h`, its
expectation `θ`, first-order conditional projection `h₁`, Hájek projection `Û`, variance parameters
`ψ₁` and `ψ₂`, and exact closed-form expressions for `θ` and `h₁`.

## Main declarations

* `hKernel`, `uStatU_eq_sum_hKernel`: symmetric U-statistic kernel `h(x₁, x₂)` and exact identity
  expressing `uStatU` as the average of `h(x_i, x_j)` over ordered pairs in `secondHalf n`.
* `thetaU`, `h1Proj`, `hatU`, `psi1Param`, `psi2Param`: U-statistic mean `θ`, centered first-order
  kernel `h₁`, Hájek projection `Û`, and variance parameters `ψ₁`, `ψ₂`.
* `thetaU_eq`, `h1Proj_eq`: closed-form representations (`eqn:taumean`, `eq:definitionofh1`).

## Source correspondence

Formalizes `eqn:definitionofh`, `eq:definitionofh1`, and `eqn:taumean` in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. U-Statistic Kernel, Hájek Projection, and Exact U-Statistic Decomposition -/

section KernelAndProjectionDefs

/-- Symmetric U-statistic kernel `h(x₁, x₂) = (1/2 - 2(n - 2)/n²) (‖x₁‖² - ‖x₂‖²)² -
(2(n - 2)/n) ⟪x₁, x₂⟫²` associated with the second-half statistic `U`. -/
def hKernel (n : ℕ) {p : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 - 2 * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) ^ 2 -
    (2 * ((n : ℝ) - 2) / (n : ℝ)) * ⟪x₁, x₂⟫_ℝ ^ 2

theorem hKernel_def (n : ℕ) {p : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin p)) :
    hKernel n x₁ x₂ =
      (1 / 2 - 2 * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) ^ 2 -
        (2 * ((n : ℝ) - 2) / (n : ℝ)) * ⟪x₁, x₂⟫_ℝ ^ 2 := by
  rfl

@[simp, grind =]
theorem hKernel_apply (n : ℕ) {p : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin p)) :
    hKernel n x₁ x₂ =
      (1 / 2 - 2 * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) ^ 2 -
        (2 * ((n : ℝ) - 2) / (n : ℝ)) * ⟪x₁, x₂⟫_ℝ ^ 2 := by
  rfl

/-- `hKernel n` is symmetric in its two vector arguments. -/
theorem hKernel_symm (n : ℕ) {p : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin p)) :
    hKernel n x₁ x₂ = hKernel n x₂ x₁ := by
  rw [hKernel_def, hKernel_def, real_inner_comm x₁ x₂]
  ring

@[fun_prop]
theorem continuous_hKernel (n : ℕ) {p : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      hKernel n q.1 q.2) := by
  simp_rw [hKernel_def]
  exact (continuous_const.mul
    (((continuous_norm.comp continuous_fst).pow 2 |>.sub
      ((continuous_norm.comp continuous_snd).pow 2)).pow 2)).sub
    (continuous_const.mul ((continuous_fst.inner continuous_snd).pow 2))

@[fun_prop]
theorem measurable_hKernel (n : ℕ) {p : ℕ} :
    Measurable (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      hKernel n q.1 q.2) :=
  (continuous_hKernel n).measurable

/-- Population mean `θ = E[h(X₁, X₂)]` of `hKernel n` under two independent draws from `P.map X`. -/
def thetaU (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ x₁, (∫ x₂, hKernel n x₁ x₂ ∂P.map X) ∂P.map X

theorem thetaU_def (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) :
    thetaU n p P X = ∫ x₁, (∫ x₂, hKernel n x₁ x₂ ∂P.map X) ∂P.map X := by
  rfl

/-- Centered first-order projection `h₁(x₁) = E[h(x₁, X₂)] - θ` of `hKernel n`. -/
def h1Proj (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (x₁ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∫ x₂, hKernel n x₁ x₂ ∂P.map X) - thetaU n p P X

theorem h1Proj_def (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (x₁ : EuclideanSpace ℝ (Fin p)) :
    h1Proj n p P X x₁ = (∫ x₂, hKernel n x₁ x₂ ∂P.map X) - thetaU n p P X := by
  rfl

/-- Hájek linear projection `Û = (2 / (n / 2)) ∑_{i ∈ secondHalf n} h₁(x_i)` of `U - θ`. -/
def hatU (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 / ((n / 2 : ℕ) : ℝ)) * ∑ i ∈ secondHalf n, h1Proj n p P X (x i)

theorem hatU_def (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    hatU n p P X x = (2 / ((n / 2 : ℕ) : ℝ)) * ∑ i ∈ secondHalf n, h1Proj n p P X (x i) := by
  rfl

/-- First-order U-statistic variance parameter `ψ₁ = Var(h₁(X₁))`. -/
def psi1Param (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Var[h1Proj n p P X; P.map X]

theorem psi1Param_def (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) :
    psi1Param n p P X = Var[h1Proj n p P X; P.map X] := by
  rfl

/-- `psi1Param` is always nonnegative. -/
theorem psi1Param_nonneg (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : 0 ≤ psi1Param n p P X :=
  variance_nonneg _ _

/-- Full kernel variance parameter `ψ₂ = Var(h(X₁, X₂))` under `(P.map X).prod (P.map X)`. -/
def psi2Param (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Var[fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ hKernel n q.1 q.2;
    (P.map X).prod (P.map X)]

theorem psi2Param_def (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) :
    psi2Param n p P X =
      Var[fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ hKernel n q.1 q.2;
        (P.map X).prod (P.map X)] := by
  rfl

/-- `psi2Param` is always nonnegative. -/
theorem psi2Param_nonneg (n p : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) : 0 ≤ psi2Param n p P X :=
  variance_nonneg _ _

private lemma sum_prod_symm_eq_diag_add_two_mul_lt {n : ℕ} (s : Finset (Fin n))
    (g : Fin n → Fin n → ℝ) (hsym : ∀ i j, g i j = g j i) :
    (∑ i ∈ s, ∑ j ∈ s, g i j) =
      (∑ i ∈ s, g i i) + 2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), g i j := by
  have hsplit (i j : Fin n) :
      g i j = (if i = j then g i j else 0) + (if i < j then g i j else 0) +
        (if j < i then g i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, asymm hij]
    · simp
    · simp [hji, hji.ne', asymm hji]
  have lhs_eq : (∑ i ∈ s, ∑ j ∈ s, g i j) =
      (∑ i ∈ s, ∑ j ∈ s, if i = j then g i j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, if j < i then g i j else 0) := by
    simp_rw [← Finset.sum_add_distrib, ← hsplit]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then g i j else 0) = ∑ i ∈ s, g i i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.sum_ite_eq, hi]
  have hlt1 : (∑ i ∈ s, ∑ j ∈ s, if i < j then g i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), g i j :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
  have hlt2 : (∑ i ∈ s, ∑ j ∈ s, if j < i then g i j else 0) =
      ∑ j ∈ s, ∑ i ∈ s.filter (fun i ↦ j < i), g j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ hsym i j
  rw [lhs_eq, hdiag, hlt1, hlt2]
  ring

theorem two_mul_choose_two (m : ℕ) :
    2 * ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  rw [Nat.choose_two_right]
  rcases m with _ | m
  · simp
  · have hev : Even ((m + 1) * m) := Nat.even_mul_pred_self (m + 1)
    obtain ⟨k, hk⟩ := hev
    have hdiv : (m + 1) * m / 2 = k := by omega
    simp only [Nat.add_sub_cancel, hdiv]
    have hcast : (((m + 1) * m : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at hcast ⊢
    linarith

theorem sum_card_lt_eq_choose {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, ((s.filter (fun j ↦ i < j)).card : ℝ)) = ((Nat.choose s.card 2 : ℕ) : ℝ) := by
  have hsym := sum_prod_symm_eq_diag_add_two_mul_lt s
    (fun i j ↦ if i = j then (0 : ℝ) else 1)
    (fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm])
  have hdiag : (∑ i ∈ s, if i = i then (0 : ℝ) else 1) = 0 := by simp
  have hrhs : (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), if i = j then (0 : ℝ) else 1) =
      ∑ i ∈ s, ((s.filter (fun j ↦ i < j)).card : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ j ∈ s.filter (fun j ↦ i < j), (if i = j then (0 : ℝ) else 1) = 1 :=
      fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2.ne
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlhs : (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℝ) else 1) =
      (s.card : ℝ) * ((s.card : ℝ) - 1) := by
    have hrow : ∀ i ∈ s, (∑ j ∈ s, if i = j then (0 : ℝ) else 1) = (s.card : ℝ) - 1 := by
      intro i hi
      have hadd : (∑ j ∈ s, if i = j then (0 : ℝ) else 1) +
          (∑ j ∈ s, if i = j then (1 : ℝ) else 0) = s.card := by
        rw [← Finset.sum_add_distrib]
        have hall : ∀ j ∈ s,
            (if i = j then (0 : ℝ) else 1) + (if i = j then 1 else 0) = 1 :=
          fun j _ ↦ by split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hone : (∑ j ∈ s, if i = j then (1 : ℝ) else 0) = 1 := by simp [Finset.sum_ite_eq, hi]
      linarith
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, hdiag, hrhs, zero_add, ← two_mul_choose_two] at hsym
  linarith

/-- Exact U-statistic representation of `uStatU`: when `n` is even and `4 ≤ n`,
`uStatU x = C(n/2, 2)⁻¹ ∑_{i < j ∈ secondHalf n} hKernel n (x i) (x j)`. -/
theorem uStatU_eq_sum_hKernel {n p : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    uStatU x = ((Nat.choose (n / 2) 2 : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ secondHalf n, ∑ j ∈ (secondHalf n).filter (fun j ↦ i < j),
        hKernel n (x i) (x j) := by
  set s := secondHalf n
  set m : ℕ := n / 2
  have hm2 : 2 ≤ m := by obtain ⟨r, rfl⟩ := hn; dsimp [m]; omega
  have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by
    obtain ⟨r, rfl⟩ := hn
    have hr : (r + r) / 2 = r := by omega
    dsimp [m]; rw [hr]; push_cast; ring
  have hcard : s.card = m := secondHalf_card hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hchoose_pos : (0 : ℝ) < ((Nat.choose m 2 : ℕ) : ℝ) := by
    have h2 := two_mul_choose_two m
    nlinarith
  set A : ℝ := ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), (‖x i‖ ^ 2 - ‖x j‖ ^ 2) ^ 2
  set B : ℝ := ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), ⟪x i, x j⟫_ℝ ^ 2
  set D : ℝ := ∑ i ∈ s, ‖x i‖ ^ 4
  set T : ℝ := (∑ i ∈ s, ‖x i‖ ^ 2) ^ 2
  have hA_id : A = (m : ℝ) * D - T := by
    have hsym := sum_prod_symm_eq_diag_add_two_mul_lt s
      (fun i j ↦ (‖x i‖ ^ 2 - ‖x j‖ ^ 2) ^ 2) (fun i j ↦ by ring)
    have hdiag : (∑ i ∈ s, (‖x i‖ ^ 2 - ‖x i‖ ^ 2) ^ 2) = 0 := by simp
    have hexp : (∑ i ∈ s, ∑ j ∈ s, (‖x i‖ ^ 2 - ‖x j‖ ^ 2) ^ 2) =
        2 * (m : ℝ) * D - 2 * T := by
      have hpt (i j : Fin n) : (‖x i‖ ^ 2 - ‖x j‖ ^ 2) ^ 2 =
          ‖x i‖ ^ 4 - 2 * (‖x i‖ ^ 2 * ‖x j‖ ^ 2) + ‖x j‖ ^ 4 := by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [D, T]; ring
    rw [hexp, hdiag, zero_add] at hsym
    dsimp only [A] at hsym ⊢; linarith
  have hnu1 : nu (sampleCovSecond x) 1 ^ 2 = (m : ℝ)⁻¹ ^ 2 * T := by
    have htr : nu (sampleCovSecond x) 1 = (m : ℝ)⁻¹ * ∑ i ∈ s, ‖x i‖ ^ 2 := by
      rw [nu_one, Matrix.trace]
      simp_rw [Matrix.diag_apply, sampleCovSecond_apply_of_even hn, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [htr, mul_pow]
  have hnu2 : nu (sampleCovSecond x) 2 = (m : ℝ)⁻¹ ^ 2 * (D + 2 * B) := by
    rw [nu_two_eq_matEntryL2Sq (isSymm_sampleCovSecond x), matEntryL2Sq_def]
    simp_rw [sampleCovSecond_apply_of_even hn, mul_pow, ← Finset.mul_sum]
    congr 1
    have hswap : (∑ j : Fin p, ∑ k : Fin p, (∑ i ∈ s, x i j * x i k) ^ 2) =
        ∑ i ∈ s, ∑ i' ∈ s, ⟪x i, x i'⟫_ℝ ^ 2 := by
      simp_rw [sq (∑ i ∈ s, _), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext k
        rw [Finset.sum_comm]
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap, sum_prod_symm_eq_diag_add_two_mul_lt s (fun i j ↦ ⟪x i, x j⟫_ℝ ^ 2)
      (fun i j ↦ by rw [real_inner_comm])]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]; ring
  have hcheck : checkVarSqNorm x = A / (2 * ((Nat.choose m 2 : ℕ) : ℝ)) := by
    rw [checkVarSqNorm_def, pairSampleVar_def, hcard,
      divOne_of_ne_zero (by positivity : (2 : ℝ) * ((Nat.choose m 2 : ℕ) : ℝ) ≠ 0)]
  have hsum_h : (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), hKernel n (x i) (x j)) =
      (1 / 2 - 2 * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * A -
        (2 * ((n : ℝ) - 2) / (n : ℝ)) * B := by
    simp_rw [hKernel_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [uStatU_def, hcheck, hnu2, hnu1, divOne_of_ne_zero hm_pos.ne', hsum_h]
  have h2c : ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    linarith [two_mul_choose_two m]
  rw [hA_id, hn_eq, h2c]
  field_simp [hm_pos.ne', hm1_pos.ne']
  ring

end KernelAndProjectionDefs

/-! ### 2. Closed Forms for `thetaU`, `h1Proj`, `psi1Param`, `psi2Param`, and U-Statistic Variances
-/

section ClosedFormsAndVariances

private lemma memLp_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ r) μ) : MemLp f (r : ℝ≥0∞) μ := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtop : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hf_meas, ENNReal.toReal_natCast]
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (r : ℝ) ∂μ < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (r : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ r) :=
      funext fun ω ↦ by
        rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
      pow_nonneg (abs_nonneg _) r)).mp hf_int.hasFiniteIntegral
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr hlt

private lemma integral_sum_sq_of_orthogonal {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hmem : ∀ i ∈ s, MemLp (f i) 2 μ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, f i ω * f j ω ∂μ = 0) :
    Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ 2) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ := by
  have hprod_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ f i ω * f j ω) μ := by
    intro i hi j hj
    have hi2 : Integrable (fun ω ↦ f i ω ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hmem i hi).integrable_norm_pow (by decide)
    have hj2 : Integrable (fun ω ↦ f j ω ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hmem j hj).integrable_norm_pow (by decide)
    refine (hi2.add hj2).mono'
      ((hmem i hi).aestronglyMeasurable.mul (hmem j hj).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f i ω| - |f j ω|), sq_abs (f i ω), sq_abs (f j ω)]
  have hpt : (fun ω ↦ (∑ i ∈ s, f i ω) ^ 2) = fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, f i ω * f j ω :=
    funext fun ω ↦ by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hint_sum : Integrable (fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, f i ω * f j ω) μ :=
    MeasureTheory.integrable_finsetSum s fun i hi ↦
      MeasureTheory.integrable_finsetSum s fun j hj ↦ hprod_int i hi j hj
  refine ⟨hpt ▸ hint_sum, ?_⟩
  rw [hpt, MeasureTheory.integral_finsetSum s fun i hi ↦
    MeasureTheory.integrable_finsetSum s fun j hj ↦ hprod_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.integral_finsetSum s fun j hj ↦ hprod_int i hi j hj,
    Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
      (fun hni ↦ absurd hi hni)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (sq _).symm)

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

theorem ellipticalRatio_one_eq_one (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 1 = 1 := by
  rw [ellipticalRatio_def, mul_one, h.xi_sq_integral k,
    integral_norm_pow_two_mul_stdGaussian (h.p_pos k) 1]
  simp [(Nat.cast_pos.mpr (h.p_pos k)).ne']

theorem integrable_norm_pow_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) {r : ℕ} (hr : r ≤ 16) :
    Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ r) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hle : ((r : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast hr
    simpa only [Real.norm_eq_abs, abs_norm] using
      ((h.memLp_obsVec k i).mono_exponent hle).integrable_norm_pow hr0

theorem integrable_xi_zero_pow_even (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {m : ℕ} (hm : m ≤ 8) :
    Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m)) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have h2m : ((2 * m : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (by omega : 2 * m ≤ 16)
    refine ((h.xi_memLp k).mono_exponent h2m |>.integrable_norm_pow (by omega)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (h.xi_nonneg k _ ω)]

theorem integral_norm_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 2 ∂P k = nu (S k) 1 := by
  simpa only [mul_one, ellipticalRatio_one_eq_one h k, one_mul, gaussianQuadMoment_one, nu_one]
    using integral_norm_pow_two_mul_obsVec h k i 1 (by decide)

theorem integral_norm_pow_four_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 4 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
        (2 * nu (S k) 2 + nu (S k) 1 ^ 2) := by
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  simpa only [show 2 * 2 = 4 by rfl, gaussianQuadMoment_two hS_symm]
    using integral_norm_pow_two_mul_obsVec h k i 2 (by decide)

theorem varsigmaSq_obsVec_eq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    varsigmaSq (P k) (obsVec S u ξ k i) =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
        (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) - nu (S k) 1 ^ 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [varsigmaSq_congr_identDistrib (h.identDistrib_obsVec k i)]
  have hξ_meas : AEMeasurable (ξ k ⟨0, h.n_pos k⟩) (P k) :=
    (h.xi_memLp k).aestronglyMeasurable.aemeasurable
  have hξ4 : MemLp (ξ k ⟨0, h.n_pos k⟩) 4 (P k) :=
    (h.xi_memLp k).mono_exponent (by norm_num)
  have hobs : obsVec S u ξ k ⟨0, h.n_pos k⟩ =
      fun ω ↦ ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω) :=
    funext fun _ ↦ obsVec_apply _ _ _ _ _ _
  rw [hobs]
  exact varsigmaSq_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
    (h.u_hasLaw k) hξ_meas (h.xi_nonneg k _) (h.u_indep_xi k) hξ4 (h.xi_sq_integral k)

theorem integral_norm_sq_sub_trace_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    ∫ ω, (‖obsVec S u ξ k i ω‖ ^ 2 - nu (S k) 1) ^ 2 ∂P k =
      varsigmaSq (P k) (obsVec S u ξ k i) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have h2 := integrable_norm_pow_obsVec h k i (r := 2) (by decide)
  have h4 := integrable_norm_pow_obsVec h k i (r := 4) (by decide)
  have hdiff : Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ 4 -
      2 * nu (S k) 1 * ‖obsVec S u ξ k i ω‖ ^ 2) (P k) :=
    h4.sub (h2.const_mul _)
  have hsub : ∫ ω, (‖obsVec S u ξ k i ω‖ ^ 4 - 2 * nu (S k) 1 * ‖obsVec S u ξ k i ω‖ ^ 2) ∂P k =
      ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 4 ∂P k -
        2 * nu (S k) 1 * ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 2 ∂P k := by
    rw [integral_sub h4 (h2.const_mul _), integral_const_mul]
  have hpt : (fun ω ↦ (‖obsVec S u ξ k i ω‖ ^ 2 - nu (S k) 1) ^ 2) =
      fun ω ↦ (‖obsVec S u ξ k i ω‖ ^ 4 - 2 * nu (S k) 1 * ‖obsVec S u ξ k i ω‖ ^ 2) +
        nu (S k) 1 ^ 2 := funext fun _ ↦ by ring
  rw [hpt, integral_add hdiff (integrable_const _), hsub,
    integral_const, probReal_univ, one_smul, integral_norm_pow_four_obsVec h k i,
    integral_norm_sq_obsVec h k i, varsigmaSq_obsVec_eq h k i]
  ring

theorem integral_quadForm_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (M : Matrix (Fin (p k)) (Fin (p k)) ℝ) :
    Integrable (fun ω ↦ ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ) (P k) ∧
      ∫ ω, ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ ∂P k =
        (M * S k).trace := by
  have hξ_meas : AEMeasurable (ξ k ⟨0, h.n_pos k⟩) (P k) :=
    (h.xi_memLp k).aestronglyMeasurable.aemeasurable
  have hξ2 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) := by
    simpa using integrable_xi_zero_pow_even h k (m := 1) (by decide)
  obtain ⟨hi0, heq0⟩ := integral_inner_toEuclideanLin_ellipticalObs (h.p_pos k)
    (h.sigma_posSemidef k) (h.u_hasLaw k) hξ_meas (h.xi_nonneg k _) (h.u_indep_xi k) hξ2 M
  have hid := (h.identDistrib_obsVec k i).comp
    (u := fun v : EuclideanSpace ℝ (Fin (p k)) ↦ ⟪v, M.toEuclideanLin v⟫_ℝ)
    (continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hi0' : Integrable (fun ω ↦
      ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
        M.toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ) (P k) := by
    simpa only [obsVec_apply] using hi0
  refine ⟨hid.symm.integrable_snd hi0', ?_⟩
  calc ∫ ω, ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ ∂P k
      = ∫ ω, ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
          M.toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ ∂P k := hid.integral_eq
    _ = ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 1 * (M * S k).trace := by
        simpa only [obsVec_apply] using heq0
    _ = (M * S k).trace := by rw [ellipticalRatio_one_eq_one h k, one_mul]

private theorem integral_inner_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (x₁ : EuclideanSpace ℝ (Fin (p k))) :
    Integrable (fun ω ↦ ⟪x₁, obsVec S u ξ k i ω⟫_ℝ ^ 2) (P k) ∧
      ∫ ω, ⟪x₁, obsVec S u ξ k i ω⟫_ℝ ^ 2 ∂P k = ⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ := by
  let M : Matrix (Fin (p k)) (Fin (p k)) ℝ := Matrix.of fun a b ↦ x₁ a * x₁ b
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  have hquad (ω : Ω k) : ⟪x₁, obsVec S u ξ k i ω⟫_ℝ ^ 2 =
      ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr : (M * S k).trace = ⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ := by
    rw [Matrix.trace, PiLp.inner_apply]
    simp only [Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hS_symm.apply b a]; ring
  obtain ⟨hM_int, hM_eq⟩ := integral_quadForm_obsVec h k i M
  refine ⟨hM_int.congr (Eventually.of_forall fun ω ↦ (hquad ω).symm), ?_⟩
  calc ∫ ω, ⟪x₁, obsVec S u ξ k i ω⟫_ℝ ^ 2 ∂P k
      = ∫ ω, ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ ∂P k :=
        integral_congr_ae (Eventually.of_forall hquad)
    _ = (M * S k).trace := hM_eq
    _ = ⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ := htr

private theorem continuous_hKernel_snd (m : ℕ) {p : ℕ} (x₁ : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun x₂ : EuclideanSpace ℝ (Fin p) ↦ hKernel m x₁ x₂) := by
  simp_rw [hKernel_def]
  exact (continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).pow 2)).sub
    (continuous_const.mul ((continuous_const.inner continuous_id).pow 2))

theorem integral_hKernel_snd_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k m : ℕ) (x₁ : EuclideanSpace ℝ (Fin (p k))) :
    ∫ x₂, hKernel m x₁ x₂ ∂(P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩) =
      (1 / 2 - 2 * ((m : ℝ) - 2) / (m : ℝ) ^ 2) *
        ((‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 + varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) -
      (2 * ((m : ℝ) - 2) / (m : ℝ)) * ⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  have hmeas_snd : AEStronglyMeasurable (fun x₂ : EuclideanSpace ℝ (Fin (p k)) ↦ hKernel m x₁ x₂)
      ((P k).map (obsVec S u ξ k i₀)) :=
    (continuous_hKernel_snd m x₁).aestronglyMeasurable
  rw [integral_map (h.aemeasurable_obsVec k i₀) hmeas_snd]
  have h2 := integrable_norm_pow_obsVec h k i₀ (r := 2) (by decide)
  have h4 := integrable_norm_pow_obsVec h k i₀ (r := 4) (by decide)
  have hdiff : Integrable (fun ω ↦ ‖obsVec S u ξ k i₀ ω‖ ^ 4 -
      2 * ‖x₁‖ ^ 2 * ‖obsVec S u ξ k i₀ ω‖ ^ 2) (P k) :=
    h4.sub (h2.const_mul _)
  have hnorm_diff_int : Integrable (fun ω ↦ (‖x₁‖ ^ 2 - ‖obsVec S u ξ k i₀ ω‖ ^ 2) ^ 2) (P k) :=
    (hdiff.add (integrable_const (‖x₁‖ ^ 4))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hnorm_diff_eq : ∫ ω, (‖x₁‖ ^ 2 - ‖obsVec S u ξ k i₀ ω‖ ^ 2) ^ 2 ∂P k =
      (‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 + varsigmaSq (P k) (obsVec S u ξ k i₀) := by
    have hsub : ∫ ω, (‖obsVec S u ξ k i₀ ω‖ ^ 4 -
        2 * ‖x₁‖ ^ 2 * ‖obsVec S u ξ k i₀ ω‖ ^ 2) ∂P k =
        ∫ ω, ‖obsVec S u ξ k i₀ ω‖ ^ 4 ∂P k -
          2 * ‖x₁‖ ^ 2 * ∫ ω, ‖obsVec S u ξ k i₀ ω‖ ^ 2 ∂P k := by
      rw [integral_sub h4 (h2.const_mul _), integral_const_mul]
    calc ∫ ω, (‖x₁‖ ^ 2 - ‖obsVec S u ξ k i₀ ω‖ ^ 2) ^ 2 ∂P k
        = ∫ ω, ((‖obsVec S u ξ k i₀ ω‖ ^ 4 -
            2 * ‖x₁‖ ^ 2 * ‖obsVec S u ξ k i₀ ω‖ ^ 2) + ‖x₁‖ ^ 4) ∂P k :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ ω, ‖obsVec S u ξ k i₀ ω‖ ^ 4 ∂P k -
            2 * ‖x₁‖ ^ 2 * ∫ ω, ‖obsVec S u ξ k i₀ ω‖ ^ 2 ∂P k) + ‖x₁‖ ^ 4 := by
          rw [integral_add hdiff (integrable_const _), hsub,
            integral_const, probReal_univ, one_smul]
      _ = (‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 + varsigmaSq (P k) (obsVec S u ξ k i₀) := by
          rw [integral_norm_pow_four_obsVec h k i₀, integral_norm_sq_obsVec h k i₀,
            varsigmaSq_obsVec_eq h k i₀]
          ring
  obtain ⟨hinner_int, hinner_eq⟩ := integral_inner_sq_obsVec h k i₀ x₁
  let c₁ : ℝ := 1 / 2 - 2 * ((m : ℝ) - 2) / (m : ℝ) ^ 2
  let c₂ : ℝ := 2 * ((m : ℝ) - 2) / (m : ℝ)
  have h1c : Integrable (fun ω ↦ c₁ * (‖x₁‖ ^ 2 - ‖obsVec S u ξ k i₀ ω‖ ^ 2) ^ 2) (P k) :=
    hnorm_diff_int.const_mul c₁
  have h2c : Integrable (fun ω ↦ c₂ * ⟪x₁, obsVec S u ξ k i₀ ω⟫_ℝ ^ 2) (P k) :=
    hinner_int.const_mul c₂
  calc ∫ ω, hKernel m x₁ (obsVec S u ξ k i₀ ω) ∂P k
      = ∫ ω, (c₁ * (‖x₁‖ ^ 2 - ‖obsVec S u ξ k i₀ ω‖ ^ 2) ^ 2 -
          c₂ * ⟪x₁, obsVec S u ξ k i₀ ω⟫_ℝ ^ 2) ∂P k :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ hKernel_def m x₁ _)
    _ = c₁ * ∫ ω, (‖x₁‖ ^ 2 - ‖obsVec S u ξ k i₀ ω‖ ^ 2) ^ 2 ∂P k -
          c₂ * ∫ ω, ⟪x₁, obsVec S u ξ k i₀ ω⟫_ℝ ^ 2 ∂P k := by
        rw [integral_sub h1c h2c, integral_const_mul, integral_const_mul]
    _ = _ := by rw [hnorm_diff_eq, hinner_eq]

/-- Closed-form expression for the U-statistic mean parameter `θ`:
`θ = (1 - 4(n - 2)/n²) ς² - (2(n - 2)/n) ν₂`. -/
theorem thetaU_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) =
      (1 - 4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
      (2 * ((n k : ℝ) - 2) / (n k : ℝ)) * nu (S k) 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  have hX₀_meas : AEMeasurable X₀ (P k) := h.aemeasurable_obsVec k i₀
  rw [thetaU_def]
  simp_rw [integral_hKernel_snd_obsVec h k (n k)]
  have hcont : Continuous (fun x₁ : EuclideanSpace ℝ (Fin (p k)) ↦
      (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        ((‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 + varsigmaSq (P k) X₀) -
      (2 * ((n k : ℝ) - 2) / (n k : ℝ)) * ⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ) := by
    refine (continuous_const.mul (((continuous_norm.pow 2 |>.sub continuous_const).pow 2).add
      continuous_const)).sub (continuous_const.mul (continuous_id.inner
        (S k).toEuclideanLin.continuous_of_finiteDimensional))
  rw [integral_map hX₀_meas hcont.aestronglyMeasurable]
  have h1_int : Integrable (fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2) (P k) := by
    have h2 := integrable_norm_pow_obsVec h k i₀ (r := 2) (by decide)
    have h4 := integrable_norm_pow_obsVec h k i₀ (r := 4) (by decide)
    have hdiff : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 4 - 2 * nu (S k) 1 * ‖X₀ ω‖ ^ 2) (P k) :=
      h4.sub (h2.const_mul _)
    have hpt : (fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2) =
        fun ω ↦ (‖X₀ ω‖ ^ 4 - 2 * nu (S k) 1 * ‖X₀ ω‖ ^ 2) + nu (S k) 1 ^ 2 :=
      funext fun _ ↦ by ring
    rw [hpt]
    exact hdiff.add (integrable_const _)
  obtain ⟨hS_int, hS_eq⟩ := integral_quadForm_obsVec h k i₀ (S k)
  have hfirst_int : Integrable (fun ω ↦
      (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        ((‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2 + varsigmaSq (P k) X₀)) (P k) :=
    (h1_int.add (integrable_const _)).const_mul _
  have hsecond_int : Integrable (fun ω ↦
      (2 * ((n k : ℝ) - 2) / (n k : ℝ)) * ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ) (P k) :=
    hS_int.const_mul _
  rw [integral_sub hfirst_int hsecond_int, integral_const_mul, integral_const_mul,
    integral_add h1_int (integrable_const _), integral_norm_sq_sub_trace_sq_obsVec h k i₀,
    integral_const, probReal_univ, one_smul, hS_eq,
    show (S k * S k).trace = nu (S k) 2 by rw [nu_def, pow_two]]
  ring

/-- Closed-form expression for the centered first-order projection `h₁(x₁)`. -/
theorem h1Proj_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    (x₁ : EuclideanSpace ℝ (Fin (p k))) :
    h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) x₁ =
      (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        ((‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 +
          (1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
          2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2) -
      (2 * ((n k : ℝ) - 2) / (n k : ℝ)) *
        (⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ - nu (S k) 2) := by
  rw [h1Proj_def, integral_hKernel_snd_obsVec h k (n k) x₁, thetaU_eq h k,
    varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
  ring

theorem continuous_h1Proj_obsVec (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    Continuous (h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) := by
  change Continuous fun x₁ ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) x₁
  simp_rw [h1Proj_eq h k]
  exact (continuous_const.mul
    ((((continuous_norm.pow 2 |>.sub continuous_const).pow 2).add continuous_const).sub
      continuous_const)).sub
    (continuous_const.mul
      ((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).sub
        continuous_const))


end ClosedFormsAndVariances

end Papers.arxiv_2408_05514
