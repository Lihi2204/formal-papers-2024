module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean,
   "Quantitative asymptotic regularity of the VAM iteration with error terms for m-accretive
   operators in Banach spaces", arXiv:2402.17947, https://arxiv.org/abs/2402.17947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2402_17947.VAMeBounds

/-!
# Linear Asymptotic-Regularity Rates and Infinite-Dimensional Non-Vacuity Witness

This module formalizes under standard Lean axioms Subsection 5.3 of Paulo Firmino and
Lauren\c{t}iu Leu\c{s}tean, *Quantitative asymptotic regularity of the VAM iteration with error
terms for $m$-accretive operators in Banach spaces* (`arXiv:2402.17947`), establishing explicit
$O(k + 1)$ linear rates of asymptotic regularity, $(J^A_{\lambda_n})$-asymptotic regularity, and
$J^A_{\lambda_m}$-asymptotic regularity for concrete Halpern-type parameter schedules via the
Sabach--Shtern recurrence lemma, together with a joint non-vacuity witness on the
infinite-dimensional non-Hilbert Banach sequence space $\ell^1(\mathbb{N})$.

All linear-rate theorems in Subsections 5.3.1 and 5.3.2 are proved over an arbitrary real normed
vector space `X` without requiring completeness, so they apply immediately to every real Banach
space while avoiding unnecessary typeclass restrictions.

## Main declarations

- **Common Halpern-type step schedule**:
  `linearStepJ`, `linearStepJ_def`, `linearStepJ_apply`, `linearAlphaSeq`, `linearAlphaSeq_def`,
  `linearAlphaSeq_apply`, `two_le_linearStepJ`, `linearAlphaSeq_pos`, `linearAlphaSeq_zero_le_one`,
  `linearAlphaSeq_mem_Icc`, `linearAlphaSeq_antitone`, `linearAlphaSeq_sub_succ`,
  `isH3Alpha_linearAlphaSeq`.
- **First example (constant regularization parameter and zero errors)**:
  `linearPhiZeroConst`, `linearPhiZeroConst_def`, `linearPhiZeroConst_apply`,
  `linearPsiZeroConst`, `linearPsiZeroConst_def`, `linearPsiZeroConst_apply`,
  `norm_vamIter_succ_sub_linearConst_le`, `isRateOfAsymptoticRegularity_vamIter_linearConst`,
  `isRateOfMapAsymptoticRegularity_vamIter_linearConst`,
  `isRateOfFamilyAsymptoticRegularity_vamIter_linearConst`,
  `norm_vameIter_zero_succ_sub_linearConst_le`,
  `isRateOfAsymptoticRegularity_vameIter_linearConst_zero`,
  `isRateOfMapAsymptoticRegularity_vameIter_linearConst_zero`,
  `isRateOfFamilyAsymptoticRegularity_vameIter_linearConst_zero`.
- **Second example (variable regularization parameter and quadratically decaying errors)**:
  `linearLambdaSeq`, `linearLambdaSeq_def`, `linearLambdaSeq_apply`, `linearErrorSeq`,
  `linearErrorSeq_def`, `linearErrorSeq_apply`, `linearLambdaSeq_pos`, `linearLambdaSeq_mem_Ioc`,
  `isH2Lambda_linearLambdaSeq`, `tsum_inv_add_linearStepJ_sq_lt`, `isH3Error_linearErrorSeq`,
  `isH2Error_linearErrorSeq`, `vameBoundSeq_linearErrorSeq_le`, `linearPhiZeroVar`,
  `linearPhiZeroVar_def`, `linearPhiZeroVar_apply`, `linearPhiZeroVar_eq_mul_sub`,
  `norm_vameIter_succ_sub_linearVar_le`, `isRateOfAsymptoticRegularity_vameIter_linearVar`,
  `linearPsiZeroVar`, `linearPsiZeroVar_def`, `linearPsiZeroVar_apply`, `linearThetaZeroVar`,
  `linearThetaZeroVar_def`, `linearThetaZeroVar_apply`, `linearPsiZeroVar_eq`,
  `linearThetaZeroVar_eq`, `isRateOfFamilyAsymptoticRegularity_vameIter_linearVar`,
  `isRateOfMapAsymptoticRegularity_vameIter_linearVar`.
- **Infinite-dimensional non-Hilbert Banach joint non-vacuity witness**:
  `lp_one_vame_joint_nonvacuity_witness`.

## Source correspondence

- Subsection 5.3 (`\label{linear-rates-as-reg}`, `main.tex`, lines 761--766, 885):
  `linearStepJ`, `linearAlphaSeq`, `two_le_linearStepJ`, `linearAlphaSeq_mem_Icc`,
  `linearAlphaSeq_antitone`, `isH3Alpha_linearAlphaSeq`.
- Subsection 5.3.1 (`main.tex`, lines 768--795):
  `linearPhiZeroConst`, `linearPsiZeroConst`, `norm_vamIter_succ_sub_linearConst_le`,
  `isRateOfAsymptoticRegularity_vamIter_linearConst`,
  `isRateOfMapAsymptoticRegularity_vamIter_linearConst`,
  `isRateOfFamilyAsymptoticRegularity_vamIter_linearConst`, and zero-error `vameIter`
  specializations.
- Subsection 5.3.2 (`main.tex`, lines 797--810, 886--887):
  `linearLambdaSeq`, `linearErrorSeq`, `linearLambdaSeq_pos`, `linearLambdaSeq_mem_Ioc`,
  `isH2Lambda_linearLambdaSeq`, `tsum_inv_add_linearStepJ_sq_lt`, `isH3Error_linearErrorSeq`,
  `isH2Error_linearErrorSeq`, `vameBoundSeq_linearErrorSeq_le`.
- Proposition 5.9 (`\label{linear-rate-as-reg-VAM-example}`, `\eqref{linear-ineq-VAM-example}`,
  `main.tex`, lines 812--868): `linearPhiZeroVar`, `linearPhiZeroVar_eq_mul_sub`,
  `norm_vameIter_succ_sub_linearVar_le`, `isRateOfAsymptoticRegularity_vameIter_linearVar`.
- Proposition 5.10 (`\label{linear-rate-J-as-reg-VAM-example}`, `main.tex`, lines 870--910):
  `linearPsiZeroVar`, `linearThetaZeroVar`, `linearPsiZeroVar_eq`, `linearThetaZeroVar_eq`,
  `isRateOfFamilyAsymptoticRegularity_vameIter_linearVar`,
  `isRateOfMapAsymptoticRegularity_vameIter_linearVar`.
-/

@[expose] public section

open Filter Finset MonotoneOperator Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_17947

/-! ### 1. Common Halpern-Type Step Schedule -/

section StepSchedule

/-- Integer shift parameter $J = 2 \lceil 1 / (1 - \alpha) \rceil$ for the Halpern-type step
schedule associated with an $\alpha$-contraction. -/
noncomputable def linearStepJ (α : ℝ) : ℕ := 2 * Nat.ceil (1 / (1 - α))

/-- Definitional unfolding of `linearStepJ`. -/
theorem linearStepJ_def (α : ℝ) : linearStepJ α = 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Evaluation formula for `linearStepJ`. -/
@[simp, grind =]
theorem linearStepJ_apply (α : ℝ) : linearStepJ α = 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Concrete Halpern-type convex-combination schedule
$\alpha_n = \frac{2}{(1 - \alpha)(n + J)}$ with $J = 2 \lceil 1 / (1 - \alpha) \rceil$. -/
noncomputable def linearAlphaSeq (α : ℝ) (n : ℕ) : ℝ :=
  2 / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ)))

/-- Definitional unfolding of `linearAlphaSeq`. -/
theorem linearAlphaSeq_def (α : ℝ) (n : ℕ) :
    linearAlphaSeq α n = 2 / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := rfl

/-- Evaluation formula for `linearAlphaSeq`. -/
@[simp, grind =]
theorem linearAlphaSeq_apply (α : ℝ) (n : ℕ) :
    linearAlphaSeq α n = 2 / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := rfl

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  have h := Finset.sum_range_add_sum_Ico (fun i ↦ f i - f (i + 1)) hab
  rw [Finset.sum_range_sub' f a, Finset.sum_range_sub' f b] at h
  linarith

private lemma one_le_ceil_inv_one_sub {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    1 ≤ Nat.ceil (1 / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  exact Nat.one_le_ceil_iff.mpr (by positivity)

private lemma two_le_one_sub_mul_linearStepJ {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    2 ≤ (1 - α) * (linearStepJ α : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h := (div_le_iff₀ h1α).mp (Nat.le_ceil (1 / (1 - α)))
  rw [linearStepJ_def, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- For every $\alpha \in [0, 1)$, the shift parameter `linearStepJ α` is at least `2`. -/
theorem two_le_linearStepJ {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) : 2 ≤ linearStepJ α := by
  have h1 := one_le_ceil_inv_one_sub hα
  rw [linearStepJ_def]; omega

/-- Every term of `linearAlphaSeq α` is strictly positive when $\alpha \in [0, 1)$. -/
theorem linearAlphaSeq_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    0 < linearAlphaSeq α n := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hnJ : 0 < (n : ℝ) + (linearStepJ α : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [linearAlphaSeq_def]; positivity

/-- The initial weight $\alpha_0 = \frac{2}{(1 - \alpha) J}$ is at most `1` for
$\alpha \in [0, 1)$. -/
theorem linearAlphaSeq_zero_le_one {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    linearAlphaSeq α 0 ≤ 1 := by
  have h2 := two_le_one_sub_mul_linearStepJ hα
  rw [linearAlphaSeq_def, Nat.cast_zero, zero_add]
  exact div_le_one_of_le₀ h2 (by linarith)

/-- `linearAlphaSeq α` is antitone (nonincreasing) on $\mathbb{N}$ for $\alpha \in [0, 1)$. -/
theorem linearAlphaSeq_antitone {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Antitone (linearAlphaSeq α) := fun m n hmn ↦ by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hmJ : 0 < (m : ℝ) + (linearStepJ α : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  rw [linearAlphaSeq_def, linearAlphaSeq_def]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos h1α hmJ)
    (mul_le_mul_of_nonneg_left (by linarith) h1α.le)

/-- Every term of `linearAlphaSeq α` lies in `[0, 1]` for $\alpha \in [0, 1)$. -/
theorem linearAlphaSeq_mem_Icc {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    linearAlphaSeq α n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(linearAlphaSeq_pos hα n).le,
    (linearAlphaSeq_antitone hα (Nat.zero_le n)).trans (linearAlphaSeq_zero_le_one hα)⟩

/-- Exact step difference identity
$\alpha_n - \alpha_{n+1} = \frac{2}{(1 - \alpha)(n + J)(n + 1 + J)}$ for $\alpha \in [0, 1)$. -/
theorem linearAlphaSeq_sub_succ {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    linearAlphaSeq α n - linearAlphaSeq α (n + 1) =
      2 / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ)) *
        ((n : ℝ) + 1 + (linearStepJ α : ℝ))) := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hnJ : (n : ℝ) + (linearStepJ α : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1J : (n : ℝ) + 1 + (linearStepJ α : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [linearAlphaSeq_def, linearAlphaSeq_def, Nat.cast_add, Nat.cast_one]
  field_simp; ring

/-- `linearAlphaSeq α` satisfies `(H3α_n)` with linear rate `k ↦ linearStepJ α * k`. -/
theorem isH3Alpha_linearAlphaSeq {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsH3Alpha (linearAlphaSeq α) (fun k ↦ linearStepJ α * k) := by
  rw [isH3Alpha_iff]
  intro k n hn
  rw [abs_of_pos (linearAlphaSeq_pos hα n), linearAlphaSeq_def]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h2 := two_le_one_sub_mul_linearStepJ hα
  have hn_cast : (linearStepJ α : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden : 2 * ((k : ℝ) + 1) ≤ (1 - α) * ((n : ℝ) + (linearStepJ α : ℝ)) :=
    calc 2 * ((k : ℝ) + 1)
        ≤ ((1 - α) * (linearStepJ α : ℝ)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 hk1.le
      _ = (1 - α) * ((linearStepJ α : ℝ) * (k : ℝ) + (linearStepJ α : ℝ)) := by ring
      _ ≤ (1 - α) * ((n : ℝ) + (linearStepJ α : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) h1α.le
  calc 2 / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ)))
      ≤ 2 / (2 * ((k : ℝ) + 1)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 1 / ((k : ℝ) + 1) := by field_simp

end StepSchedule

/-! ### 2. First Example: Constant Step Size `λ_n = lam > 0` and Zero Errors `e_n = 0` -/

section ConstantExampleDefs

/-- Linear rate of asymptotic regularity
$\Phi_0(k) = 4 K_z^* \lceil 1 / (1 - \alpha) \rceil^2 (k + 1) - 2 \lceil 1 / (1 - \alpha) \rceil$
for the exact VAM iteration with constant regularization parameter $\lambda_n = \lambda > 0$. -/
noncomputable def linearPhiZeroConst (α : ℝ) (KzStar : ℕ) (k : ℕ) : ℕ :=
  4 * KzStar * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) - 2 * Nat.ceil (1 / (1 - α))

/-- Definitional unfolding of `linearPhiZeroConst`. -/
theorem linearPhiZeroConst_def (α : ℝ) (KzStar : ℕ) (k : ℕ) :
    linearPhiZeroConst α KzStar k =
      4 * KzStar * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) - 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Evaluation formula for `linearPhiZeroConst`. -/
@[simp, grind =]
theorem linearPhiZeroConst_apply (α : ℝ) (KzStar : ℕ) (k : ℕ) :
    linearPhiZeroConst α KzStar k =
      4 * KzStar * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) - 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Linear rate of $J^A_\lambda$-asymptotic regularity
$\Psi_0(k) = (4 K_z^* \lceil 1 / (1 - \alpha) \rceil^2 +
4 K_z^* \lceil 1 / (1 - \alpha) \rceil)(k + 1) - 2 \lceil 1 / (1 - \alpha) \rceil$
for the exact VAM iteration with constant regularization parameter $\lambda_n = \lambda > 0$. -/
noncomputable def linearPsiZeroConst (α : ℝ) (KzStar : ℕ) (k : ℕ) : ℕ :=
  (4 * KzStar * (Nat.ceil (1 / (1 - α))) ^ 2 + 4 * KzStar * Nat.ceil (1 / (1 - α))) * (k + 1) -
    2 * Nat.ceil (1 / (1 - α))

/-- Definitional unfolding of `linearPsiZeroConst`. -/
theorem linearPsiZeroConst_def (α : ℝ) (KzStar : ℕ) (k : ℕ) :
    linearPsiZeroConst α KzStar k =
      (4 * KzStar * (Nat.ceil (1 / (1 - α))) ^ 2 + 4 * KzStar * Nat.ceil (1 / (1 - α))) *
        (k + 1) - 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Evaluation formula for `linearPsiZeroConst`. -/
@[simp, grind =]
theorem linearPsiZeroConst_apply (α : ℝ) (KzStar : ℕ) (k : ℕ) :
    linearPsiZeroConst α KzStar k =
      (4 * KzStar * (Nat.ceil (1 / (1 - α))) ^ 2 + 4 * KzStar * Nat.ceil (1 / (1 - α))) *
        (k + 1) - 2 * Nat.ceil (1 / (1 - α)) := rfl

end ConstantExampleDefs

section ConstantExampleRates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise $O(1 / (n + J))$ step decay for the exact VAM iteration with schedule
`linearAlphaSeq α` and constant regularization parameter $\lambda_n = \lambda > 0$:
$\|x_{n+1} - x_n\| \le \frac{2 J K_z^*}{(1 - \alpha)(n + J)}$. -/
theorem norm_vamIter_succ_sub_linearConst_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x (n + 1) -
        vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x n‖ ≤
      (2 * (linearStepJ α : ℝ) * (KzStar : ℝ)) /
        ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := by
  rw [vamIter_eq_vameIter_zero]
  set s : ℕ → ℝ := fun m ↦
    ‖vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x (m + 1) -
      vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x m‖
  have hbound : ∀ m, vameBoundSeq α f (0 : ℕ → X) x z m ≤ (KzStar : ℝ) := fun m ↦ by
    rw [vameBoundSeq_zero_error]; exact hKz
  have hαSeq := linearAlphaSeq_mem_Icc hα
  have hL : 0 < 2 * (KzStar : ℝ) := by
    have : (1 : ℝ) ≤ (KzStar : ℝ) := by exact_mod_cast hKz_pos
    linarith
  have hs₀ : s 0 ≤ 2 * (KzStar : ℝ) :=
    norm_vameIter_succ_sub_le_of_vameBoundSeq_le hA hα hf hαSeq (fun _ ↦ hlam) 0 x hz hbound 0
  have hrec : ∀ m,
      s (m + 1) ≤
        (1 - (1 - α) * ((2 : ℝ) / ((1 - α) * (((m + 1 : ℕ) : ℝ) + (linearStepJ α : ℝ))))) * s m +
          ((2 : ℝ) / ((1 - α) * ((m : ℝ) + (linearStepJ α : ℝ))) -
            (2 : ℝ) / ((1 - α) * (((m + 1 : ℕ) : ℝ) + (linearStepJ α : ℝ)))) *
            (2 * (KzStar : ℝ)) := by
    intro m
    have hstep := norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le hA hα hf hαSeq
      (fun _ ↦ hlam) 0 x hz hbound m
    have hdiv : lam / lam = 1 := div_self hlam.ne'
    have habs : |linearAlphaSeq α (m + 1) - linearAlphaSeq α m| =
        linearAlphaSeq α m - linearAlphaSeq α (m + 1) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (linearAlphaSeq_antitone hα (Nat.le_succ m)))]
    simp only [hdiv, sub_self, abs_zero, mul_zero, add_zero, Pi.zero_apply, norm_zero,
      habs] at hstep
    simpa only [s, linearAlphaSeq_def, mul_comm (2 * (KzStar : ℝ))] using hstep
  exact (sabach_shtern_bound hL le_rfl (two_le_linearStepJ hα)
    ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩ (fun _ ↦ le_rfl) hs₀ hrec n).trans_eq (by ring)

/-- `linearPhiZeroConst α KzStar` is a linear rate of asymptotic regularity of the exact VAM
iteration with schedule `linearAlphaSeq α` and constant step size `lam > 0`. -/
theorem isRateOfAsymptoticRegularity_vamIter_linearConst {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x)
      (linearPhiZeroConst α KzStar) := by
  rw [isRateOfAsymptoticRegularity_def]
  set Cα : ℕ := Nat.ceil (1 / (1 - α))
  have hJ1 : 1 ≤ linearStepJ α := by have := two_le_linearStepJ hα; omega
  have hCM : (2 * (linearStepJ α : ℝ) * (KzStar : ℝ)) / (1 - α) ≤
      ((4 * KzStar * Cα ^ 2 : ℕ) : ℝ) :=
    calc (2 * (linearStepJ α : ℝ) * (KzStar : ℝ)) / (1 - α)
        = (2 * (linearStepJ α : ℝ) * (KzStar : ℝ)) * (1 / (1 - α)) := div_eq_mul_one_div _ _
      _ ≤ (2 * (linearStepJ α : ℝ) * (KzStar : ℝ)) * (Cα : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      _ = ((4 * KzStar * Cα ^ 2 : ℕ) : ℝ) := by rw [linearStepJ_def]; push_cast [Cα]; ring
  have hrate := isRateOfConvergence_of_le_div_add
    (s := fun n ↦ dist (vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x n)
      (vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x (n + 1)))
    (M := 4 * KzStar * Cα ^ 2) (J := linearStepJ α) hJ1 (fun _ ↦ dist_nonneg)
    (fun n ↦ by
      rw [dist_comm, dist_eq_norm, div_div]
      exact norm_vamIter_succ_sub_linearConst_le hA hα hf hlam hz hKz_pos hKz n) hCM
  have hfun : (fun k ↦ 4 * KzStar * Cα ^ 2 * (k + 1) - linearStepJ α) =
      linearPhiZeroConst α KzStar := funext fun k ↦ by rw [linearPhiZeroConst_def, linearStepJ_def]
  rwa [hfun] at hrate

/-- `linearPsiZeroConst α KzStar` is a linear rate of $J^A_\lambda$-asymptotic regularity of the
exact VAM iteration with schedule `linearAlphaSeq α` and constant step size `lam > 0`. -/
theorem isRateOfMapAsymptoticRegularity_vamIter_linearConst {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A lam)
      (vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x) (linearPsiZeroConst α KzStar) := by
  rw [isRateOfMapAsymptoticRegularity_def]
  set Cα : ℕ := Nat.ceil (1 / (1 - α))
  set y : ℕ → X := vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x
  have hJ1 : 1 ≤ linearStepJ α := by have := two_le_linearStepJ hα; omega
  have hαSeq := linearAlphaSeq_mem_Icc hα
  have hbound : ∀ m, vameBoundSeq α f (0 : ℕ → X) x z m ≤ (KzStar : ℝ) := fun m ↦ by
    rw [vameBoundSeq_zero_error]; exact hKz
  have hstep_res : ∀ n : ℕ, dist (y n) (resolvent A lam (y n)) ≤
      ((2 * (linearStepJ α : ℝ) * (KzStar : ℝ) + 4 * (KzStar : ℝ)) / (1 - α)) /
        ((n : ℝ) + (linearStepJ α : ℝ)) := by
    intro n
    have hy_eq : y = vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x :=
      vamIter_eq_vameIter_zero _ _ _ _ _
    have hsucc := norm_resolvent_vameIter_sub_succ_le A f hαSeq (lamSeq := fun _ ↦ lam) 0 x n
    have happ := (norm_resolvent_vameIter_sub_self_and_apply_le_of_vameBoundSeq_le hA hα hf hαSeq
      (fun _ ↦ hlam) 0 x hz hbound n n).2
    have hdiff := norm_vamIter_succ_sub_linearConst_le hA hα hf hlam hz hKz_pos hKz n
    rw [dist_comm, dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub (resolvent A lam (y n)) (y (n + 1)) (y n)
    have hres_succ : ‖resolvent A lam (y n) - y (n + 1)‖ ≤
        (4 * (KzStar : ℝ)) / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := by
      rw [hy_eq]; simp only [Pi.zero_apply, norm_zero, add_zero] at hsucc
      calc ‖resolvent A lam (vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x n) -
              vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x (n + 1)‖
          ≤ linearAlphaSeq α n * (2 * (KzStar : ℝ)) :=
            hsucc.trans (mul_le_mul_of_nonneg_left happ (hαSeq n).1)
        _ = (4 * (KzStar : ℝ)) / ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := by
            rw [linearAlphaSeq_def]; ring
    exact (htri.trans (add_le_add hres_succ hdiff)).trans_eq (by rw [← add_div, div_div]; ring)
  have hCM : (2 * (linearStepJ α : ℝ) * (KzStar : ℝ) + 4 * (KzStar : ℝ)) / (1 - α) ≤
      ((4 * KzStar * Cα ^ 2 + 4 * KzStar * Cα : ℕ) : ℝ) :=
    calc (2 * (linearStepJ α : ℝ) * (KzStar : ℝ) + 4 * (KzStar : ℝ)) / (1 - α)
        = (2 * (linearStepJ α : ℝ) * (KzStar : ℝ) + 4 * (KzStar : ℝ)) * (1 / (1 - α)) :=
          div_eq_mul_one_div _ _
      _ ≤ (2 * (linearStepJ α : ℝ) * (KzStar : ℝ) + 4 * (KzStar : ℝ)) * (Cα : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      _ = ((4 * KzStar * Cα ^ 2 + 4 * KzStar * Cα : ℕ) : ℝ) := by
          rw [linearStepJ_def]; push_cast [Cα]; ring
  have hrate := isRateOfConvergence_of_le_div_add
    (M := 4 * KzStar * Cα ^ 2 + 4 * KzStar * Cα) (J := linearStepJ α)
    hJ1 (fun _ ↦ dist_nonneg) hstep_res hCM
  have hfun : (fun k ↦ (4 * KzStar * Cα ^ 2 + 4 * KzStar * Cα) * (k + 1) - linearStepJ α) =
      linearPsiZeroConst α KzStar := funext fun k ↦ by rw [linearPsiZeroConst_def, linearStepJ_def]
  rwa [hfun] at hrate

/-- For the constant step-size sequence `fun _ ↦ lam`, `linearPsiZeroConst α KzStar` is also a
linear rate of $(J^A_{\lambda_n})$-asymptotic regularity of `vamIter`. -/
theorem isRateOfFamilyAsymptoticRegularity_vamIter_linearConst {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A ((fun _ : ℕ ↦ lam) n))
      (vamIter A f (linearAlphaSeq α) (fun _ ↦ lam) x) (linearPsiZeroConst α KzStar) :=
  isRateOfFamilyAsymptoticRegularity_const_iff.mpr
    (isRateOfMapAsymptoticRegularity_vamIter_linearConst hA hα hf hlam hz hKz_pos hKz)

/-- Zero-error `vameIter` form of `norm_vamIter_succ_sub_linearConst_le`. -/
theorem norm_vameIter_zero_succ_sub_linearConst_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) (n : ℕ) :
    ‖vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x (n + 1) -
        vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x n‖ ≤
      (2 * (linearStepJ α : ℝ) * (KzStar : ℝ)) /
        ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := by
  rw [← vamIter_eq_vameIter_zero]
  exact norm_vamIter_succ_sub_linearConst_le hA hα hf hlam hz hKz_pos hKz n

/-- Zero-error `vameIter` form of `isRateOfAsymptoticRegularity_vamIter_linearConst`. -/
theorem isRateOfAsymptoticRegularity_vameIter_linearConst_zero {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfAsymptoticRegularity (vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x)
      (linearPhiZeroConst α KzStar) := by
  rw [← vamIter_eq_vameIter_zero]
  exact isRateOfAsymptoticRegularity_vamIter_linearConst hA hα hf hlam hz hKz_pos hKz

/-- Zero-error `vameIter` form of `isRateOfMapAsymptoticRegularity_vamIter_linearConst`. -/
theorem isRateOfMapAsymptoticRegularity_vameIter_linearConst_zero {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfMapAsymptoticRegularity (resolvent A lam)
      (vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x) (linearPsiZeroConst α KzStar) := by
  rw [← vamIter_eq_vameIter_zero]
  exact isRateOfMapAsymptoticRegularity_vamIter_linearConst hA hα hf hlam hz hKz_pos hKz

/-- Zero-error `vameIter` form of `isRateOfFamilyAsymptoticRegularity_vamIter_linearConst`. -/
theorem isRateOfFamilyAsymptoticRegularity_vameIter_linearConst_zero {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) {lam : ℝ} (hlam : 0 < lam)
    {x z : X} (hz : z ∈ zeroSet A) {KzStar : ℕ} (hKz_pos : 1 ≤ KzStar)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) ≤ (KzStar : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A ((fun _ : ℕ ↦ lam) n))
      (vameIter A f (linearAlphaSeq α) (fun _ ↦ lam) 0 x) (linearPsiZeroConst α KzStar) := by
  rw [← vamIter_eq_vameIter_zero]
  exact isRateOfFamilyAsymptoticRegularity_vamIter_linearConst hA hα hf hlam hz hKz_pos hKz

end ConstantExampleRates

/-! ### 3. Second Example: Variable `λ_n = (n + J)/(n + J - 1)` and `e_n = (1/(n + J)^2) • eStar` -/

section VariableLambdaAndSeries

/-- Concrete variable regularization parameter sequence
$\lambda_n = \frac{n + J}{n + J - 1}$ with $J = 2 \lceil 1 / (1 - \alpha) \rceil$. -/
noncomputable def linearLambdaSeq (α : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + (linearStepJ α : ℝ)) / ((n : ℝ) + (linearStepJ α : ℝ) - 1)

/-- Definitional unfolding of `linearLambdaSeq`. -/
theorem linearLambdaSeq_def (α : ℝ) (n : ℕ) :
    linearLambdaSeq α n =
      ((n : ℝ) + (linearStepJ α : ℝ)) / ((n : ℝ) + (linearStepJ α : ℝ) - 1) := rfl

/-- Evaluation formula for `linearLambdaSeq`. -/
@[simp, grind =]
theorem linearLambdaSeq_apply (α : ℝ) (n : ℕ) :
    linearLambdaSeq α n =
      ((n : ℝ) + (linearStepJ α : ℝ)) / ((n : ℝ) + (linearStepJ α : ℝ) - 1) := rfl

/-- Every term of `linearLambdaSeq α` lies in `(1, 2]` when $\alpha \in [0, 1)$. -/
theorem linearLambdaSeq_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    linearLambdaSeq α n ∈ Set.Ioc (1 : ℝ) 2 := by
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 0 < (n : ℝ) + (linearStepJ α : ℝ) - 1 := by linarith
  rw [linearLambdaSeq_def]
  exact ⟨(one_lt_div hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩

/-- Every term of `linearLambdaSeq α` is strictly positive when $\alpha \in [0, 1)$. -/
theorem linearLambdaSeq_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    0 < linearLambdaSeq α n :=
  zero_lt_one.trans (linearLambdaSeq_mem_Ioc hα n).1

/-- `linearLambdaSeq α` satisfies `(H2λ_n)` globally from `N_Λ = 0` with `Λ = 1`. -/
theorem isH2Lambda_linearLambdaSeq {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsH2Lambda (linearLambdaSeq α) 1 0 :=
  ⟨le_rfl, fun n _ ↦ by
    rw [Nat.cast_one, div_self one_ne_zero]
    exact (linearLambdaSeq_mem_Ioc hα n).1.le⟩

private lemma inv_add_linearStepJ_sq_le_sub {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) :
    1 / ((i : ℝ) + (linearStepJ α : ℝ)) ^ 2 ≤
      1 / ((i : ℝ) + (linearStepJ α : ℝ) - 1) -
        1 / (((i + 1 : ℕ) : ℝ) + (linearStepJ α : ℝ) - 1) := by
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hd1 : 0 < (i : ℝ) + (linearStepJ α : ℝ) - 1 := by linarith
  have hd2 : 0 < (i : ℝ) + (linearStepJ α : ℝ) := by linarith
  have hc : ((i + 1 : ℕ) : ℝ) + (linearStepJ α : ℝ) - 1 = (i : ℝ) + (linearStepJ α : ℝ) := by
    push_cast; ring
  have hdiff : 1 / ((i : ℝ) + (linearStepJ α : ℝ) - 1) -
      1 / (((i + 1 : ℕ) : ℝ) + (linearStepJ α : ℝ) - 1) =
        1 / (((i : ℝ) + (linearStepJ α : ℝ) - 1) * ((i : ℝ) + (linearStepJ α : ℝ))) := by
    rw [hc]; field_simp [hd1.ne', hd2.ne']; ring
  rw [hdiff]
  exact one_div_le_one_div_of_le (mul_pos hd1 hd2) (by nlinarith)

private lemma sum_range_inv_add_linearStepJ_sq_le {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + (linearStepJ α : ℝ)) ^ 2 ≤
      1 / ((linearStepJ α : ℝ) - 1) := by
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  let g : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + (linearStepJ α : ℝ) - 1)
  calc ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + (linearStepJ α : ℝ)) ^ 2
      ≤ ∑ i ∈ Finset.range N, (g i - g (i + 1)) :=
        Finset.sum_le_sum fun i _ ↦ inv_add_linearStepJ_sq_le_sub hα i
    _ = g 0 - g N := Finset.sum_range_sub' g N
    _ ≤ g 0 := by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hgN : 0 ≤ g N := by dsimp only [g]; exact one_div_nonneg.mpr (by linarith)
        linarith
    _ = 1 / ((linearStepJ α : ℝ) - 1) := by simp [g]

/-- Shifted quadratic series estimate: for $\alpha \in [0, 1)$ and
$J = 2 \lceil 1 / (1 - \alpha) \rceil \ge 2$, the series $\sum_{n=0}^\infty \frac{1}{(n + J)^2}$
is summable and strictly bounded above by $\frac{1}{J - 1}$. -/
theorem tsum_inv_add_linearStepJ_sq_lt {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) ∧
      (∑' n : ℕ, 1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) <
        1 / ((linearStepJ α : ℝ) - 1) := by
  have hJ_cast : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  set J : ℝ := (linearStepJ α : ℝ)
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + J) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_add_linearStepJ_sq_le hα)
  refine ⟨hsum, ?_⟩
  let g : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + J - 1)
  set δ : ℝ := (g 0 - g 1) - 1 / J ^ 2
  have hδ_pos : 0 < δ := by
    have hd1 : 0 < J - 1 := by linarith
    have hd2 : 0 < J := by linarith
    have hdiff0 : g 0 - g 1 = 1 / ((J - 1) * J) := by
      dsimp only [g]
      have hc : ((1 : ℕ) : ℝ) + J - 1 = J := by push_cast; ring
      have hc0 : ((0 : ℕ) : ℝ) + J - 1 = J - 1 := by push_cast; ring
      rw [hc0, hc]; field_simp [hd1.ne', hd2.ne']; ring
    have hlt : 1 / J ^ 2 < g 0 - g 1 := by
      rw [hdiff0]; exact one_div_lt_one_div_of_lt (mul_pos hd1 hd2) (by nlinarith)
    dsimp only [δ]; linarith
  have hpartial : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1), 1 / ((i : ℝ) + J) ^ 2 ≤ 1 / (J - 1) - δ := by
    intro m
    have hsplit_f : ∑ i ∈ Finset.range (m + 1), 1 / ((i : ℝ) + J) ^ 2 =
        1 / J ^ 2 + ∑ i ∈ Finset.Ico 1 (m + 1), 1 / ((i : ℝ) + J) ^ 2 := by
      have h := Finset.sum_range_add_sum_Ico (fun i : ℕ ↦ 1 / ((i : ℝ) + J) ^ 2)
        (by omega : 1 ≤ m + 1)
      rw [Finset.sum_range_one, Nat.cast_zero, zero_add] at h
      exact h.symm
    have hico : ∑ i ∈ Finset.Ico 1 (m + 1), 1 / ((i : ℝ) + J) ^ 2 ≤ g 1 - g (m + 1) :=
      (Finset.sum_le_sum fun i _ ↦ inv_add_linearStepJ_sq_le_sub hα i).trans_eq
        (sum_Ico_sub_succ g (by omega : 1 ≤ m + 1))
    have hg0 : g 0 = 1 / (J - 1) := by dsimp only [g]; rw [Nat.cast_zero, zero_add]
    have hgm : 0 ≤ g (m + 1) := by
      have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp only [g]; exact one_div_nonneg.mpr (by linarith)
    dsimp only [δ]; linarith
  have htend :
      Filter.Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (m + 1), 1 / ((i : ℝ) + J) ^ 2)
        Filter.atTop (nhds (∑' n : ℕ, 1 / ((n : ℝ) + J) ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  linarith [le_of_tendsto htend (Eventually.of_forall hpartial)]

end VariableLambdaAndSeries

section VariableRateDefs

variable {X : Type*} [NormedAddCommGroup X]

/-- Linear rate of asymptotic regularity
$\Phi_0(k) = 6 K_z \lceil 1 / (1 - \alpha) \rceil^2 (k + 1) +
\lceil \|e^*\| \rceil \lceil 1 / (1 - \alpha) \rceil (k + 1) - 2 \lceil 1 / (1 - \alpha) \rceil$
for the VAMe iteration with `linearAlphaSeq`, `linearLambdaSeq`, and `linearErrorSeq`. -/
noncomputable def linearPhiZeroVar (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) : ℕ :=
  6 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
    Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) - 2 * Nat.ceil (1 / (1 - α))

/-- Definitional unfolding of `linearPhiZeroVar`. -/
theorem linearPhiZeroVar_def (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearPhiZeroVar α Kz eStar k =
      6 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
        Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) - 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Evaluation formula for `linearPhiZeroVar`. -/
@[simp, grind =]
theorem linearPhiZeroVar_apply (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearPhiZeroVar α Kz eStar k =
      6 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
        Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) - 2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Factored representation
$\Phi_0(k) = (3 J K_z + \lceil \|e^*\| \rceil) \lceil 1 / (1 - \alpha) \rceil (k + 1) - J$. -/
theorem linearPhiZeroVar_eq_mul_sub (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearPhiZeroVar α Kz eStar k =
      (3 * linearStepJ α * Kz + Nat.ceil ‖eStar‖) * Nat.ceil (1 / (1 - α)) * (k + 1) -
        linearStepJ α := by
  rw [linearPhiZeroVar_def, linearStepJ_def]; congr 1; ring

/-- Linear rate of $(J^A_{\lambda_n})$-asymptotic regularity
$\Psi_0(k) = 18 K_z \lceil 1 / (1 - \alpha) \rceil^2 (k + 1) +
3 \lceil \|e^*\| \rceil \lceil 1 / (1 - \alpha) \rceil (k + 1) -
2 \lceil 1 / (1 - \alpha) \rceil$. -/
noncomputable def linearPsiZeroVar (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) : ℕ :=
  18 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
    3 * Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) - 2 * Nat.ceil (1 / (1 - α))

/-- Definitional unfolding of `linearPsiZeroVar`. -/
theorem linearPsiZeroVar_def (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearPsiZeroVar α Kz eStar k =
      18 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
        3 * Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) -
        2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Evaluation formula for `linearPsiZeroVar`. -/
@[simp, grind =]
theorem linearPsiZeroVar_apply (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearPsiZeroVar α Kz eStar k =
      18 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
        3 * Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) -
        2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Linear rate of $J^A_{\lambda_m}$-asymptotic regularity
$\Theta_0(k) = 36 K_z \lceil 1 / (1 - \alpha) \rceil^2 (k + 1) +
6 \lceil \|e^*\| \rceil \lceil 1 / (1 - \alpha) \rceil (k + 1) -
2 \lceil 1 / (1 - \alpha) \rceil$. -/
noncomputable def linearThetaZeroVar (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) : ℕ :=
  36 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
    6 * Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) - 2 * Nat.ceil (1 / (1 - α))

/-- Definitional unfolding of `linearThetaZeroVar`. -/
theorem linearThetaZeroVar_def (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearThetaZeroVar α Kz eStar k =
      36 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
        6 * Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) -
        2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Evaluation formula for `linearThetaZeroVar`. -/
@[simp, grind =]
theorem linearThetaZeroVar_apply (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearThetaZeroVar α Kz eStar k =
      36 * Kz * (Nat.ceil (1 / (1 - α))) ^ 2 * (k + 1) +
        6 * Nat.ceil ‖eStar‖ * Nat.ceil (1 / (1 - α)) * (k + 1) -
        2 * Nat.ceil (1 / (1 - α)) := rfl

/-- Composition identity $\Psi_0(k) = \Phi_0(3k + 2)$. -/
theorem linearPsiZeroVar_eq (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearPsiZeroVar α Kz eStar k = linearPhiZeroVar α Kz eStar (3 * k + 2) := by
  rw [linearPsiZeroVar_def, linearPhiZeroVar_def]; congr 1; ring

/-- Composition identity $\Theta_0(k) = \Psi_0(2k + 1)$. -/
theorem linearThetaZeroVar_eq (α : ℝ) (Kz : ℕ) (eStar : X) (k : ℕ) :
    linearThetaZeroVar α Kz eStar k = linearPsiZeroVar α Kz eStar (2 * k + 1) := by
  rw [linearThetaZeroVar_def, linearPsiZeroVar_def]; congr 1; ring

end VariableRateDefs

section VariableExampleRates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Quadratically decaying error sequence $e_n = \frac{1}{(n + J)^2} e^*$ with
$J = 2 \lceil 1 / (1 - \alpha) \rceil$. -/
noncomputable def linearErrorSeq (α : ℝ) (eStar : X) (n : ℕ) : X :=
  (1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) • eStar

/-- Definitional unfolding of `linearErrorSeq`. -/
theorem linearErrorSeq_def (α : ℝ) (eStar : X) (n : ℕ) :
    linearErrorSeq α eStar n = (1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) • eStar := rfl

/-- Evaluation formula for `linearErrorSeq`. -/
@[simp, grind =]
theorem linearErrorSeq_apply (α : ℝ) (eStar : X) (n : ℕ) :
    linearErrorSeq α eStar n = (1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) • eStar := rfl

/-- For every nonzero $e^* \in X$ and $\alpha \in [0, 1)$, `linearErrorSeq α eStar` satisfies
`(H3e_n)` with explicit integer bound $E = \lceil \|e^*\| / (J - 1) \rceil$. -/
theorem isH3Error_linearErrorSeq {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {eStar : X}
    (heStar : eStar ≠ 0) :
    IsH3Error (linearErrorSeq α eStar)
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1))) := by
  obtain ⟨hsum, hlt⟩ := tsum_inv_add_linearStepJ_sq_lt hα
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hnorm_pos : 0 < ‖eStar‖ := norm_pos_iff.mpr heStar
  have hE_pos : 1 ≤ Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) :=
    Nat.one_le_ceil_iff.mpr (div_pos hnorm_pos (by linarith))
  have hnorm_eq : (fun n : ℕ ↦ ‖linearErrorSeq α eStar n‖) =
      fun n : ℕ ↦ (1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) * ‖eStar‖ := by
    ext n; rw [linearErrorSeq_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [isH3Error_iff, hnorm_eq]
  refine ⟨hE_pos, hsum.mul_right ‖eStar‖, ?_⟩
  rw [tsum_mul_right]
  calc (∑' n : ℕ, 1 / ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2) * ‖eStar‖
      ≤ (1 / ((linearStepJ α : ℝ) - 1)) * ‖eStar‖ :=
        mul_le_mul_of_nonneg_right hlt.le hnorm_pos.le
    _ = ‖eStar‖ / ((linearStepJ α : ℝ) - 1) := one_div_mul_eq_div _ _
    _ ≤ (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) := Nat.le_ceil _

/-- For every $e^* \in X$ (including $e^* = 0$) and $\alpha \in [0, 1)$, `linearErrorSeq α eStar`
satisfies `(H2e_n)` with rate $\theta_2(k) = \lceil \sqrt{\|e^*\| (k + 1)} \rceil - J$. -/
theorem isH2Error_linearErrorSeq {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (eStar : X) :
    IsH2Error (linearErrorSeq α eStar)
      (fun k ↦ Nat.ceil (Real.sqrt (‖eStar‖ * ((k : ℝ) + 1))) - linearStepJ α) := by
  rw [isH2Error_iff]
  intro k n hn
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  have hnJ_nat : Nat.ceil (Real.sqrt (‖eStar‖ * ((k : ℝ) + 1))) ≤ n + linearStepJ α :=
    Nat.sub_le_iff_le_add.mp hn
  have hnJ_pos : 0 < (n : ℝ) + (linearStepJ α : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsqrt_le : Real.sqrt (‖eStar‖ * ((k : ℝ) + 1)) ≤ (n : ℝ) + (linearStepJ α : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnJ_nat)
  have hsq : ‖eStar‖ * ((k : ℝ) + 1) ≤ ((n : ℝ) + (linearStepJ α : ℝ)) ^ 2 := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at hmul
  rw [linearErrorSeq_def, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
  exact (div_le_div_iff₀ (sq_pos_of_pos hnJ_pos) (by positivity)).mpr (by linarith)

/-- Uniform bound on `vameBoundSeq` for `linearErrorSeq α eStar`, holding unconditionally for all
$e^* \in X$ (including $e^* = 0$): if
$\max\{\|x - z\|, \|f(z) - z\| / (1 - \alpha)\} + \lceil \|e^*\| / (J - 1) \rceil \le K_z$,
then $K_{z,n} \le K_z$ for every $n \in \mathbb{N}$. -/
theorem vameBoundSeq_linearErrorSeq_le {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {f : X → X}
    {eStar x z : X} {Kz : ℕ}
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) ≤ (Kz : ℝ))
    (n : ℕ) :
    vameBoundSeq α f (linearErrorSeq α eStar) x z n ≤ (Kz : ℝ) := by
  rw [vameBoundSeq_def]
  have hsum_eq : ∑ i ∈ Finset.range n, ‖linearErrorSeq α eStar i‖ =
      (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + (linearStepJ α : ℝ)) ^ 2) * ‖eStar‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [linearErrorSeq_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hmul : (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + (linearStepJ α : ℝ)) ^ 2) * ‖eStar‖ ≤
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) :=
    calc (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + (linearStepJ α : ℝ)) ^ 2) * ‖eStar‖
        ≤ (1 / ((linearStepJ α : ℝ) - 1)) * ‖eStar‖ :=
          mul_le_mul_of_nonneg_right (sum_range_inv_add_linearStepJ_sq_le hα n) (norm_nonneg eStar)
      _ = ‖eStar‖ / ((linearStepJ α : ℝ) - 1) := one_div_mul_eq_div _ _
      _ ≤ (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) := Nat.le_ceil _
  rw [hsum_eq]; linarith

private lemma linearVar_lambda_term_le {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (1 - linearAlphaSeq α (n + 1)) *
        |1 - linearLambdaSeq α (n + 1) / linearLambdaSeq α n| ≤
      (1 / 2 : ℝ) * (linearAlphaSeq α n - linearAlphaSeq α (n + 1)) := by
  have hJ : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  set t : ℝ := (n : ℝ) + (linearStepJ α : ℝ)
  have ht : 2 ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_le : 1 - α ≤ 1 := by linarith [hα.1]
  have ht_succ1 : ((n + 1 : ℕ) : ℝ) + (linearStepJ α : ℝ) = t + 1 := by
    dsimp only [t]; push_cast; ring
  have ht_succ2 : (n : ℝ) + 1 + (linearStepJ α : ℝ) = t + 1 := by dsimp only [t]; ring
  have hratio : 1 - linearLambdaSeq α (n + 1) / linearLambdaSeq α n = 1 / t ^ 2 := by
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t - 1 ≠ 0 := by linarith
    rw [linearLambdaSeq_def, linearLambdaSeq_def, ht_succ1]
    change 1 - ((t + 1) / (t + 1 - 1)) / (t / (t - 1)) = 1 / t ^ 2
    field_simp [ht0, ht1]; ring
  rw [hratio, abs_of_pos (by positivity), linearAlphaSeq_sub_succ hα n, linearAlphaSeq_def,
    ht_succ1, ht_succ2]
  change (1 - 2 / ((1 - α) * (t + 1))) * (1 / t ^ 2) ≤
    (1 / 2 : ℝ) * (2 / ((1 - α) * t * (t + 1)))
  have hlhs : (1 - 2 / ((1 - α) * (t + 1))) * (1 / t ^ 2) =
      ((1 - α) * (t + 1) - 2) / ((1 - α) * t ^ 2 * (t + 1)) := by
    have hd1 : (1 - α) * (t + 1) ≠ 0 := by positivity
    have hd2 : t ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  have hrhs : (1 / 2 : ℝ) * (2 / ((1 - α) * t * (t + 1))) =
      t / ((1 - α) * t ^ 2 * (t + 1)) := by
    have hd : (1 - α) * t * (t + 1) ≠ 0 := by positivity
    have ht0 : t ≠ 0 := by positivity
    field_simp [hd, ht0]
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

private lemma linearVar_error_diff_le {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (eStar : X) (n : ℕ) :
    ‖linearErrorSeq α eStar (n + 1) - linearErrorSeq α eStar n‖ ≤
      (linearAlphaSeq α n - linearAlphaSeq α (n + 1)) * (‖eStar‖ / (linearStepJ α : ℝ)) := by
  have hJ_cast : (2 : ℝ) ≤ (linearStepJ α : ℝ) := by exact_mod_cast two_le_linearStepJ hα
  set J : ℝ := (linearStepJ α : ℝ)
  set t : ℝ := (n : ℝ) + J
  have ht : J ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_pos : 0 < t := by linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_le : 1 - α ≤ 1 := by linarith [hα.1]
  have ht_succ1 : ((n + 1 : ℕ) : ℝ) + J = t + 1 := by dsimp only [t]; push_cast; ring
  have ht_succ2 : (n : ℝ) + 1 + J = t + 1 := by dsimp only [t]; ring
  have hnorm_diff :
      ‖linearErrorSeq α eStar (n + 1) - linearErrorSeq α eStar n‖ =
        ((2 * t + 1) / (t ^ 2 * (t + 1) ^ 2)) * ‖eStar‖ := by
    rw [norm_sub_rev, linearErrorSeq_def, linearErrorSeq_def]
    change ‖(1 / t ^ 2) • eStar - (1 / (((n + 1 : ℕ) : ℝ) + J) ^ 2) • eStar‖ = _
    rw [ht_succ1, ← sub_smul, norm_smul]
    have hcoeff : 1 / t ^ 2 - 1 / (t + 1) ^ 2 = (2 * t + 1) / (t ^ 2 * (t + 1) ^ 2) := by
      have hd1 : t ^ 2 ≠ 0 := by positivity
      have hd2 : (t + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    rw [hcoeff, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_diff, linearAlphaSeq_sub_succ hα n]
  change ((2 * t + 1) / (t ^ 2 * (t + 1) ^ 2)) * ‖eStar‖ ≤
    (2 / ((1 - α) * t * ((n : ℝ) + 1 + J))) * (‖eStar‖ / J)
  have hrhs_eq : (2 / ((1 - α) * t * (t + 1))) * (‖eStar‖ / J) =
      (2 / ((1 - α) * t * (t + 1) * J)) * ‖eStar‖ := by
    rw [div_mul_div_comm, mul_div_right_comm]
  rw [ht_succ2, hrhs_eq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg eStar)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac1 : (1 - α) * J ≤ t := by nlinarith
  have hfac2 : 2 * t + 1 ≤ 2 * (t + 1) := by linarith
  calc (2 * t + 1) * ((1 - α) * t * (t + 1) * J)
      = ((2 * t + 1) * ((1 - α) * J)) * (t * (t + 1)) := by ring
    _ ≤ (2 * (t + 1) * t) * (t * (t + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hfac2 hfac1 (by positivity) (by positivity))
          (by positivity)
    _ = 2 * (t ^ 2 * (t + 1) ^ 2) := by ring

/-- Pointwise $O(1 / (n + J))$ step decay for the VAMe iteration with `linearAlphaSeq α`,
`linearLambdaSeq α`, and `linearErrorSeq α eStar`: for every $n \in \mathbb{N}$,
$\|x_{n+1} - x_n\| \le \frac{3 J K_z + \|e^*\|}{(1 - \alpha)(n + J)}$. -/
theorem norm_vameIter_succ_sub_linearVar_le {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) (eStar x : X) {z : X} (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) ≤ (Kz : ℝ))
    (n : ℕ) :
    ‖vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x (n + 1) -
        vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x n‖ ≤
      (3 * (linearStepJ α : ℝ) * (Kz : ℝ) + ‖eStar‖) /
        ((1 - α) * ((n : ℝ) + (linearStepJ α : ℝ))) := by
  set J : ℕ := linearStepJ α
  set L : ℝ := 3 * (Kz : ℝ) + ‖eStar‖ / (J : ℝ)
  set s : ℕ → ℝ := fun m ↦
    ‖vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x (m + 1) -
      vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x m‖
  have hJ2 : 2 ≤ J := two_le_linearStepJ hα
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hKz1 : (1 : ℝ) ≤ (Kz : ℝ) := by exact_mod_cast hKz_pos
  have he_nonneg : 0 ≤ ‖eStar‖ / (J : ℝ) := div_nonneg (norm_nonneg _) hJ_pos.le
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hbound := vameBoundSeq_linearErrorSeq_le (f := f) (x := x) (z := z) hα hKz
  have hs₀ : s 0 ≤ L := by
    have hs0_2K := norm_vameIter_succ_sub_le_of_vameBoundSeq_le hA hα hf
      (linearAlphaSeq_mem_Icc hα) (linearLambdaSeq_pos hα) (linearErrorSeq α eStar) x hz hbound 0
    dsimp only [s, L] at hs0_2K ⊢; linarith
  have hrec : ∀ m,
      s (m + 1) ≤
        (1 - (1 - α) * ((2 : ℝ) / ((1 - α) * (((m + 1 : ℕ) : ℝ) + (J : ℝ))))) * s m +
          ((2 : ℝ) / ((1 - α) * ((m : ℝ) + (J : ℝ))) -
            (2 : ℝ) / ((1 - α) * (((m + 1 : ℕ) : ℝ) + (J : ℝ)))) * L := by
    intro m
    have hstep := norm_vameIter_add_two_sub_add_one_le_of_vameBoundSeq_le hA hα hf
      (linearAlphaSeq_mem_Icc hα) (linearLambdaSeq_pos hα) (linearErrorSeq α eStar) x hz hbound m
    have habs : |linearAlphaSeq α (m + 1) - linearAlphaSeq α m| =
        linearAlphaSeq α m - linearAlphaSeq α (m + 1) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (linearAlphaSeq_antitone hα (Nat.le_succ m)))]
    have hlam_term := linearVar_lambda_term_le hα m
    have herr_term := linearVar_error_diff_le hα eStar m
    have hmul_2K := mul_le_mul_of_nonneg_left
      (add_le_add_left hlam_term (linearAlphaSeq α m - linearAlphaSeq α (m + 1)))
      (by positivity : (0 : ℝ) ≤ 2 * (Kz : ℝ))
    have hcomb : s (m + 1) ≤
        (1 - (1 - α) * linearAlphaSeq α (m + 1)) * s m +
          (linearAlphaSeq α m - linearAlphaSeq α (m + 1)) * L := by
      rw [habs] at hstep
      dsimp only [s, L, J] at hstep herr_term ⊢
      linarith
    simpa only [J, linearAlphaSeq_def] using hcomb
  have hss := sabach_shtern_bound hL_pos le_rfl hJ2 ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩
    (fun _ ↦ le_rfl) hs₀ hrec n
  refine hss.trans_eq ?_
  have hJ_ne : (linearStepJ α : ℝ) ≠ 0 := by exact_mod_cast (by omega : linearStepJ α ≠ 0)
  dsimp only [L, J]; congr 1
  rw [mul_add, mul_div_cancel₀ _ hJ_ne]; ring

/-- `linearPhiZeroVar α Kz eStar` is a linear rate of asymptotic regularity of the VAMe iteration
with schedule `linearAlphaSeq α`, step sizes `linearLambdaSeq α`, and errors
`linearErrorSeq α eStar`. -/
theorem isRateOfAsymptoticRegularity_vameIter_linearVar {A : X → Set X} (hA : IsMAccretive A)
    {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) (eStar x : X) {z : X} (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) ≤ (Kz : ℝ)) :
    IsRateOfAsymptoticRegularity
      (vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x)
      (linearPhiZeroVar α Kz eStar) := by
  rw [isRateOfAsymptoticRegularity_def]
  set J : ℕ := linearStepJ α
  set Cα : ℕ := Nat.ceil (1 / (1 - α))
  set M : ℕ := (3 * J * Kz + Nat.ceil ‖eStar‖) * Cα
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hJ1 : 1 ≤ J := by have := two_le_linearStepJ hα; omega
  have hCM : (3 * (J : ℝ) * (Kz : ℝ) + ‖eStar‖) / (1 - α) ≤ (M : ℝ) := by
    have hnum_le : 3 * (J : ℝ) * (Kz : ℝ) + ‖eStar‖ ≤
        ((3 * J * Kz + Nat.ceil ‖eStar‖ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil ‖eStar‖]
    calc (3 * (J : ℝ) * (Kz : ℝ) + ‖eStar‖) / (1 - α)
        = (3 * (J : ℝ) * (Kz : ℝ) + ‖eStar‖) * (1 / (1 - α)) := div_eq_mul_one_div _ _
      _ ≤ ((3 * J * Kz + Nat.ceil ‖eStar‖ : ℕ) : ℝ) * (Cα : ℝ) :=
          mul_le_mul hnum_le (Nat.le_ceil _) (by positivity) (by positivity)
      _ = (M : ℝ) := by dsimp only [M]; push_cast; ring
  have hrate := isRateOfConvergence_of_le_div_add
    (s := fun n ↦ dist
      (vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x n)
      (vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x (n + 1)))
    (M := M) (J := J) hJ1 (fun _ ↦ dist_nonneg)
    (fun n ↦ by
      rw [dist_comm, dist_eq_norm, div_div]
      exact norm_vameIter_succ_sub_linearVar_le hA hα hf eStar x hz hKz_pos hKz n) hCM
  have hfun_eq : (fun k ↦ M * (k + 1) - J) = linearPhiZeroVar α Kz eStar :=
    funext fun k ↦ (linearPhiZeroVar_eq_mul_sub α Kz eStar k).symm
  rwa [hfun_eq] at hrate

private lemma ceil_sqrt_nat_le (M : ℕ) : Nat.ceil (Real.sqrt (M : ℝ)) ≤ M := by
  rw [Nat.ceil_le]
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩

/-- `linearPsiZeroVar α Kz eStar` is a linear rate of $(J^A_{\lambda_n})$-asymptotic regularity of
the VAMe iteration with `linearAlphaSeq α`, `linearLambdaSeq α`, and `linearErrorSeq α eStar`. -/
theorem isRateOfFamilyAsymptoticRegularity_vameIter_linearVar {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) (eStar x : X) {z : X} (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) ≤ (Kz : ℝ)) :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ resolvent A (linearLambdaSeq α n))
      (vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x)
      (linearPsiZeroVar α Kz eStar) := by
  rw [isRateOfFamilyAsymptoticRegularity_norm_iff]
  intro k n hn
  set y : ℕ → X := vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x
  set Cα : ℕ := Nat.ceil (1 / (1 - α))
  have hCα1 : 1 ≤ Cα := one_le_ceil_inv_one_sub hα
  have hbound := vameBoundSeq_linearErrorSeq_le (f := f) (x := x) (z := z) hα hKz
  have hn_phi : linearPhiZeroVar α Kz eStar (3 * k + 2) ≤ n := by rwa [← linearPsiZeroVar_eq]
  have hn_α3 : linearStepJ α * (6 * Kz * (k + 1) - 1) ≤ n := by
    have hle_psi : linearStepJ α * (6 * Kz * (k + 1) - 1) ≤ linearPsiZeroVar α Kz eStar k := by
      rw [linearStepJ_def, linearPsiZeroVar_def]
      change (2 * Cα) * (6 * Kz * (k + 1) - 1) ≤
        18 * Kz * Cα ^ 2 * (k + 1) + 3 * Nat.ceil ‖eStar‖ * Cα * (k + 1) - 2 * Cα
      have hmul_sub : (2 * Cα) * (6 * Kz * (k + 1) - 1) = 12 * Kz * Cα * (k + 1) - 2 * Cα := by
        rw [Nat.mul_sub_left_distrib]; congr 1 <;> ring
      rw [hmul_sub]
      refine Nat.sub_le_sub_right ?_ (2 * Cα)
      have hCα_sq : Cα ≤ Cα ^ 2 := by nlinarith
      have h1 : 12 * (Kz * Cα * (k + 1)) ≤ 18 * (Kz * Cα * (k + 1)) :=
        Nat.mul_le_mul_right _ (by decide)
      have h2 : 18 * Kz * Cα * (k + 1) ≤ 18 * Kz * Cα ^ 2 * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) (Nat.mul_le_mul_left (18 * Kz) hCα_sq)
      exact (by linarith : 12 * Kz * Cα * (k + 1) ≤ 18 * Kz * Cα ^ 2 * (k + 1)).trans
        (Nat.le_add_right _ _)
    exact hle_psi.trans hn
  have hn_e2 :
      Nat.ceil (Real.sqrt (‖eStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1))) - linearStepJ α ≤ n := by
    have hsqrt_le : Nat.ceil (Real.sqrt (‖eStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1))) ≤
        3 * Nat.ceil ‖eStar‖ * (k + 1) := by
      have harg_le : ‖eStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1) ≤
          ((3 * Nat.ceil ‖eStar‖ * (k + 1) : ℕ) : ℝ) := by
        have h3k : (((3 * k + 2 : ℕ) : ℝ) + 1) = 3 * ((k : ℝ) + 1) := by push_cast; ring
        rw [h3k]
        calc ‖eStar‖ * (3 * ((k : ℝ) + 1))
            ≤ (Nat.ceil ‖eStar‖ : ℝ) * (3 * ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
          _ = ((3 * Nat.ceil ‖eStar‖ * (k + 1) : ℕ) : ℝ) := by push_cast; ring
      exact (Nat.ceil_mono (Real.sqrt_le_sqrt harg_le)).trans (ceil_sqrt_nat_le _)
    have hle_psi :
        Nat.ceil (Real.sqrt (‖eStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1))) - linearStepJ α ≤
          linearPsiZeroVar α Kz eStar k := by
      rw [linearStepJ_def, linearPsiZeroVar_def]
      change _ - 2 * Cα ≤
        18 * Kz * Cα ^ 2 * (k + 1) + 3 * Nat.ceil ‖eStar‖ * Cα * (k + 1) - 2 * Cα
      refine Nat.sub_le_sub_right (hsqrt_le.trans ?_) (2 * Cα)
      have hterm : 3 * Nat.ceil ‖eStar‖ * (k + 1) ≤ 3 * Nat.ceil ‖eStar‖ * Cα * (k + 1) := by
        simpa only [mul_one] using
          Nat.mul_le_mul_right (k + 1) (Nat.mul_le_mul_left (3 * Nat.ceil ‖eStar‖) hCα1)
      exact hterm.trans (Nat.le_add_left _ _)
    exact hle_psi.trans hn
  have h1 : 2 * (Kz : ℝ) * linearAlphaSeq α n ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have hα_le := (isH3Alpha_iff.mp (isH3Alpha_linearAlphaSeq hα)) (6 * Kz * (k + 1) - 1) n hn_α3
    rw [abs_of_pos (linearAlphaSeq_pos hα n)] at hα_le
    have hpos_idx : 1 ≤ 6 * Kz * (k + 1) := by nlinarith [Nat.le_add_left 1 k]
    have hden : (((6 * Kz * (k + 1) - 1 : ℕ) : ℝ) + 1) = 6 * (Kz : ℝ) * ((k : ℝ) + 1) := by
      have hcast : (((6 * Kz * (k + 1) - 1) + 1 : ℕ) : ℝ) = ((6 * Kz * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hpos_idx
      push_cast at hcast ⊢; exact hcast
    rw [hden] at hα_le
    have hKz_pos_r : (0 : ℝ) < (Kz : ℝ) := by exact_mod_cast hKz_pos
    calc 2 * (Kz : ℝ) * linearAlphaSeq α n
        ≤ 2 * (Kz : ℝ) * (1 / (6 * (Kz : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hα_le (by positivity)
      _ = 1 / (3 * ((k : ℝ) + 1)) := by field_simp; ring
  have h2 : ‖y (n + 1) - y n‖ ≤ 1 / (3 * ((k : ℝ) + 1)) := by
    have hphi := (isRateOfAsymptoticRegularity_norm_iff.mp
      (isRateOfAsymptoticRegularity_vameIter_linearVar hA hα hf eStar x hz hKz_pos hKz))
      (3 * k + 2) n hn_phi
    rw [norm_sub_rev] at hphi
    exact hphi.trans_eq (by push_cast; congr 1; ring)
  have h3 : ‖linearErrorSeq α eStar n‖ ≤ 1 / (3 * ((k : ℝ) + 1)) :=
    ((isH2Error_iff.mp (isH2Error_linearErrorSeq hα eStar)) (3 * k + 2) n hn_e2).trans_eq
      (by push_cast; congr 1; ring)
  have hsucc := norm_resolvent_vameIter_sub_succ_le A f (linearAlphaSeq_mem_Icc hα)
    (lamSeq := linearLambdaSeq α) (linearErrorSeq α eStar) x n
  have happ := (norm_resolvent_vameIter_sub_self_and_apply_le_of_vameBoundSeq_le hA hα hf
    (linearAlphaSeq_mem_Icc hα) (linearLambdaSeq_pos hα)
    (linearErrorSeq α eStar) x hz hbound n n).2
  have htri : ‖y n - resolvent A (linearLambdaSeq α n) (y n)‖ ≤
      ‖resolvent A (linearLambdaSeq α n) (y n) - y (n + 1)‖ + ‖y (n + 1) - y n‖ := by
    rw [norm_sub_rev (y n)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hres_succ : ‖resolvent A (linearLambdaSeq α n) (y n) - y (n + 1)‖ ≤
      2 * (Kz : ℝ) * linearAlphaSeq α n + ‖linearErrorSeq α eStar n‖ := by
    have hmul := mul_le_mul_of_nonneg_left happ (linearAlphaSeq_mem_Icc hα n).1
    dsimp only [y] at htri ⊢; linarith
  calc ‖y n - resolvent A (linearLambdaSeq α n) (y n)‖
      ≤ 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) := by linarith
    _ = 1 / ((k : ℝ) + 1) := by field_simp; ring

/-- For every $m \in \mathbb{N}$, `linearThetaZeroVar α Kz eStar` is a linear rate of
$J^A_{\lambda_m}$-asymptotic regularity of the VAMe iteration with `linearAlphaSeq α`,
`linearLambdaSeq α`, and `linearErrorSeq α eStar`. -/
theorem isRateOfMapAsymptoticRegularity_vameIter_linearVar {A : X → Set X}
    (hA : IsMAccretive A) {f : X → X} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hf : ∀ u v : X, ‖f u - f v‖ ≤ α * ‖u - v‖) (eStar x : X) {z : X} (hz : z ∈ zeroSet A)
    {Kz : ℕ} (hKz_pos : 1 ≤ Kz)
    (hKz : max ‖x - z‖ (‖f z - z‖ / (1 - α)) +
      (Nat.ceil (‖eStar‖ / ((linearStepJ α : ℝ) - 1)) : ℝ) ≤ (Kz : ℝ))
    (m : ℕ) :
    IsRateOfMapAsymptoticRegularity (resolvent A (linearLambdaSeq α m))
      (vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x)
      (linearThetaZeroVar α Kz eStar) := by
  rw [isRateOfMapAsymptoticRegularity_norm_iff]
  intro k n hn
  set y : ℕ → X := vameIter A f (linearAlphaSeq α) (linearLambdaSeq α) (linearErrorSeq α eStar) x
  have hn_psi : linearPsiZeroVar α Kz eStar (2 * k + 1) ≤ n := by rwa [← linearThetaZeroVar_eq]
  have hfam := (isRateOfFamilyAsymptoticRegularity_norm_iff.mp
    (isRateOfFamilyAsymptoticRegularity_vameIter_linearVar hA hα hf eStar x hz hKz_pos hKz))
    (2 * k + 1) n hn_psi
  have hpert := hA.norm_resolvent_sub_resolvent_le
    (linearLambdaSeq_pos hα n) (linearLambdaSeq_pos hα m) (y n)
  have htri : ‖y n - resolvent A (linearLambdaSeq α m) (y n)‖ ≤
      ‖resolvent A (linearLambdaSeq α m) (y n) - resolvent A (linearLambdaSeq α n) (y n)‖ +
        ‖y n - resolvent A (linearLambdaSeq α n) (y n)‖ := by
    rw [norm_sub_rev (y n) (resolvent A (linearLambdaSeq α m) (y n)),
      norm_sub_rev (y n) (resolvent A (linearLambdaSeq α n) (y n))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hstep : ‖y n - resolvent A (linearLambdaSeq α m) (y n)‖ ≤
      (|1 - linearLambdaSeq α m / linearLambdaSeq α n| + 1) *
        ‖y n - resolvent A (linearLambdaSeq α n) (y n)‖ := by
    rw [norm_sub_rev (resolvent A (linearLambdaSeq α n) (y n)) (y n)] at hpert; linarith
  have hfactor_le : |1 - linearLambdaSeq α m / linearLambdaSeq α n| + 1 ≤ 2 := by
    have hm_ioc := linearLambdaSeq_mem_Ioc hα m
    have hn_ioc := linearLambdaSeq_mem_Ioc hα n
    have hn_pos : 0 < linearLambdaSeq α n := zero_lt_one.trans hn_ioc.1
    have hdiv_pos : 0 < linearLambdaSeq α m / linearLambdaSeq α n :=
      div_pos (zero_lt_one.trans hm_ioc.1) hn_pos
    have hdiv_le_two : linearLambdaSeq α m / linearLambdaSeq α n ≤ 2 :=
      (div_le_iff₀ hn_pos).mpr (by linarith [hm_ioc.2, hn_ioc.1])
    rcases le_or_gt (linearLambdaSeq α m / linearLambdaSeq α n) 1 with hle1 | hgt1
    · rw [abs_of_nonneg (sub_nonneg.mpr hle1)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hgt1)]; linarith
  calc ‖y n - resolvent A (linearLambdaSeq α m) (y n)‖
      ≤ 2 * ‖y n - resolvent A (linearLambdaSeq α n) (y n)‖ :=
        hstep.trans (mul_le_mul_of_nonneg_right hfactor_le (norm_nonneg _))
    _ ≤ 2 * (1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left hfam (by norm_num)
    _ = 1 / ((k : ℝ) + 1) := by push_cast; field_simp; ring

end VariableExampleRates

/-! ### 4. Infinite-Dimensional Non-Hilbert Banach Joint Non-Vacuity Witness (`ℓ¹(ℕ)`) -/

section LpOneJointWitness

/-- Joint non-vacuity witness on the infinite-dimensional non-Hilbert Banach sequence space
$L_1 = \ell^1(\mathbb{N}) = \mathrm{lp}(\lambda \_ : \mathbb{N} \mapsto \mathbb{R})\; 1$:
1. $L_1$ is complete, infinite-dimensional over $\mathbb{R}$, and violates the Jordan--von Neumann
   parallelogram law;
2. the nonlinear operator $A(x) = \{x - \|x\|_{\ell^1} e_0\}$ is $m$-accretive with multiple
   distinct zeros $0 \ne e_0$ in $\mathrm{zer} A$;
3. $f(x) = \frac{1}{2} x + \frac{1}{2} e_1$ is a nontrivial $\frac{1}{2}$-contraction with
   $f(0) \ne 0$;
4. starting from the nonzero initial point $x_0 = e_0 + e_1$ with nonzero error direction
   $e^* = e_1$, the VAMe iteration with `linearAlphaSeq (1 / 2)`, `linearLambdaSeq (1 / 2)`, and
   `linearErrorSeq (1 / 2) e₁` simultaneously satisfies explicit linear rates of asymptotic
   regularity (`linearPhiZeroVar`), $(J^A_{\lambda_n})$-asymptotic regularity
   (`linearPsiZeroVar`), and $J^A_{\lambda_m}$-asymptotic regularity (`linearThetaZeroVar`) at
   $K_z = 3$; and
5. concrete parameter sequences on $L_1$ simultaneously inhabit all ten quantitative hypotheses
   `(H1α_n)`--`(H3α_n)`, `(H1λ_n)`, `(H1λ_n^*)`, `(H2λ_n)`--`(H3λ_n)`, and `(H1e_n)`--`(H3e_n)`. -/
theorem lp_one_vame_joint_nonvacuity_witness :
    let L₁ := lp (fun _ : ℕ ↦ ℝ) 1
    let e₀ : L₁ := lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)
    let e₁ : L₁ := lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)
    let A : L₁ → Set L₁ := ofFun (fun x : L₁ ↦ x - ‖x‖ • e₀)
    let f : L₁ → L₁ := fun x : L₁ ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • e₁
    let x₀ : L₁ := e₀ + e₁
    CompleteSpace L₁ ∧ ¬ FiniteDimensional ℝ L₁ ∧
      (∃ u v : L₁, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ∧
      IsMAccretive A ∧ (0 : L₁) ≠ e₀ ∧ (0 : L₁) ∈ zeroSet A ∧ e₀ ∈ zeroSet A ∧
      f 0 ≠ 0 ∧ (∀ u v : L₁, ‖f u - f v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖) ∧
      IsRateOfAsymptoticRegularity
        (vameIter A f (linearAlphaSeq (1 / 2)) (linearLambdaSeq (1 / 2))
          (linearErrorSeq (1 / 2) e₁) x₀)
        (linearPhiZeroVar (1 / 2) 3 e₁) ∧
      IsRateOfFamilyAsymptoticRegularity
        (fun n ↦ resolvent A (linearLambdaSeq (1 / 2) n))
        (vameIter A f (linearAlphaSeq (1 / 2)) (linearLambdaSeq (1 / 2))
          (linearErrorSeq (1 / 2) e₁) x₀)
        (linearPsiZeroVar (1 / 2) 3 e₁) ∧
      (∀ m : ℕ, IsRateOfMapAsymptoticRegularity
        (resolvent A (linearLambdaSeq (1 / 2) m))
        (vameIter A f (linearAlphaSeq (1 / 2)) (linearLambdaSeq (1 / 2))
          (linearErrorSeq (1 / 2) e₁) x₀)
        (linearThetaZeroVar (1 / 2) 3 e₁)) ∧
      (∃ αSeq lamSeq : ℕ → ℝ, ∃ eSeq : ℕ → L₁,
        ∃ σ₁ σ₂ σ₃ γ₁ γ₁Star γ₃ θ₁ θ₂ : ℕ → ℕ, ∃ Λ NΛ E : ℕ,
          (∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n, 0 < lamSeq n) ∧ (∀ n, eSeq n ≠ 0) ∧
          IsH1Alpha αSeq σ₁ ∧ IsH2Alpha αSeq σ₂ ∧ IsH3Alpha αSeq σ₃ ∧
          IsH1Lambda lamSeq γ₁ ∧ IsH1StarLambda lamSeq γ₁Star ∧
          IsH2Lambda lamSeq Λ NΛ ∧ IsH3Lambda lamSeq γ₃ ∧
          IsH1Error eSeq θ₁ ∧ IsH2Error eSeq θ₂ ∧ IsH3Error eSeq E) := by
  intro L₁ e₀ e₁ A f x₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single zero_lt_one]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single zero_lt_one]
  have he₀_ne : (0 : L₁) ≠ e₀ := fun h0 ↦ by
    have hnorm : ‖e₀‖ = 0 := by rw [← h0, norm_zero]
    linarith
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hnorm : ‖e₁‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hS_lip : LipschitzWith 1 (fun x : L₁ ↦ ‖x‖ • e₀) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le x y
  have hA : IsMAccretive A := isMAccretive_ofFun_sub_of_lipschitzWith_one hS_lip
  have hz₀ : (0 : L₁) ∈ zeroSet A := by
    dsimp [A]; rw [zeroSet_ofFun_sub_eq_fixedPoints, Function.mem_fixedPoints_iff]; simp
  have hze₀ : e₀ ∈ zeroSet A := by
    dsimp [A]; rw [zeroSet_ofFun_sub_eq_fixedPoints, Function.mem_fixedPoints_iff]; simp [he₀_norm]
  have hf0_ne : f 0 ≠ 0 := fun h0 ↦ by
    have hnorm : ‖f 0‖ = 0 := by rw [h0, norm_zero]
    have hf0_norm : ‖f 0‖ = 1 / 2 := by
      dsimp [f]; rw [smul_zero, zero_add, norm_smul, he₁_norm, mul_one]; norm_num
    linarith
  have hf_contr : ∀ u v : L₁, ‖f u - f v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := fun u v ↦ by
    have hsub : f u - f v = (1 / 2 : ℝ) • (u - v) := by dsimp [f]; rw [smul_sub]; abel
    rw [hsub, norm_smul]; norm_num
  have hα_half : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have hJ_half : linearStepJ (1 / 2 : ℝ) = 4 := by
    rw [linearStepJ_def]
    have hdiv : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hdiv, Nat.ceil_natCast]
  have hKz_bound :
      max ‖x₀ - e₀‖ (‖f e₀ - e₀‖ / (1 - (1 / 2 : ℝ))) +
        (Nat.ceil (‖e₁‖ / ((linearStepJ (1 / 2 : ℝ) : ℝ) - 1)) : ℝ) ≤ (3 : ℝ) := by
    have hx₀_sub : ‖x₀ - e₀‖ = 1 := by dsimp [x₀]; rw [add_sub_cancel_left, he₁_norm]
    have hfe₀_le : ‖f e₀ - e₀‖ ≤ 1 := by
      have hfe₀_eq : f e₀ - e₀ = (-1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ := by
        dsimp [f]; simp only [sub_eq_add_neg]; module
      rw [hfe₀_eq]
      calc ‖(-1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁‖
          ≤ ‖(-1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₁‖ := norm_add_le _ _
        _ = 1 := by rw [norm_smul, norm_smul, he₀_norm, he₁_norm]; norm_num
    have hmax_le : max ‖x₀ - e₀‖ (‖f e₀ - e₀‖ / (1 - (1 / 2 : ℝ))) ≤ 2 := by
      rw [hx₀_sub]
      refine max_le (by norm_num) ?_
      have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hsub, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hceil_eq : Nat.ceil (‖e₁‖ / ((linearStepJ (1 / 2 : ℝ) : ℝ) - 1)) = 1 := by
      rw [he₁_norm, hJ_half]
      exact le_antisymm (by rw [Nat.ceil_le]; norm_num) (Nat.one_le_ceil_iff.mpr (by norm_num))
    rw [hceil_eq, Nat.cast_one]; linarith
  have hKz_pos : 1 ≤ (3 : ℕ) := by decide
  obtain ⟨hα_mem, hlam_pos, hα1, hα2, hα3, hlam2, hlam3, hlam1, hlam1s,
    ⟨θ₁, θ₂, E, he1, he2, he3⟩⟩ :=
      parameter_hypotheses_joint_witness (X := L₁) (v := e₁) he₁_norm.le
  exact ⟨inferInstance, not_finiteDimensional_lp_one_nat, not_parallelogram_law_lp_one_nat,
    hA, he₀_ne, hz₀, hze₀, hf0_ne, hf_contr,
    isRateOfAsymptoticRegularity_vameIter_linearVar hA hα_half hf_contr e₁ x₀ hze₀ hKz_pos
      hKz_bound,
    isRateOfFamilyAsymptoticRegularity_vameIter_linearVar hA hα_half hf_contr e₁ x₀ hze₀ hKz_pos
      hKz_bound,
    isRateOfMapAsymptoticRegularity_vameIter_linearVar hA hα_half hf_contr e₁ x₀ hze₀ hKz_pos
      hKz_bound,
    ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun n ↦ 1 + 1 / ((n : ℝ) + 1),
      fun n ↦ ((1 / 2 : ℝ) ^ (n + 1)) • e₁,
      fun n ↦ 4 ^ n - 1, id, id, id, id, id, θ₁, θ₂, 1, 0, E,
      hα_mem, hlam_pos, fun n ↦ smul_ne_zero (pow_ne_zero (n + 1) (by norm_num)) he₁_ne,
      hα1, hα2, hα3, hlam1, hlam1s, hlam2, hlam3, he1, he2, he3⟩⟩

end LpOneJointWitness

end Papers.arxiv_2402_17947
