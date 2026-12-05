module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15851.CharFun
public import Papers.arxiv_2412_15851.FirstMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second Moments, Variance Recurrences, and Uniform State-Pair Closeness

Second-moment and conditional-variance analysis for Bartosz Sobolewski, *On the behavior of binary
block-counting functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2412.15851».blockVar`, `Papers.«arxiv-2412.15851».condSecondMoment`,
  `Papers.«arxiv-2412.15851».condVar`, `Papers.«arxiv-2412.15851».condSecondMomentVec`
- `Papers.«arxiv-2412.15851».varForcingVec`, `Papers.«arxiv-2412.15851».varForcingScalar`,
  `Papers.«arxiv-2412.15851».condSecondMomentVec_two_mul`,
  `Papers.«arxiv-2412.15851».condSecondMomentVec_two_mul_add_one`,
  `Papers.«arxiv-2412.15851».condVar_recurrence`, `Papers.«arxiv-2412.15851».blockVar_two_mul`,
  `Papers.«arxiv-2412.15851».blockVar_two_mul_add_one`
- `Papers.«arxiv-2412.15851».two_pow_mul_varForcingScalar_of_mod_ne_zero`,
  `Papers.«arxiv-2412.15851».abs_blockVar_succ_sub_le`,
  `Papers.«arxiv-2412.15851».abs_condSecondMoment_sub_blockVar_le`

## Source correspondence
`Block_counting.tex` (`arXiv:2412.15851v1`): Sections 1 & 7
(`179–181, 2149–2150`: `blockVar`, `condVar`, `condVar_recurrence`) and Section 6 (`1538–1918`).
-/

@[expose] public section
namespace Papers.arxiv_2412_15851
open scoped Matrix

/-! ### 1. Second moments `v^w_t`, `v^w_{t, j}`, conditional variance `u^w_{t, j}`, and vectors -/
/-- Variance `v^w_t = ∑_{k ∈ ℤ} k^2 δ^w_t(k)` of the difference distribution `δ^w_t`. -/
noncomputable def blockVar (w : List Bool) (t : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) ^ 2 * blockDiffDensity w t k
theorem blockVar_def (w : List Bool) (t : ℕ) :
    blockVar w t = ∑' k : ℤ, (k : ℝ) ^ 2 * blockDiffDensity w t k := rfl
/-- Residue-conditioned second moment `v^w_{t, j} = ∑_{k ∈ ℤ} k^2 δ^w_{t, j}(k)`. -/
noncomputable def condSecondMoment (w : List Bool) (t j : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) ^ 2 * condBlockDiffDensity w t j k
theorem condSecondMoment_def (w : List Bool) (t j : ℕ) :
    condSecondMoment w t j = ∑' k : ℤ, (k : ℝ) ^ 2 * condBlockDiffDensity w t j k := rfl
/-- Conditional variance `u^w_{t, j} = v^w_{t, j} - (m^w_{t, j})^2` of `δ^w_{t, j}`. -/
noncomputable def condVar (w : List Bool) (t j : ℕ) : ℝ :=
  condSecondMoment w t j - condMean w t j ^ 2
theorem condVar_def (w : List Bool) (t j : ℕ) :
    condVar w t j = condSecondMoment w t j - condMean w t j ^ 2 := rfl
/-- Column state vector `V^w_t = [v^w_{t, 0}, …, v^w_{t, 2^{|w|-1}-1}]^T` on `StateIdx w`. -/
noncomputable def condSecondMomentVec (w : List Bool) (t : ℕ) : StateIdx w → ℝ :=
  fun j ↦ condSecondMoment w t j.1
theorem condSecondMomentVec_def (w : List Bool) (t : ℕ) :
    condSecondMomentVec w t = fun j ↦ condSecondMoment w t j.1 := rfl
@[simp, grind =] theorem condSecondMomentVec_apply (w : List Bool) (t : ℕ) (j : StateIdx w) :
    condSecondMomentVec w t j = condSecondMoment w t j.1 := rfl
/-- First-derivative moment identity `(γ^w_{t, j})'(0) = i m^w_{t, j}` when `2 ≤ |w|`. -/
theorem deriv_condCharFun_zero_eq_I_mul_condMean {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    deriv (condCharFun w t j) 0 = Complex.I * (condMean w t j : ℂ) := deriv_condCharFun_zero hw t j
/-- Second-derivative moment identity `(γ^w_{t, j})''(0) = -v^w_{t, j}` when `2 ≤ |w|`. -/
theorem deriv_deriv_condCharFun_zero_eq_neg_condSecondMoment {w : List Bool} (hw : 2 ≤ w.length)
    (t j : ℕ) : deriv (deriv (condCharFun w t j)) 0 = -(condSecondMoment w t j : ℂ) :=
  deriv_deriv_condCharFun_zero hw t j
/-- Second-derivative variance identity `(γ^w_t)''(0) = -v^w_t` when `2 ≤ |w|`. -/
theorem deriv_deriv_charFun_zero_eq_neg_blockVar {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    deriv (deriv (charFun w t)) 0 = -(blockVar w t : ℂ) := deriv_deriv_charFun_zero hw t
/-- Periodicity of `condSecondMoment w t j` in the residue index `j` modulo `2 ^ (|w| - 1)`. -/
theorem condSecondMoment_periodic_j (w : List Bool) (t j : ℕ) :
    condSecondMoment w t (j + 2 ^ (w.length - 1)) = condSecondMoment w t j := by
  simp_rw [condSecondMoment_def, condBlockDiffDensity_periodic_j]
private lemma condSecondMoment_mod_j (w : List Bool) (t j : ℕ) :
    condSecondMoment w t j = condSecondMoment w t (j % 2 ^ (w.length - 1)) :=
  (Function.Periodic.map_mod_nat (condSecondMoment_periodic_j w t) j).symm
/-- Periodicity of `condVar w t j` in the residue index `j` modulo `2 ^ (|w| - 1)`. -/
theorem condVar_periodic_j (w : List Bool) (t j : ℕ) :
    condVar w t (j + 2 ^ (w.length - 1)) = condVar w t j := by
  rw [condVar_def, condVar_def, condSecondMoment_periodic_j, condMean_periodic_j]
/-- Averaging `condSecondMoment w t j` over `0 ≤ j < 2 ^ (|w| - 1)` recovers `blockVar w t`. -/
theorem blockVar_eq_sum_condSecondMoment {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar w t = (1 / (2 : ℝ) ^ (w.length - 1)) *
      ∑ j ∈ Finset.range (2 ^ (w.length - 1)), condSecondMoment w t j := by
  have hsum := (hasSum_sum (s := Finset.range (2 ^ (w.length - 1))) fun j _ ↦
    (summable_pow_mul_condBlockDiffDensity hw t j 2).hasSum).mul_left (1 / (2 : ℝ) ^ (w.length - 1))
  have hcongr : (fun k : ℤ ↦ (k : ℝ) ^ 2 * blockDiffDensity w t k) = fun k : ℤ ↦
      (1 / (2 : ℝ) ^ (w.length - 1)) * ∑ j ∈ Finset.range (2 ^ (w.length - 1)),
        (k : ℝ) ^ 2 * condBlockDiffDensity w t j k := by
    ext k; rw [blockDiffDensity_eq_sum_condBlockDiffDensity hw t k, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [blockVar_def, hcongr]; simpa [condSecondMoment_def] using hsum.tsum_eq
/-- Averaging `condSecondMomentVec w t` over `StateIdx w` recovers `blockVar w t`. -/
theorem blockVar_eq_sum_condSecondMomentVec {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar w t =
      (1 / (2 : ℝ) ^ (w.length - 1)) * ∑ j : StateIdx w, condSecondMomentVec w t j := by
  rw [blockVar_eq_sum_condSecondMoment hw t,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ condSecondMoment w t j)]; rfl
/-- Nonnegativity `0 ≤ v^w_t` for every binary word `w` and shift `t`. -/
theorem blockVar_nonneg (w : List Bool) (t : ℕ) : 0 ≤ blockVar w t :=
  tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (blockDiffDensity_nonneg w t k)
/-- Nonnegativity `0 ≤ v^w_{t, j}` for every binary word `w`, shift `t`, and residue `j`. -/
theorem condSecondMoment_nonneg (w : List Bool) (t j : ℕ) : 0 ≤ condSecondMoment w t j :=
  tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (condBlockDiffDensity_nonneg w t j k)
/-- Centered variance formula `u^w_{t, j} = ∑_k (k - m^w_{t, j})^2 δ^w_{t, j}(k)` (`2 ≤ |w|`). -/
theorem condVar_eq_tsum_centered_sq {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condVar w t j = ∑' k : ℤ, ((k : ℝ) - condMean w t j) ^ 2 * condBlockDiffDensity w t j k := by
  set m := condMean w t j
  have h2 : HasSum (fun k : ℤ ↦ (k : ℝ) ^ 2 * condBlockDiffDensity w t j k)
      (condSecondMoment w t j) := (summable_pow_mul_condBlockDiffDensity hw t j 2).hasSum
  have h1 : HasSum (fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j k) m :=
    (by simpa using summable_pow_mul_condBlockDiffDensity hw t j 1 :
      Summable (fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j k)).hasSum
  have htot := (((h2.sub (h1.mul_left (2 * m))).add
    ((hasSum_condBlockDiffDensity hw t j).mul_left (m ^ 2)))).congr_fun
      (g := fun k : ℤ ↦ ((k : ℝ) - m) ^ 2 * condBlockDiffDensity w t j k) fun _ ↦ by ring
  rw [condVar_def, htot.tsum_eq]; dsimp [m]; ring
/-- Nonnegativity `0 ≤ u^w_{t, j}` of the conditional variance when `2 ≤ |w|`. -/
theorem condVar_nonneg {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) : 0 ≤ condVar w t j := by
  rw [condVar_eq_tsum_centered_sq hw t j]
  exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (condBlockDiffDensity_nonneg w t j k)
/-- Upper bound `u^w_{t, j} ≤ v^w_{t, j}` for all `w`, `t`, and `j`. -/
theorem condVar_le_condSecondMoment (w : List Bool) (t j : ℕ) :
    condVar w t j ≤ condSecondMoment w t j := by
  rw [condVar_def]; linarith [sq_nonneg (condMean w t j)]
/-- At `t = 0`, the variance `blockVar w 0` vanishes. -/
theorem blockVar_zero (w : List Bool) : blockVar w 0 = 0 := by
  rw [blockVar_def]; convert tsum_zero with k
  rw [blockDiffDensity_zero]; split_ifs with hk <;> simp [hk]
/-- At `t = 0`, every residue-conditioned second moment `condSecondMoment w 0 j` vanishes. -/
theorem condSecondMoment_zero (w : List Bool) (j : ℕ) : condSecondMoment w 0 j = 0 := by
  rw [condSecondMoment_def]; convert tsum_zero with k
  rw [condBlockDiffDensity_zero]; split_ifs with hk <;> simp [hk]
/-- At `t = 0`, the second-moment state vector `condSecondMomentVec w 0` is zero. -/
theorem condSecondMomentVec_zero (w : List Bool) : condSecondMomentVec w 0 = 0 := by
  ext j; simp [condSecondMoment_zero]
/-- At `t = 0`, every conditional variance `condVar w 0 j` vanishes. -/
theorem condVar_zero (w : List Bool) (j : ℕ) : condVar w 0 j = 0 := by
  rw [condVar_def, condSecondMoment_zero, condMean_zero]; norm_num
/-- Bitwise-complement invariance `v^{\overline{w}}_t = v^w_t` of the variance when `2 ≤ |w|`. -/
theorem blockVar_bitCompl {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar (List.bitCompl w) t = blockVar w t := by
  rw [blockVar_def, blockVar_def]; simp_rw [blockDiffDensity_bitCompl hw t]
  rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun k ↦ by simp [Equiv.neg_apply]

/-! ### 2. Forcing terms `Q^w_t` and `q^w_t`, matrix recurrences, and variance recurrences -/
/-- Forcing vector `Q^w_t` in the parity recurrences for `condSecondMomentVec w t`. -/
noncomputable def varForcingVec (w : List Bool) (t : ℕ) : StateIdx w → ℝ := fun j ↦
  if t % 2 = 0 then
    ((-2 * Complex.I) * ∑ k : StateIdx w,
        deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0 * (condMeanVec w (t / 2) k : ℂ) -
      ∑ k : StateIdx w, deriv (deriv (fun θ : ℝ ↦ charMatA w t θ j k)) 0).re
  else
    ((-2 * Complex.I) * ∑ k : StateIdx w,
        (deriv (fun θ : ℝ ↦ charMatB w t θ j k) 0 * (condMeanVec w (t / 2) k : ℂ) +
          deriv (fun θ : ℝ ↦ charMatC w t θ j k) 0 * (condMeanVec w (t / 2 + 1) k : ℂ)) -
      ∑ k : StateIdx w, deriv (deriv (fun θ : ℝ ↦ charMatA w t θ j k)) 0).re
theorem varForcingVec_def (w : List Bool) (t : ℕ) : varForcingVec w t = fun j ↦
    if t % 2 = 0 then
      ((-2 * Complex.I) * ∑ k : StateIdx w,
          deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0 * (condMeanVec w (t / 2) k : ℂ) -
        ∑ k : StateIdx w, deriv (deriv (fun θ : ℝ ↦ charMatA w t θ j k)) 0).re
    else
      ((-2 * Complex.I) * ∑ k : StateIdx w,
          (deriv (fun θ : ℝ ↦ charMatB w t θ j k) 0 * (condMeanVec w (t / 2) k : ℂ) +
            deriv (fun θ : ℝ ↦ charMatC w t θ j k) 0 * (condMeanVec w (t / 2 + 1) k : ℂ)) -
        ∑ k : StateIdx w, deriv (deriv (fun θ : ℝ ↦ charMatA w t θ j k)) 0).re := rfl
/-- Scalar forcing term `q^w_t = 2^{-(|w| - 1)} 1^T Q^w_t` in the recurrence for `blockVar`. -/
noncomputable def varForcingScalar (w : List Bool) (t : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (w.length - 1)) * ∑ j : StateIdx w, varForcingVec w t j
theorem varForcingScalar_def (w : List Bool) (t : ℕ) : varForcingScalar w t =
    (1 / (2 : ℝ) ^ (w.length - 1)) * ∑ j : StateIdx w, varForcingVec w t j := rfl
private lemma hasDerivAt_half_mul_expI (c θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℂ) * expI (c * x))
      (((1 / 2 : ℂ) * (Complex.I * (c : ℂ))) * expI (c * θ)) θ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * ((c * x : ℝ) : ℂ)) (Complex.I * (c : ℂ)) θ := by
    simpa using (((hasDerivAt_id θ).const_mul c).ofReal_comp).const_mul Complex.I
  simpa only [mul_assoc] using (show HasDerivAt (fun x : ℝ ↦ expI (c * x))
    (Complex.I * (c : ℂ) * expI (c * θ)) θ by
    simpa only [← expI_def, mul_comm (expI (c * θ))] using hlin.cexp).const_mul (1 / 2 : ℂ)
private lemma deriv_half_mul_expI_zero (c : ℝ) :
    deriv (fun θ : ℝ ↦ (1 / 2 : ℂ) * expI (c * θ)) 0 = (1 / 2 : ℂ) * (Complex.I * (c : ℂ)) := by
  simpa using (hasDerivAt_half_mul_expI c 0).deriv
private lemma deriv_deriv_half_mul_expI_zero (c : ℝ) :
    deriv (deriv (fun θ : ℝ ↦ (1 / 2 : ℂ) * expI (c * θ))) 0 = -((1 / 2 : ℂ) * (c : ℂ) ^ 2) := by
  have hexp : HasDerivAt (fun x : ℝ ↦ expI (c * x)) (Complex.I * (c : ℂ)) 0 := by
    simpa using hasDerivAt_half_mul_expI c 0 |>.const_mul 2
  rw [show deriv (fun θ : ℝ ↦ (1 / 2 : ℂ) * expI (c * θ)) =
      fun θ : ℝ ↦ ((1 / 2 : ℂ) * (Complex.I * (c : ℂ))) * expI (c * θ) from
      funext fun θ ↦ (hasDerivAt_half_mul_expI c θ).deriv,
    (hexp.const_mul ((1 / 2 : ℂ) * (Complex.I * (c : ℂ)))).deriv]
  linear_combination ((1 / 2 : ℂ) * (c : ℂ) ^ 2) * Complex.I_mul_I
private lemma sum_stateIdx_row_pair {w : List Bool} (hw : 2 ≤ w.length) (j : StateIdx w)
    {M : Type*} [AddCommMonoid M] (f : StateIdx w → M)
    (h0 : ∀ k : StateIdx w, k.1 ≠ j.1 / 2 → k.1 ≠ j.1 / 2 + 2 ^ (w.length - 2) → f k = 0) :
    (∑ k : StateIdx w, f k) = f ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩ +
      f ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩ := by
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have hval := congrArg Fin.val h; have := Nat.one_le_two_pow (n := w.length - 2)
    dsimp [k₁, k₂] at hval; omega
  rw [← Finset.sum_subset (Finset.subset_univ {k₁, k₂}), Finset.sum_pair hk_ne]
  intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact h0 k (fun h ↦ hk.1 (Fin.ext h)) (fun h ↦ hk.2 (Fin.ext h))
private lemma neg_two_I_mul_sum_deriv_charMatA {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (v : StateIdx w → ℝ) (j : StateIdx w) :
    (-2 * Complex.I) * (∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0 * (v k : ℂ)) =
      (((stepPhi w t j.1 : ℝ) * v ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩ +
        (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℝ) *
          v ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩ : ℝ) : ℂ) := by
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  rw [sum_stateIdx_row_pair hw j _ fun k h1 h2 ↦ by
      rw [funext fun θ ↦ charMatA_apply_of_ne w t θ j k h1 h2, deriv_const, zero_mul],
    funext fun θ ↦ charMatA_apply_div_two w t θ j k₁ rfl,
    funext fun θ ↦ charMatA_apply_div_two_add w t θ j k₂ rfl, deriv_half_mul_expI_zero,
    deriv_half_mul_expI_zero, Nat.add_comm j.1 (2 ^ (w.length - 1))]; push_cast
  linear_combination -(((stepPhi w t j.1 : ℂ) * (v k₁ : ℂ) +
    (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℂ) * (v k₂ : ℂ))) * Complex.I_mul_I
private lemma sum_deriv_deriv_charMatA {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (j : StateIdx w) : (∑ k : StateIdx w, deriv (deriv (fun θ : ℝ ↦ charMatA w t θ j k)) 0) =
      -(((1 / 2 : ℝ) * ((stepPhi w t j.1 : ℝ) ^ 2 +
        (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [sum_stateIdx_row_pair hw j _ fun k h1 h2 ↦ by
      rw [funext fun θ ↦ charMatA_apply_of_ne w t θ j k h1 h2,
        show deriv (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
        deriv_const],
    funext fun θ ↦ charMatA_apply_div_two w t θ j _ rfl,
    funext fun θ ↦ charMatA_apply_div_two_add w t θ j _ rfl, deriv_deriv_half_mul_expI_zero,
    deriv_deriv_half_mul_expI_zero, Nat.add_comm j.1 (2 ^ (w.length - 1))]; push_cast; ring
/-- Explicit formula for `(Q^w_t)_j` in terms of `stepPhi` and `condMean` when `2 ≤ |w|`. -/
theorem varForcingVec_apply {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (j : StateIdx w) :
    varForcingVec w t j =
      (stepPhi w t j.1 : ℝ) * condMean w (t / 2 + (t * j.1) % 2) (j.1 / 2) +
      (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℝ) *
        condMean w (t / 2 + (t * j.1) % 2) (j.1 / 2 + 2 ^ (w.length - 2)) +
      (1 / 2 : ℝ) *
        ((stepPhi w t j.1 : ℝ) ^ 2 + (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℝ) ^ 2) := by
  rw [varForcingVec_def]; dsimp only
  have hA := neg_two_I_mul_sum_deriv_charMatA hw t (condMeanVec w (t / 2 + (t * j.1) % 2)) j
  rw [sum_deriv_deriv_charMatA hw t j]; split_ifs with ht
  · rw [show (t * j.1) % 2 = 0 by rw [Nat.mul_mod, ht, zero_mul, Nat.zero_mod], add_zero] at hA ⊢
    rw [hA, condMeanVec_apply, condMeanVec_apply, sub_neg_eq_add, ← Complex.ofReal_add,
      Complex.ofReal_re]
  · have hm : (t * j.1) % 2 = j.1 % 2 := by
      rw [Nat.mul_mod, show t % 2 = 1 by omega, one_mul, Nat.mod_mod]
    have hBC : (∑ k : StateIdx w,
          (deriv (fun θ : ℝ ↦ charMatB w t θ j k) 0 * (condMeanVec w (t / 2) k : ℂ) +
            deriv (fun θ : ℝ ↦ charMatC w t θ j k) 0 * (condMeanVec w (t / 2 + 1) k : ℂ))) =
        ∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0 *
          (condMeanVec w (t / 2 + (t * j.1) % 2) k : ℂ) := by
      rw [hm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj
      · have hB : (fun θ : ℝ ↦ charMatB w t θ j k) = fun θ : ℝ ↦ charMatA w t θ j k :=
          funext fun θ ↦ by simp [charMatB_def, hj]
        have hC : (fun θ : ℝ ↦ charMatC w t θ j k) = fun _ : ℝ ↦ 0 :=
          funext fun θ ↦ by simp [charMatC_def, hj]
        rw [hB, hC, deriv_const, zero_mul, add_zero, hj, add_zero]
      · have hB : (fun θ : ℝ ↦ charMatB w t θ j k) = fun _ : ℝ ↦ 0 :=
          funext fun θ ↦ by simp [charMatB_def, hj]
        have hC : (fun θ : ℝ ↦ charMatC w t θ j k) = fun θ : ℝ ↦ charMatA w t θ j k :=
          funext fun θ ↦ by simp [charMatC_def, hj]
        rw [hB, hC, deriv_const, zero_mul, zero_add, hj]
    rw [hBC, hA, condMeanVec_apply, condMeanVec_apply, sub_neg_eq_add, ← Complex.ofReal_add,
      Complex.ofReal_re]
private lemma hasSum_sq_mul_condBlockDiffDensity_sub {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (φ : ℤ) : HasSum (fun k : ℤ ↦ (k : ℝ) ^ 2 * condBlockDiffDensity w t j (k - φ))
      (condSecondMoment w t j + 2 * (φ : ℝ) * condMean w t j + (φ : ℝ) ^ 2) := by
  have h2 : HasSum (fun m : ℤ ↦ (m : ℝ) ^ 2 * condBlockDiffDensity w t j m)
      (condSecondMoment w t j) := (summable_pow_mul_condBlockDiffDensity hw t j 2).hasSum
  have h1 : HasSum (fun m : ℤ ↦ (m : ℝ) * condBlockDiffDensity w t j m) (condMean w t j) :=
    (by simpa using summable_pow_mul_condBlockDiffDensity hw t j 1 :
      Summable (fun m : ℤ ↦ (m : ℝ) * condBlockDiffDensity w t j m)).hasSum
  have h0 : HasSum (fun m : ℤ ↦ (φ : ℝ) ^ 2 * condBlockDiffDensity w t j m) ((φ : ℝ) ^ 2) := by
    simpa using (hasSum_condBlockDiffDensity hw t j).mul_left ((φ : ℝ) ^ 2)
  have hbase := ((h2.add (h1.mul_left (2 * (φ : ℝ)))).add h0).congr_fun
    (g := fun m : ℤ ↦ ((m + φ : ℤ) : ℝ) ^ 2 * condBlockDiffDensity w t j m) fun m ↦ by
      push_cast; ring
  exact ((Equiv.addRight φ).hasSum_iff
    (f := fun k : ℤ ↦ (k : ℝ) ^ 2 * condBlockDiffDensity w t j (k - φ))).mp
    (hbase.congr_fun fun m ↦ by dsimp [Function.comp_apply]; rw [add_sub_cancel_right])
/-- Scalar parity recurrence for `condSecondMoment w t j` when `2 ≤ |w|`. -/
theorem condSecondMoment_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condSecondMoment w t j =
      (1 / 2 : ℝ) * condSecondMoment w (t / 2 + (t * j) % 2) (j / 2) +
      (1 / 2 : ℝ) * condSecondMoment w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2)) +
      (stepPhi w t j : ℝ) * condMean w (t / 2 + (t * j) % 2) (j / 2) +
      (stepPhi w t (2 ^ (w.length - 1) + j) : ℝ) *
        condMean w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2)) +
      (1 / 2 : ℝ) *
        ((stepPhi w t j : ℝ) ^ 2 + (stepPhi w t (2 ^ (w.length - 1) + j) : ℝ) ^ 2) := by
  set t' := t / 2 + (t * j) % 2
  have h₀ := (hasSum_sq_mul_condBlockDiffDensity_sub hw t' (j / 2) (stepPhi w t j)).mul_left (1 / 2)
  have h₁ := (hasSum_sq_mul_condBlockDiffDensity_sub hw t' (j / 2 + 2 ^ (w.length - 2))
    (stepPhi w t (2 ^ (w.length - 1) + j))).mul_left (1 / 2)
  have htot : HasSum (fun k : ℤ ↦ (k : ℝ) ^ 2 * condBlockDiffDensity w t j k) _ :=
    (h₀.add h₁).congr_fun fun k ↦ by
      rw [condBlockDiffDensity_recurrence hw t j k]; dsimp only [t']; ring
  rw [condSecondMoment_def, htot.tsum_eq]; ring
private lemma realMatA_mulVec_apply {w : List Bool} (hw : 2 ≤ w.length) (v : StateIdx w → ℝ)
    (j : StateIdx w) : (realMatA w *ᵥ v) j =
      (1 / 2 : ℝ) * v ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩ +
        (1 / 2 : ℝ) * v ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩ := by
  rw [Matrix.mulVec, dotProduct, sum_stateIdx_row_pair hw j _ fun k h1 h2 ↦ by
    simp [realMatA_def, h1, h2]]; simp [realMatA_def]
private lemma realMatB_mulVec_apply (w : List Bool) (v : StateIdx w → ℝ) (j : StateIdx w) :
    (realMatB w *ᵥ v) j = if j.1 % 2 = 0 then (realMatA w *ᵥ v) j else 0 := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  split_ifs with hj <;> simp [realMatB_def, hj]
private lemma realMatC_mulVec_apply (w : List Bool) (v : StateIdx w → ℝ) (j : StateIdx w) :
    (realMatC w *ᵥ v) j = if j.1 % 2 = 1 then (realMatA w *ᵥ v) j else 0 := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  split_ifs with hj <;> simp [realMatC_def, hj]
/-- Even-step matrix recurrence `V^w_{2t} = A V^w_t + Q^w_{2t}` when `2 ≤ |w|`. -/
theorem condSecondMomentVec_two_mul {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    condSecondMomentVec w (2 * t) =
      realMatA w *ᵥ condSecondMomentVec w t + varForcingVec w (2 * t) := by
  ext j; rw [Pi.add_apply, condSecondMomentVec_apply, realMatA_mulVec_apply hw,
    varForcingVec_apply hw, condSecondMomentVec_apply, condSecondMomentVec_apply,
    condSecondMoment_recurrence hw (2 * t), show (2 * t) / 2 = t by omega,
    show (2 * t * j.1) % 2 = 0 by rw [mul_assoc]; omega, add_zero]; ring
/-- Odd-step matrix recurrence `V^w_{2t+1} = B V^w_t + C V^w_{t+1} + Q^w_{2t+1}` (`2 ≤ |w|`). -/
theorem condSecondMomentVec_two_mul_add_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    condSecondMomentVec w (2 * t + 1) =
      realMatB w *ᵥ condSecondMomentVec w t + realMatC w *ᵥ condSecondMomentVec w (t + 1) +
        varForcingVec w (2 * t + 1) := by
  ext j; rw [Pi.add_apply, Pi.add_apply, condSecondMomentVec_apply, realMatB_mulVec_apply,
    realMatC_mulVec_apply, varForcingVec_apply hw, condSecondMoment_recurrence hw (2 * t + 1),
    show (2 * t + 1) / 2 = t by omega, show ((2 * t + 1) * j.1) % 2 = j.1 % 2 by
      rw [Nat.mul_mod, show (2 * t + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
    simp [hj, realMatA_mulVec_apply hw] <;> ring
/-- Periodicity `Q^w_{t + 2^|w|} = Q^w_t` of the forcing vector when `2 ≤ |w|`. -/
theorem varForcingVec_periodic {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varForcingVec w (t + 2 ^ w.length) = varForcingVec w t := by
  ext j; have hpow : 2 ^ w.length = 2 * 2 ^ (w.length - 1) := by
    rw [mul_comm, ← pow_succ, show w.length - 1 + 1 = w.length by omega]
  have hshift : (t + 2 ^ w.length) / 2 + ((t + 2 ^ w.length) * j.1) % 2 =
      (t / 2 + (t * j.1) % 2) + 2 ^ (w.length - 1) := by
    rw [show (t + 2 ^ w.length) / 2 = t / 2 + 2 ^ (w.length - 1) by rw [hpow]; omega,
      show ((t + 2 ^ w.length) * j.1) % 2 = (t * j.1) % 2 by
        rw [hpow, show (t + 2 * 2 ^ (w.length - 1)) * j.1 =
          t * j.1 + 2 * (2 ^ (w.length - 1) * j.1) by ring, Nat.add_mul_mod_self_left]]; ring
  rw [varForcingVec_apply hw, varForcingVec_apply hw, stepPhi_periodic_t, stepPhi_periodic_t,
    hshift, condMean_periodic_t hw, condMean_periodic_t hw]
/-- Periodicity `q^w_{t + 2^|w|} = q^w_t` of the forcing scalar when `2 ≤ |w|`. -/
theorem varForcingScalar_periodic {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varForcingScalar w (t + 2 ^ w.length) = varForcingScalar w t := by
  rw [varForcingScalar_def, varForcingScalar_def, varForcingVec_periodic hw]
/-- Mixture variance identity for `condVar w t j` at `⌊t / 2⌋ + (t j mod 2)` when `2 ≤ |w|`. -/
theorem condVar_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condVar w t j =
      (1 / 2 : ℝ) * condVar w (t / 2 + (t * j) % 2) (j / 2) +
      (1 / 2 : ℝ) * condVar w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2)) +
      (1 / 4 : ℝ) * ((condMean w (t / 2 + (t * j) % 2) (j / 2) + (stepPhi w t j : ℝ)) -
        (condMean w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2)) +
          (stepPhi w t (2 ^ (w.length - 1) + j) : ℝ))) ^ 2 := by
  rw [condVar_def, condVar_def, condVar_def, condSecondMoment_recurrence hw t j,
    condMean_recurrence hw t j]; ring
private lemma sum_snakeFactor_mulVec {w : List Bool} (hw : 2 ≤ w.length) (b : Bool)
    (v : StateIdx w → ℝ) :
    (∑ j : StateIdx w, (snakeFactor w b *ᵥ v) j) = (1 / 2 : ℝ) * ∑ k : StateIdx w, v k := by
  simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let j₀ : StateIdx w :=
    ⟨(2 * k.1 + b.toNat) % 2 ^ (w.length - 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  rw [← Finset.sum_mul, Finset.sum_eq_single j₀]
  · simpa [j₀, snakeProd_singleton] using
      congrArg (· * v k) (snakeProd_apply hw (ε := [b]) (by simp) j₀ k)
  · intro j _ hj; simp [← snakeProd_singleton, snakeProd_apply hw (ε := [b]) (by simp) j k,
      show j.1 ≠ (2 * k.1 + b.toNat) % 2 ^ (w.length - 1) from fun h ↦ hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ j₀) h
private lemma sum_realMatA_mulVec {w : List Bool} (hw : 2 ≤ w.length) (v : StateIdx w → ℝ) :
    (∑ j : StateIdx w, (realMatA w *ᵥ v) j) = ∑ k : StateIdx w, v k := by
  rw [realMatA_eq_add, Matrix.add_mulVec, ← snakeFactor_false, ← snakeFactor_true]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_snakeFactor_mulVec hw]; ring
/-- Even-shift variance recurrence `v^w_{2t} = v^w_t + q^w_{2t}` when `2 ≤ |w|`. -/
theorem blockVar_two_mul {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar w (2 * t) = blockVar w t + varForcingScalar w (2 * t) := by
  rw [blockVar_eq_sum_condSecondMomentVec hw (2 * t), condSecondMomentVec_two_mul hw t]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_realMatA_mulVec hw, mul_add,
    ← blockVar_eq_sum_condSecondMomentVec hw t, ← varForcingScalar_def]
/-- Odd-shift recurrence `v^w_{2t+1} = (v^w_t + v^w_{t+1}) / 2 + q^w_{2t+1}` (`2 ≤ |w|`). -/
theorem blockVar_two_mul_add_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar w (2 * t + 1) =
      (1 / 2 : ℝ) * (blockVar w t + blockVar w (t + 1)) + varForcingScalar w (2 * t + 1) := by
  rw [blockVar_eq_sum_condSecondMomentVec hw (2 * t + 1), condSecondMomentVec_two_mul_add_one hw t,
    ← snakeFactor_false, ← snakeFactor_true]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_snakeFactor_mulVec hw]
  rw [blockVar_eq_sum_condSecondMomentVec hw t, blockVar_eq_sum_condSecondMomentVec hw (t + 1),
    varForcingScalar_def]; ring
/-- At `t = 0`, the forcing scalar `varForcingScalar w 0` vanishes when `2 ≤ |w|`. -/
theorem varForcingScalar_zero {w : List Bool} (hw : 2 ≤ w.length) : varForcingScalar w 0 = 0 := by
  linarith [blockVar_two_mul hw 0]
/-- At `t = 1`, `v^w_1 = 2 q^w_1` when `2 ≤ |w|`. -/
theorem blockVar_one {w : List Bool} (hw : 2 ≤ w.length) :
    blockVar w 1 = 2 * varForcingScalar w 1 := by
  have h := blockVar_two_mul_add_one hw 0; rw [zero_add, blockVar_zero] at h; linarith
/-- Bitwise-complement invariance `q^{\overline{w}}_t = q^w_t` of the forcing scalar (`2 ≤ |w|`). -/
theorem varForcingScalar_bitCompl {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varForcingScalar (List.bitCompl w) t = varForcingScalar w t := by
  have hw' : 2 ≤ (List.bitCompl w).length := by simp [hw]
  rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
  · linarith [blockVar_two_mul hw r, blockVar_two_mul hw' r, blockVar_bitCompl hw (2 * r),
      blockVar_bitCompl hw r]
  · linarith [blockVar_two_mul_add_one hw r, blockVar_two_mul_add_one hw' r,
      blockVar_bitCompl hw (2 * r + 1), blockVar_bitCompl hw r, blockVar_bitCompl hw (r + 1)]

/-! ### 3. Two-term formula for `q^w_t`, shift-difference bound, and state-pair closeness -/
private noncomputable def forcingHalfTerm (w : List Bool) (t n : ℕ) : ℝ :=
  (stepPhi w t n : ℝ) * condMean w (t / 2 + (t * n) % 2) (n / 2) +
    (1 / 2 : ℝ) * (stepPhi w t n : ℝ) ^ 2
private lemma varForcingVec_eq_add_forcingHalfTerm {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (j : StateIdx w) : varForcingVec w t j =
      forcingHalfTerm w t j.1 + forcingHalfTerm w t (2 ^ (w.length - 1) + j.1) := by
  set m : ℕ := j.1
  have hpow : 2 ^ (w.length - 1) = 2 * 2 ^ (w.length - 2) := by
    rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = w.length - 1 by omega]
  have hdiv : (2 ^ (w.length - 1) + m) / 2 = m / 2 + 2 ^ (w.length - 2) := by rw [hpow]; omega
  have hmod : (t * (2 ^ (w.length - 1) + m)) % 2 = (t * m) % 2 := by
    rw [hpow, show t * (2 * 2 ^ (w.length - 2) + m) =
      t * m + 2 * (t * 2 ^ (w.length - 2)) by ring, Nat.add_mul_mod_self_left]
  dsimp only [forcingHalfTerm]; rw [varForcingVec_apply hw t j, hdiv, hmod]; ring
private lemma sum_stateIdx_pair_eq_sum_fin {w : List Bool} (hw : 2 ≤ w.length) (g : ℕ → ℝ) :
    (∑ j : StateIdx w, (g j.1 + g (2 ^ (w.length - 1) + j.1))) =
      ∑ n : Fin (2 ^ w.length), g n.1 := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range g,
    Fin.sum_univ_eq_sum_range (fun n ↦ g (2 ^ (w.length - 1) + n)),
    ← Finset.sum_range_add g (2 ^ (w.length - 1)) (2 ^ (w.length - 1)),
    show 2 ^ (w.length - 1) + 2 ^ (w.length - 1) = 2 ^ w.length by
      rw [← two_mul, mul_comm, ← pow_succ, show w.length - 1 + 1 = w.length by omega],
    ← Fin.sum_univ_eq_sum_range g]
/-- Universal identity expressing `∑_j (Q^w_t)_j` as a sum over `0 ≤ n < 2 ^ |w|` when `2 ≤ |w|`. -/
theorem sum_varForcingVec_eq_sum_fin {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    (∑ j : StateIdx w, varForcingVec w t j) = ∑ n : Fin (2 ^ w.length),
      ((stepPhi w t n.1 : ℝ) * condMean w (t / 2 + (t * n.1) % 2) (n.1 / 2) +
        (1 / 2 : ℝ) * (stepPhi w t n.1 : ℝ) ^ 2) := by
  simp_rw [varForcingVec_eq_add_forcingHalfTerm hw t]
  exact sum_stateIdx_pair_eq_sum_fin hw (forcingHalfTerm w t)
/-- When `t ≡ 0 (mod 2 ^ |w|)` (`2 ≤ |w|`), the forcing vector `varForcingVec w t` vanishes. -/
theorem varForcingVec_of_mod_eq_zero {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : t % 2 ^ w.length = 0) : varForcingVec w t = 0 := by
  ext j; rw [varForcingVec_apply hw t j]; simp [stepPhi_zero_of_dvd (Nat.dvd_of_mod_eq_zero ht)]
/-- When `t ≡ 0 (mod 2 ^ |w|)` (`2 ≤ |w|`), the forcing scalar `varForcingScalar w t` vanishes. -/
theorem varForcingScalar_of_mod_eq_zero {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : t % 2 ^ w.length = 0) : varForcingScalar w t = 0 := by
  rw [varForcingScalar_def, varForcingVec_of_mod_eq_zero hw ht]; simp
private lemma sum_fin_stepPhi_support {w : List Bool} {t : ℕ} (ht : t % 2 ^ w.length ≠ 0)
    (F : ℤ → ℕ → ℝ) (hF0 : ∀ n, F 0 n = 0) :
    (∑ n : Fin (2 ^ w.length), F (stepPhi w t n.1) n.1) = F (-1) (binWordVal w) +
      F 1 ((2 ^ w.length + binWordVal w - t % 2 ^ w.length) % 2 ^ w.length) := by
  set N := 2 ^ w.length; have hN : 0 < N := Nat.two_pow_pos w.length; let _ : NeZero N := ⟨hN.ne'⟩
  set n₁ : Fin N := ⟨binWordVal w, binWordVal_lt_two_pow w⟩
  set n₂ : Fin N := ⟨(N + binWordVal w - t % N) % N, Nat.mod_lt _ hN⟩
  have hzmod : ∀ {a b : ℕ}, b < N → (a % N = b ↔ (a : ZMod N) = (b : ZMod N)) := fun hb ↦ by
    rw [← (ZMod.val_injective N).eq_iff, ZMod.val_natCast, ZMod.val_natCast_of_lt hb]
  have hn₂_zmod : (n₂.1 : ZMod N) = (binWordVal w : ZMod N) - (t : ZMod N) := by
    dsimp [n₂]; rw [ZMod.natCast_mod, Nat.cast_sub ((Nat.mod_lt t hN).le.trans
      (Nat.le_add_right _ _)), Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_mod]
  have ht_zmod : (t : ZMod N) ≠ 0 := fun h0 ↦
    ht (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff t N).mp h0))
  have hadd_iff : ∀ n : Fin N, (n.1 + t) % N = binWordVal w ↔ n = n₂ := fun n ↦ by
    rw [hzmod (binWordVal_lt_two_pow w), Nat.cast_add, ← eq_sub_iff_add_eq, ← hn₂_zmod,
      ← hzmod n₂.2, Nat.mod_eq_of_lt n.2, Fin.ext_iff]
  have hne : n₁ ≠ n₂ := fun heq ↦ ht_zmod <| by
    have h := congrArg (fun x : Fin N ↦ (x.1 : ZMod N)) heq
    dsimp [n₁] at h; rw [hn₂_zmod] at h; exact sub_eq_self.mp h.symm
  have hphi : ∀ n : Fin N,
      stepPhi w t n.1 = (if n = n₂ then (1 : ℤ) else 0) - (if n = n₁ then 1 else 0) := fun n ↦ by
    rw [stepPhi_eq_indicator_sub w t n.1]
    exact congrArg₂ Sub.sub (if_congr (hadd_iff n) rfl rfl)
      (if_congr (by rw [Nat.mod_eq_of_lt n.2, Fin.ext_iff]) rfl rfl)
  rw [← Finset.sum_subset (Finset.subset_univ {n₁, n₂}), Finset.sum_pair hne, hphi n₁, hphi n₂]
  · simp [hne, hne.symm]; rfl
  · intro n _ hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hphi n]; simp [hn.1, hn.2, hF0]
/-- Two-term formula for `2 ^ (|w| - 1) q^w_t` when `t ≢ 0 (mod 2 ^ |w|)` and `2 ≤ |w|`. -/
theorem two_pow_mul_varForcingScalar_of_mod_ne_zero {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : t % 2 ^ w.length ≠ 0) : (2 : ℝ) ^ (w.length - 1) * varForcingScalar w t =
      1 + condMean w (t / 2 + (t * ((2 ^ w.length + binWordVal w - t % 2 ^ w.length) %
        2 ^ w.length)) % 2)
          (((2 ^ w.length + binWordVal w - t % 2 ^ w.length) % 2 ^ w.length) / 2) -
        condMean w (t / 2 + (t * binWordVal w) % 2) (binWordVal w / 2) := by
  have hmul : (2 : ℝ) ^ (w.length - 1) * varForcingScalar w t =
      ∑ j : StateIdx w, varForcingVec w t j := by
    rw [varForcingScalar_def]; field_simp [pow_ne_zero (w.length - 1) (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [hmul, sum_varForcingVec_eq_sum_fin hw t, sum_fin_stepPhi_support ht
    (fun φ n ↦ (φ : ℝ) * condMean w (t / 2 + (t * n) % 2) (n / 2) + (1 / 2 : ℝ) * (φ : ℝ) ^ 2)
    (by simp)]; push_cast; ring
/-- Strict `ℓ^1` bound `∑_j |(Q^w_t)_j| < 3` on the forcing vector when `2 ≤ |w|`. -/
theorem sum_abs_varForcingVec_lt_three {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    (∑ j : StateIdx w, |varForcingVec w t j|) < 3 := by
  by_cases ht : t % 2 ^ w.length = 0
  · rw [varForcingVec_of_mod_eq_zero hw ht]; simp
  · have hsum_le : (∑ j : StateIdx w, |varForcingVec w t j|) ≤
        ∑ n : Fin (2 ^ w.length), |forcingHalfTerm w t n.1| :=
      (Finset.sum_le_sum fun j _ ↦ by
        rw [varForcingVec_eq_add_forcingHalfTerm hw t j]; exact abs_add_le _ _).trans_eq
        (sum_stateIdx_pair_eq_sum_fin hw fun n ↦ |forcingHalfTerm w t n|)
    have hfin := sum_fin_stepPhi_support ht
      (fun φ n ↦ |(φ : ℝ) * condMean w (t / 2 + (t * n) % 2) (n / 2) + (1 / 2 : ℝ) * (φ : ℝ) ^ 2|)
      (by simp)
    have hbd : ∀ (s : ℝ) (n : ℕ), |s| = 1 →
        |s * condMean w (t / 2 + (t * n) % 2) (n / 2) + (1 / 2 : ℝ) * s ^ 2| < 3 / 2 := by
      intro s n hs; have hm := abs_condMean_le hw (t / 2 + (t * n) % 2) (n / 2)
      have htri : |s * condMean w (t / 2 + (t * n) % 2) (n / 2) + (1 / 2 : ℝ) * s ^ 2| ≤
          |condMean w (t / 2 + (t * n) % 2) (n / 2)| + 1 / 2 := by
        rw [show s ^ 2 = 1 by rw [← sq_abs, hs, one_pow], mul_one]
        exact (abs_add_le _ _).trans
          (by rw [abs_mul, hs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
      linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (w.length - 1) by positivity]
    have h1 := hbd (-1 : ℤ) (binWordVal w) (by norm_num)
    have h2 := hbd (1 : ℤ) ((2 ^ w.length + binWordVal w - t % 2 ^ w.length) % 2 ^ w.length)
      (by norm_num)
    dsimp only [forcingHalfTerm] at hsum_le; linarith
/-- Strict upper bound `q^w_t < 3 / 2 ^ (|w| - 1)` on the forcing scalar when `2 ≤ |w|`. -/
theorem varForcingScalar_lt {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varForcingScalar w t < 3 / (2 : ℝ) ^ (w.length - 1) := by
  have hle : (∑ j : StateIdx w, varForcingVec w t j) < 3 :=
    (Finset.sum_le_sum fun j _ ↦ le_abs_self _).trans_lt (sum_abs_varForcingVec_lt_three hw t)
  rw [varForcingScalar_def, show (3 : ℝ) / (2 : ℝ) ^ (w.length - 1) =
    (1 / (2 : ℝ) ^ (w.length - 1)) * 3 by ring]
  exact mul_lt_mul_of_pos_left hle (by positivity)
/-- Strict lower bound `-1 / 2 ^ (|w| - 1) < q^w_t` on the forcing scalar when `2 ≤ |w|`. -/
theorem neg_inv_two_pow_lt_varForcingScalar {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    -(1 / (2 : ℝ) ^ (w.length - 1)) < varForcingScalar w t := by
  by_cases ht : t % 2 ^ w.length = 0
  · rw [varForcingScalar_of_mod_eq_zero hw ht]
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (w.length - 1) by positivity]
  · have hq := two_pow_mul_varForcingScalar_of_mod_ne_zero hw ht
    have hm₂ := (abs_le.mp (abs_condMean_le hw (t / 2 + (t *
      ((2 ^ w.length + binWordVal w - t % 2 ^ w.length) % 2 ^ w.length)) % 2)
      (((2 ^ w.length + binWordVal w - t % 2 ^ w.length) % 2 ^ w.length) / 2))).1
    have hm₁ :=
      (abs_le.mp (abs_condMean_le hw (t / 2 + (t * binWordVal w) % 2) (binWordVal w / 2))).2
    rw [neg_div', div_lt_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (w.length - 1))]
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (w.length - 1) by positivity]
/-- Uniform difference bound `|q^w_t - q^w_s| ≤ 4 / 2 ^ (|w| - 1)` when `2 ≤ |w|`. -/
theorem abs_varForcingScalar_sub_le {w : List Bool} (hw : 2 ≤ w.length) (t s : ℕ) :
    |varForcingScalar w t - varForcingScalar w s| ≤ 4 / (2 : ℝ) ^ (w.length - 1) := by
  have h4 : (3 : ℝ) / (2 : ℝ) ^ (w.length - 1) + 1 / (2 : ℝ) ^ (w.length - 1) =
      4 / (2 : ℝ) ^ (w.length - 1) := by ring
  rw [abs_le]; constructor <;> linarith [neg_inv_two_pow_lt_varForcingScalar hw t,
    varForcingScalar_lt hw t, neg_inv_two_pow_lt_varForcingScalar hw s, varForcingScalar_lt hw s]
private lemma blockVar_succ_sub_rec {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar w (t + 1) - blockVar w t =
      (1 / 2 : ℝ) * (blockVar w (t / 2 + 1) - blockVar w (t / 2)) +
        (varForcingScalar w (t + 1) - varForcingScalar w t) := by
  rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
  · rw [show 2 * r / 2 = r by omega, blockVar_two_mul_add_one hw r, blockVar_two_mul hw r]; ring
  · rw [show (2 * r + 1) / 2 = r by omega, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
      blockVar_two_mul hw (r + 1), blockVar_two_mul_add_one hw r]; ring
/-- Shift-difference variance bound `|v^w_{t + 1} - v^w_t| ≤ 16 / 2 ^ |w|` when `2 ≤ |w|`. -/
theorem abs_blockVar_succ_sub_le_div {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    |blockVar w (t + 1) - blockVar w t| ≤ 16 / (2 : ℝ) ^ w.length := by
  rw [← show 2 * (4 / (2 : ℝ) ^ (w.length - 1)) = 16 / (2 : ℝ) ^ w.length by
    rw [show (2 : ℝ) ^ w.length = 2 * (2 : ℝ) ^ (w.length - 1) by
      rw [mul_comm, ← pow_succ, show w.length - 1 + 1 = w.length by omega]]; ring]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_add, blockVar_one hw, blockVar_zero, sub_zero, ← sub_zero (varForcingScalar w 1),
        ← varForcingScalar_zero hw, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_varForcingScalar_sub_le hw 1 0) (by positivity)
    · rw [blockVar_succ_sub_rec hw t]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [ih (t / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ht0) (by omega)),
        abs_varForcingScalar_sub_le hw (t + 1) t]
/-- Consecutive-shift variance difference bound `|v^w_{t + 1} - v^w_t| ≤ 1 / 2 ^ (|w| - 4)`
(stated with `ℤ` exponent `zpow` so `|w| = 2, 3` do not truncate) when `2 ≤ |w|`. -/
theorem abs_blockVar_succ_sub_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    |blockVar w (t + 1) - blockVar w t| ≤ 1 / (2 : ℝ) ^ ((w.length : ℤ) - 4) := by
  refine (abs_blockVar_succ_sub_le_div hw t).trans_eq ?_
  rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast]; norm_num
/-- Paired second-moment block vector `[V^w_t; V^w_{t + 1}]` on `PairIdx w`. -/
noncomputable def condSecondMomentPair (w : List Bool) (t : ℕ) : PairIdx w → ℝ :=
  Sum.elim (condSecondMomentVec w t) (condSecondMomentVec w (t + 1))
theorem condSecondMomentPair_def (w : List Bool) (t : ℕ) :
    condSecondMomentPair w t = Sum.elim (condSecondMomentVec w t) (condSecondMomentVec w (t + 1)) :=
  rfl
private noncomputable def varForcingPair (w : List Bool) (t : ℕ) : PairIdx w → ℝ :=
  Sum.elim (varForcingVec w t) (varForcingVec w (t + 1))
private lemma condSecondMomentPair_step {w : List Bool} (hw : 2 ≤ w.length) (m : ℕ) :
    condSecondMomentPair w m =
      realBlockD w (m % 2 == 1) *ᵥ condSecondMomentPair w (m / 2) + varForcingPair w m := by
  rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
  · rw [beq_eq_false_iff_ne.mpr (by omega : 2 * s % 2 ≠ 1), show 2 * s / 2 = s by omega,
      realBlockD_false, condSecondMomentPair_def, condSecondMomentPair_def, varForcingPair,
      Matrix.fromBlocks_mulVec]
    ext i; cases i <;>
      simp [condSecondMomentVec_two_mul hw s, condSecondMomentVec_two_mul_add_one hw s, add_assoc]
  · rw [beq_iff_eq.mpr (by omega : (2 * s + 1) % 2 = 1), show (2 * s + 1) / 2 = s by omega,
      realBlockD_true, condSecondMomentPair_def, condSecondMomentPair_def, varForcingPair,
      Matrix.fromBlocks_mulVec, show 2 * s + 1 + 1 = 2 * (s + 1) by omega]
    ext i; cases i <;> simp [condSecondMomentVec_two_mul hw (s + 1),
      condSecondMomentVec_two_mul_add_one hw s, add_assoc]
private def shiftBitList : ℕ → ℕ → List Bool
  | _, 0 => []
  | t, K + 1 => (t % 2 == 1) :: shiftBitList (t / 2) K
private lemma shiftBitList_succ (t K : ℕ) :
    shiftBitList t (K + 1) = (t % 2 == 1) :: shiftBitList (t / 2) K := rfl
private lemma length_shiftBitList (t K : ℕ) : (shiftBitList t K).length = K := by
  induction K generalizing t with | zero => rfl | succ K ih => simp [shiftBitList, ih]
private lemma mulVec_finset_sum {m n : Type*} [Fintype n] (M : Matrix m n ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → n → ℝ) : M *ᵥ (∑ x ∈ s, f x) = ∑ x ∈ s, M *ᵥ f x := by
  ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
private lemma condSecondMomentPair_unroll {w : List Bool} (hw : 2 ≤ w.length) (t K : ℕ) :
    condSecondMomentPair w t =
      realBlockProd w (shiftBitList t K) *ᵥ condSecondMomentPair w (t / 2 ^ K) +
        ∑ h ∈ Finset.range K,
          realBlockProd w (shiftBitList t h) *ᵥ varForcingPair w (t / 2 ^ h) := by
  induction K generalizing t with
  | zero => simp [shiftBitList]
  | succ K ih =>
    rw [condSecondMomentPair_step hw t, ih (t / 2), Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← realBlockProd_cons, ← shiftBitList_succ t K,
      show (t / 2) / 2 ^ K = t / 2 ^ (K + 1) by rw [pow_succ', Nat.div_div_eq_div_mul],
      Finset.sum_range_succ', show shiftBitList t 0 = [] from rfl, realBlockProd_nil,
      Matrix.one_mulVec, pow_zero, Nat.div_one, add_assoc, mulVec_finset_sum]
    congr 2; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← realBlockProd_cons, ← shiftBitList_succ t h,
      pow_succ', Nat.div_div_eq_div_mul]
private lemma abs_snakeProd_le {w : List Bool} (hw : 2 ≤ w.length) (δ : List Bool)
    (j k : StateIdx w) : |snakeProd w δ j k| ≤ 1 / (2 : ℝ) ^ δ.length := by
  rcases eq_or_ne δ [] with rfl | hne
  · simp only [snakeProd_nil, List.length_nil, pow_zero, div_one, Matrix.one_apply]
    split_ifs <;> norm_num
  · rw [snakeProd_apply hw (List.length_pos_iff_ne_nil.mpr hne) j k]
    split_ifs <;> [rw [abs_of_pos (by positivity)]; (rw [abs_zero]; positivity)]
private lemma abs_realBlockProd_mulVec_varForcingPair_le {w : List Bool} (hw : 2 ≤ w.length)
    {ε : List Bool} (hε : ε.length ≤ w.length - 1) (m : ℕ) (i : PairIdx w) :
    |(realBlockProd w ε *ᵥ varForcingPair w m) i| ≤ 3 / (2 : ℝ) ^ ε.length := by
  obtain ⟨s, δ, hδlen, hL, hR⟩ := realBlockProd_row_dichotomy hw hε i
  set j : StateIdx w := i.elim id id
  set u : StateIdx w → ℝ := if s then varForcingVec w (m + 1) else varForcingVec w m
  have hrow : (realBlockProd w ε *ᵥ varForcingPair w m) i =
      ∑ k : StateIdx w, snakeProd w δ j k * u k := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, varForcingPair]
    cases s <;> simp [hL, hR, j, u]
  have hu_lt : (∑ k : StateIdx w, |u k|) < 3 := by
    cases s <;> simp [u, sum_abs_varForcingVec_lt_three hw]
  rw [hrow, ← hδlen]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun k ↦ (1 / (2 : ℝ) ^ δ.length) * |u k|) fun k _ ↦ ?_)).trans ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_snakeProd_le hw δ j k) (abs_nonneg _)
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hu_lt.le (by positivity)).trans_eq (by ring)
private lemma sum_three_div_two_pow_le (K : ℕ) :
    (∑ h ∈ Finset.range K, (3 : ℝ) / (2 : ℝ) ^ h) ≤ 6 := by
  have hgeom : ∀ n : ℕ, (∑ h ∈ Finset.range n, (3 : ℝ) / (2 : ℝ) ^ h) = 6 - 6 / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [hgeom K]; linarith [show (0 : ℝ) ≤ 6 / (2 : ℝ) ^ K by positivity]
private lemma exists_condSecondMoment_sub_blockVar_div_le_six {w : List Bool} (hw : 2 ≤ w.length)
    (t : ℕ) (j : StateIdx w) : ∃ s : Bool,
      |condSecondMoment w t j.1 - blockVar w (t / 2 ^ (w.length - 1) + s.toNat)| ≤ 6 := by
  set K := w.length - 1; set q := t / 2 ^ K
  obtain ⟨s, hL, hR⟩ := realBlockProd_row_uniform hw (length_shiftBitList t K) (Sum.inl j)
  refine ⟨s, ?_⟩
  have hunroll := congrFun (condSecondMomentPair_unroll hw t K) (Sum.inl j)
  rw [condSecondMomentPair_def, Sum.elim_inl, condSecondMomentVec_apply, Pi.add_apply,
    Finset.sum_apply] at hunroll
  have hhom : (realBlockProd w (shiftBitList t K) *ᵥ condSecondMomentPair w q) (Sum.inl j) =
      blockVar w (q + s.toNat) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, condSecondMomentPair_def]; cases s
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.toNat_false, add_zero, hL, hR,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero]
      rw [← Finset.mul_sum, ← blockVar_eq_sum_condSecondMomentVec hw q]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, hL, hR,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← Finset.mul_sum, ← blockVar_eq_sum_condSecondMomentVec hw (q + 1)]
  rw [hunroll, hhom, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun h hh ↦ ?_).trans
    (sum_three_div_two_pow_le K))
  rw [Finset.mem_range] at hh; have hh_len := length_shiftBitList t h
  simpa only [hh_len] using abs_realBlockProd_mulVec_varForcingPair_le hw (ε := shiftBitList t h)
    (by rw [hh_len]; omega) (t / 2 ^ h) (Sum.inl j)
/-- Bound `|v^w_{t, j} - v^w_{t, k}| ≤ 16` for `j, k < 2 ^ (|w| - 1)` when `2 ≤ |w|`. -/
theorem abs_condSecondMoment_sub_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {j k : ℕ}
    (hj : j < 2 ^ (w.length - 1)) (hk : k < 2 ^ (w.length - 1)) :
    |condSecondMoment w t j - condSecondMoment w t k| ≤ 16 := by
  obtain ⟨s₁, hs₁⟩ := exists_condSecondMoment_sub_blockVar_div_le_six hw t ⟨j, hj⟩
  obtain ⟨s₂, hs₂⟩ := exists_condSecondMoment_sub_blockVar_div_le_six hw t ⟨k, hk⟩
  set q := t / 2 ^ (w.length - 1)
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ w.length :=
    mod_cast (Nat.pow_le_pow_right (by omega) hw : 2 ^ 2 ≤ 2 ^ w.length)
  have hstep : |blockVar w (q + 1) - blockVar w q| ≤ 4 :=
    (abs_blockVar_succ_sub_le_div hw q).trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hmid : |blockVar w (q + s₁.toNat) - blockVar w (q + s₂.toNat)| ≤ 4 := by
    cases s₁ <;> cases s₂ <;> [simp; simpa [abs_sub_comm] using hstep; simpa using hstep; simp]
  have htri := (abs_add_le
    ((condSecondMoment w t j - blockVar w (q + s₁.toNat)) +
      (blockVar w (q + s₁.toNat) - blockVar w (q + s₂.toNat)))
    (blockVar w (q + s₂.toNat) - condSecondMoment w t k)).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [show (condSecondMoment w t j - blockVar w (q + s₁.toNat)) +
      (blockVar w (q + s₁.toNat) - blockVar w (q + s₂.toNat)) +
      (blockVar w (q + s₂.toNat) - condSecondMoment w t k) =
    condSecondMoment w t j - condSecondMoment w t k by ring,
    abs_sub_comm (blockVar w (q + s₂.toNat))] at htri; linarith
/-- Uniform state-difference bound `|v^w_{t, j} - v^w_{t, k}| ≤ 16` (`2 ≤ |w|`). -/
theorem abs_condSecondMoment_sub_le_all {w : List Bool} (hw : 2 ≤ w.length) (t j k : ℕ) :
    |condSecondMoment w t j - condSecondMoment w t k| ≤ 16 := by
  rw [condSecondMoment_mod_j w t j, condSecondMoment_mod_j w t k]
  exact abs_condSecondMoment_sub_le hw t (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.mod_lt _ (Nat.two_pow_pos _))
/-- Uniform bound `|v^w_{t, j} - v^w_t| ≤ 16` when `2 ≤ |w|`. -/
theorem abs_condSecondMoment_sub_blockVar_le {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    |condSecondMoment w t j - blockVar w t| ≤ 16 := by
  have hident : condSecondMoment w t j - blockVar w t = (1 / (2 : ℝ) ^ (w.length - 1)) *
      ∑ k : StateIdx w, (condSecondMoment w t j - condSecondMoment w t k.1) := by
    rw [blockVar_eq_sum_condSecondMomentVec hw t, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [condSecondMomentVec_apply]
    field_simp [pow_ne_zero (w.length - 1) (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [hident, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (w.length - 1))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ abs_condSecondMoment_sub_le_all hw t j k.1))
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]; field_simp [pow_ne_zero (w.length - 1) (two_ne_zero : (2 : ℝ) ≠ 0)]

end Papers.arxiv_2412_15851
