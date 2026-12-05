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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_15851.Density
public import Papers.arxiv_2412_15851.MatrixRecurrence

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First Moments, Dyadic Limit Representation, and Finite Overlap Formulas

Section 5 of Bartosz Sobolewski, *On the behavior of binary block-counting functions under
addition* (`arXiv:2412.15851v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.15851».condMean`, `Papers.«arxiv-2412.15851».blockMean`,
  `Papers.«arxiv-2412.15851».condMeanVec`, `Papers.«arxiv-2412.15851».meanForcingVec`,
  `Papers.«arxiv-2412.15851».condMean_recurrence`, `Papers.«arxiv-2412.15851».condMeanVec_two_mul`,
  `Papers.«arxiv-2412.15851».condMeanVec_two_mul_add_one`
- `Papers.«arxiv-2412.15851».tendsto_dyadic_condMean`, `Papers.«arxiv-2412.15851».prefixSuffixSet`,
  `Papers.«arxiv-2412.15851».sum_listWordCount_append_eq_sum_prefixSuffixSet`,
  `Papers.«arxiv-2412.15851».condMean_eq_sum_listWordCount`,
  `Papers.«arxiv-2412.15851».condMean_eq_sum_prefixSuffixSet`
- `Papers.«arxiv-2412.15851».sum_condMean_eq_zero`, `Papers.«arxiv-2412.15851».condMean_periodic_t`,
  `Papers.«arxiv-2412.15851».vecInfNorm_condMeanVec_le`,
  `Papers.«arxiv-2412.15851».blockMean_eq_zero`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`), Section 5:
- `\label{sec:first}`, `\label{prop:mean_recurrence}` (lines 1155–1181): `condMean`, `blockMean`,
  `condMeanVec`, `meanForcingVec`, `meanForcingVec_coe_eq_neg_I_deriv`, `meanForcingVec_apply`,
  `condMean_recurrence`, `condMeanVec_two_mul`, `condMeanVec_two_mul_add_one`.
- `\label{lem:mean_limit}`, `\label{lem:mean_formula}`, `\eqref{eq:mean_formula1}`,
  `\eqref{eq:mean_formula2}`, `\eqref{eq:double_counting}` (lines 1195–1320):
  `tendsto_dyadic_condMean`, `prefixSuffixSet`, `sum_listWordCount_append_eq_sum_prefixSuffixSet`,
  `condMean_eq_sum_listWordCount`, `condMean_eq_sum_prefixSuffixSet`.
- `\label{prop:mean_properties}`, `\label{cor:mean_0}` (lines 1324–1341): `sum_condMean_eq_zero`,
  `sum_condMeanVec_eq_zero`, `condMean_periodic_t`, `condMeanVec_periodic`, `abs_condMean_le`,
  `vecInfNorm_condMeanVec_le`, `blockMean_eq_zero`.
-/

@[expose] public section
namespace Papers.arxiv_2412_15851
open Filter ProbabilityTheory
open scoped Topology Matrix

/-! ### 1. First moments `m^w_{t, j}`, `M^w_t`, and forcing vector `U^w_t` -/
/-- Residue-conditioned first moment `m^w_{t, j} = ∑_{k ∈ ℤ} k δ^w_{t, j}(k)`. -/
noncomputable def condMean (w : List Bool) (t j : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) * condBlockDiffDensity w t j k
theorem condMean_def (w : List Bool) (t j : ℕ) :
    condMean w t j = ∑' k : ℤ, (k : ℝ) * condBlockDiffDensity w t j k := rfl
/-- Unconditioned first moment `∑_{k ∈ ℤ} k δ^w_t(k)` of the difference distribution `δ^w_t`. -/
noncomputable def blockMean (w : List Bool) (t : ℕ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) * blockDiffDensity w t k
theorem blockMean_def (w : List Bool) (t : ℕ) :
    blockMean w t = ∑' k : ℤ, (k : ℝ) * blockDiffDensity w t k := rfl
/-- Column vector `M_t` of residue-conditioned means `(m^w_{t, 0}, …, m^w_{t, 2^{|w|-1}-1})`. -/
noncomputable def condMeanVec (w : List Bool) (t : ℕ) : StateIdx w → ℝ := fun j ↦ condMean w t j.1
theorem condMeanVec_def (w : List Bool) (t : ℕ) :
    condMeanVec w t = fun j ↦ condMean w t j.1 := rfl
@[simp, grind =] theorem condMeanVec_apply (w : List Bool) (t : ℕ) (j : StateIdx w) :
    condMeanVec w t j = condMean w t j.1 := rfl
/-- Periodicity of `condMean w t j` in the residue index `j` modulo `2 ^ (|w| - 1)`. -/
theorem condMean_periodic_j (w : List Bool) (t j : ℕ) :
    condMean w t (j + 2 ^ (w.length - 1)) = condMean w t j := by
  simp_rw [condMean_def, condBlockDiffDensity_periodic_j]
private lemma condMean_mod_j (w : List Bool) (t j : ℕ) :
    condMean w t j = condMean w t (j % 2 ^ (w.length - 1)) := by
  have hmul : ∀ q r : ℕ, condMean w t (2 ^ (w.length - 1) * q + r) = condMean w t r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 ^ (w.length - 1) * (q + 1) + r =
        (2 ^ (w.length - 1) * q + r) + 2 ^ (w.length - 1) by ring, condMean_periodic_j, ih]
  conv_lhs => rw [← Nat.div_add_mod j (2 ^ (w.length - 1)), hmul]
private lemma summable_mul_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    Summable (fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j k) := by
  simpa using summable_pow_mul_condBlockDiffDensity hw t j 1
private lemma summable_abs_mul_condBlockDiffDensity {w : List Bool} (hw : 2 ≤ w.length)
    (t j : ℕ) : Summable (fun k : ℤ ↦ |(k : ℝ)| * condBlockDiffDensity w t j k) := by
  simpa using summable_abs_pow_mul_condBlockDiffDensity hw t j 1
/-- Averaging `condMean w t j` over `0 ≤ j < 2 ^ (|w| - 1)` recovers `blockMean w t`. -/
theorem blockMean_eq_sum_condMean {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockMean w t = (1 / (2 : ℝ) ^ (w.length - 1)) *
      ∑ j ∈ Finset.range (2 ^ (w.length - 1)), condMean w t j := by
  have hsum := (hasSum_sum (s := Finset.range (2 ^ (w.length - 1))) fun j _ ↦
    (summable_mul_condBlockDiffDensity hw t j).hasSum).mul_left (1 / (2 : ℝ) ^ (w.length - 1))
  have hcongr : (fun k : ℤ ↦ (k : ℝ) * blockDiffDensity w t k) = fun k : ℤ ↦
      (1 / (2 : ℝ) ^ (w.length - 1)) *
        ∑ j ∈ Finset.range (2 ^ (w.length - 1)), (k : ℝ) * condBlockDiffDensity w t j k := by
    ext k; rw [blockDiffDensity_eq_sum_condBlockDiffDensity hw t k, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [blockMean_def, hcongr]; simpa [condMean_def] using hsum.tsum_eq
/-- Forcing vector `U_t = Re(-i A'_t(0) 1)` in the mean recurrence for `condMeanVec`. -/
noncomputable def meanForcingVec (w : List Bool) (t : ℕ) : StateIdx w → ℝ :=
  fun j ↦ ((-Complex.I) * ∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0).re
theorem meanForcingVec_def (w : List Bool) (t : ℕ) : meanForcingVec w t =
    fun j ↦ ((-Complex.I) * ∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0).re := rfl
private lemma deriv_half_mul_expI_zero (c : ℝ) :
    deriv (fun θ : ℝ ↦ (1 / 2 : ℂ) * expI (c * θ)) 0 = (1 / 2 : ℂ) * (Complex.I * (c : ℂ)) := by
  have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * ((c * θ : ℝ) : ℂ)) (Complex.I * (c : ℂ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).ofReal_comp).const_mul Complex.I
  have hexp : HasDerivAt (fun θ : ℝ ↦ expI (c * θ)) (Complex.I * (c : ℂ)) 0 := by
    simpa [expI_def] using hlin.cexp
  exact (hexp.const_mul (1 / 2 : ℂ)).deriv
private lemma neg_I_mul_sum_deriv_charMatA {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (j : StateIdx w) : -Complex.I * (∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0) =
      (((1 / 2 : ℝ) * ((stepPhi w t j.1 : ℝ) +
        (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℝ)) : ℝ) : ℂ) := by
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have hval := congrArg Fin.val h; have := Nat.one_le_two_pow (n := w.length - 2)
    dsimp [k₁, k₂] at hval; omega
  have hsum : (∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0) =
      deriv (fun θ : ℝ ↦ charMatA w t θ j k₁) 0 + deriv (fun θ : ℝ ↦ charMatA w t θ j k₂) 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ {k₁, k₂}), Finset.sum_pair hk_ne]
    intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [funext fun θ ↦ charMatA_apply_of_ne w t θ j k (fun h ↦ hk.1 (Fin.ext h))
      (fun h ↦ hk.2 (Fin.ext h)), deriv_const]
  rw [hsum, funext fun θ ↦ charMatA_apply_div_two w t θ j k₁ rfl,
    funext fun θ ↦ charMatA_apply_div_two_add w t θ j k₂ rfl, deriv_half_mul_expI_zero,
    deriv_half_mul_expI_zero, Nat.add_comm j.1 (2 ^ (w.length - 1))]; push_cast
  linear_combination -((1 / 2 : ℂ) * ((stepPhi w t j.1 : ℂ) +
    (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℂ))) * Complex.I_mul_I
/-- Explicit algebraic formula for the components of `meanForcingVec w t` in terms of `stepPhi`. -/
theorem meanForcingVec_apply {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (j : StateIdx w) :
    meanForcingVec w t j =
      (1 / 2 : ℝ) * ((stepPhi w t j.1 : ℝ) + (stepPhi w t (2 ^ (w.length - 1) + j.1) : ℝ)) := by
  rw [meanForcingVec_def]; dsimp only; rw [neg_I_mul_sum_deriv_charMatA hw t j, Complex.ofReal_re]
/-- Complex identity `(U_t)_j = (-i A'_t(0) 1)_j` showing `-i A'_t(0) 1` is purely real. -/
theorem meanForcingVec_coe_eq_neg_I_deriv {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (j : StateIdx w) : (meanForcingVec w t j : ℂ) =
      -Complex.I * ∑ k : StateIdx w, deriv (fun θ : ℝ ↦ charMatA w t θ j k) 0 := by
  rw [neg_I_mul_sum_deriv_charMatA hw t j, meanForcingVec_apply hw t j]

/-! ### 2. Scalar and matrix parity recurrences for `condMean` and `condMeanVec` -/
private lemma hasSum_mul_condBlockDiffDensity_sub {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (φ : ℤ) : HasSum (fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j (k - φ))
      (condMean w t j + (φ : ℝ)) := by
  have hbase : HasSum (fun m : ℤ ↦ ((m + φ : ℤ) : ℝ) * condBlockDiffDensity w t j m)
      (condMean w t j + (φ : ℝ)) := by
    have h2 : HasSum (fun m : ℤ ↦ (φ : ℝ) * condBlockDiffDensity w t j m) (φ : ℝ) := by
      simpa using (hasSum_condBlockDiffDensity hw t j).mul_left (φ : ℝ)
    exact ((summable_mul_condBlockDiffDensity hw t j).hasSum.add h2).congr_fun fun m ↦ by
      push_cast; ring
  exact ((Equiv.addRight φ).hasSum_iff
    (f := fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j (k - φ))).mp
    (hbase.congr_fun fun m ↦ by dsimp [Function.comp_apply]; rw [add_sub_cancel_right])
/-- Scalar parity recurrence for the residue-conditioned first moments `condMean w t j`. -/
theorem condMean_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condMean w t j = (1 / 2 : ℝ) * condMean w (t / 2 + (t * j) % 2) (j / 2) +
      (1 / 2 : ℝ) * condMean w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2)) +
      (1 / 2 : ℝ) * ((stepPhi w t j : ℝ) + (stepPhi w t (2 ^ (w.length - 1) + j) : ℝ)) := by
  set t' := t / 2 + (t * j) % 2
  have h₀ := (hasSum_mul_condBlockDiffDensity_sub hw t' (j / 2) (stepPhi w t j)).mul_left (1 / 2)
  have h₁ := (hasSum_mul_condBlockDiffDensity_sub hw t' (j / 2 + 2 ^ (w.length - 2))
    (stepPhi w t (2 ^ (w.length - 1) + j))).mul_left (1 / 2)
  have htot : HasSum (fun k : ℤ ↦ (k : ℝ) * condBlockDiffDensity w t j k)
      ((1 / 2 : ℝ) * (condMean w t' (j / 2) + (stepPhi w t j : ℝ)) +
        (1 / 2 : ℝ) * (condMean w t' (j / 2 + 2 ^ (w.length - 2)) +
          (stepPhi w t (2 ^ (w.length - 1) + j) : ℝ))) :=
    (h₀.add h₁).congr_fun fun k ↦ by
      rw [condBlockDiffDensity_recurrence hw t j k]; dsimp only [t']; ring
  rw [condMean_def, htot.tsum_eq]; ring
/-- At `t = 0`, every residue-conditioned mean `condMean w 0 j` vanishes. -/
theorem condMean_zero (w : List Bool) (j : ℕ) : condMean w 0 j = 0 := by
  rw [condMean_def]; convert tsum_zero with k
  rw [condBlockDiffDensity_zero]; split_ifs with hk <;> simp [hk]
/-- At `t = 0`, the mean vector `condMeanVec w 0` is zero. -/
theorem condMeanVec_zero (w : List Bool) : condMeanVec w 0 = 0 := by ext j; simp [condMean_zero]
private lemma realMatA_mulVec_apply {w : List Bool} (hw : 2 ≤ w.length)
    (v : StateIdx w → ℝ) (j : StateIdx w) : (realMatA w *ᵥ v) j =
      (1 / 2 : ℝ) * v ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩ +
        (1 / 2 : ℝ) * v ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩ := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [realMatA_def, add_mul]; rw [Finset.sum_add_distrib]
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  congr 1
  · rw [Finset.sum_eq_single k₁] <;>
      [simp [k₁]; (intro k _ hk; simp [show k.1 ≠ j.1 / 2 from fun h ↦ hk (Fin.ext h)]);
       (intro h; exact absurd (Finset.mem_univ k₁) h)]
  · rw [Finset.sum_eq_single k₂] <;>
      [simp [k₂];
       (intro k _ hk; simp [show k.1 ≠ j.1 / 2 + 2 ^ (w.length - 2) from fun h ↦ hk (Fin.ext h)]);
       (intro h; exact absurd (Finset.mem_univ k₂) h)]
private lemma realMatB_mulVec_apply (w : List Bool) (v : StateIdx w → ℝ) (j : StateIdx w) :
    (realMatB w *ᵥ v) j = if j.1 % 2 = 0 then (realMatA w *ᵥ v) j else 0 := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  split_ifs with hj <;> simp [realMatB_def, hj]
private lemma realMatC_mulVec_apply (w : List Bool) (v : StateIdx w → ℝ) (j : StateIdx w) :
    (realMatC w *ᵥ v) j = if j.1 % 2 = 1 then (realMatA w *ᵥ v) j else 0 := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  split_ifs with hj <;> simp [realMatC_def, hj]
/-- Even-step matrix recurrence `M_{2t} = A M_t + U_{2t}` for `2 ≤ |w|`. -/
theorem condMeanVec_two_mul {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    condMeanVec w (2 * t) = realMatA w *ᵥ condMeanVec w t + meanForcingVec w (2 * t) := by
  ext j
  rw [Pi.add_apply, condMeanVec_apply, realMatA_mulVec_apply hw, meanForcingVec_apply hw,
    condMeanVec_apply, condMeanVec_apply, condMean_recurrence hw (2 * t) j.1,
    show (2 * t) / 2 = t by omega, show (2 * t * j.1) % 2 = 0 by rw [mul_assoc]; omega, add_zero]
/-- Odd-step matrix recurrence `M_{2t + 1} = B M_t + C M_{t + 1} + U_{2t + 1}` for `2 ≤ |w|`. -/
theorem condMeanVec_two_mul_add_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    condMeanVec w (2 * t + 1) = realMatB w *ᵥ condMeanVec w t +
      realMatC w *ᵥ condMeanVec w (t + 1) + meanForcingVec w (2 * t + 1) := by
  ext j
  rw [Pi.add_apply, Pi.add_apply, condMeanVec_apply, realMatB_mulVec_apply, realMatC_mulVec_apply,
    meanForcingVec_apply hw, condMean_recurrence hw (2 * t + 1) j.1,
    show (2 * t + 1) / 2 = t by omega,
    show ((2 * t + 1) * j.1) % 2 = j.1 % 2 by
      rw [Nat.mul_mod, show (2 * t + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hj, realMatA_mulVec_apply hw]

/-! ### 3. Dyadic Cesàro limit representation of `condMean` -/
private lemma binLen_le_of_lt_two_pow {x K : ℕ} (hx : x < 2 ^ K) : binLen x ≤ K := by
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
    ((two_pow_pred_le_of_ne_zero hx0).trans_lt hx)
  rw [← binLen_def] at hlt; omega
private lemma blockCount_le_add_binLen {w : List Bool} (hw : 2 ≤ w.length) (x : ℕ) :
    blockCount w x ≤ w.length + binLen x := by
  rw [blockCount_def]; exact (Nat.listWordCount_le w _).trans (by simp [← binLen_def]; omega)
private noncomputable def modBlockCount (w : List Bool) (m : ℕ) : ℤ :=
  if w = List.replicate w.length false then (blockCount w m : ℤ) - binLen m else blockCount w m
private lemma blockDiff_eq_modBlockCount_sub (w : List Bool) (t m : ℕ) :
    blockDiff w t m = modBlockCount w (m + t) - modBlockCount w m := by
  rw [blockDiff_def, modBlockCount, modBlockCount]; split_ifs <;> ring
private lemma abs_modBlockCount_le {w : List Bool} (hw : 2 ≤ w.length) (m : ℕ) :
    |(modBlockCount w m : ℝ)| ≤ (w.length : ℝ) + 2 * (binLen m : ℝ) := by
  have hc : (blockCount w m : ℝ) ≤ (w.length : ℝ) + (binLen m : ℝ) :=
    mod_cast blockCount_le_add_binLen hw m
  have hn : (0 : ℝ) ≤ blockCount w m := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ binLen m := Nat.cast_nonneg _
  rw [modBlockCount]; split_ifs <;> { push_cast; rw [abs_le]; constructor <;> linarith }
private lemma sum_fiberwise_condBlockDiffSet (w : List Bool) (t j : ℕ) (A : Finset ℕ)
    (S : Finset ℤ) (hmaps : ∀ n ∈ A, blockDiff w t (2 ^ (w.length - 1) * n + j) ∈ S) :
    (∑ n ∈ A, (blockDiff w t (2 ^ (w.length - 1) * n + j) : ℝ)) =
      ∑ k ∈ S, (k : ℝ) * ((A.filter (· ∈ condBlockDiffSet w t j k)).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ n ∈ A.filter (fun n ↦ blockDiff w t (2 ^ (w.length - 1) * n + j) = k),
      (blockDiff w t (2 ^ (w.length - 1) * n + j) : ℝ) = (k : ℝ) := fun n hn ↦ by
    rw [(Finset.mem_filter.mp hn).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
private lemma tendsto_Icc_half_atTop :
    Tendsto (fun lam : ℕ ↦ Finset.Icc (-(lam / 2 : ℕ) : ℤ) (lam / 2 : ℕ)) atTop atTop := by
  rw [tendsto_atTop]; intro F
  refine eventually_atTop.mpr ⟨2 * F.sup Int.natAbs, fun lam hlam k hk ↦ ?_⟩
  have hle : k.natAbs ≤ lam / 2 := (Finset.le_sup (f := Int.natAbs) hk).trans (by omega)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
/-- Dyadic Cesàro limit representation
`m^w_{t, j} = lim_{λ → ∞} 2^{-λ} ∑_{n < 2^λ} d^w_t(2^{|w|-1} n + j)` for `j < 2 ^ (|w| - 1)`. -/
theorem tendsto_dyadic_condMean {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {j : ℕ}
    (hj : j < 2 ^ (w.length - 1)) : Filter.Tendsto (fun lam : ℕ ↦ (1 / (2 : ℝ) ^ lam) *
      ∑ n ∈ Finset.range (2 ^ lam), (blockDiff w t (2 ^ (w.length - 1) * n + j) : ℝ))
      Filter.atTop (nhds (condMean w t j)) := by
  by_cases hconst : w = List.replicate w.length false ∨ w = List.replicate w.length true
  · let S : ℕ → Finset ℤ := fun lam ↦ Finset.Icc (-(lam / 2 : ℕ) : ℤ) (lam / 2 : ℕ)
    let g : ℕ → ℤ := fun n ↦ blockDiff w t (2 ^ (w.length - 1) * n + j)
    let mainTerm : ℕ → ℝ := fun lam ↦ ∑ k ∈ S lam, (k : ℝ) * condBlockDiffDensity w t j k
    let remTerm : ℕ → ℝ := fun lam ↦
      (1 / (2 : ℝ) ^ lam) * ∑ n ∈ (Finset.range (2 ^ lam)).filter (fun n ↦ g n ∉ S lam), (g n : ℝ)
    let totAbs : ℝ := ∑' k : ℤ, |(k : ℝ)| * condBlockDiffDensity w t j k
    let tailAbs : ℕ → ℝ := fun lam ↦ totAbs - ∑ k ∈ S lam, |(k : ℝ)| * condBlockDiffDensity w t j k
    have hmain_lim : Tendsto mainTerm atTop (𝓝 (condMean w t j)) :=
      condMean_def w t j ▸ (summable_mul_condBlockDiffDensity hw t j).hasSum.comp
        tendsto_Icc_half_atTop
    have htail_lim : Tendsto (fun lam ↦ 12 * tailAbs lam) atTop (𝓝 0) := by
      have hsub : Tendsto tailAbs atTop (𝓝 (totAbs - totAbs)) := (tendsto_const_nhds).sub
        ((summable_abs_mul_condBlockDiffDensity hw t j).hasSum.comp tendsto_Icc_half_atTop)
      rw [sub_self] at hsub; simpa only [mul_zero] using hsub.const_mul 12
    let L₀ : ℕ := 4 * (binLen t + w.length + 2)
    have hcard_eq : ∀ (lam : ℕ) (k : ℤ), k ∈ S lam →
        ((Finset.range (2 ^ lam)).filter (fun n ↦ g n ∈ S lam)).filter (fun n ↦ g n = k) =
          (Finset.range (2 ^ lam)).filter (· ∈ condBlockDiffSet w t j k) := fun lam k hk ↦ by
      ext n; simp only [Finset.mem_filter, mem_condBlockDiffSet, g]
      exact ⟨fun ⟨⟨hn, _⟩, hnk⟩ ↦ ⟨hn, hnk⟩, fun ⟨hn, hnk⟩ ↦ ⟨⟨hn, hnk ▸ hk⟩, hnk⟩⟩
    have hsplit_eq : ∀ lam ≥ L₀, (1 / (2 : ℝ) ^ lam) * ∑ n ∈ Finset.range (2 ^ lam), (g n : ℝ) =
        mainTerm lam + remTerm lam := fun lam hlam ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ lam)) (fun n ↦ g n ∈ S lam),
        mul_add]; congr 1
      rw [sum_fiberwise_condBlockDiffSet w t j _ (S lam) fun n hn ↦ (Finset.mem_filter.mp hn).2,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_abs : k.natAbs ≤ lam / 2 := by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega
      have hce : ((Finset.range (2 ^ lam)).filter (fun n ↦ g n ∈ S lam)).filter
          (· ∈ condBlockDiffSet w t j k) =
          (Finset.range (2 ^ lam)).filter (· ∈ condBlockDiffSet w t j k) := hcard_eq lam k hk
      rw [hce, card_condBlockDiffSet_inter_range_two_pow hw hconst t hj k
        (by dsimp [L₀] at hlam; omega)]; field_simp
    have hrem_bd : ∀ lam ≥ L₀, |remTerm lam| ≤ 12 * tailAbs lam := fun lam hlam ↦ by
      have hpt : ∀ n ∈ Finset.range (2 ^ lam), |(g n : ℝ)| ≤ 6 * (lam : ℝ) := fun n hn ↦ by
        rw [Finset.mem_range] at hn; set m := 2 ^ (w.length - 1) * n + j
        have hm_lt : m < 2 ^ ((w.length - 1) + lam) :=
          (by rw [mul_add, mul_one]; omega : m < 2 ^ (w.length - 1) * (n + 1)).trans_le
            (by rw [pow_add]; exact Nat.mul_le_mul_left _ (by omega))
        have ht_lt : t < 2 ^ binLen t := by
          simpa [← binLen_def] using lt_two_pow_length_canonicalBin t
        have hmt_lt : m + t < 2 ^ ((w.length - 1) + lam + binLen t + 1) := by
          have := Nat.pow_le_pow_right (n := 2) (by omega)
            (Nat.le_add_right (w.length - 1 + lam) (binLen t))
          have := Nat.pow_le_pow_right (n := 2) (by omega)
            (Nat.le_add_left (binLen t) (w.length - 1 + lam))
          rw [pow_succ]; omega
        have hb1 : (binLen m : ℝ) ≤ ((w.length - 1 + lam : ℕ) : ℝ) :=
          mod_cast binLen_le_of_lt_two_pow hm_lt
        have hb2 : (binLen (m + t) : ℝ) ≤ ((w.length - 1 + lam + binLen t + 1 : ℕ) : ℝ) :=
          mod_cast binLen_le_of_lt_two_pow hmt_lt
        have habs_sub : |(g n : ℝ)| ≤
            |(modBlockCount w (m + t) : ℝ)| + |(modBlockCount w m : ℝ)| := by
          dsimp [g]; rw [blockDiff_eq_modBlockCount_sub, Int.cast_sub]; exact abs_sub _ _
        have hlam_real : (4 * (binLen t + w.length + 2) : ℝ) ≤ (lam : ℝ) := mod_cast hlam
        have hw1 : (1 : ℝ) ≤ (w.length : ℝ) := mod_cast (by omega : 1 ≤ w.length)
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at hb1
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at hb2
        linarith [abs_modBlockCount_le hw (m + t), abs_modBlockCount_le hw m]
      set Rset := (Finset.range (2 ^ lam)).filter (fun n ↦ g n ∉ S lam)
      set Iset := (Finset.range (2 ^ lam)).filter (fun n ↦ g n ∈ S lam)
      have hcard_I : (Iset.card : ℝ) =
          (2 : ℝ) ^ lam * ∑ k ∈ S lam, condBlockDiffDensity w t j k := by
        have h1 := (Finset.sum_fiberwise_of_maps_to (s := Iset) (t := S lam) (g := g)
          (f := fun _ ↦ (1 : ℕ)) fun n hn ↦ (Finset.mem_filter.mp hn).2).symm
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
        rw [h1.trans (Finset.sum_congr rfl fun k hk ↦ congrArg Finset.card (hcard_eq lam k hk)),
          Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_abs : k.natAbs ≤ lam / 2 := by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega
        exact card_condBlockDiffSet_inter_range_two_pow hw hconst t hj k
          (by dsimp [L₀] at hlam; omega)
      have hcard_R : (1 / (2 : ℝ) ^ lam) * (Rset.card : ℝ) =
          1 - ∑ k ∈ S lam, condBlockDiffDensity w t j k := by
        have hsum_nat := Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ lam))
          (fun n ↦ g n ∈ S lam) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at hsum_nat
        have htot_card : (Iset.card : ℝ) + (Rset.card : ℝ) = (2 : ℝ) ^ lam := mod_cast hsum_nat
        rw [hcard_I] at htot_card; have : (2 : ℝ) ^ lam ≠ 0 := by positivity
        field_simp at htot_card ⊢; linarith
      have hrem_step1 : |remTerm lam| ≤
          6 * (lam : ℝ) * (1 - ∑ k ∈ S lam, condBlockDiffDensity w t j k) := by
        dsimp only [remTerm]; rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / (2 : ℝ) ^ lam))]
        calc (1 / (2 : ℝ) ^ lam) * |∑ n ∈ Rset, (g n : ℝ)|
            ≤ (1 / (2 : ℝ) ^ lam) * ∑ _n ∈ Rset, 6 * (lam : ℝ) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun n hn ↦ hpt n (Finset.mem_filter.mp hn).1)) (by positivity)
          _ = 6 * (lam : ℝ) * (1 - ∑ k ∈ S lam, condBlockDiffDensity w t j k) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← hcard_R]; ring
      refine hrem_step1.trans ?_
      have hu_lim : Tendsto (fun F : Finset ℤ ↦ 6 * (lam : ℝ) *
          ((∑ k ∈ F, condBlockDiffDensity w t j k) -
            ∑ k ∈ S lam, condBlockDiffDensity w t j k)) atTop
          (𝓝 (6 * (lam : ℝ) * (1 - ∑ k ∈ S lam, condBlockDiffDensity w t j k))) :=
        (Tendsto.sub (hasSum_condBlockDiffDensity hw t j) tendsto_const_nhds).const_mul _
      refine le_of_tendsto hu_lim (eventually_ge_atTop (S lam) |>.mono fun F hFS ↦ ?_)
      have hsdiff1 := (Finset.sum_sdiff hFS (f := condBlockDiffDensity w t j)).symm
      have hsdiff2 := (Finset.sum_sdiff hFS
        (f := fun k : ℤ ↦ |(k : ℝ)| * condBlockDiffDensity w t j k)).symm
      have hF_le : (∑ k ∈ F, |(k : ℝ)| * condBlockDiffDensity w t j k) ≤ totAbs :=
        (summable_abs_mul_condBlockDiffDensity hw t j).sum_le_tsum F fun k _ ↦
          mul_nonneg (abs_nonneg _) (condBlockDiffDensity_nonneg w t j k)
      have hterm_le : 6 * (lam : ℝ) * (∑ k ∈ F \ S lam, condBlockDiffDensity w t j k) ≤
          12 * ∑ k ∈ F \ S lam, |(k : ℝ)| * condBlockDiffDensity w t j k := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hnot : ¬ (-(lam / 2 : ℕ) : ℤ) ≤ k ∨ ¬ k ≤ (lam / 2 : ℕ) := by
          rw [← not_and_or]; exact Finset.mem_Icc.not.mp (Finset.mem_sdiff.mp hk).2
        have h2 : lam ≤ 2 * k.natAbs := by omega
        have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have hreal : (lam : ℝ) ≤ 2 * |(k : ℝ)| := hcast ▸ (mod_cast h2)
        nlinarith [condBlockDiffDensity_nonneg w t j k]
      have h1 : (∑ k ∈ F, condBlockDiffDensity w t j k) - ∑ k ∈ S lam, condBlockDiffDensity w t j k
          = ∑ k ∈ F \ S lam, condBlockDiffDensity w t j k := by linarith
      rw [h1]; dsimp [tailAbs]; linarith
    have hrem_lim : Tendsto remTerm atTop (𝓝 0) :=
      squeeze_zero_norm' (eventually_ge_atTop L₀ |>.mono fun lam hlam ↦ by
        rw [Real.norm_eq_abs]; exact hrem_bd lam hlam) htail_lim
    refine (by simpa using hmain_lim.add hrem_lim :
      Tendsto (fun lam ↦ mainTerm lam + remTerm lam) atTop (𝓝 (condMean w t j))).congr' ?_
    filter_upwards [eventually_ge_atTop L₀] with lam hlam using (hsplit_eq lam hlam).symm
  · push Not at hconst; obtain ⟨hw0, hw1⟩ := hconst
    let B : ℤ := (binLen t + 4 : ℕ); let S : Finset ℤ := Finset.Icc (-B) B
    have hmaps : ∀ n : ℕ, blockDiff w t (2 ^ (w.length - 1) * n + j) ∈ S := fun n ↦ by
      have hbd := abs_blockDiff_le_of_not_const_word hw hw0 hw1 t (2 ^ (w.length - 1) * n + j)
      have hB : |(blockDiff w t (2 ^ (w.length - 1) * n + j) : ℝ)| ≤ (B : ℝ) := by
        dsimp [B]; push_cast; linarith
      rw [← Int.cast_abs, Int.cast_le] at hB; exact Finset.mem_Icc.mpr (abs_le.mp hB)
    have hzero_out : ∀ k ∉ S, condBlockDiffDensity w t j k = 0 := fun k hk ↦ by
      have hgt : (B : ℝ) < |(k : ℝ)| := by
        rw [← Int.cast_abs, Int.cast_lt]
        by_contra! hle; exact hk (Finset.mem_Icc.mpr (abs_le.mp hle))
      have hempty_all : blockDiffSet w t k = ∅ :=
        blockDiffSet_eq_empty_of_not_const_word hw hw0 hw1 t
          (by dsimp [B] at hgt; push_cast at hgt; linarith)
      have hempty_cond : condBlockDiffSet w t j k = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
          have : 2 ^ (w.length - 1) * n + j ∈ blockDiffSet w t k := hn
          rw [hempty_all] at this; exact this
      rw [condBlockDiffDensity_def, hempty_cond, setAsymptoticDensity_empty]
    have hpow_top : Tendsto (fun lam : ℕ ↦ 2 ^ lam) atTop atTop :=
      StrictMono.tendsto_atTop fun _ _ hlt ↦ Nat.pow_lt_pow_right (by omega) hlt
    have hterm_lim : ∀ k ∈ S, Tendsto (fun lam : ℕ ↦ (k : ℝ) *
        (((Finset.range (2 ^ lam)).filter (· ∈ condBlockDiffSet w t j k)).card / (2 : ℝ) ^ lam))
        atTop (𝓝 ((k : ℝ) * condBlockDiffDensity w t j k)) := fun k _ ↦
      (((hasAsymptoticDensity_condBlockDiffSet hw t j k).comp hpow_top).const_mul _).congr fun lam ↦
        by simp [Function.comp_apply, natInitialDensity_def, natInitialCount_eq_card_filter]
    rw [condMean_def, tsum_eq_sum fun k hk ↦ by rw [hzero_out k hk, mul_zero]]
    refine (tendsto_finsetSum S hterm_lim).congr fun lam ↦ ?_
    rw [sum_fiberwise_condBlockDiffSet w t j (Finset.range (2 ^ lam)) S fun n _ ↦ hmaps n,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Prefix-suffix overlap set `𝒫^w(v)` and closed finite-sum formulas -/
/-- Set `𝒫^w(v)` of nonempty prefixes of `v` that are simultaneously suffixes of `w`. -/
def prefixSuffixSet (w v : List Bool) : Finset (List Bool) :=
  ((Finset.Icc 1 v.length).image (fun m ↦ v.take m)).filter (fun p ↦ p <:+ w)
theorem prefixSuffixSet_def (w v : List Bool) : prefixSuffixSet w v =
    ((Finset.Icc 1 v.length).image (fun m ↦ v.take m)).filter (fun p ↦ p <:+ w) := rfl
/-- Membership characterization for `prefixSuffixSet w v`. -/
theorem mem_prefixSuffixSet_iff (w v p : List Bool) :
    p ∈ prefixSuffixSet w v ↔ p ≠ [] ∧ p <+: v ∧ p <:+ w := by
  simp only [prefixSuffixSet_def, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨⟨m, ⟨hm1, hmv⟩, htake⟩, hsuf⟩ ↦ ?_, fun ⟨hne, hpre, hsuf⟩ ↦ ?_⟩
  · subst htake; refine ⟨?_, List.take_prefix m v, hsuf⟩
    rw [← List.length_pos_iff_ne_nil, List.length_take_of_le hmv]; omega
  · rcases hpre with ⟨q, rfl⟩
    exact ⟨⟨p.length, ⟨List.length_pos_iff_ne_nil.mpr hne, by simp⟩, List.take_left⟩, hsuf⟩
private def finTwoPowAddEquiv' {a b c : ℕ} (h : a + b = c) :
    Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ c) where
  toFun p := ⟨2 ^ b * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [← h, pow_add]; nlinarith⟩
  invFun x := (⟨x.1 / 2 ^ b, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add, h]; exact x.2)⟩,
    ⟨x.1 % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩)
  left_inv := fun ⟨p1, p2⟩ ↦ by
    ext <;> dsimp only
    · rw [Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt p2.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p2.2]
  right_inv x := by ext; dsimp only; exact Nat.div_add_mod x.1 (2 ^ b)
private lemma wordOfNat_split' {a b c : ℕ} (h : a + b = c) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    wordOfNat c (2 ^ b * x.1 + y.1) = wordOfNat a x.1 ++ wordOfNat b y.1 := by
  have hlt : 2 ^ b * x.1 + y.1 < 2 ^ c := (finTwoPowAddEquiv' h (x, y)).2
  rw [← binWordVal_inj_of_length_eq (by simp [h]), binWordVal_wordOfNat_of_lt hlt,
    binWordVal_append, length_wordOfNat, binWordVal_wordOfNat_of_lt x.2,
    binWordVal_wordOfNat_of_lt y.2]
private lemma sum_image_take_Icc {α : Type*} [AddCommMonoid α] (z : List Bool)
    (f : List Bool → α) : (∑ p ∈ (Finset.Icc 1 z.length).image (fun m ↦ z.take m), f p) =
      ∑ i ∈ Finset.range z.length, f (z.take (i + 1)) := by
  rw [Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ by
    have hlen := congrArg List.length heq
    rwa [List.length_take_of_le (Finset.mem_Icc.mp hm₁).2,
      List.length_take_of_le (Finset.mem_Icc.mp hm₂).2] at hlen]
  generalize z.length = n; induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]
/-- Double-counting identity `∑_{u ∈ {0, 1}^{|w|-1}} |u ++ z|_w = ∑_{p ∈ 𝒫^w(z)} 2 ^ (|p| - 1)` for
`2 ≤ |w|` and `|z| = |w| - 1`. -/
theorem sum_listWordCount_append_eq_sum_prefixSuffixSet {w z : List Bool} (hw : 2 ≤ w.length)
    (hz : z.length = w.length - 1) : (∑ u : Fin (2 ^ (w.length - 1)),
      Nat.listWordCount w (wordOfNat (w.length - 1) u.1 ++ z)) =
      ∑ p ∈ prefixSuffixSet w z, 2 ^ (p.length - 1) := by
  set r := w.length - 1
  have hlhs : ∀ u : Fin (2 ^ r), Nat.listWordCount w (wordOfNat r u.1 ++ z) =
      ∑ i ∈ Finset.range r, if (wordOfNat r u.1).drop i ++ z.take (i + 1) = w then 1 else 0 :=
      fun u ↦ by
    rw [Nat.listWordCount_eq_card_filter_take_drop, Finset.card_filter,
      show (wordOfNat r u.1 ++ z).length + 1 - w.length = r by simp [hz, r]; omega]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append, List.length_drop,
      length_wordOfNat, List.take_of_length_le (by rw [List.length_drop, length_wordOfNat]; omega),
      show w.length - (r - i) = i + 1 by omega]
  simp_rw [hlhs]; rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range r,
      (∑ u : Fin (2 ^ r), if (wordOfNat r u.1).drop i ++ z.take (i + 1) = w then 1 else 0) =
        if z.take (i + 1) <:+ w then 2 ^ i else 0 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hsuf_iff : z.take (i + 1) <:+ w ↔ z.take (i + 1) = w.drop (r - i) := by
      refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun heq ↦ heq ▸ List.drop_suffix (r - i) w⟩
      have hlen := congrArg List.length hs
      simp only [List.length_append, List.length_take_of_le (by omega : i + 1 ≤ z.length)] at hlen
      rw [← hs, show r - i = s.length by omega, List.drop_left]
    have happend_iff : ∀ u : Fin (2 ^ r), ((wordOfNat r u.1).drop i ++ z.take (i + 1) = w) ↔
        ((wordOfNat r u.1).drop i = w.take (r - i) ∧ z.take (i + 1) = w.drop (r - i)) :=
      fun u ↦ ⟨fun h ↦ List.append_inj (h.trans (List.take_append_drop (r - i) w).symm)
        (by rw [List.length_drop, length_wordOfNat, List.length_take_of_le (by omega)]),
        fun ⟨h1, h2⟩ ↦ by rw [h1, h2, List.take_append_drop]⟩
    simp_rw [happend_iff]
    by_cases hsuf : z.take (i + 1) <:+ w
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hsuf).elim]; simp_rw [hsuf_iff.mp hsuf, and_true]
      have hsplit : i + (r - i) = r := by omega
      rw [← Equiv.sum_comp (finTwoPowAddEquiv' hsplit), Fintype.sum_prod_type]
      have hdrop_eq : ∀ (x : Fin (2 ^ i)) (y : Fin (2 ^ (r - i))),
          (wordOfNat r (finTwoPowAddEquiv' hsplit (x, y)).1).drop i = wordOfNat (r - i) y.1 :=
        fun x y ↦ (wordOfNat_split' hsplit x y ▸ List.drop_left' (length_wordOfNat i x.1) :
          (wordOfNat r (2 ^ (r - i) * x.1 + y.1)).drop i = _)
      simp_rw [hdrop_eq]
      set s := w.take (r - i); have hs_len : s.length = r - i := List.length_take_of_le (by omega)
      let y₀ : Fin (2 ^ (r - i)) := ⟨binWordVal s, hs_len ▸ binWordVal_lt_two_pow s⟩
      have hrow : ∀ _x : Fin (2 ^ i),
          (∑ y : Fin (2 ^ (r - i)), if wordOfNat (r - i) y.1 = s then 1 else 0) = 1 := fun _ ↦ by
        rw [Finset.sum_eq_single y₀]
        · simp [show wordOfNat (r - i) y₀.1 = s by simpa [y₀, hs_len] using wordOfNat_binWordVal s]
        · intro y _ hy; simp [show wordOfNat (r - i) y.1 ≠ s from fun heq ↦ hy <| Fin.ext <| by
            have hv := congrArg binWordVal heq; rwa [binWordVal_wordOfNat_of_lt y.2] at hv]
        · intro h; exact absurd (Finset.mem_univ y₀) h
      rw [Finset.sum_congr rfl fun x _ ↦ hrow x]; simp
    · simp [hsuf, hsuf_iff.not.mp hsuf]
  rw [Finset.sum_congr rfl hinner, prefixSuffixSet_def, Finset.sum_filter, sum_image_take_Icc z, hz]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  rw [List.length_take_of_le (by omega : i + 1 ≤ z.length), Nat.add_sub_cancel]
private lemma modBlockCount_sub_no_carry {w x y u : List Bool} (v : List Bool) (hw : 2 ≤ w.length)
    (hx : x.length = w.length - 1) (hy : y.length = w.length - 1) (hu : u.length = w.length - 1) :
    modBlockCount w (binWordVal (v ++ u ++ y)) - modBlockCount w (binWordVal (v ++ u ++ x)) =
      (Nat.listWordCount w (u ++ y) : ℤ) - Nat.listWordCount w (u ++ x) := by
  rcases le_or_gt (binWordVal x) (binWordVal y) with hle | hgt
  · have hadd : binWordVal (v ++ u ++ y) =
        binWordVal (v ++ u ++ x) + (binWordVal y - binWordVal x) := by
      simp only [binWordVal_append, hx, hy]; omega
    rw [hadd, ← blockDiff_eq_modBlockCount_sub,
      blockDiff_no_carry v hw (hx.trans hy.symm) hu (by omega)]
  · have hadd : binWordVal (v ++ u ++ x) =
        binWordVal (v ++ u ++ y) + (binWordVal x - binWordVal y) := by
      simp only [binWordVal_append, hx, hy]; omega
    have hbd := blockDiff_no_carry v hw (hy.trans hx.symm) hu
      (show binWordVal x = binWordVal y + (binWordVal x - binWordVal y) by omega)
    rw [blockDiff_eq_modBlockCount_sub, ← hadd] at hbd; omega
private lemma sum_range_shift_sub (H : ℕ → ℝ) (N q : ℕ) :
    (∑ n ∈ Finset.range N, H (n + q)) - (∑ n ∈ Finset.range N, H n) =
      ∑ i ∈ Finset.range q, (H (N + i) - H i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := Finset.sum_range_succ (fun n ↦ H (n + q)) N
    have h2 := Finset.sum_range_succ' (fun n ↦ H (n + q)) N
    simp_rw [zero_add, show ∀ x : ℕ, x + 1 + q = x + (q + 1) by intro x; omega] at h2
    rw [Finset.sum_range_succ]; linarith
/-- Closed finite-sum word-count formula for `condMean w t j`:
`m^w_{t, j} = 2^{-(ℓ - 1)} ∑_{u ∈ {0, 1}^{ℓ - 1}} (|u ++ y|_w - |u ++ x|_w)`. -/
theorem condMean_eq_sum_listWordCount {w x y : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (hx : x.length = w.length - 1) (hy : y.length = w.length - 1)
    (hjx : binWordVal x = j % 2 ^ (w.length - 1))
    (hjy : binWordVal y = (j + t) % 2 ^ (w.length - 1)) : condMean w t j =
      (1 / (2 : ℝ) ^ (w.length - 1)) * ∑ u : Fin (2 ^ (w.length - 1)),
        ((Nat.listWordCount w (wordOfNat (w.length - 1) u.1 ++ y) : ℝ) -
          (Nat.listWordCount w (wordOfNat (w.length - 1) u.1 ++ x) : ℝ)) := by
  set r := w.length - 1; set M := 2 ^ r
  set j₀ := j % M; set j₁ := (j₀ + t) % M; set q := (j₀ + t) / M
  have hj₀_lt : j₀ < M := Nat.mod_lt _ (Nat.two_pow_pos r)
  have hjy₁ : binWordVal y = j₁ := by dsimp [j₁, j₀, M, r]; rw [Nat.mod_add_mod]; exact hjy
  have hadd_jt : j₀ + t = M * q + j₁ := (Nat.div_add_mod (j₀ + t) M).symm
  rw [condMean_mod_j w t j]
  set target : ℝ := (1 / (2 : ℝ) ^ r) * ∑ u : Fin M,
    ((Nat.listWordCount w (wordOfNat r u.1 ++ y) : ℝ) -
      (Nat.listWordCount w (wordOfNat r u.1 ++ x) : ℝ))
  let H : ℕ → ℝ := fun n ↦ (modBlockCount w (M * n + j₁) : ℝ)
  let errTerm : ℕ → ℝ := fun lam ↦
    (1 / (2 : ℝ) ^ lam) * ∑ i ∈ Finset.range q, (H (2 ^ lam + i) - H i)
  have hdecomp : ∀ lam ≥ r,
      (1 / (2 : ℝ) ^ lam) * ∑ n ∈ Finset.range (2 ^ lam), (blockDiff w t (M * n + j₀) : ℝ) =
        target + errTerm lam := fun lam hlam ↦ by
    have hstep : ∀ n : ℕ, (blockDiff w t (M * n + j₀) : ℝ) =
        ((modBlockCount w (M * n + j₁) : ℝ) - (modBlockCount w (M * n + j₀) : ℝ)) +
          (H (n + q) - H n) := fun n ↦ by
      rw [blockDiff_eq_modBlockCount_sub,
        show M * n + j₀ + t = M * (n + q) + j₁ by linear_combination hadd_jt]
      dsimp [H]; push_cast; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_range_shift_sub H (2 ^ lam) q, mul_add]; congr 1
    let d := lam - r; have hd_add : d + r = lam := by omega
    have hmain_sum : (∑ n ∈ Finset.range (2 ^ lam), (modBlockCount w (M * n + j₁) : ℝ) -
        ∑ n ∈ Finset.range (2 ^ lam), (modBlockCount w (M * n + j₀) : ℝ)) =
        (2 : ℝ) ^ d * ∑ u : Fin M, ((Nat.listWordCount w (wordOfNat r u.1 ++ y) : ℝ) -
          (Nat.listWordCount w (wordOfNat r u.1 ++ x) : ℝ)) := by
      rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range,
        ← Equiv.sum_comp (finTwoPowAddEquiv' hd_add), Fintype.sum_prod_type]
      have hpair : ∀ (v : Fin (2 ^ d)) (u : Fin (2 ^ r)),
          ((modBlockCount w (M * (finTwoPowAddEquiv' hd_add (v, u)).1 + j₁) : ℝ) -
            (modBlockCount w (M * (finTwoPowAddEquiv' hd_add (v, u)).1 + j₀) : ℝ)) =
            ((Nat.listWordCount w (wordOfNat r u.1 ++ y) : ℝ) -
              (Nat.listWordCount w (wordOfNat r u.1 ++ x) : ℝ)) := fun v u ↦ by
        have hvx : binWordVal (wordOfNat d v.1 ++ wordOfNat r u.1 ++ x) =
            M * (finTwoPowAddEquiv' hd_add (v, u)).1 + j₀ := by
          rw [binWordVal_append, binWordVal_append, hx, length_wordOfNat, hjx,
            binWordVal_wordOfNat_of_lt v.2, binWordVal_wordOfNat_of_lt u.2]; rfl
        have hvy : binWordVal (wordOfNat d v.1 ++ wordOfNat r u.1 ++ y) =
            M * (finTwoPowAddEquiv' hd_add (v, u)).1 + j₁ := by
          rw [binWordVal_append, binWordVal_append, hy, length_wordOfNat, hjy₁,
            binWordVal_wordOfNat_of_lt v.2, binWordVal_wordOfNat_of_lt u.2]; rfl
        rw [← hvx, ← hvy]
        exact_mod_cast modBlockCount_sub_no_carry _ hw hx hy (length_wordOfNat r u.1)
      simp_rw [hpair]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hmain_sum, show (2 : ℝ) ^ lam = (2 : ℝ) ^ d * (2 : ℝ) ^ r by rw [← pow_add, hd_add]]
    dsimp [target]; field_simp
  have herr_lim : Tendsto errTerm atTop (𝓝 0) := by
    have hlin_zero : Tendsto (fun lam : ℕ ↦ (lam : ℝ) * (1 / 2 : ℝ) ^ lam) atTop (𝓝 0) := by
      simpa using (summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_atTop_zero
    have hgeo_zero : Tendsto (fun lam : ℕ ↦ (1 / 2 : ℝ) ^ lam) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hsingle : ∀ i ∈ Finset.range q, Tendsto
        (fun lam : ℕ ↦ (1 / (2 : ℝ) ^ lam) * (H (2 ^ lam + i) - H i)) atTop (𝓝 0) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      let C : ℝ := 2 * (w.length : ℝ) + 4 * ((r + q + 2 : ℕ) : ℝ) + |H i|
      have hup : Tendsto
          (fun lam : ℕ ↦ C * (1 / 2 : ℝ) ^ lam + 2 * ((lam : ℝ) * (1 / 2 : ℝ) ^ lam))
          atTop (𝓝 0) := by simpa using (hgeo_zero.const_mul C).add (hlin_zero.const_mul 2)
      refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun lam _ ↦ ?_) hup
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 / (2 : ℝ) ^ lam))]
      have hlt_m : M * (2 ^ lam + i) + j₁ < 2 ^ (r + lam + q + 2) := by
        have hj₁_lt : j₁ < M := Nat.mod_lt _ (Nat.two_pow_pos r)
        have hq_lt : q < 2 ^ (q + 1) := by
          induction q with | zero => simp | succ _ ih => rw [pow_succ]; omega
        have h2 : 2 ^ lam + q < 2 ^ (lam + q + 2) := by
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show lam ≤ lam + q + 1 by omega)
          have := Nat.pow_le_pow_right (n := 2) (by omega) (show q + 1 ≤ lam + q + 1 by omega)
          rw [pow_succ]; omega
        calc M * (2 ^ lam + i) + j₁ < M * (2 ^ lam + i) + M := by omega
          _ ≤ M * (2 ^ lam + q) := by
              rw [show M * (2 ^ lam + i) + M = M * (2 ^ lam + i + 1) by ring]
              exact Nat.mul_le_mul_left M (by omega)
          _ < 2 ^ (r + lam + q + 2) := by
              rw [show r + lam + q + 2 = r + (lam + q + 2) by omega, pow_add]
              exact Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos r)
      have hbl : (binLen (M * (2 ^ lam + i) + j₁) : ℝ) ≤ ((r + q + 2 : ℕ) : ℝ) + (lam : ℝ) := by
        have hcast : (binLen (M * (2 ^ lam + i) + j₁) : ℝ) ≤ ((r + lam + q + 2 : ℕ) : ℝ) :=
          mod_cast binLen_le_of_lt_two_pow hlt_m
        push_cast at hcast ⊢; linarith
      have hH_le : |H (2 ^ lam + i) - H i| ≤ C + 2 * (lam : ℝ) := by
        have habs1 := abs_sub (H (2 ^ lam + i)) (H i)
        have habs2 := abs_modBlockCount_le hw (M * (2 ^ lam + i) + j₁)
        dsimp [H, C] at habs1 ⊢; linarith
      exact (mul_le_mul_of_nonneg_left hH_le (by positivity)).trans_eq
        (by rw [one_div, ← inv_pow, ← one_div]; ring)
    have hsum0 := tendsto_finsetSum (Finset.range q) hsingle
    rw [Finset.sum_const_zero] at hsum0; exact hsum0.congr fun lam ↦ (Finset.mul_sum _ _ _).symm
  have hrhs_lim : Tendsto (fun lam : ℕ ↦ (1 / (2 : ℝ) ^ lam) *
      ∑ n ∈ Finset.range (2 ^ lam), (blockDiff w t (M * n + j₀) : ℝ)) atTop (𝓝 target) := by
    refine (by simpa using (tendsto_const_nhds (x := target)).add herr_lim :
      Tendsto (fun lam ↦ target + errTerm lam) atTop (𝓝 target)).congr' ?_
    filter_upwards [eventually_ge_atTop r] with lam hlam using (hdecomp lam hlam).symm
  exact tendsto_nhds_unique (tendsto_dyadic_condMean hw t hj₀_lt) hrhs_lim
/-- Closed finite-sum prefix-suffix overlap formula for `condMean w t j`:
`m^w_{t, j} = 2^{-(ℓ - 1)} (∑_{p ∈ 𝒫^w(y)} 2^{|p| - 1} - ∑_{p ∈ 𝒫^w(x)} 2^{|p| - 1})`. -/
theorem condMean_eq_sum_prefixSuffixSet {w x y : List Bool} (hw : 2 ≤ w.length) (t j : ℕ)
    (hx : x.length = w.length - 1) (hy : y.length = w.length - 1)
    (hjx : binWordVal x = j % 2 ^ (w.length - 1))
    (hjy : binWordVal y = (j + t) % 2 ^ (w.length - 1)) : condMean w t j =
      (1 / (2 : ℝ) ^ (w.length - 1)) * ((∑ p ∈ prefixSuffixSet w y, (2 : ℝ) ^ (p.length - 1)) -
        (∑ p ∈ prefixSuffixSet w x, (2 : ℝ) ^ (p.length - 1))) := by
  rw [condMean_eq_sum_listWordCount hw t j hx hy hjx hjy, Finset.sum_sub_distrib]
  have h1 := congrArg (Nat.cast (R := ℝ)) (sum_listWordCount_append_eq_sum_prefixSuffixSet hw hy)
  have h2 := congrArg (Nat.cast (R := ℝ)) (sum_listWordCount_append_eq_sum_prefixSuffixSet hw hx)
  push_cast at h1 h2; rw [h1, h2]

/-! ### 5. Zero-sum, periodicity, `ℓ^∞` bound, and unconditioned mean zero -/
private lemma mod_add_sub_cancel {M : ℕ} (hM : 0 < M) (t : ℕ) (a : Fin M) :
    (a.1 + t + (M - t % M)) % M = a.1 := by
  have := Nat.mod_lt t hM; have := Nat.div_add_mod t M
  have heq : a.1 + t + (M - t % M) = M * (t / M + 1) + a.1 :=
    (by omega : a.1 + t + (M - t % M) = M * (t / M) + M + a.1).trans (by ring)
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
private def modAddPerm {M : ℕ} (hM : 0 < M) (t : ℕ) : Equiv.Perm (Fin M) where
  toFun j := ⟨(j.1 + t) % M, Nat.mod_lt _ hM⟩
  invFun k := ⟨(k.1 + (M - t % M)) % M, Nat.mod_lt _ hM⟩
  left_inv j := by ext1; dsimp only; rw [Nat.mod_add_mod]; exact mod_add_sub_cancel hM t j
  right_inv k := by
    ext1; dsimp only; rw [Nat.mod_add_mod, show k.1 + (M - t % M) + t = k.1 + t + (M - t % M)
      by ring]; exact mod_add_sub_cancel hM t k
/-- The residue-conditioned means `condMean w t j` sum to `0` over `0 ≤ j < 2 ^ (|w| - 1)`. -/
theorem sum_condMean_eq_zero {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    (∑ j ∈ Finset.range (2 ^ (w.length - 1)), condMean w t j) = 0 := by
  set r := w.length - 1; set M := 2 ^ r
  let F : List Bool → ℝ := fun z ↦ ∑ p ∈ prefixSuffixSet w z, (2 : ℝ) ^ (p.length - 1)
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ j : Fin M, condMean w t j.1 =
      (1 / (2 : ℝ) ^ r) * (F (wordOfNat r ((modAddPerm (Nat.two_pow_pos r) t j).1)) -
        F (wordOfNat r j.1)) := fun j ↦ by
    dsimp [modAddPerm]; rw [wordOfNat_mod r (j.1 + t)]
    exact condMean_eq_sum_prefixSuffixSet hw t j.1 (length_wordOfNat r j.1)
      (length_wordOfNat r (j.1 + t)) (binWordVal_wordOfNat r j.1)
      (binWordVal_wordOfNat r (j.1 + t))
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (modAddPerm (Nat.two_pow_pos r) t) (fun k : Fin M ↦ F (wordOfNat r k.1)),
    sub_self, mul_zero]
/-- The entries of the mean state vector `condMeanVec w t` sum to `0`. -/
theorem sum_condMeanVec_eq_zero {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    (∑ j : StateIdx w, condMeanVec w t j) = 0 := by
  simp_rw [condMeanVec_apply]; rw [Fin.sum_univ_eq_sum_range]; exact sum_condMean_eq_zero hw t
/-- Periodicity of `condMean w t j` in the shift `t` with period `2 ^ (|w| - 1)`. -/
theorem condMean_periodic_t {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    condMean w (t + 2 ^ (w.length - 1)) j = condMean w t j := by
  set r := w.length - 1
  rw [condMean_eq_sum_prefixSuffixSet hw (t + 2 ^ r) j (length_wordOfNat r j)
      (length_wordOfNat r (j + t)) (binWordVal_wordOfNat r j)
      (by rw [binWordVal_wordOfNat, ← add_assoc, Nat.add_mod_right]),
    condMean_eq_sum_prefixSuffixSet hw t j (length_wordOfNat r j) (length_wordOfNat r (j + t))
      (binWordVal_wordOfNat r j) (binWordVal_wordOfNat r (j + t))]
/-- Periodicity of the mean state vector `condMeanVec w t` in `t` with period `2 ^ (|w| - 1)`. -/
theorem condMeanVec_periodic {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    condMeanVec w (t + 2 ^ (w.length - 1)) = condMeanVec w t := by
  ext j; exact condMean_periodic_t hw t j.1
private lemma sum_two_pow_range (r : ℕ) :
    (∑ i ∈ Finset.range r, (2 : ℝ) ^ i) = (2 : ℝ) ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
private lemma sum_prefixSuffixSet_bounds {w z : List Bool} :
    0 ≤ (∑ p ∈ prefixSuffixSet w z, (2 : ℝ) ^ (p.length - 1)) ∧
      (∑ p ∈ prefixSuffixSet w z, (2 : ℝ) ^ (p.length - 1)) ≤ (2 : ℝ) ^ z.length - 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  calc (∑ p ∈ prefixSuffixSet w z, (2 : ℝ) ^ (p.length - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 z.length).image (fun m ↦ z.take m), (2 : ℝ) ^ (p.length - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = ∑ i ∈ Finset.range z.length, (2 : ℝ) ^ i := by
        rw [sum_image_take_Icc z]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [List.length_take_of_le (by omega : i + 1 ≤ z.length), Nat.add_sub_cancel]
    _ = (2 : ℝ) ^ z.length - 1 := sum_two_pow_range z.length
/-- Pointwise bound `|m^w_{t, j}| ≤ 1 - 2 ^ (-(|w| - 1))` for `2 ≤ |w|`. -/
theorem abs_condMean_le {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    |condMean w t j| ≤ 1 - 1 / (2 : ℝ) ^ (w.length - 1) := by
  set r := w.length - 1
  rw [condMean_eq_sum_prefixSuffixSet hw t j (length_wordOfNat r j) (length_wordOfNat r (j + t))
    (binWordVal_wordOfNat r j) (binWordVal_wordOfNat r (j + t))]
  obtain ⟨hx0, hx1⟩ := sum_prefixSuffixSet_bounds (w := w) (z := wordOfNat r j)
  obtain ⟨hy0, hy1⟩ := sum_prefixSuffixSet_bounds (w := w) (z := wordOfNat r (j + t))
  rw [length_wordOfNat] at hx1 hy1
  set d := (∑ p ∈ prefixSuffixSet w (wordOfNat r (j + t)), (2 : ℝ) ^ (p.length - 1)) -
    (∑ p ∈ prefixSuffixSet w (wordOfNat r j), (2 : ℝ) ^ (p.length - 1))
  have hd : |d| ≤ (2 : ℝ) ^ r - 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / (2 : ℝ) ^ r))]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by field_simp)
/-- Uniform `ℓ^∞` bound `‖M_t‖_∞ ≤ 1 - 2 ^ (-(|w| - 1))` on the mean state vector for `2 ≤ |w|`. -/
theorem vecInfNorm_condMeanVec_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    vecInfNorm (condMeanVec w t) ≤ 1 - 1 / (2 : ℝ) ^ (w.length - 1) := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (w.length - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hB : 0 ≤ 1 - 1 / (2 : ℝ) ^ (w.length - 1) := by
    have : 1 / (2 : ℝ) ^ (w.length - 1) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
    linarith
  rw [vecInfNorm_le_iff hB]; intro j; rw [condMeanVec_apply, Real.norm_eq_abs]
  exact abs_condMean_le hw t j.1
/-- For every `2 ≤ |w|` and `t ∈ ℕ`, the unconditioned mean `blockMean w t` of `δ^w_t` is `0`. -/
theorem blockMean_eq_zero {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockMean w t = 0 := by
  rw [blockMean_eq_sum_condMean hw t, sum_condMean_eq_zero hw t, mul_zero]

end Papers.arxiv_2412_15851
