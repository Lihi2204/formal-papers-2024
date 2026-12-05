module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipnit Biswas, Irfan Habib, R. Venkatesh,
   "On the characterization of chordal graphs using Horn hypergeometric series",
   arXiv:2406.02244v2, https://arxiv.org/abs/2406.02244, DOI:
   https://doi.org/10.1007/s40993-024-00612-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02244.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.Basic

/-!
# Non-Hypergeometricity of Cycle Graph Diagonal Sums

Self-contained proof under standard Lean axioms of the Radchenko–Villegas non-hypergeometricity
criterion for the diagonal coefficients of $I(C_n, \mathbf{x})^{-1}$ ($n \ge 4$), used in the
proof of the main characterization theorem of Biswas–Habib–Venkatesh (`arXiv:2406.02244v2`).

## Main declarations

* `cycleDiagSum`: the alternating binomial-power sum
  $\sum_{|k| \le a} (-1)^{|k|} \binom{2a}{a+k}^n$.
* `cycleIntegrand`, `cycleBox`: the $(n-1)$-dimensional trigonometric integrand and domain
  $[-\pi/2, \pi/2]^{n-1}$.
* `cycleDiagSum_eq_integral`, `cycleDiagSum_pos`: integral representation and strict positivity.
* `abs_cycleIntegrand_le`: sharp upper bound via concavity of $\log \circ \cos$.
* `tendsto_cycleDiagSum_rpow`: exact $a$-th root limit $(2 + 2 \cos(\pi / n))^n$.
* `irrational_two_add_two_cos_pi_div_pow`: irrationality of $(2 + 2 \cos(\pi / n))^n$ for
  $n \ge 4$ via cyclotomic Galois conjugation.
* `not_exists_ratFun_cycleDiagSum`: non-existence of a rational recurrence for the diagonal
  ratios over any characteristic-zero field.
-/

public section

namespace Papers.arxiv_2406_02244

open scoped BigOperators Topology IntermediateField
open MeasureTheory Filter

/-! ### Auxiliary Helpers -/

private lemma integrable_finset_sum_local {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa (integrable_finset_sum_local hfs), ih hfs]

private lemma tendsto_finset_sum_local {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_local {X ι R : Type*} [TopologicalSpace X]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R] {s : Finset ι} {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_local {X ι R : Type*} [TopologicalSpace X]
    [CommMonoid R] [TopologicalSpace R] [ContinuousMul R] {s : Finset ι} {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma pi_div_two_n_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / n by ring]
  exact div_lt_self (by positivity) hn1

private lemma cos_pi_div_two_n_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
  have hpos : 0 < Real.pi / (2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], pi_div_two_n_lt hn⟩

private lemma rpow_two_mul_inv {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 1 ≤ a) :
    (x ^ (2 * a)) ^ (1 / (a : ℝ)) = x ^ 2 := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hexp : ((2 * a : ℕ) : ℝ) * (1 / (a : ℝ)) = (2 : ℝ) := by
    push_cast
    field_simp [ha_pos.ne']
  rw [hexp]
  norm_cast

/-! ### Diagonal Sum and Indexing Equivalence -/

/-- The alternating diagonal binomial-power sum
$s_n(a) = \sum_{k=-a}^{a} (-1)^{|k|} \binom{2a}{a + k}^n$ associated to the $n$-cycle $C_n$. -/
def cycleDiagSum (n a : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
    (-1 : ℤ) ^ k.natAbs * (((2 * a).choose (a + k).toNat : ℤ) ^ n)

/-- Definitional expansion of `cycleDiagSum`. -/
theorem cycleDiagSum_def (n a : ℕ) :
    cycleDiagSum n a =
      ∑ k ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
        (-1 : ℤ) ^ k.natAbs * (((2 * a).choose (a + k).toNat : ℤ) ^ n) := by
  rfl

private lemma neg_one_pow_natAbs_sub {R : Type*} [Ring R] (k a : ℕ) :
    (-1 : R) ^ ((k : ℤ) - (a : ℤ)).natAbs = (-1 : R) ^ (k + a) := by
  by_cases h : a ≤ k
  · rw [show ((k : ℤ) - (a : ℤ)).natAbs = k - a by omega,
      show k + a = (k - a) + 2 * a by omega, pow_add, pow_mul]
    simp
  · rw [show ((k : ℤ) - (a : ℤ)).natAbs = a - k by omega,
      show k + a = (a - k) + 2 * k by omega, pow_add, pow_mul]
    simp

/-- Re-indexing `cycleDiagSum` over `Finset.range (2 * a + 1)`. -/
theorem cycleDiagSum_eq_range (n a : ℕ) :
    cycleDiagSum n a =
      ∑ k ∈ Finset.range (2 * a + 1),
        (-1 : ℤ) ^ (k + a) * (((2 * a).choose k : ℤ) ^ n) := by
  rw [cycleDiagSum_def]
  symm
  refine Finset.sum_bij (fun k _ => (k : ℤ) - (a : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨(a + m).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  · intro k _
    rw [show ((a : ℤ) + ((k : ℤ) - (a : ℤ))).toNat = k by omega, neg_one_pow_natAbs_sub]

/-! ### Step 1: Integral Representation and Positivity -/

/-- The trigonometric integrand
$f_n(\theta) = 2^n \sin(\sum_{j} \theta_j) \prod_{j} \cos(\theta_j)$ on $\mathbb{R}^{n-1}$. -/
noncomputable def cycleIntegrand (n : ℕ) (θ : Fin (n - 1) → ℝ) : ℝ :=
  (2 : ℝ) ^ n * Real.sin (∑ j, θ j) * ∏ j, Real.cos (θ j)

/-- Definitional expansion of `cycleIntegrand`. -/
theorem cycleIntegrand_def (n : ℕ) (θ : Fin (n - 1) → ℝ) :
    cycleIntegrand n θ =
      (2 : ℝ) ^ n * Real.sin (∑ j, θ j) * ∏ j, Real.cos (θ j) := by
  rfl

/-- Evaluation lemma for `cycleIntegrand`. -/
@[simp]
theorem cycleIntegrand_apply (n : ℕ) (θ : Fin (n - 1) → ℝ) :
    cycleIntegrand n θ =
      (2 : ℝ) ^ n * Real.sin (∑ j, θ j) * ∏ j, Real.cos (θ j) := by
  rfl

/-- The integration cube $[-\pi/2, \pi/2]^{n-1} \subseteq \mathbb{R}^{n-1}$. -/
noncomputable def cycleBox (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  Set.pi Set.univ (fun _ : Fin (n - 1) => Set.Icc (-(Real.pi / 2)) (Real.pi / 2))

/-- Definitional expansion of `cycleBox`. -/
theorem cycleBox_def (n : ℕ) :
    cycleBox n =
      Set.pi Set.univ (fun _ : Fin (n - 1) => Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  rfl

private lemma two_mul_cos_pow_two_mul (a : ℕ) (x : ℝ) :
    (2 * (Real.cos x : ℂ)) ^ (2 * a) =
      ∑ l ∈ Finset.range (2 * a + 1),
        ((2 * a).choose l : ℂ) *
          Complex.exp (2 * ((l : ℤ) - (a : ℤ) : ℂ) * Complex.I * x) := by
  have hcos : 2 * (Real.cos x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-((x : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_comm (2 : ℂ),
      div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul]
  rw [hcos, add_pow]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm]
  congr 2
  have hcast : (l : ℂ) - ((2 * a - l : ℕ) : ℂ) = 2 * ((l : ℤ) - (a : ℤ) : ℂ) := by
    rw [Nat.cast_sub (by omega : l ≤ 2 * a)]
    push_cast
    ring
  calc (l : ℂ) * ((x : ℂ) * Complex.I) + ((2 * a - l : ℕ) : ℂ) * -((x : ℂ) * Complex.I)
      = ((l : ℂ) - ((2 * a - l : ℕ) : ℂ)) * Complex.I * (x : ℂ) := by ring
    _ = 2 * ((l : ℤ) - (a : ℤ) : ℂ) * Complex.I * (x : ℂ) := by rw [hcast]

private lemma two_mul_sin_pow_two_mul (a : ℕ) (ψ : ℝ) :
    (2 * (Real.sin ψ : ℂ)) ^ (2 * a) =
      ∑ k ∈ Finset.range (2 * a + 1),
        (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
          Complex.exp (2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * ψ) := by
  have hsin : 2 * (Real.sin ψ : ℂ) =
      (-Complex.I) *
        (Complex.exp ((ψ : ℂ) * Complex.I) + (-Complex.exp (-((ψ : ℂ) * Complex.I)))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring
  rw [hsin, mul_pow, pow_mul, neg_sq, Complex.I_sq, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ 2 * a := by omega
  have hneg : (-Complex.exp (-((ψ : ℂ) * Complex.I))) ^ (2 * a - k) =
      (-1 : ℂ) ^ (2 * a - k) * Complex.exp (-((ψ : ℂ) * Complex.I)) ^ (2 * a - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hneg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hpow : (-1 : ℂ) ^ a * (-1 : ℂ) ^ (2 * a - k) = (-1 : ℂ) ^ (k + a) := by
    rw [← pow_add]
    calc (-1 : ℂ) ^ (a + (2 * a - k))
        = (-1 : ℂ) ^ (a + (2 * a - k)) * ((-1 : ℂ) ^ 2) ^ k := by simp
      _ = (-1 : ℂ) ^ (a + (2 * a - k) + 2 * k) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℂ) ^ ((k + a) + 2 * a) := by
          rw [show a + (2 * a - k) + 2 * k = k + a + 2 * a by omega]
      _ = (-1 : ℂ) ^ (k + a) * ((-1 : ℂ) ^ 2) ^ a := by rw [pow_add, pow_mul]
      _ = (-1 : ℂ) ^ (k + a) := by simp
  have hcast : (k : ℂ) - ((2 * a - k : ℕ) : ℂ) = 2 * ((k : ℤ) - (a : ℤ) : ℂ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hexp :
      Complex.exp ((k : ℂ) * ((ψ : ℂ) * Complex.I)) *
        Complex.exp (((2 * a - k : ℕ) : ℂ) * -((ψ : ℂ) * Complex.I)) =
      Complex.exp (2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * (ψ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    calc (k : ℂ) * ((ψ : ℂ) * Complex.I) + ((2 * a - k : ℕ) : ℂ) * -((ψ : ℂ) * Complex.I)
        = ((k : ℂ) - ((2 * a - k : ℕ) : ℂ)) * Complex.I * (ψ : ℂ) := by ring
      _ = 2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * (ψ : ℂ) := by rw [hcast]
  calc (-1 : ℂ) ^ a *
        (Complex.exp ((k : ℂ) * ((ψ : ℂ) * Complex.I)) *
          ((-1 : ℂ) ^ (2 * a - k) *
            Complex.exp (((2 * a - k : ℕ) : ℂ) * -((ψ : ℂ) * Complex.I))) *
          ((2 * a).choose k : ℂ))
      = ((-1 : ℂ) ^ a * (-1 : ℂ) ^ (2 * a - k)) * ((2 * a).choose k : ℂ) *
          (Complex.exp ((k : ℂ) * ((ψ : ℂ) * Complex.I)) *
            Complex.exp (((2 * a - k : ℕ) : ℂ) * -((ψ : ℂ) * Complex.I))) := by ring
    _ = (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
          Complex.exp (2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * (ψ : ℂ)) := by
        rw [hpow, hexp]

private lemma integral_Icc_exp_two_mul_int (m : ℤ) :
    (∫ x in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      Complex.exp (2 * (m : ℂ) * Complex.I * (x : ℂ))) =
      if m = 0 then (Real.pi : ℂ) else 0 := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hm, ite_false]
    have hc : (2 * (m : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hpos :
        2 * (m : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (m : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    have hneg :
        2 * (m : ℂ) * Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [hpos, hneg, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have heq : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (-m) := by
      rw [zpow_neg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
        norm_num
      exact eq_inv_of_mul_eq_one_left hsq
    rw [heq, sub_self, zero_div]

private lemma integral_Icc_cycleFactor (a k : ℕ) (hk : k ≤ 2 * a) :
    (∫ x in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      ∑ l ∈ Finset.range (2 * a + 1),
        ((2 * a).choose l : ℂ) *
          Complex.exp (2 * (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ))) : ℂ) *
            Complex.I * (x : ℂ))) =
      ((2 * a).choose k : ℂ) * (Real.pi : ℂ) := by
  rw [integral_finset_sum_local]
  · have hterm : ∀ l ∈ Finset.range (2 * a + 1),
        (∫ x in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          ((2 * a).choose l : ℂ) *
            Complex.exp (2 * (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ))) : ℂ) *
              Complex.I * (x : ℂ))) =
          if l = 2 * a - k then ((2 * a).choose l : ℂ) * (Real.pi : ℂ) else 0 := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [MeasureTheory.integral_const_mul]
      have hcast :
          (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ)) : ℤ) : ℂ) =
            ((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ)) : ℂ) := by
        push_cast; ring
      rw [← hcast, integral_Icc_exp_two_mul_int]
      have hiff : (k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ)) = 0 ↔ l = 2 * a - k := by omega
      simp only [hiff]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range, show 2 * a - k < 2 * a + 1 by omega, ↓reduceIte,
      Nat.choose_symm hk]
  · intro l _
    refine Continuous.integrableOn_Icc ?_
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))

private lemma continuous_cycleIntegrand (n : ℕ) : Continuous (cycleIntegrand n) := by
  unfold cycleIntegrand
  exact (continuous_const.mul
    (Real.continuous_sin.comp (continuous_finset_sum_local fun j _ => continuous_apply j))).mul
    (continuous_finset_prod_local fun j _ => Real.continuous_cos.comp (continuous_apply j))

/-- Integral representation of `cycleDiagSum n a` over $[-\pi/2, \pi/2]^{n-1}$. -/
theorem cycleDiagSum_eq_integral {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    (cycleDiagSum n a : ℝ) =
      (Real.pi ^ (n - 1))⁻¹ * ∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a) := by
  have hpi_ne : (Real.pi : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  suffices hC :
      (∫ θ in cycleBox n, Complex.ofReal ((cycleIntegrand n θ) ^ (2 * a))) =
        (cycleDiagSum n a : ℂ) * (Real.pi : ℂ) ^ (n - 1) by
    have hofReal :
        (∫ θ in cycleBox n, Complex.ofReal ((cycleIntegrand n θ) ^ (2 * a))) =
          Complex.ofReal (∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a)) := integral_ofReal
    rw [hofReal] at hC
    have hR : ∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a) =
        (cycleDiagSum n a : ℝ) * Real.pi ^ (n - 1) :=
      Complex.ofReal_injective (by simpa using hC)
    rw [hR]
    field_simp [hpi_ne]
  have hexpand : ∀ θ : Fin (n - 1) → ℝ,
      Complex.ofReal ((cycleIntegrand n θ) ^ (2 * a)) =
        ∑ k ∈ Finset.range (2 * a + 1),
          (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
            ∏ j : Fin (n - 1),
              ∑ l ∈ Finset.range (2 * a + 1),
                ((2 * a).choose l : ℂ) *
                  Complex.exp
                    (2 * (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ))) : ℂ) *
                      Complex.I * (θ j : ℂ)) := by
    intro θ
    have hbaseR : cycleIntegrand n θ =
        (2 * Real.sin (∑ j, θ j)) * ∏ j : Fin (n - 1), (2 * Real.cos (θ j)) := by
      rw [cycleIntegrand_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
          rw [← pow_succ', show n - 1 + 1 = n by omega]]
      ac_rfl
    have hbase : (cycleIntegrand n θ : ℂ) =
        (2 * (Real.sin (∑ j, θ j) : ℂ)) * ∏ j : Fin (n - 1), (2 * (Real.cos (θ j) : ℂ)) := by
      rw [hbaseR]
      push_cast
      rfl
    calc Complex.ofReal ((cycleIntegrand n θ) ^ (2 * a))
        = (cycleIntegrand n θ : ℂ) ^ (2 * a) := by push_cast; rfl
      _ = (2 * (Real.sin (∑ j, θ j) : ℂ)) ^ (2 * a) *
            ∏ j : Fin (n - 1), (2 * (Real.cos (θ j) : ℂ)) ^ (2 * a) := by
          rw [hbase, mul_pow, Finset.prod_pow]
      _ = (∑ k ∈ Finset.range (2 * a + 1),
            (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
              Complex.exp (2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * (∑ j, θ j : ℝ))) *
            ∏ j : Fin (n - 1),
              ∑ l ∈ Finset.range (2 * a + 1),
                ((2 * a).choose l : ℂ) *
                  Complex.exp (2 * ((l : ℤ) - (a : ℤ) : ℂ) * Complex.I * (θ j : ℂ)) := by
          rw [two_mul_sin_pow_two_mul]
          congr 1
          exact Finset.prod_congr rfl fun j _ => two_mul_cos_pow_two_mul a (θ j)
      _ = ∑ k ∈ Finset.range (2 * a + 1),
            (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
              ∏ j : Fin (n - 1),
                ∑ l ∈ Finset.range (2 * a + 1),
                  ((2 * a).choose l : ℂ) *
                    Complex.exp
                      (2 * (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ))) : ℂ) *
                        Complex.I * (θ j : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hexp_sum :
              Complex.exp (2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * (∑ j, θ j : ℝ)) =
                ∏ j : Fin (n - 1),
                  Complex.exp (2 * ((k : ℤ) - (a : ℤ) : ℂ) * Complex.I * (θ j : ℂ)) := by
            push_cast
            rw [Finset.mul_sum, Complex.exp_sum]
          rw [mul_assoc, hexp_sum, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          congr 2
          ring
  simp_rw [hexpand]
  have hcompact : IsCompact (cycleBox n) := isCompact_univ_pi fun _ => isCompact_Icc
  rw [integral_finset_sum_local]
  · have hpi_meas :
        (volume : Measure (Fin (n - 1) → ℝ)).restrict (cycleBox n) =
          Measure.pi (fun _ : Fin (n - 1) =>
            (volume : Measure ℝ).restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2))) := by
      rw [cycleBox_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    have hterm : ∀ k ∈ Finset.range (2 * a + 1),
        (∫ θ in cycleBox n,
          (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
            ∏ j : Fin (n - 1),
              ∑ l ∈ Finset.range (2 * a + 1),
                ((2 * a).choose l : ℂ) *
                  Complex.exp
                    (2 * (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ))) : ℂ) *
                      Complex.I * (θ j : ℂ))) =
          (-1 : ℂ) ^ (k + a) * (((2 * a).choose k : ℂ) ^ n) * (Real.pi : ℂ) ^ (n - 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [MeasureTheory.integral_const_mul, hpi_meas]
      let g : ℝ → ℂ := fun x =>
        ∑ l ∈ Finset.range (2 * a + 1),
          ((2 * a).choose l : ℂ) *
            Complex.exp
              (2 * (((k : ℤ) - (a : ℤ) + ((l : ℤ) - (a : ℤ))) : ℂ) * Complex.I * (x : ℂ))
      have hprod_int := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin (n - 1)) g
        (μ := (volume : Measure ℝ).restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))
      rw [Fintype.card_fin] at hprod_int
      change (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
          (∫ θ : Fin (n - 1) → ℝ, ∏ j : Fin (n - 1), g (θ j)
            ∂Measure.pi (fun _ : Fin (n - 1) =>
              (volume : Measure ℝ).restrict (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))) = _
      rw [hprod_int]
      have h1d : (∫ x in Set.Icc (-(Real.pi / 2)) (Real.pi / 2), g x) =
          ((2 * a).choose k : ℂ) * (Real.pi : ℂ) := integral_Icc_cycleFactor a k (by omega)
      rw [h1d, mul_pow]
      have hpow_n :
          ((2 * a).choose k : ℂ) * (((2 * a).choose k : ℂ) ^ (n - 1)) =
            ((2 * a).choose k : ℂ) ^ n := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      calc (-1 : ℂ) ^ (k + a) * ((2 * a).choose k : ℂ) *
            (((2 * a).choose k : ℂ) ^ (n - 1) * (Real.pi : ℂ) ^ (n - 1))
          = (-1 : ℂ) ^ (k + a) *
              (((2 * a).choose k : ℂ) * ((2 * a).choose k : ℂ) ^ (n - 1)) *
              (Real.pi : ℂ) ^ (n - 1) := by ring
        _ = (-1 : ℂ) ^ (k + a) * (((2 * a).choose k : ℂ) ^ n) * (Real.pi : ℂ) ^ (n - 1) := by
            rw [hpow_n]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, cycleDiagSum_eq_range]
    push_cast
    rfl
  · intro k _
    refine ContinuousOn.integrableOn_compact hcompact (Continuous.continuousOn ?_)
    exact continuous_const.mul (continuous_finset_prod_local fun j _ =>
      continuous_finset_sum_local fun l _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))))

/-! ### Step 2: Sharp Upper Bound via Concavity of $\log \circ \cos$ -/

private lemma concaveOn_log_cos_Ico :
    ConcaveOn ℝ (Set.Ico 0 (Real.pi / 2)) (fun x => Real.log (Real.cos x)) := by
  have hopen : ConcaveOn ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (fun x => Real.log (Real.cos x)) := by
    have hderiv1 : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t => Real.log (Real.cos t)) (-Real.sin x / Real.cos x) x :=
      fun x hx => (Real.hasDerivAt_cos x).log (Real.cos_pos_of_mem_Ioo hx).ne'
    have hderiv2 : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun t => -Real.sin t / Real.cos t) (-(Real.cos x ^ 2)⁻¹) x := by
      intro x hx
      have hne : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo hx).ne'
      have h := ((Real.hasDerivAt_sin x).neg).div (Real.hasDerivAt_cos x) hne
      convert h using 1
      have hsq := Real.sin_sq_add_cos_sq x
      field_simp [hne]
      simp only [Pi.neg_apply]
      linarith
    have hev : ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        deriv (fun t => Real.log (Real.cos t)) =ᶠ[𝓝 x] (fun t => -Real.sin t / Real.cos t) :=
      fun x hx => Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
        (fun y hy => (hderiv1 y hy).deriv)
    refine concaveOn_of_deriv2_nonpos' (convex_Ioo _ _)
      (fun x hx => (hderiv1 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx =>
        ((hderiv2 x hx).congr_of_eventuallyEq (hev x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hd2 : deriv (deriv (fun t => Real.log (Real.cos t))) x = -(Real.cos x ^ 2)⁻¹ :=
      ((hderiv2 x hx).congr_of_eventuallyEq (hev x hx)).deriv
    change deriv (deriv (fun t => Real.log (Real.cos t))) x ≤ 0
    rw [hd2]
    linarith [inv_nonneg.mpr (sq_nonneg (Real.cos x))]
  exact hopen.subset (fun x hx => ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) (convex_Ico _ _)

/-- Sharp uniform upper bound on `|cycleIntegrand n θ|` over `cycleBox n`. -/
theorem abs_cycleIntegrand_le {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n - 1) → ℝ)
    (hθ : θ ∈ cycleBox n) :
    |cycleIntegrand n θ| ≤ (2 * Real.cos (Real.pi / (2 * n))) ^ n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi_n_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hcos_opt_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := cos_pi_div_two_n_pos hn
  rw [cycleIntegrand_def, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    Finset.abs_prod, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let α : Fin (n - 1) → ℝ := fun j => |θ j|
  let αLast : ℝ := Real.arccos |Real.sin (∑ j, θ j)|
  have hα_mem : ∀ j, α j ∈ Set.Icc 0 (Real.pi / 2) :=
    fun j => ⟨abs_nonneg _, abs_le.mpr (hθ j (Set.mem_univ j))⟩
  have hcos_α : ∀ j, |Real.cos (θ j)| = Real.cos (α j) := fun j => by
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (hθ j (Set.mem_univ j))), Real.cos_abs]
  have hαLast_mem : αLast ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩
  have hcos_αLast : Real.cos αLast = |Real.sin (∑ j, θ j)| :=
    Real.cos_arccos (by linarith [abs_nonneg (Real.sin (∑ j, θ j))]) (Real.abs_sin_le_one _)
  have hsum_ge : Real.pi / 2 ≤ (∑ j, α j) + αLast := by
    have htri : |∑ j, θ j| ≤ ∑ j, α j := Finset.abs_sum_le_sum_abs _ _
    by_cases hbig : Real.pi / 2 ≤ |∑ j, θ j|
    · linarith [hαLast_mem.1]
    · push Not at hbig
      have hsin_abs : |Real.sin (∑ j, θ j)| = Real.sin |∑ j, θ j| := by
        rcases le_total 0 (∑ j, θ j) with hge | hle
        · rw [abs_of_nonneg hge, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [abs_of_nonneg hge]))]
        · have hsin_nn : 0 ≤ Real.sin (-(∑ j, θ j)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos hle])
          rw [abs_of_nonpos hle, ← abs_neg (Real.sin (∑ j, θ j)), ← Real.sin_neg,
            abs_of_nonneg hsin_nn]
      have hαLast_eq : αLast = Real.pi / 2 - |∑ j, θ j| := by
        dsimp only [αLast]
        rw [hsin_abs, ← Real.cos_pi_div_two_sub,
          Real.arccos_cos (by linarith) (by linarith [abs_nonneg (∑ j, θ j)])]
      linarith
  let β : Option (Fin (n - 1)) → ℝ := fun x =>
    match x with
    | none => αLast
    | some j => α j
  have hprod_eq :
      |Real.sin (∑ j, θ j)| * ∏ j, |Real.cos (θ j)| =
        ∏ x : Option (Fin (n - 1)), Real.cos (β x) := by
    rw [Fintype.prod_option]
    simp only [β, hcos_αLast]
    congr 1
    exact Finset.prod_congr rfl fun j _ => hcos_α j
  rw [hprod_eq]
  by_cases hhit : ∃ x : Option (Fin (n - 1)), β x = Real.pi / 2
  · rcases hhit with ⟨x₀, hx₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (by rw [hx₀, Real.cos_pi_div_two])]
    positivity
  · push Not at hhit
    have hβ_mem : ∀ x : Option (Fin (n - 1)), β x ∈ Set.Ico 0 (Real.pi / 2) := by
      intro x
      cases x with
      | none => exact ⟨hαLast_mem.1, lt_of_le_of_ne hαLast_mem.2 (hhit none)⟩
      | some j => exact ⟨(hα_mem j).1, lt_of_le_of_ne (hα_mem j).2 (hhit (some j))⟩
    have hcos_β_pos : ∀ x : Option (Fin (n - 1)), 0 < Real.cos (β x) :=
      fun x => Real.cos_pos_of_mem_Ioo ⟨by linarith [(hβ_mem x).1, Real.pi_pos], (hβ_mem x).2⟩
    have hcard : Fintype.card (Option (Fin (n - 1))) = n := by
      simp only [Fintype.card_option, Fintype.card_fin]
      omega
    have hw_sum : ∑ _x : Option (Fin (n - 1)), (1 : ℝ) / n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hjensen := concaveOn_log_cos_Ico.le_map_sum (t := Finset.univ)
      (w := fun _ : Option (Fin (n - 1)) => (1 : ℝ) / n) (p := β)
      (fun _ _ => by positivity) hw_sum (fun x _ => hβ_mem x)
    simp only [smul_eq_mul] at hjensen
    let μ : ℝ := ∑ x : Option (Fin (n - 1)), (1 : ℝ) / n * β x
    have hμ_eq : μ = (∑ x : Option (Fin (n - 1)), β x) / n := by
      dsimp only [μ]
      rw [← Finset.mul_sum]
      ring
    have hsum_β : Real.pi / 2 ≤ ∑ x : Option (Fin (n - 1)), β x := by
      rw [Fintype.sum_option]
      dsimp only [β]
      linarith
    have hμ_ge : Real.pi / (2 * (n : ℝ)) ≤ μ := by
      rw [hμ_eq, show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / n by ring]
      exact div_le_div_of_nonneg_right hsum_β hn_pos.le
    have hμ_lt : μ < Real.pi / 2 := by
      rw [hμ_eq, div_lt_iff₀ hn_pos]
      calc ∑ x : Option (Fin (n - 1)), β x
          < ∑ _x : Option (Fin (n - 1)), (Real.pi / 2) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => (hβ_mem x).2)
        _ = (Real.pi / 2) * n := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring
    have hcos_μ_pos : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hμ_lt⟩
    have hcos_le : Real.cos μ ≤ Real.cos (Real.pi / (2 * (n : ℝ))) :=
      Real.antitoneOn_cos ⟨hpi_n_pos.le, by linarith [pi_div_two_n_lt hn]⟩
        ⟨by linarith, by linarith⟩ hμ_ge
    have hlog_le :
        (1 : ℝ) / n * ∑ x : Option (Fin (n - 1)), Real.log (Real.cos (β x)) ≤
          Real.log (Real.cos (Real.pi / (2 * (n : ℝ)))) := by
      calc (1 : ℝ) / n * ∑ x : Option (Fin (n - 1)), Real.log (Real.cos (β x))
          = ∑ x : Option (Fin (n - 1)), (1 : ℝ) / n * Real.log (Real.cos (β x)) := by
            rw [Finset.mul_sum]
        _ ≤ Real.log (Real.cos μ) := hjensen
        _ ≤ Real.log (Real.cos (Real.pi / (2 * (n : ℝ)))) := Real.log_le_log hcos_μ_pos hcos_le
    have hsum_log :
        ∑ x : Option (Fin (n - 1)), Real.log (Real.cos (β x)) ≤
          (n : ℝ) * Real.log (Real.cos (Real.pi / (2 * (n : ℝ)))) := by
      have h := mul_le_mul_of_nonneg_left hlog_le hn_pos.le
      rwa [show (n : ℝ) * ((1 : ℝ) / n * ∑ x, Real.log (Real.cos (β x))) =
        ∑ x, Real.log (Real.cos (β x)) by field_simp [hn_pos.ne']] at h
    have hexp := Real.exp_le_exp.mpr hsum_log
    rw [Real.exp_sum, Real.exp_nat_mul, Real.exp_log hcos_opt_pos] at hexp
    rwa [Finset.prod_congr rfl fun x _ => Real.exp_log (hcos_β_pos x)] at hexp

/-! ### Step 3: Positivity and Exact $a$-th Root Limit -/

private lemma cycleIntegrand_at_opt {n : ℕ} (hn : 2 ≤ n) :
    cycleIntegrand n (fun _ => Real.pi / (2 * (n : ℝ))) =
      (2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ n := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [cycleIntegrand_def]
  simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have harg : ((n - 1 : ℕ) : ℝ) * (Real.pi / (2 * (n : ℝ))) =
      Real.pi / 2 - Real.pi / (2 * (n : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_ne]
  rw [harg, Real.sin_pi_div_two_sub, mul_pow, mul_assoc]
  congr 1
  rw [← pow_succ', show n - 1 + 1 = n by omega]

private lemma exists_subbox_lower_bound {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < (2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, K * c ^ (2 * a) ≤ (cycleDiagSum n a : ℝ) := by
  let θ₀ : Fin (n - 1) → ℝ := fun _ => Real.pi / (2 * (n : ℝ))
  have hpi_n_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hpi_n_lt : Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := pi_div_two_n_lt hn
  have hcont : Continuous (cycleIntegrand n) := continuous_cycleIntegrand n
  have hval : c < cycleIntegrand n θ₀ := by
    dsimp only [θ₀]
    rwa [cycleIntegrand_at_opt hn]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const hcont) θ₀ hval
  let δ : ℝ := min (r / 2) (Real.pi / 2 - Real.pi / (2 * (n : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_margin : δ ≤ Real.pi / 2 - Real.pi / (2 * (n : ℝ)) := min_le_right _ _
  let subBox : Set (Fin (n - 1) → ℝ) :=
    Set.pi Set.univ (fun _ : Fin (n - 1) =>
      Set.Icc (Real.pi / (2 * (n : ℝ)) - δ) (Real.pi / (2 * (n : ℝ)) + δ))
  have hsub_cycleBox : subBox ⊆ cycleBox n := fun θ hθ j _ =>
    ⟨by linarith [(hθ j (Set.mem_univ j)).1, hpi_n_pos, hδ_le_margin],
      by linarith [(hθ j (Set.mem_univ j)).2, hδ_le_margin]⟩
  have hsub_ball : subBox ⊆ Metric.ball θ₀ r := by
    intro θ hθ
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro j
    rw [Real.dist_eq]
    have hj := hθ j (Set.mem_univ j)
    exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩) hδ_lt_r
  have hvol_sub : (volume subBox).toReal = (2 * δ) ^ (n - 1) := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show Real.pi / (2 * (n : ℝ)) + δ - (Real.pi / (2 * (n : ℝ)) - δ) = 2 * δ by ring,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨((2 * δ) / Real.pi) ^ (n - 1), by positivity, fun a => ?_⟩
  rw [cycleDiagSum_eq_integral hn a]
  have hbox_cpt : IsCompact (cycleBox n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub_cpt : IsCompact subBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hint_box : IntegrableOn (fun θ => (cycleIntegrand n θ) ^ (2 * a)) (cycleBox n) volume :=
    (hcont.pow (2 * a)).continuousOn.integrableOn_compact hbox_cpt
  have hnonneg : ∀ θ : Fin (n - 1) → ℝ, 0 ≤ (cycleIntegrand n θ) ^ (2 * a) := fun θ => by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) a
  have hle1 : ∫ θ in subBox, c ^ (2 * a) ≤ ∫ θ in subBox, (cycleIntegrand n θ) ^ (2 * a) :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact hsub_cpt)
      (hint_box.mono_set hsub_cycleBox) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      fun θ hθ => pow_le_pow_left₀ hc_pos.le (le_of_lt (hr_sub (hsub_ball hθ))) (2 * a)
  have hle2 :
      ∫ θ in subBox, (cycleIntegrand n θ) ^ (2 * a) ≤
        ∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a) :=
    setIntegral_mono_set hint_box (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall hsub_cycleBox)
  have hconst_eval : ∫ _θ in subBox, c ^ (2 * a) = (2 * δ) ^ (n - 1) * c ^ (2 * a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_sub]
  calc ((2 * δ) / Real.pi) ^ (n - 1) * c ^ (2 * a)
      = (Real.pi ^ (n - 1))⁻¹ * ((2 * δ) ^ (n - 1) * c ^ (2 * a)) := by
        rw [div_pow, div_eq_inv_mul, mul_assoc]
    _ ≤ (Real.pi ^ (n - 1))⁻¹ * ∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Strict positivity of `cycleDiagSum n a` for all `n ≥ 2` and `a : ℕ`. -/
theorem cycleDiagSum_pos {n : ℕ} (hn : 2 ≤ n) (a : ℕ) : 0 < cycleDiagSum n a := by
  have hM_pos : 0 < (2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ n := by
    have := cos_pi_div_two_n_pos hn; positivity
  obtain ⟨K, hK_pos, hK_le⟩ :=
    exists_subbox_lower_bound hn
      (by positivity : 0 < ((2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ n) / 2) (by linarith)
  have hreal : (0 : ℝ) < (cycleDiagSum n a : ℝ) := lt_of_lt_of_le (by positivity) (hK_le a)
  exact_mod_cast hreal

private lemma two_mul_cos_sq_eq (n : ℕ) :
    (2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ 2 = 2 + 2 * Real.cos (Real.pi / (n : ℝ)) := by
  rw [show Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * (n : ℝ))) by ring, Real.cos_two_mul]
  ring

private lemma tendsto_const_rpow_inv_nat {K : ℝ} (hK : 0 < K) :
    Tendsto (fun a : ℕ => K ^ (1 / (a : ℝ))) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow hK.ne').tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun a : ℕ => (1 : ℝ) / a) atTop (𝓝 0))
  simpa [Function.comp_def] using h

/-- Exact $a$-th root limit of `cycleDiagSum n a` for all `n ≥ 2`. -/
theorem tendsto_cycleDiagSum_rpow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun a : ℕ => ((cycleDiagSum n a : ℝ) ^ (1 / (a : ℝ))))
      atTop (𝓝 ((2 + 2 * Real.cos (Real.pi / n)) ^ n)) := by
  let M : ℝ := (2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ n
  have hM_pos : 0 < M := by have := cos_pi_div_two_n_pos hn; dsimp only [M]; positivity
  have hM_sq : M ^ 2 = (2 + 2 * Real.cos (Real.pi / n)) ^ n := by
    dsimp only [M]
    rw [← pow_mul, mul_comm n 2, pow_mul, two_mul_cos_sq_eq]
  rw [← hM_sq, tendsto_order]
  have hvol_box : (volume (cycleBox n)).toReal = Real.pi ^ (n - 1) := by
    rw [cycleBox_def, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have hupper : ∀ a : ℕ, 1 ≤ a → ((cycleDiagSum n a : ℝ) ^ (1 / (a : ℝ))) ≤ M ^ 2 := by
    intro a ha
    have hs_le : (cycleDiagSum n a : ℝ) ≤ M ^ (2 * a) := by
      rw [cycleDiagSum_eq_integral hn a]
      have hbox_cpt : IsCompact (cycleBox n) := isCompact_univ_pi fun _ => isCompact_Icc
      have hcont : Continuous (cycleIntegrand n) := continuous_cycleIntegrand n
      have hmono :
          ∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a) ≤
            ∫ _θ in cycleBox n, M ^ (2 * a) := by
        refine setIntegral_mono_on
          ((hcont.pow (2 * a)).continuousOn.integrableOn_compact hbox_cpt)
          (continuousOn_const.integrableOn_compact hbox_cpt)
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun θ hθ => ?_
        rw [show (cycleIntegrand n θ) ^ (2 * a) = |cycleIntegrand n θ| ^ (2 * a) by
          rw [pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cycleIntegrand_le hn θ hθ) (2 * a)
      have heval : ∫ _θ in cycleBox n, M ^ (2 * a) = Real.pi ^ (n - 1) * M ^ (2 * a) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_box]
      calc (Real.pi ^ (n - 1))⁻¹ * ∫ θ in cycleBox n, (cycleIntegrand n θ) ^ (2 * a)
          ≤ (Real.pi ^ (n - 1))⁻¹ * (Real.pi ^ (n - 1) * M ^ (2 * a)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = M ^ (2 * a) := by
            have hpi_ne : Real.pi ^ (n - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
            field_simp [hpi_ne]
    have hs_nn : (0 : ℝ) ≤ (cycleDiagSum n a : ℝ) := by
      exact_mod_cast (cycleDiagSum_pos hn a).le
    have hpow := Real.rpow_le_rpow hs_nn hs_le (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))
    rwa [rpow_two_mul_inv hM_pos.le ha] at hpow
  constructor
  · intro L hL
    by_cases hL0 : L ≤ 0
    · filter_upwards [eventually_ge_atTop 1] with a _
      have hs_pos : (0 : ℝ) < (cycleDiagSum n a : ℝ) := by exact_mod_cast cycleDiagSum_pos hn a
      exact lt_of_le_of_lt hL0 (Real.rpow_pos_of_pos hs_pos _)
    · push Not at hL0
      have hsqrt_lt : Real.sqrt L < M := by
        rw [← Real.sqrt_sq hM_pos.le]
        exact Real.sqrt_lt_sqrt hL0.le hL
      let c : ℝ := (Real.sqrt L + M) / 2
      have hc_pos : 0 < c := by dsimp only [c]; linarith [Real.sqrt_pos.mpr hL0, hM_pos]
      have hc_lt : c < M := by dsimp only [c]; linarith
      have hL_lt_c2 : L < c ^ 2 := by
        have hsq := sq_lt_sq' (by dsimp only [c]; linarith [Real.sqrt_nonneg L])
          (by dsimp only [c]; linarith : Real.sqrt L < c)
        rwa [Real.sq_sqrt hL0.le] at hsq
      obtain ⟨K, hK_pos, hK_le⟩ := exists_subbox_lower_bound hn hc_pos hc_lt
      have hlim : Tendsto (fun a : ℕ => K ^ (1 / (a : ℝ)) * c ^ 2) atTop (𝓝 (c ^ 2)) := by
        simpa using (tendsto_const_rpow_inv_nat hK_pos).mul_const (c ^ 2)
      filter_upwards [(tendsto_order.mp hlim).1 L hL_lt_c2, eventually_ge_atTop 1] with a ha_lt ha1
      have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ K * c ^ (2 * a))
        (hK_le a) (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))
      rw [Real.mul_rpow hK_pos.le (by positivity), rpow_two_mul_inv hc_pos.le ha1] at hrpow
      exact lt_of_lt_of_le ha_lt hrpow
  · intro U hU
    filter_upwards [eventually_ge_atTop 1] with a ha1
    exact lt_of_le_of_lt (hupper a ha1) hU

/-! ### Step 4: Irrationality of $(2 + 2 \cos(\pi / n))^n$ for $n \ge 4$ -/

private lemma coprime_conj_exponent {n : ℕ} (hn : 4 ≤ n) :
    Nat.Coprime (if Even n then n - 1 else n - 2) (2 * n) := by
  split_ifs with heven
  · rcases heven with ⟨m, rfl⟩
    have hcop2 : Nat.Coprime (m + m - 1) 2 := by
      rw [Nat.coprime_two_right]; exact ⟨m - 1, by omega⟩
    have hcopn : Nat.Coprime (m + m - 1) (m + m) := by
      rw [show m + m = (m + m - 1) + 1 by omega]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop2.mul_right hcopn
  · rcases Nat.not_even_iff_odd.mp heven with ⟨m, rfl⟩
    have hcop2 : Nat.Coprime (2 * m + 1 - 2) 2 := by
      rw [Nat.coprime_two_right]; exact ⟨m - 1, by omega⟩
    have hcopn : Nat.Coprime (2 * m + 1 - 2) (2 * m + 1) := by
      rw [show 2 * m + 1 = (2 * m + 1 - 2) + 2 by omega]
      exact Nat.coprime_self_add_right.mpr hcop2
    exact hcop2.mul_right hcopn

/-- For every $n \ge 4$, the asymptotic growth rate $(2 + 2 \cos(\pi / n))^n$ is irrational. -/
theorem irrational_two_add_two_cos_pi_div_pow {n : ℕ} (hn : 4 ≤ n) :
    Irrational ((2 + 2 * Real.cos (Real.pi / n)) ^ n) := by
  intro ⟨r, hr⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))
  have h2n_pos : 0 < 2 * n := by omega
  have : NeZero ((2 * n : ℕ) : ℚ) := ⟨by exact_mod_cast h2n_pos.ne'⟩
  have hζ : IsPrimitiveRoot ζ (2 * n) := Complex.isPrimitiveRoot_exp (2 * n) h2n_pos.ne'
  let k : ℕ := if Even n then n - 1 else n - 2
  have hζk : IsPrimitiveRoot (ζ ^ k) (2 * n) := hζ.pow_of_coprime k (coprime_conj_exponent hn)
  have hirr : Irreducible (Polynomial.cyclotomic (2 * n) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat h2n_pos
  have hmin1 : minpoly ℚ ζ = Polynomial.cyclotomic (2 * n) ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hmin2 : minpoly ℚ (ζ ^ k) = Polynomial.cyclotomic (2 * n) ℚ :=
    (hζk.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hζ_int : IsIntegral ℚ ζ := (hζ.isIntegral h2n_pos).tower_top
  let pb := IntermediateField.adjoin.powerBasis hζ_int
  have hgen_coe : (pb.gen : ℂ) = ζ := by
    rw [IntermediateField.adjoin.powerBasis_gen hζ_int]; rfl
  have hcyc_gen : Polynomial.aeval pb.gen (Polynomial.cyclotomic (2 * n) ℚ) = 0 := by
    apply Subtype.val_injective
    calc (IntermediateField.val ℚ⟮ζ⟯)
            (Polynomial.aeval pb.gen (Polynomial.cyclotomic (2 * n) ℚ))
        = Polynomial.aeval ((IntermediateField.val ℚ⟮ζ⟯) pb.gen)
            (Polynomial.cyclotomic (2 * n) ℚ) :=
          (Polynomial.aeval_algHom_apply (IntermediateField.val ℚ⟮ζ⟯) pb.gen _).symm
      _ = Polynomial.aeval ζ (Polynomial.cyclotomic (2 * n) ℚ) := by
          rw [show (IntermediateField.val ℚ⟮ζ⟯) pb.gen = ζ from hgen_coe]
      _ = 0 := by rw [← hmin1]; exact minpoly.aeval ℚ ζ
      _ = (0 : ℚ⟮ζ⟯).val := rfl
  have hdvd : minpoly ℚ pb.gen ∣ Polynomial.cyclotomic (2 * n) ℚ :=
    minpoly.dvd ℚ pb.gen hcyc_gen
  have hnotunit : ¬ IsUnit (minpoly ℚ pb.gen) := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have h1 : Polynomial.aeval pb.gen (u.val * u.inv) = 1 := by
      rw [u.val_inv, map_one]
    rw [map_mul, hu, minpoly.aeval ℚ pb.gen, zero_mul] at h1
    exact zero_ne_one h1
  have hcyc_dvd : Polynomial.cyclotomic (2 * n) ℚ ∣ minpoly ℚ pb.gen := by
    rcases hdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with h1 | h2
    · exact (hnotunit h1).elim
    · rcases h2 with ⟨u, hu⟩
      refine ⟨u.inv, ?_⟩
      rw [hq, ← hu, mul_assoc, u.val_inv, mul_one]
  have hroot : Polynomial.aeval (ζ ^ k) (minpoly ℚ pb.gen) = 0 := by
    rcases hcyc_dvd with ⟨q, hq⟩
    rw [hq, map_mul, ← hmin2, minpoly.aeval ℚ (ζ ^ k), zero_mul]
  let σ : ℚ⟮ζ⟯ →ₐ[ℚ] ℂ := pb.lift (ζ ^ k) hroot
  have hσ_gen : σ pb.gen = ζ ^ k := pb.lift_gen (ζ ^ k) hroot
  have hζ_eq : ζ = Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ]
    congr 1
    push_cast
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne]
  have hcos_sum : ∀ m : ℕ,
      ζ ^ m + (ζ ^ m)⁻¹ = 2 * ((Real.cos ((m : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
    intro m
    rw [hζ_eq, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    have harg : (m : ℂ) * (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((m : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, mul_comm (2 : ℂ), div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_mul]
  let x : ℚ⟮ζ⟯ := 2 + pb.gen + pb.gen⁻¹
  have hx_coe : (x : ℂ) = ((2 + 2 * Real.cos (Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
    have h1 := hcos_sum 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    change (2 : ℂ) + (pb.gen : ℂ) + (pb.gen : ℂ)⁻¹ = _
    rw [hgen_coe, add_assoc, h1]
    push_cast; ring
  have hx_pow : x ^ n = algebraMap ℚ ℚ⟮ζ⟯ r := by
    apply Subtype.ext
    change (IntermediateField.val ℚ⟮ζ⟯) (x ^ n) = ((algebraMap ℚ ℚ⟮ζ⟯ r : ℚ⟮ζ⟯) : ℂ)
    rw [map_pow]
    change (x : ℂ) ^ n = ((algebraMap ℚ ℚ⟮ζ⟯ r : ℚ⟮ζ⟯) : ℂ)
    rw [hx_coe]
    have hrc : ((algebraMap ℚ ℚ⟮ζ⟯ r : ℚ⟮ζ⟯) : ℂ) = ((r : ℝ) : ℂ) := by
      simp
    rw [hrc, hr]
    push_cast; rfl
  have hσ_eq : (σ x) ^ n = ((2 + 2 * Real.cos (Real.pi / (n : ℝ))) ^ n : ℂ) := by
    have h1 : σ (x ^ n) = σ (algebraMap ℚ ℚ⟮ζ⟯ r) := congrArg σ hx_pow
    rw [map_pow, AlgHom.commutes] at h1
    rw [h1]
    have hrc : algebraMap ℚ ℂ r = ((r : ℝ) : ℂ) := by simp
    rw [hrc, hr]
    push_cast; rfl
  have hσx : σ x = ((2 + 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
    dsimp only [x]
    rw [map_add, map_add, map_ofNat, map_inv₀, hσ_gen, add_assoc, hcos_sum k]
    push_cast; ring
  rw [hσx] at hσ_eq
  have hreal_eq :
      (2 + 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) ^ n =
        (2 + 2 * Real.cos (Real.pi / (n : ℝ))) ^ n :=
    Complex.ofReal_injective (by simpa using hσ_eq)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi_n_pos : 0 < Real.pi / (n : ℝ) := by positivity
  have hpi_n_lt_half : Real.pi / (n : ℝ) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by exact_mod_cast (by omega : 2 < n))
  have hcos1_pos : 0 < Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi_n_lt_half⟩
  have hcos1_lt_one : Real.cos (Real.pi / (n : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩ ⟨hpi_n_pos.le, by linarith⟩ hpi_n_pos
  have hbounds :
      0 < 2 + 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ∧
        2 + 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) <
          2 + 2 * Real.cos (Real.pi / (n : ℝ)) := by
    dsimp only [k]
    split_ifs with heven
    · have harg : ((n - 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']
      rw [harg, Real.cos_pi_sub]
      constructor <;> linarith
    · rcases Nat.not_even_iff_odd.mp heven with ⟨m, hm⟩
      have harg : ((n - 2 : ℕ) : ℝ) * Real.pi / (n : ℝ) = Real.pi - 2 * Real.pi / (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; field_simp [hn_pos.ne']
      have h2pi_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
      have h2pi_lt_half : 2 * Real.pi / (n : ℝ) < Real.pi / 2 := by
        have hn4 : (4 : ℝ) < n := by exact_mod_cast (by omega : 4 < n)
        rw [div_lt_div_iff₀ hn_pos (by positivity : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      have hcos2_pos : 0 < Real.cos (2 * Real.pi / (n : ℝ)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, h2pi_lt_half⟩
      have hcos2_lt_one : Real.cos (2 * Real.pi / (n : ℝ)) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩
          ⟨h2pi_pos.le, by linarith⟩ h2pi_pos
      rw [harg, Real.cos_pi_sub]
      constructor <;> linarith
  have hlt := pow_lt_pow_left₀ hbounds.2 hbounds.1.le (by omega : n ≠ 0)
  linarith

/-! ### Step 5: Non-Rationality of the Ratio Sequence Over Characteristic-Zero Fields -/

private noncomputable def projPoly {F : Type*} [Field F] [CharZero F]
    (φ : F →ₗ[ℚ] ℚ) (P : Polynomial F) : Polynomial ℚ :=
  ∑ i ∈ P.support, Polynomial.monomial i (φ (P.coeff i))

private lemma coeff_projPoly {F : Type*} [Field F] [CharZero F]
    (φ : F →ₗ[ℚ] ℚ) (P : Polynomial F) (i : ℕ) :
    (projPoly φ P).coeff i = φ (P.coeff i) := by
  change (Polynomial.lcoeff ℚ i) (projPoly φ P) = φ (P.coeff i)
  rw [projPoly, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hi, φ.map_zero]

private lemma eval_projPoly {F : Type*} [Field F] [CharZero F]
    (φ : F →ₗ[ℚ] ℚ) (P : Polynomial F) (q : ℚ) :
    (projPoly φ P).eval q = φ (P.eval (q : F)) := by
  change (Polynomial.evalRingHom q) (projPoly φ P) = φ (P.eval (q : F))
  rw [projPoly, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Polynomial.monomial i (φ (P.coeff i))).eval q = φ (P.coeff i * (q : F) ^ i)
  rw [Polynomial.eval_monomial]
  have hsmul : P.coeff i * (q : F) ^ i = (q ^ i) • P.coeff i := by
    rw [Algebra.smul_def, map_pow, show algebraMap ℚ F q = (q : F) from by simp]
    ring
  rw [hsmul, φ.map_smul, smul_eq_mul, mul_comm]

private lemma tendsto_poly_eval_div_pow (P : Polynomial ℚ) :
    Tendsto (fun a : ℕ => ((P.eval (a : ℚ) : ℚ) : ℝ) / (a : ℝ) ^ P.natDegree)
      atTop (𝓝 (P.leadingCoeff : ℝ)) := by
  have heval : ∀ a : ℕ, 1 ≤ a →
      ((P.eval (a : ℚ) : ℚ) : ℝ) / (a : ℝ) ^ P.natDegree =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          ((P.coeff i : ℝ) * ((a : ℝ) ^ (P.natDegree - i))⁻¹) := by
    intro a ha
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show (a : ℝ) ^ P.natDegree = (a : ℝ) ^ i * (a : ℝ) ^ (P.natDegree - i) by
      rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ P.natDegree)]]
    have hai_ne : (a : ℝ) ^ i ≠ 0 := pow_ne_zero _ ha_ne
    field_simp [hai_ne]
  have hsum_lim :
      Tendsto
        (fun a : ℕ => ∑ i ∈ Finset.range (P.natDegree + 1),
          ((P.coeff i : ℝ) * ((a : ℝ) ^ (P.natDegree - i))⁻¹))
        atTop
        (𝓝 (∑ i ∈ Finset.range (P.natDegree + 1),
          if i = P.natDegree then (P.coeff i : ℝ) else 0)) := by
    refine tendsto_finset_sum_local fun i hi => ?_
    rw [Finset.mem_range] at hi
    split_ifs with heq
    · subst heq
      simp only [Nat.sub_self, pow_zero, inv_one, mul_one]
      exact tendsto_const_nhds
    · have hpos : 0 < P.natDegree - i := by omega
      have hinv : Tendsto (fun a : ℕ => ((a : ℝ) ^ (P.natDegree - i))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop hpos.ne').comp tendsto_natCast_atTop_atTop)
      simpa using hinv.const_mul (P.coeff i : ℝ)
  have htarget :
      (∑ i ∈ Finset.range (P.natDegree + 1),
        if i = P.natDegree then (P.coeff i : ℝ) else 0) = (P.leadingCoeff : ℝ) := by
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, lt_add_one, ↓reduceIte]
    rfl
  rw [htarget] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  exact (heval a ha).symm

private lemma lim_le_of_eventually_ratio_le {s : ℕ → ℝ} {L B : ℝ}
    (hs_pos : ∀ a, 0 < s a) (hB_pos : 0 < B)
    (hlim : Tendsto (fun a : ℕ => s a ^ (1 / (a : ℝ))) atTop (𝓝 L))
    (hratio : ∀ᶠ a in atTop, s (a + 1) / s a ≤ B) :
    L ≤ B := by
  rcases Filter.eventually_atTop.mp hratio with ⟨N, hN⟩
  have hgeom : ∀ k : ℕ, s (N + k) ≤ s N * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (div_le_iff₀ (hs_pos (N + k))).mp (hN (N + k) (by omega))
      calc s (N + (k + 1)) = s (N + k + 1) := by ring_nf
        _ ≤ B * s (N + k) := hstep
        _ ≤ B * (s N * B ^ k) := mul_le_mul_of_nonneg_left ih hB_pos.le
        _ = s N * B ^ (k + 1) := by rw [pow_succ]; ring
  let C : ℝ := s N * (B ^ N)⁻¹
  have hC_pos : 0 < C := by have := hs_pos N; positivity
  have hub : ∀ᶠ a : ℕ in atTop, s a ^ (1 / (a : ℝ)) ≤ C ^ (1 / (a : ℝ)) * B := by
    filter_upwards [eventually_ge_atTop (max N 1)] with a ha
    have haN : N ≤ a := le_trans (le_max_left _ _) ha
    have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hbound : s a ≤ C * B ^ a := by
      have h1 := hgeom (a - N)
      rw [Nat.add_sub_of_le haN] at h1
      have hBpow : B ^ (a - N) = (B ^ N)⁻¹ * B ^ a := by
        rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hB_pos.ne'), ← pow_add, Nat.add_sub_of_le haN]
      calc s a ≤ s N * B ^ (a - N) := h1
        _ = C * B ^ a := by dsimp only [C]; rw [hBpow]; ring
    have hrpow := Real.rpow_le_rpow (hs_pos a).le hbound (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))
    rw [Real.mul_rpow hC_pos.le (by positivity)] at hrpow
    have hBa : (B ^ a) ^ (1 / (a : ℝ)) = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le,
        show (a : ℝ) * (1 / (a : ℝ)) = 1 by field_simp [ha_pos.ne'], Real.rpow_one]
    rwa [hBa] at hrpow
  have hC_lim : Tendsto (fun a : ℕ => C ^ (1 / (a : ℝ)) * B) atTop (𝓝 B) := by
    simpa using (tendsto_const_rpow_inv_nat hC_pos).mul_const B
  exact le_of_tendsto_of_tendsto hlim hC_lim hub

private lemma le_lim_of_eventually_ratio_ge {s : ℕ → ℝ} {L A : ℝ}
    (hs_pos : ∀ a, 0 < s a) (hA_pos : 0 < A)
    (hlim : Tendsto (fun a : ℕ => s a ^ (1 / (a : ℝ))) atTop (𝓝 L))
    (hratio : ∀ᶠ a in atTop, A ≤ s (a + 1) / s a) :
    A ≤ L := by
  rcases Filter.eventually_atTop.mp hratio with ⟨N, hN⟩
  have hgeom : ∀ k : ℕ, s N * A ^ k ≤ s (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (le_div_iff₀ (hs_pos (N + k))).mp (hN (N + k) (by omega))
      calc s N * A ^ (k + 1) = A * (s N * A ^ k) := by rw [pow_succ]; ring
        _ ≤ A * s (N + k) := mul_le_mul_of_nonneg_left ih hA_pos.le
        _ ≤ s (N + k + 1) := hstep
        _ = s (N + (k + 1)) := by ring_nf
  let C : ℝ := s N * (A ^ N)⁻¹
  have hC_pos : 0 < C := by have := hs_pos N; positivity
  have hlb : ∀ᶠ a : ℕ in atTop, C ^ (1 / (a : ℝ)) * A ≤ s a ^ (1 / (a : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max N 1)] with a ha
    have haN : N ≤ a := le_trans (le_max_left _ _) ha
    have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hbound : C * A ^ a ≤ s a := by
      have h1 := hgeom (a - N)
      rw [Nat.add_sub_of_le haN] at h1
      have hApow : A ^ (a - N) = (A ^ N)⁻¹ * A ^ a := by
        rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hA_pos.ne'), ← pow_add, Nat.add_sub_of_le haN]
      calc C * A ^ a = s N * A ^ (a - N) := by dsimp only [C]; rw [hApow]; ring
        _ ≤ s a := h1
    have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ C * A ^ a) hbound
      (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))
    rw [Real.mul_rpow hC_pos.le (by positivity)] at hrpow
    have hAa : (A ^ a) ^ (1 / (a : ℝ)) = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
        show (a : ℝ) * (1 / (a : ℝ)) = 1 by field_simp [ha_pos.ne'], Real.rpow_one]
    rwa [hAa] at hrpow
  have hC_lim : Tendsto (fun a : ℕ => C ^ (1 / (a : ℝ)) * A) atTop (𝓝 A) := by
    simpa using (tendsto_const_rpow_inv_nat hC_pos).mul_const A
  exact le_of_tendsto_of_tendsto hC_lim hlim hlb

/-- For $n \ge 4$, the alternating diagonal ratio sequence
$(-1)^n s_n(a + 1) / s_n(a)$ cannot agree with a rational function $P(a) / Q(a)$ for all $a \ge 1$
over any characteristic-zero field $F$. -/
theorem not_exists_ratFun_cycleDiagSum {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ P Q : Polynomial F,
      ∀ a : ℕ, 1 ≤ a →
        Q.eval (a : F) ≠ 0 ∧
          ((-1 : F) ^ n * (cycleDiagSum n (a + 1) : F)) / (cycleDiagSum n a : F) =
            P.eval (a : F) / Q.eval (a : F) := by
  rintro ⟨P, Q, hPQ⟩
  have hn2 : 2 ≤ n := by omega
  have hQ_ne : Q ≠ 0 := fun h0 => by
    have h1 := (hPQ 1 le_rfl).1
    rw [h0, Polynomial.eval_zero] at h1
    exact h1 rfl
  have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  let b := Module.Basis.ofVectorSpace ℚ F
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr Q.leadingCoeff idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hlead_ne (b.repr.injective (by
      rw [map_zero]
      exact Finsupp.ext fun i => by simpa using hall i))
  let φ : F →ₗ[ℚ] ℚ := b.coord idx
  let P₀ : Polynomial ℚ := projPoly φ P
  let Q₀ : Polynomial ℚ := projPoly φ Q
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => by
    have hcoeff : Q₀.coeff Q.natDegree = φ Q.leadingCoeff := coeff_projPoly φ Q Q.natDegree
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hidx hcoeff.symm
  let P₁ : Polynomial ℚ := ((-1 : ℚ) ^ n) • P₀
  have hrel_rat : ∀ a : ℕ, 1 ≤ a →
      Q₀.eval (a : ℚ) * (cycleDiagSum n (a + 1) : ℚ) =
        P₁.eval (a : ℚ) * (cycleDiagSum n a : ℚ) := by
    intro a ha
    obtain ⟨hQa, hdiv⟩ := hPQ a ha
    have hsa_ne : (cycleDiagSum n a : F) ≠ 0 :=
      Int.cast_ne_zero.mpr (ne_of_gt (cycleDiagSum_pos hn2 a))
    have hcross :
        Q.eval (a : F) * (((-1 : ℤ) ^ n * cycleDiagSum n (a + 1) : ℤ) : F) =
          P.eval (a : F) * (cycleDiagSum n a : F) := by
      push_cast
      rw [mul_comm]
      exact (div_eq_div_iff hsa_ne hQa).mp hdiv
    have hmul_int : ∀ (x : F) (m : ℤ), φ (x * (m : F)) = φ x * (m : ℚ) := by
      intro x m
      have hsmul : x * (m : F) = (m : ℚ) • x := by
        rw [Algebra.smul_def, map_intCast]
        ring
      rw [hsmul, φ.map_smul, smul_eq_mul, mul_comm]
    have hφeq := congrArg φ hcross
    rw [hmul_int, hmul_int,
      show φ (Q.eval (a : F)) = Q₀.eval (a : ℚ) by simpa using (eval_projPoly φ Q (a : ℚ)).symm,
      show φ (P.eval (a : F)) = P₀.eval (a : ℚ) by simpa using (eval_projPoly φ P (a : ℚ)).symm]
      at hφeq
    push_cast at hφeq
    have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hP₁_eval : P₁.eval (a : ℚ) = (-1 : ℚ) ^ n * P₀.eval (a : ℚ) := by
      dsimp only [P₁]
      rw [Polynomial.eval_smul, smul_eq_mul]
    rw [hP₁_eval]
    linear_combination (-1 : ℚ) ^ n * hφeq -
      (Q₀.eval (a : ℚ) * (cycleDiagSum n (a + 1) : ℚ)) * hsq
  have hQ₀_ev : ∀ᶠ a : ℕ in atTop, Q₀.eval (a : ℚ) ≠ 0 := by
    have hnat_fin : {a : ℕ | Q₀.eval (a : ℚ) = 0}.Finite :=
      ((Finset.finite_toSet Q₀.roots.toFinset).preimage Nat.cast_injective.injOn).subset
        fun a ha => by
          change ((a : ℚ) ∈ (Q₀.roots.toFinset : Set ℚ))
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ₀_ne,
            Polynomial.IsRoot.def]
          exact ha
    rcases hnat_fin.bddAbove with ⟨M, hM⟩
    filter_upwards [eventually_ge_atTop (M + 1)] with a ha hzero
    have := hM hzero
    omega
  let s : ℕ → ℝ := fun a => (cycleDiagSum n a : ℝ)
  have hs_pos : ∀ a, 0 < s a := fun a => by dsimp only [s]; exact_mod_cast cycleDiagSum_pos hn2 a
  have hratio_eq : ∀ᶠ a : ℕ in atTop,
      s (a + 1) / s a = ((P₁.eval (a : ℚ) : ℚ) : ℝ) / ((Q₀.eval (a : ℚ) : ℚ) : ℝ) := by
    filter_upwards [hQ₀_ev, eventually_ge_atTop 1] with a hQa ha1
    have hrelR : ((Q₀.eval (a : ℚ) : ℚ) : ℝ) * s (a + 1) =
        ((P₁.eval (a : ℚ) : ℚ) : ℝ) * s a := by
      simpa [s] using congrArg (Rat.cast (K := ℝ)) (hrel_rat a ha1)
    rw [div_eq_div_iff (hs_pos a).ne' (Rat.cast_ne_zero.mpr hQa)]
    linarith
  have hP₁_ne : P₁ ≠ 0 := fun h0 => by
    rcases Filter.eventually_atTop.mp hratio_eq with ⟨A, hA⟩
    have hzero := hA A le_rfl
    rw [h0, Polynomial.eval_zero, Rat.cast_zero, zero_div] at hzero
    linarith [div_pos (hs_pos (A + 1)) (hs_pos A)]
  let L : ℝ := (2 + 2 * Real.cos (Real.pi / n)) ^ n
  have hL_lim : Tendsto (fun a : ℕ => s a ^ (1 / (a : ℝ))) atTop (𝓝 L) :=
    tendsto_cycleDiagSum_rpow hn2
  have hL_pos : 0 < L := by
    have := cos_pi_div_two_n_pos hn2
    rw [show L = (2 * Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (2 * n) by
      dsimp only [L]; rw [pow_mul, two_mul_cos_sq_eq]]
    positivity
  have hcP_ne : (P₁.leadingCoeff : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne)
  have hcQ_ne : (Q₀.leadingCoeff : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)
  have hquot_lim :
      Tendsto
        (fun a : ℕ =>
          (((P₁.eval (a : ℚ) : ℚ) : ℝ) / (a : ℝ) ^ P₁.natDegree) /
            (((Q₀.eval (a : ℚ) : ℚ) : ℝ) / (a : ℝ) ^ Q₀.natDegree))
        atTop (𝓝 ((P₁.leadingCoeff : ℝ) / (Q₀.leadingCoeff : ℝ))) :=
    (tendsto_poly_eval_div_pow P₁).div (tendsto_poly_eval_div_pow Q₀) hcQ_ne
  rcases lt_trichotomy P₁.natDegree Q₀.natDegree with hlt | heq | hgt
  · have hpos_diff : 0 < Q₀.natDegree - P₁.natDegree := by omega
    have hinv_lim : Tendsto (fun a : ℕ => ((a : ℝ) ^ (Q₀.natDegree - P₁.natDegree))⁻¹)
        atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop hpos_diff.ne').comp tendsto_natCast_atTop_atTop)
    have hrat_zero : Tendsto (fun a : ℕ => s (a + 1) / s a) atTop (𝓝 0) := by
      have hprod := hquot_lim.mul hinv_lim
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hratio_eq, eventually_ge_atTop 1] with a ha ha1
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      rw [ha, show (a : ℝ) ^ Q₀.natDegree =
        (a : ℝ) ^ P₁.natDegree * (a : ℝ) ^ (Q₀.natDegree - P₁.natDegree) by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]]
      field_simp [pow_ne_zero P₁.natDegree ha_ne, pow_ne_zero (Q₀.natDegree - P₁.natDegree) ha_ne]
    have hev_le : ∀ᶠ a in atTop, s (a + 1) / s a ≤ L / 2 := by
      filter_upwards [(tendsto_order.mp hrat_zero).2 (L / 2) (by positivity)] with a ha
      exact ha.le
    linarith [lim_le_of_eventually_ratio_le hs_pos (by positivity) hL_lim hev_le]
  · have hrat_lim :
        Tendsto (fun a : ℕ => s (a + 1) / s a) atTop
          (𝓝 (((P₁.leadingCoeff / Q₀.leadingCoeff : ℚ) : ℝ))) := by
      push_cast
      refine hquot_lim.congr' ?_
      filter_upwards [hratio_eq, eventually_ge_atTop 1] with a ha ha1
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      rw [ha, heq]
      field_simp [pow_ne_zero Q₀.natDegree ha_ne]
    let r : ℚ := P₁.leadingCoeff / Q₀.leadingCoeff
    have hL_eq : L = (r : ℝ) := by
      rcases lt_trichotomy L (r : ℝ) with h1 | h2 | h3
      · let A : ℝ := (L + (r : ℝ)) / 2
        have hA_pos : 0 < A := by dsimp only [A]; linarith
        have hA_lt : A < (r : ℝ) := by dsimp only [A]; linarith
        have hev : ∀ᶠ a in atTop, A ≤ s (a + 1) / s a := by
          filter_upwards [(tendsto_order.mp hrat_lim).1 A hA_lt] with a ha
          exact ha.le
        have hle := le_lim_of_eventually_ratio_ge hs_pos hA_pos hL_lim hev
        dsimp only [A] at hle
        linarith
      · exact h2
      · let B : ℝ := max (((r : ℝ) + L) / 2) (L / 2)
        have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have hB_gt : (r : ℝ) < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hB_lt : B < L := max_lt (by linarith) (by linarith)
        have hev : ∀ᶠ a in atTop, s (a + 1) / s a ≤ B := by
          filter_upwards [(tendsto_order.mp hrat_lim).2 B hB_gt] with a ha
          exact ha.le
        linarith [lim_le_of_eventually_ratio_le hs_pos hB_pos hL_lim hev]
    exact irrational_two_add_two_cos_pi_div_pow hn ⟨r, hL_eq.symm⟩
  · have hpos_diff : 0 < P₁.natDegree - Q₀.natDegree := by omega
    have hquot_nonneg : 0 ≤ (P₁.leadingCoeff : ℝ) / (Q₀.leadingCoeff : ℝ) := by
      refine ge_of_tendsto hquot_lim ?_
      filter_upwards [hratio_eq, eventually_ge_atTop 1] with a ha ha1
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      have hrew :
          (((P₁.eval (a : ℚ) : ℚ) : ℝ) / (a : ℝ) ^ P₁.natDegree) /
            (((Q₀.eval (a : ℚ) : ℚ) : ℝ) / (a : ℝ) ^ Q₀.natDegree) =
            (s (a + 1) / s a) / (a : ℝ) ^ (P₁.natDegree - Q₀.natDegree) := by
        rw [ha, show (a : ℝ) ^ P₁.natDegree =
          (a : ℝ) ^ Q₀.natDegree * (a : ℝ) ^ (P₁.natDegree - Q₀.natDegree) by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]]
        field_simp [pow_ne_zero Q₀.natDegree ha_pos.ne',
          pow_ne_zero (P₁.natDegree - Q₀.natDegree) ha_pos.ne']
      rw [hrew]
      exact div_nonneg (div_pos (hs_pos (a + 1)) (hs_pos a)).le (by positivity)
    have hquot_pos : 0 < (P₁.leadingCoeff : ℝ) / (Q₀.leadingCoeff : ℝ) :=
      lt_of_le_of_ne hquot_nonneg (Ne.symm (div_ne_zero hcP_ne hcQ_ne))
    have hpow_top : Tendsto (fun a : ℕ => (a : ℝ) ^ (P₁.natDegree - Q₀.natDegree)) atTop atTop :=
      (tendsto_pow_atTop hpos_diff.ne').comp tendsto_natCast_atTop_atTop
    have hrat_top : Tendsto (fun a : ℕ => s (a + 1) / s a) atTop atTop := by
      refine (Filter.Tendsto.pos_mul_atTop hquot_pos hquot_lim hpow_top).congr' ?_
      filter_upwards [hratio_eq, eventually_ge_atTop 1] with a ha ha1
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      rw [ha, show (a : ℝ) ^ P₁.natDegree =
        (a : ℝ) ^ Q₀.natDegree * (a : ℝ) ^ (P₁.natDegree - Q₀.natDegree) by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]]
      field_simp [pow_ne_zero Q₀.natDegree ha_ne, pow_ne_zero (P₁.natDegree - Q₀.natDegree) ha_ne]
    have hle := le_lim_of_eventually_ratio_ge hs_pos (by linarith) hL_lim
      ((tendsto_atTop.mp hrat_top) (L + 1))
    linarith

end Papers.arxiv_2406_02244

end
