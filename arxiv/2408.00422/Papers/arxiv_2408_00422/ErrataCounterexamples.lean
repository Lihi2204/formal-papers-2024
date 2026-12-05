module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.CutNorm
public import Papers.arxiv_2408_00422.Limit2
public import Papers.arxiv_2408_00422.Limit4
public import Papers.arxiv_2408_00422.ExamplesConstantYM
public import Papers.arxiv_2408_00422.ExamplesSBM

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Compiled Errata Counterexamples for Sections 6 and 7

This module provides explicit, non-degenerate counterexamples on canonical carriers witnessing the
discrepancies in Sections 6 and 7 of Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals in
the Large-Graph Limit*, `arXiv:2408.00422v8`), complementing the Section 3 and Section 5
counterexamples already established in `CutNorm.lean` and `Limit1.lean`:

1. **Section 6.1.2**: Sylvester--Hadamard signed kernels
   `hadamardKernel m` in `L^p((0, 1)^2)` converge to `0` in cut norm (`TendstoCutNorm`) while
   their `L^1` norms `(2 : ℝ) ^ m` diverge; together with uniformly bounded Dirac step graph
   functions converging narrowly to `δ_0` and a bounded continuous test function `hadamardTestBCF`,
   `graphonFunctional` diverges to `+∞`.
2. **Section 6.3**:
   `unboundedDirichletCounterexample n` converges narrowly to `δ_0` in
   `YoungMeasureSpace ℝ unitMeasure`, yet `graphonDirichlet 1` tends to `2 ≠ 0`, disproving narrow
   continuity on all of `YoungMeasureSpace ℝ unitMeasure`.
3. **Section 6.3**: `doubleWellPaperEreal` evaluates to `⊤` on
   `δ_0` (whereas `doubleWellEreal` equals `(1 / ε : EReal)`) and is independent of `ε`.
4. **Section 7.1**:
   `constYM₁` and `constYM₂` have spatial mean `c * √(1 - ε p) ≠ c`, and in the oversaturated
   regime `graphGL` at `c = 1` (`0`) is strictly smaller than at `c = √(1 - ε p)` (`1 / 4`).
5. **Section 7.2.1**:
   unconstrained minimization at `u ≡ 1` (`0`), factor-of-`2` Dirichlet mismatch from dropping
   `(Sᶜ, S)`, asymmetric `S` vs. `Sᶜ` scaling under zero mean, and limiting Young-measure energy
   and support-radius comparison at `a = 1 / 3, ε = 1 / 2`.
6. **Section 7.2.2**: for equal
   communities (`n = 2, S = {0}, ε = 1 / 2`), the zero-mean binary profile `![1, -1]` attains
   `graphGL = 0 < 2 / 9`, and Case 1 strictly beats Case 2 in `communityPaperG1` and
   `communityPaperEn`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2408_00422

section SharedHelpers

private lemma isProbabilityMeasure_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂) :=
  ⟨by simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add hw₁ hw₂, hsum, ENNReal.ofReal_one]⟩

private lemma two_dirac_pair_compl_eq_zero (w₁ w₂ s₁ s₂ : ℝ) :
    (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂)
        ({s₁, s₂} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet ({s₁, s₂} : Set ℝ) := (measurableSet_singleton s₂).insert s₁
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hm.compl, Measure.dirac_apply' _ hm.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp)),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp))]
  simp

private lemma integral_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (g : ℝ → ℝ) :
    ∫ t, g t ∂(ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂) =
      w₁ * g s₁ + w₂ * g s₂ := by
  have h1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac s₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac s₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private lemma integral_prod_two_dirac {w₁ w₂ v₁ v₂ s₁ s₂ t₁ t₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsumw : w₁ + w₂ = 1)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hsumv : v₁ + v₂ = 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    let μ₁ := ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂
    let μ₂ := ENNReal.ofReal v₁ • Measure.dirac t₁ + ENNReal.ofReal v₂ • Measure.dirac t₂
    ∫ q : ℝ × ℝ, f q ∂(μ₁.prod μ₂) =
      w₁ * (v₁ * f (s₁, t₁) + v₂ * f (s₁, t₂)) +
        w₂ * (v₁ * f (s₂, t₁) + v₂ * f (s₂, t₂)) := by
  intro μ₁ μ₂
  have hp1 : IsProbabilityMeasure μ₁ := isProbabilityMeasure_two_dirac hw₁ hw₂ hsumw
  have hp2 : IsProbabilityMeasure μ₂ := isProbabilityMeasure_two_dirac hv₁ hv₂ hsumv
  let M : ℝ := max (‖f (s₁, t₁)‖) (max (‖f (s₁, t₂)‖) (max (‖f (s₂, t₁)‖) ‖f (s₂, t₂)‖))
  have hae_prod : ∀ᵐ q : ℝ × ℝ ∂(μ₁.prod μ₂), q ∈ ({s₁, s₂} : Set ℝ) ×ˢ ({t₁, t₂} : Set ℝ) :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae
      (ae_iff.mpr (two_dirac_pair_compl_eq_zero w₁ w₂ s₁ s₂))).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae
        (ae_iff.mpr (two_dirac_pair_compl_eq_zero v₁ v₂ t₁ t₂)))
  have hint : Integrable f (μ₁.prod μ₂) := by
    refine Integrable.of_bound hf.aestronglyMeasurable M (hae_prod.mono fun ⟨x, y⟩ hq ↦ ?_)
    simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [M]
  rw [integral_prod _ hint, integral_congr_ae (.of_forall fun x ↦
    integral_two_dirac hv₁ hv₂ (fun y ↦ f (x, y)))]
  exact integral_two_dirac hw₁ hw₂ _

end SharedHelpers

/-! ### 1. Section 6.1.2: Sylvester--Hadamard Counterexample -/

section HadamardCounterexample

/-- Recursive Sylvester--Hadamard entry at level `m` on `ℕ × ℕ`. -/
def hadamardNat : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | m + 1, i, j =>
    if i < 2 ^ m then
      if j < 2 ^ m then hadamardNat m i j else hadamardNat m i (j - 2 ^ m)
    else
      if j < 2 ^ m then hadamardNat m (i - 2 ^ m) j
      else -hadamardNat m (i - 2 ^ m) (j - 2 ^ m)

/-- Definitional unfolding of `hadamardNat` at `0`. -/
theorem hadamardNat_zero (i j : ℕ) : hadamardNat 0 i j = 1 := rfl

/-- Definitional unfolding of `hadamardNat` at `m + 1`. -/
theorem hadamardNat_succ (m i j : ℕ) :
    hadamardNat (m + 1) i j =
      if i < 2 ^ m then
        if j < 2 ^ m then hadamardNat m i j else hadamardNat m i (j - 2 ^ m)
      else
        if j < 2 ^ m then hadamardNat m (i - 2 ^ m) j
        else -hadamardNat m (i - 2 ^ m) (j - 2 ^ m) := rfl

/-- Sylvester--Hadamard matrix of order `2 ^ m`. -/
def hadamard (m : ℕ) (i j : Fin (2 ^ m)) : ℝ := hadamardNat m i.val j.val

/-- Definitional unfolding of `hadamard`. -/
theorem hadamard_def (m : ℕ) (i j : Fin (2 ^ m)) :
    hadamard m i j = hadamardNat m i.val j.val := rfl

private lemma hadamardNat_eq_one_or_neg_one (m : ℕ) :
    ∀ i j : ℕ, hadamardNat m i j = 1 ∨ hadamardNat m i j = -1 := by
  induction m with
  | zero => intro _ _; exact Or.inl rfl
  | succ m ih =>
    intro i j; rw [hadamardNat_succ]; split_ifs
    · exact ih i j
    · exact ih i (j - 2 ^ m)
    · exact ih (i - 2 ^ m) j
    · rcases ih (i - 2 ^ m) (j - 2 ^ m) with h | h <;> simp [h]

/-- Every entry of `hadamard m` has absolute value `1`. -/
theorem abs_hadamard (m : ℕ) (i j : Fin (2 ^ m)) : |hadamard m i j| = 1 := by
  rw [hadamard_def]
  rcases hadamardNat_eq_one_or_neg_one m i.val j.val with h | h <;> rw [h] <;> norm_num

private lemma hadamard_sq (m : ℕ) (i j : Fin (2 ^ m)) :
    hadamard m i j * hadamard m i j = 1 := by
  rw [hadamard_def]
  rcases hadamardNat_eq_one_or_neg_one m i.val j.val with h | h <;> rw [h] <;> norm_num

private lemma hadamardNat_symm (m : ℕ) : ∀ i j : ℕ, hadamardNat m i j = hadamardNat m j i := by
  induction m with
  | zero => intro _ _; rfl
  | succ m ih => intro i j; rw [hadamardNat_succ, hadamardNat_succ]; split_ifs <;> simp only [ih]

/-- Symmetry of `hadamard m`. -/
theorem hadamard_symm (m : ℕ) (i j : Fin (2 ^ m)) : hadamard m i j = hadamard m j i :=
  hadamardNat_symm m i.val j.val

private lemma sum_hadamardNat_mul (m : ℕ) :
    ∀ i i' : ℕ, i < 2 ^ m → i' < 2 ^ m →
      ∑ j ∈ Finset.range (2 ^ m), hadamardNat m i j * hadamardNat m i' j =
        if i = i' then (2 ^ m : ℝ) else 0 := by
  induction m with
  | zero =>
    intro i i' hi hi'
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : i' = 0 := Nat.lt_one_iff.mp hi'
    simp [hadamardNat_zero]
  | succ m ih =>
    intro i i' hi hi'
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have hlow : ∀ j ∈ Finset.range (2 ^ m),
        hadamardNat (m + 1) i j * hadamardNat (m + 1) i' j =
          (if i < 2 ^ m then hadamardNat m i j else hadamardNat m (i - 2 ^ m) j) *
            (if i' < 2 ^ m then hadamardNat m i' j else hadamardNat m (i' - 2 ^ m) j) := by
      intro j hj; have hj' : j < 2 ^ m := Finset.mem_range.mp hj
      rw [hadamardNat_succ, hadamardNat_succ]; split_ifs <;> rfl
    have hhi : ∀ j ∈ Finset.range (2 ^ m),
        hadamardNat (m + 1) i (2 ^ m + j) * hadamardNat (m + 1) i' (2 ^ m + j) =
          (if i < 2 ^ m then hadamardNat m i j else -hadamardNat m (i - 2 ^ m) j) *
            (if i' < 2 ^ m then hadamardNat m i' j else -hadamardNat m (i' - 2 ^ m) j) := by
      intro j _; have hj' : ¬ (2 ^ m + j < 2 ^ m) := by omega
      rw [hadamardNat_succ, hadamardNat_succ]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhi]
    by_cases hi1 : i < 2 ^ m <;> by_cases hi2 : i' < 2 ^ m
    · simp only [hi1, hi2, ite_true, ih i i' hi1 hi2]
      by_cases heq : i = i'
      · simp only [heq, ite_true]; ring
      · simp [heq]
    · have hi2' : i' - 2 ^ m < 2 ^ m := by omega
      have hne : i ≠ i' := by omega
      simp only [hi1, hi2, ite_true, ite_false, mul_neg, Finset.sum_neg_distrib]
      rw [ih i (i' - 2 ^ m) hi1 hi2', add_neg_cancel]; simp [hne]
    · have hi1' : i - 2 ^ m < 2 ^ m := by omega
      have hne : i ≠ i' := by omega
      simp only [hi1, hi2, ite_true, ite_false, neg_mul, Finset.sum_neg_distrib]
      rw [ih (i - 2 ^ m) i' hi1' hi2, add_neg_cancel]; simp [hne]
    · have hi1' : i - 2 ^ m < 2 ^ m := by omega
      have hi2' : i' - 2 ^ m < 2 ^ m := by omega
      simp only [hi1, hi2, ite_false, neg_mul_neg, ih (i - 2 ^ m) (i' - 2 ^ m) hi1' hi2']
      by_cases heq : i = i'
      · simp only [heq, ite_true]; ring
      · have hne' : i - 2 ^ m ≠ i' - 2 ^ m := by omega
        simp [heq, hne']

/-- Row orthogonality of `hadamard m`. -/
theorem sum_hadamard_mul (m : ℕ) (i i' : Fin (2 ^ m)) :
    ∑ j : Fin (2 ^ m), hadamard m i j * hadamard m i' j =
      if i = i' then (2 ^ m : ℝ) else 0 := by
  have hsum : ∑ j : Fin (2 ^ m), hadamard m i j * hadamard m i' j =
      ∑ j ∈ Finset.range (2 ^ m), hadamardNat m i.val j * hadamardNat m i'.val j := by
    simpa [hadamard_def] using
      Fin.sum_univ_eq_sum_range (fun j ↦ hadamardNat m i.val j * hadamardNat m i'.val j) (2 ^ m)
  rw [hsum, sum_hadamardNat_mul m i.val i'.val i.isLt i'.isLt]
  by_cases heq : i = i' <;> simp [heq, Fin.val_ne_of_ne]

private lemma integrable_stepInterval_indicator {n : ℕ} (k : Fin n) {w : ℝ → ℝ}
    (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1) :
    Integrable ((stepInterval n k).indicator w) unitMeasure :=
  Integrable.of_bound (hw.indicator (measurableSet_stepInterval n k)).aestronglyMeasurable 1
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ stepInterval n k
      · rw [Set.indicator_of_mem hx]; exact hw1 x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact zero_le_one)

private lemma integral_stepGraphonFn_mul_fst_snd {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1)
    (hψ : Measurable ψ) (hψ1 : ∀ y, |ψ y| ≤ 1) :
    ∫ p, stepGraphonFn n A p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure =
      ∑ i : Fin n, ∑ j : Fin n, A i j *
        (∫ x, (stepInterval n i).indicator φ x ∂unitMeasure) *
        (∫ y, (stepInterval n j).indicator ψ y ∂unitMeasure) := by
  have heq : (fun p : ℝ × ℝ ↦ stepGraphonFn n A p.1 p.2 * φ p.1 * ψ p.2) =
      fun p ↦ ∑ i : Fin n, ∑ j : Fin n,
        (A i j * (stepInterval n i).indicator φ p.1) * (stepInterval n j).indicator ψ p.2 := by
    ext p
    by_cases hp : p.1 ∈ unitOpenInterval ∧ p.2 ∈ unitOpenInterval
    · have hp1 := hp.1; have hp2 := hp.2
      rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hp1 hp2
      obtain ⟨i₀, hi₀⟩ := hp1; obtain ⟨j₀, hj₀⟩ := hp2
      rw [stepGraphonFn_apply_of_mem A hi₀ hj₀, Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem hi₀, Set.indicator_of_mem hj₀]
        · intro j _ hjj₀
          rw [Set.indicator_of_notMem
            (Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hjj₀.symm) hj₀), mul_zero]
        · intro hj₀'; exact absurd (Finset.mem_univ j₀) hj₀'
      · intro i _ hii₀
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [Set.indicator_of_notMem
            (Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hii₀.symm) hi₀),
            mul_zero, zero_mul]
      · intro hi₀'; exact absurd (Finset.mem_univ i₀) hi₀'
    · rw [stepGraphonFn_apply_of_notMem A (fun h ↦ hp ⟨h.1, h.2⟩), zero_mul, zero_mul]
      symm; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rcases not_and_or.mp hp with hp1 | hp2
      · rw [Set.indicator_of_notMem (fun h ↦ hp1 (stepInterval_subset_unitOpenInterval n i h)),
          mul_zero, zero_mul]
      · rw [Set.indicator_of_notMem (fun h ↦ hp2 (stepInterval_subset_unitOpenInterval n j h)),
          mul_zero]
  have hint_prod : ∀ i j : Fin n,
      Integrable (fun p : ℝ × ℝ ↦
        (A i j * (stepInterval n i).indicator φ p.1) * (stepInterval n j).indicator ψ p.2)
        unitProdMeasure := fun i j ↦
    Integrable.op_fst_snd continuous_mul ⟨1, fun x y ↦ by rw [one_mul]; exact norm_mul_le x y⟩
      ((integrable_stepInterval_indicator i hφ hφ1).const_mul (A i j))
      (integrable_stepInterval_indicator j hψ hψ1)
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitProdMeasure_def, integral_prod_mul (fun x ↦ A i j * (stepInterval n i).indicator φ x)
    (fun y ↦ (stepInterval n j).indicator ψ y), integral_const_mul]

/-- Bilinear cut-norm bound on `stepGraphonFn (2 ^ m) (hadamard m)`: `cutNormBilin ≤ 1 / √(2^m)`. -/
theorem cutNormBilin_stepGraphonFn_hadamard_le (m : ℕ) :
    cutNormBilin (stepGraphonFn (2 ^ m) (hadamard m)) ≤ 1 / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
  let N : ℕ := 2 ^ m
  have hN_pos : 0 < N := pow_pos (by norm_num) m
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr_pos
  refine cutNormBilin_le (by positivity) fun φ hφ hφ1 ψ hψ hψ1 ↦ ?_
  rw [integral_stepGraphonFn_mul_fst_snd hN_pos (hadamard m) hφ hφ1 hψ hψ1]
  let a : Fin N → ℝ := fun i ↦ (N : ℝ) * ∫ x, (stepInterval N i).indicator φ x ∂unitMeasure
  let b : Fin N → ℝ := fun j ↦ (N : ℝ) * ∫ y, (stepInterval N j).indicator ψ y ∂unitMeasure
  have hind_bd : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1) (k : Fin N),
      |(N : ℝ) * ∫ x, (stepInterval N k).indicator w x ∂unitMeasure| ≤ 1 := fun w hw hw1 k ↦ by
    have hi_one : Integrable ((stepInterval N k).indicator (fun _ : ℝ ↦ (1 : ℝ))) unitMeasure :=
      (integrable_indicator_iff (measurableSet_stepInterval N k)).mpr
        (integrableOn_const (hs := measure_ne_top unitMeasure _))
    have hmono := integral_mono (integrable_stepInterval_indicator k hw hw1).abs hi_one fun x ↦ by
      by_cases hx : x ∈ stepInterval N k <;> simp [hx, hw1]
    have hvol : ∫ x, (stepInterval N k).indicator (fun _ : ℝ ↦ (1 : ℝ)) x ∂unitMeasure =
        1 / (N : ℝ) := by
      rw [integral_indicator (measurableSet_stepInterval N k), setIntegral_const, smul_eq_mul,
        mul_one, unitMeasure_real_stepInterval hN_pos k]
    rw [abs_mul, abs_of_pos hNr_pos]
    exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (hmono.trans_eq hvol))
      hNr_pos.le).trans_eq (mul_one_div_cancel hNr_pos.ne')
  have hsum_eq :
      ∑ i : Fin N, ∑ j : Fin N,
        hadamard m i j * (∫ x, (stepInterval N i).indicator φ x ∂unitMeasure) *
          (∫ y, (stepInterval N j).indicator ψ y ∂unitMeasure) =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, a i * ∑ j : Fin N, hadamard m i j * b j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a, b]; field_simp [hNr_pos.ne']
  rw [hsum_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    fun i ↦ ∑ j : Fin N, hadamard m i j * b j
  have hgram :
      ∑ i : Fin N, (∑ j : Fin N, hadamard m i j * b j) ^ 2 =
        (N : ℝ) * ∑ j : Fin N, b j ^ 2 := by
    have hexp : ∀ i : Fin N, (∑ j : Fin N, hadamard m i j * b j) ^ 2 =
        ∑ j : Fin N, ∑ j' : Fin N, (hadamard m j i * hadamard m j' i) * (b j * b j') := fun i ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [hadamard_symm m i j, hadamard_symm m i j']; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        (∑ i : Fin N, ∑ j' : Fin N, (hadamard m j i * hadamard m j' i) * (b j * b j')) =
          (N : ℝ) * b j ^ 2 := fun j ↦ by
      rw [Finset.sum_comm]
      have hdiag : ∀ j' : Fin N,
          (∑ i : Fin N, (hadamard m j i * hadamard m j' i) * (b j * b j')) =
            (if j = j' then (N : ℝ) else 0) * (b j * b j') := fun j' ↦ by
        rw [← Finset.sum_mul, sum_hadamard_mul m j j']; dsimp only [N]; push_cast; rfl
      simp_rw [hdiag]; rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; ring
      · intro j' _ hjj'; simp [hjj'.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner, ← Finset.mul_sum]
  have hsq_le : ∀ w : Fin N → ℝ, (∀ k, |w k| ≤ 1) → ∑ k : Fin N, w k ^ 2 ≤ (N : ℝ) :=
    fun w hw ↦ (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ by
      nlinarith [abs_le.mp (hw k)]).trans_eq (by simp)
  have hS_sq : (∑ i : Fin N, a i * ∑ j : Fin N, hadamard m i j * b j) ^ 2 ≤ (N : ℝ) ^ 3 := by
    rw [hgram] at hcs
    have h1 : (∑ i : Fin N, a i ^ 2) * ((N : ℝ) * ∑ j : Fin N, b j ^ 2) ≤
        (N : ℝ) * ((N : ℝ) * (N : ℝ)) :=
      mul_le_mul (hsq_le a (hind_bd φ hφ hφ1))
        (mul_le_mul_of_nonneg_left (hsq_le b (hind_bd ψ hψ hψ1)) hNr_pos.le)
        (mul_nonneg hNr_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hNr_pos.le
    exact hcs.trans (h1.trans_eq (by ring))
  have hS_abs : |∑ i : Fin N, a i * ∑ j : Fin N, hadamard m i j * b j| ≤
      (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hS_sq).trans_eq (by
      rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * (N : ℝ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hNr_pos.le])
  calc (1 / (N : ℝ) ^ 2) * |∑ i : Fin N, a i * ∑ j : Fin N, hadamard m i j * b j|
      ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
    _ = 1 / Real.sqrt (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNr_pos.le
        field_simp [hNr_pos.ne', hsqrt_pos.ne']; nlinarith

/-- Rescaled Sylvester--Hadamard kernel `2 ^ m * stepGraphonFn (2 ^ (4 * m)) (hadamard (4 * m))`
providing a counterexample to `\label{lemma: limit 3 pointwise}` without a uniform `L¹` bound. -/
noncomputable def hadamardKernel (m : ℕ) (x y : ℝ) : ℝ :=
  (2 : ℝ) ^ m * stepGraphonFn (2 ^ (4 * m)) (hadamard (4 * m)) x y

/-- Definitional unfolding of `hadamardKernel`. -/
theorem hadamardKernel_def (m : ℕ) (x y : ℝ) :
    hadamardKernel m x y =
      (2 : ℝ) ^ m * stepGraphonFn (2 ^ (4 * m)) (hadamard (4 * m)) x y := rfl

private lemma stepGraphonFn_const_mul {n : ℕ} (c : ℝ) (A : Fin n → Fin n → ℝ) (x y : ℝ) :
    stepGraphonFn n (fun i j ↦ c * A i j) x y = c * stepGraphonFn n A x y := by
  rw [stepGraphonFn_def, stepGraphonFn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (x, y) ∈ stepInterval n i ×ˢ stepInterval n j <;> simp [h]

/-- Canonical `SymmKernel` packaging of `hadamardKernel m`. -/
noncomputable def hadamardSymmKernel (m : ℕ) :
    TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure :=
  stepGraphonSymmKernel (fun i j ↦ (2 : ℝ) ^ m * hadamard (4 * m) i j) fun i j ↦ by
    rw [hadamard_symm]

/-- Pointwise evaluation of `hadamardSymmKernel m` equals `hadamardKernel m`. -/
@[simp]
theorem hadamardSymmKernel_apply (m : ℕ) (x y : ℝ) :
    hadamardSymmKernel m x y = hadamardKernel m x y := by
  change stepGraphonSymmKernel (fun i j ↦ (2 : ℝ) ^ m * hadamard (4 * m) i j) _ x y = _
  rw [stepGraphonSymmKernel_apply, stepGraphonFn_const_mul, hadamardKernel_def]

/-- Every `hadamardKernel m` belongs to `L^p(unitProdMeasure)` for all `p : ℝ≥0∞`. -/
theorem hadamardKernel_memLp (m : ℕ) (p : ℝ≥0∞) :
    MemLp (Function.uncurry (hadamardKernel m)) p unitProdMeasure := by
  refine MemLp.of_bound
    ((measurable_const.mul (measurable_uncurry_stepGraphonFn (2 ^ (4 * m))
      (hadamard (4 * m)))).aestronglyMeasurable) ((2 : ℝ) ^ m) (.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, hadamardKernel_def, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (abs_stepGraphonFn_le zero_le_one (fun i j ↦ (abs_hadamard (4 * m) i j).le) q.1 q.2)

/-- Cut-norm bound `cutNormBilin (hadamardKernel m) ≤ (1 / 2 : ℝ) ^ m`. -/
theorem cutNormBilin_hadamardKernel_le (m : ℕ) :
    cutNormBilin (hadamardKernel m) ≤ (1 / 2 : ℝ) ^ m := by
  have hcut_mul : cutNormBilin (hadamardKernel m) ≤
      (2 : ℝ) ^ m * cutNormBilin (stepGraphonFn (2 ^ (4 * m)) (hadamard (4 * m))) := by
    refine cutNormBilin_le (mul_nonneg (by positivity) (cutNormBilin_nonneg _))
      fun φ hφ hφ1 ψ hψ hψ1 ↦ ?_
    have heq : (fun p : ℝ × ℝ ↦ hadamardKernel m p.1 p.2 * φ p.1 * ψ p.2) =
        fun p ↦ (2 : ℝ) ^ m *
          (stepGraphonFn (2 ^ (4 * m)) (hadamard (4 * m)) p.1 p.2 * φ p.1 * ψ p.2) :=
      funext fun p ↦ by rw [hadamardKernel_def]; ring
    rw [heq, integral_const_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_left (abs_integral_mul_le_cutNormBilin
      (integrable_uncurry_stepGraphonFn _ _) hφ hφ1 hψ hψ1) (by positivity)
  have hle := hcut_mul.trans (mul_le_mul_of_nonneg_left
    (cutNormBilin_stepGraphonFn_hadamard_le (4 * m)) (by positivity))
  have hsqrt : Real.sqrt ((2 ^ (4 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
    have hsq : ((2 ^ (4 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ (2 * m)) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm (2 * m) 2]; ring_nf
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hle
  refine hle.trans_eq ?_
  rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [two_mul, pow_add], one_div_pow]
  field_simp

/-- The signed kernel sequence `hadamardKernel` converges to `0` in cut norm (`W_m →_□ 0`). -/
theorem tendstoCutNorm_hadamardKernel :
    TendstoCutNorm hadamardKernel (fun _ _ ↦ 0) := by
  rw [tendstoCutNorm_iff]; simp_rw [sub_zero]
  exact squeeze_zero (fun m ↦ cutNormBilin_nonneg _) cutNormBilin_hadamardKernel_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- The `L¹` norm of `hadamardKernel m` on `(0, 1)²` is `(2 : ℝ) ^ m` (unbounded in `m`). -/
theorem integral_abs_hadamardKernel (m : ℕ) :
    ∫ p, |hadamardKernel m p.1 p.2| ∂unitProdMeasure = (2 : ℝ) ^ m := by
  have hn : 0 < 2 ^ (4 * m) := pow_pos (by norm_num) (4 * m)
  have hae : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure, p.1 ∈ unitOpenInterval ∧ p.2 ∈ unitOpenInterval :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
      ae_mem_unitOpenInterval).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
        ae_mem_unitOpenInterval)
  have hkern : (fun p : ℝ × ℝ ↦ |hadamardKernel m p.1 p.2|) =ᵐ[unitProdMeasure]
      fun p ↦ stepGraphonFn (2 ^ (4 * m)) (fun _ _ ↦ (2 : ℝ) ^ m) p.1 p.2 * 1 := by
    refine hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_
    rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hp1 hp2
    obtain ⟨i, hi⟩ := hp1; obtain ⟨j, hj⟩ := hp2; dsimp only
    rw [hadamardKernel_def, stepGraphonFn_apply_of_mem (hadamard (4 * m)) hi hj,
      stepGraphonFn_apply_of_mem (fun _ _ ↦ (2 : ℝ) ^ m) hi hj, abs_mul,
      abs_of_nonneg (by positivity), abs_hadamard, mul_one]
  rw [integral_congr_ae hkern]
  have hid := integral_stepGraphonFn_mul_comp hn (fun (_ _ : Fin (2 ^ (4 * m))) ↦ (2 : ℝ) ^ m)
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at hid ⊢
  rw [hid]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((2 ^ (4 * m) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hpos]

/-- `hadamardKernel` fails the uniform `L¹` bound hypothesis of
`\label{lemma: limit 3 pointwise}`. -/
theorem not_bddAbove_L1_hadamardKernel :
    ¬ ∃ C : ℝ, ∀ m : ℕ, ∫ p, |hadamardKernel m p.1 p.2| ∂unitProdMeasure ≤ C := by
  rintro ⟨C, hC⟩; obtain ⟨m, hm⟩ := exists_nat_gt C
  have hlt : C < (2 : ℝ) ^ m := hm.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
  linarith [hC m, integral_abs_hadamardKernel m]

/-- Lower endpoint `1 / (2 m + 2)` of the `m`-th disjoint interval `I_m`. -/
noncomputable def hadamardLow (m : ℕ) : ℝ := 1 / (2 * (m : ℝ) + 2)

/-- Upper endpoint `1 / (2 m + 1)` of the `m`-th disjoint interval `I_m`. -/
noncomputable def hadamardHigh (m : ℕ) : ℝ := 1 / (2 * (m : ℝ) + 1)

/-- Half-spacing radius between consecutive nodes inside `(hadamardLow m, hadamardHigh m)`. -/
noncomputable def hadamardRadius (m : ℕ) : ℝ :=
  (hadamardHigh m - hadamardLow m) / (2 * (((2 ^ (4 * m) : ℕ) : ℝ) + 1))

/-- Node `u_{m, i}` inside `(hadamardLow m, hadamardHigh m)` for `i : Fin (2 ^ (4 * m))`. -/
noncomputable def hadamardNode (m : ℕ) (i : Fin (2 ^ (4 * m))) : ℝ :=
  hadamardLow m + ((i.val : ℝ) + 1) * (2 * hadamardRadius m)

private lemma hadamardLow_pos (m : ℕ) : 0 < hadamardLow m := by
  unfold hadamardLow; positivity

private lemma hadamardHigh_le_one (m : ℕ) : hadamardHigh m ≤ 1 := by
  unfold hadamardHigh; exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma hadamardLow_lt_hadamardHigh (m : ℕ) : hadamardLow m < hadamardHigh m := by
  unfold hadamardLow hadamardHigh; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma hadamardRadius_pos (m : ℕ) : 0 < hadamardRadius m := by
  unfold hadamardRadius; exact div_pos (sub_pos.mpr (hadamardLow_lt_hadamardHigh m)) (by positivity)

private lemma hadamardHigh_lt_hadamardLow_of_lt {m' m : ℕ} (h : m' < m) :
    hadamardHigh m < hadamardLow m' := by
  unfold hadamardHigh hadamardLow
  have hlt : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma hadamardNode_mem_Ioo (m : ℕ) (i : Fin (2 ^ (4 * m))) :
    hadamardLow m < hadamardNode m i - hadamardRadius m ∧
      hadamardNode m i + hadamardRadius m < hadamardHigh m := by
  have hr := hadamardRadius_pos m
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hi1 : (i.val : ℝ) + 1 ≤ ((2 ^ (4 * m) : ℕ) : ℝ) := by exact_mod_cast i.isLt
  have hspan : 2 * (((2 ^ (4 * m) : ℕ) : ℝ) + 1) * hadamardRadius m =
      hadamardHigh m - hadamardLow m := by
    unfold hadamardRadius; exact mul_div_cancel₀ _ (by positivity)
  constructor
  · rw [show hadamardNode m i - hadamardRadius m =
        hadamardLow m + (2 * (i.val : ℝ) + 1) * hadamardRadius m by unfold hadamardNode; ring]
    nlinarith
  · rw [show hadamardNode m i + hadamardRadius m =
        hadamardLow m + (2 * (i.val : ℝ) + 3) * hadamardRadius m by unfold hadamardNode; ring]
    nlinarith

/-- Uniform bound `|hadamardNode m i| ≤ 1`. -/
theorem hadamardNode_abs_le_one (m : ℕ) (i : Fin (2 ^ (4 * m))) :
    |hadamardNode m i| ≤ 1 := by
  have hr := hadamardRadius_pos m
  obtain ⟨hlo, hhi⟩ := hadamardNode_mem_Ioo m i
  have h0 : 0 < hadamardNode m i := by linarith [hadamardLow_pos m]
  rw [abs_of_pos h0]; linarith [hadamardHigh_le_one m]

private lemma two_mul_hadamardRadius_le_dist {m : ℕ} {i j : Fin (2 ^ (4 * m))} (hij : i ≠ j) :
    2 * hadamardRadius m ≤ |hadamardNode m i - hadamardNode m j| := by
  have hr := hadamardRadius_pos m
  have hdiff : hadamardNode m i - hadamardNode m j =
      ((i.val : ℝ) - (j.val : ℝ)) * (2 * hadamardRadius m) := by unfold hadamardNode; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * hadamardRadius m)]
  have hge : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  exact le_mul_of_one_le_left (by positivity) hge

/-- Continuous tent bump centered at `c` of radius `r`. -/
noncomputable def tentBump (c r s : ℝ) : ℝ := max 0 (1 - |s - c| / r)

private lemma continuous_tentBump (c r : ℝ) : Continuous (tentBump c r) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const r))

private lemma tentBump_nonneg (c r s : ℝ) : 0 ≤ tentBump c r s := le_max_left _ _

private lemma tentBump_le_one {r : ℝ} (hr : 0 < r) (c s : ℝ) : tentBump c r s ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hr.le))

private lemma tentBump_self (c r : ℝ) : tentBump c r c = 1 := by simp [tentBump]

private lemma tentBump_eq_zero_of_abs_ge {r : ℝ} (hr : 0 < r) {c s : ℝ} (hs : r ≤ |s - c|) :
    tentBump c r s = 0 :=
  max_eq_left (by have := (one_le_div hr).mpr hs; linarith)

/-- `m`-th Hadamard tent-interpolation block supported in `(hadamardLow m, hadamardHigh m)²`. -/
noncomputable def hadamardTentBlock (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  (1 / ((m : ℝ) + 1) ^ 2) *
    ∑ i : Fin (2 ^ (4 * m)), ∑ j : Fin (2 ^ (4 * m)),
      hadamard (4 * m) i j *
        tentBump (hadamardNode m i) (hadamardRadius m) q.1 *
        tentBump (hadamardNode m j) (hadamardRadius m) q.2

/-- Continuity of `hadamardTentBlock m`. -/
theorem continuous_hadamardTentBlock (m : ℕ) : Continuous (hadamardTentBlock m) := by
  unfold hadamardTentBlock
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact (continuous_const.mul ((continuous_tentBump _ _).comp continuous_fst)).mul
    ((continuous_tentBump _ _).comp continuous_snd)

private lemma hadamardTent_atMostOne (m : ℕ) (s : ℝ) :
    (∀ i : Fin (2 ^ (4 * m)), tentBump (hadamardNode m i) (hadamardRadius m) s = 0) ∨
      ∃ i₀ : Fin (2 ^ (4 * m)),
        ∀ i : Fin (2 ^ (4 * m)), i ≠ i₀ → tentBump (hadamardNode m i) (hadamardRadius m) s = 0 := by
  classical
  by_cases h : ∃ i₀ : Fin (2 ^ (4 * m)), tentBump (hadamardNode m i₀) (hadamardRadius m) s ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    refine Or.inr ⟨i₀, fun i hii₀ ↦ ?_⟩
    have hr := hadamardRadius_pos m
    have hlt : |s - hadamardNode m i₀| < hadamardRadius m := by
      by_contra hge; push Not at hge; exact hi₀ (tentBump_eq_zero_of_abs_ge hr hge)
    have hsep := two_mul_hadamardRadius_le_dist hii₀
    have htri : |hadamardNode m i - hadamardNode m i₀| ≤
        |s - hadamardNode m i| + |s - hadamardNode m i₀| := by
      rw [show hadamardNode m i - hadamardNode m i₀ =
          (s - hadamardNode m i₀) - (s - hadamardNode m i) by ring]
      linarith [abs_sub (s - hadamardNode m i₀) (s - hadamardNode m i)]
    exact tentBump_eq_zero_of_abs_ge hr (by linarith)
  · push Not at h; exact Or.inl h

/-- Uniform `M`-test bound `|hadamardTentBlock m q| ≤ 1 / (m + 1) ^ 2`. -/
theorem abs_hadamardTentBlock_le (m : ℕ) (q : ℝ × ℝ) :
    |hadamardTentBlock m q| ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
  have hr := hadamardRadius_pos m
  have hcoef : 0 ≤ 1 / ((m : ℝ) + 1) ^ 2 := by positivity
  rcases hadamardTent_atMostOne m q.1 with h0 | ⟨i₀, hi₀⟩
  · have : hadamardTentBlock m q = 0 := by unfold hadamardTentBlock; simp [h0]
    rw [this, abs_zero]; exact hcoef
  · rcases hadamardTent_atMostOne m q.2 with h0 | ⟨j₀, hj₀⟩
    · have : hadamardTentBlock m q = 0 := by unfold hadamardTentBlock; simp [h0]
      rw [this, abs_zero]; exact hcoef
    · have hsum : hadamardTentBlock m q =
          (1 / ((m : ℝ) + 1) ^ 2) *
            (hadamard (4 * m) i₀ j₀ *
              tentBump (hadamardNode m i₀) (hadamardRadius m) q.1 *
              tentBump (hadamardNode m j₀) (hadamardRadius m) q.2) := by
        unfold hadamardTentBlock; congr 1
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · intro j _ hjj₀; simp [hj₀ j hjj₀]
          · intro hj₀'; exact absurd (Finset.mem_univ j₀) hj₀'
        · intro i _ hii₀; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi₀ i hii₀]
        · intro hi₀'; exact absurd (Finset.mem_univ i₀) hi₀'
      rw [hsum, abs_mul, abs_of_nonneg hcoef, abs_mul, abs_mul, abs_hadamard, one_mul,
        abs_of_nonneg (tentBump_nonneg _ _ _), abs_of_nonneg (tentBump_nonneg _ _ _)]
      have h1 := tentBump_le_one hr (hadamardNode m i₀) q.1
      have h2 := tentBump_le_one hr (hadamardNode m j₀) q.2
      exact mul_le_of_le_one_right hcoef
        ((mul_le_mul h1 h2 (tentBump_nonneg _ _ _) zero_le_one).trans_eq (mul_one 1))

private lemma hadamardTentBlock_eq_zero_of_notMem (m : ℕ) {q : ℝ × ℝ}
    (hq : q.1 ∉ Set.Ioo (hadamardLow m) (hadamardHigh m) ∨
      q.2 ∉ Set.Ioo (hadamardLow m) (hadamardHigh m)) :
    hadamardTentBlock m q = 0 := by
  have hr := hadamardRadius_pos m
  have hvanish : ∀ s, s ∉ Set.Ioo (hadamardLow m) (hadamardHigh m) →
      ∀ i : Fin (2 ^ (4 * m)), tentBump (hadamardNode m i) (hadamardRadius m) s = 0 := by
    intro s hs i
    obtain ⟨hlo, hhi⟩ := hadamardNode_mem_Ioo m i
    have hge : hadamardRadius m ≤ |s - hadamardNode m i| := by
      by_contra hlt; push Not at hlt; rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact hs ⟨by linarith, by linarith⟩
    exact tentBump_eq_zero_of_abs_ge hr hge
  unfold hadamardTentBlock
  rcases hq with hq1 | hq2 <;> simp [hvanish _ ‹_›]

private lemma hadamardTentBlock_at_node (m : ℕ) (i j : Fin (2 ^ (4 * m))) :
    hadamardTentBlock m (hadamardNode m i, hadamardNode m j) =
      (1 / ((m : ℝ) + 1) ^ 2) * hadamard (4 * m) i j := by
  have hr := hadamardRadius_pos m
  have hid : ∀ k₀ k : Fin (2 ^ (4 * m)),
      tentBump (hadamardNode m k) (hadamardRadius m) (hadamardNode m k₀) =
        if k = k₀ then 1 else 0 := fun k₀ k ↦ by
    by_cases h : k = k₀
    · simp [h, tentBump_self]
    · have h2 := two_mul_hadamardRadius_le_dist (Ne.symm h)
      simp [h, tentBump_eq_zero_of_abs_ge hr (by linarith)]
  unfold hadamardTentBlock; simp [hid]

/-- Summability of `1 / ((m : ℝ) + 1) ^ 2` over `ℕ`. -/
theorem summable_one_div_add_one_sq : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
  have h0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  exact (h0.comp_injective Nat.succ_injective).congr fun m ↦ by
    simp only [Function.comp_apply, Nat.cast_succ]

/-- Bounded continuous test function `f ∈ C^b(ℝ²)` interpolating the Hadamard blocks on disjoint
intervals `(hadamardLow m, hadamardHigh m)²`. -/
noncomputable def hadamardTestBCF : ℝ × ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q ↦ ∑' m : ℕ, hadamardTentBlock m q)
    (continuous_tsum continuous_hadamardTentBlock summable_one_div_add_one_sq
      fun m q ↦ by simpa only [Real.norm_eq_abs] using abs_hadamardTentBlock_le m q)
    (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2)
    fun q ↦ by
      have hsum_q : Summable (fun m : ℕ ↦ ‖hadamardTentBlock m q‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ by simpa only [Real.norm_eq_abs] using abs_hadamardTentBlock_le m q)
          summable_one_div_add_one_sq
      exact (norm_tsum_le_tsum_norm hsum_q).trans
        (hsum_q.tsum_le_tsum
          (fun m ↦ by simpa only [Real.norm_eq_abs] using abs_hadamardTentBlock_le m q)
          summable_one_div_add_one_sq)

/-- Pointwise evaluation of `hadamardTestBCF` at `(hadamardNode m i, hadamardNode m j)`. -/
theorem hadamardTestBCF_at_node (m : ℕ) (i j : Fin (2 ^ (4 * m))) :
    hadamardTestBCF (hadamardNode m i, hadamardNode m j) =
      (1 / ((m : ℝ) + 1) ^ 2) * hadamard (4 * m) i j := by
  change (∑' m' : ℕ, hadamardTentBlock m' (hadamardNode m i, hadamardNode m j)) = _
  rw [tsum_eq_single m, hadamardTentBlock_at_node m i j]
  intro m' hm'
  refine hadamardTentBlock_eq_zero_of_notMem m' (Or.inl ?_)
  obtain ⟨hlo, hhi⟩ := hadamardNode_mem_Ioo m i
  have hr := hadamardRadius_pos m
  have hmem : hadamardNode m i ∈ Set.Ioo (hadamardLow m) (hadamardHigh m) :=
    ⟨by linarith, by linarith⟩
  rintro ⟨hm1, hm2⟩
  rcases lt_or_gt_of_ne hm' with hlt | hgt
  · linarith [hmem.2, hadamardHigh_lt_hadamardLow_of_lt hlt]
  · linarith [hmem.1, hadamardHigh_lt_hadamardLow_of_lt hgt]

/-- Uniformly bounded Dirac step-graph Young measure sequence in
`BoundedYoungMeasure ℝ unitMeasure 1` converging narrowly to `δ_0`. -/
noncomputable def hadamardCounterYM (m : ℕ) : BoundedYoungMeasure ℝ unitMeasure 1 :=
  ⟨fun x ↦ Measure.dirac (stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) x),
    isBoundedYoungMeasure_dirac_stepGraphFunction zero_le_one (hadamardNode_abs_le_one m)⟩

/-- Constant Dirac Young measure `δ_0` in `BoundedYoungMeasure ℝ unitMeasure 1`. -/
noncomputable def diracZeroBoundedYM : BoundedYoungMeasure ℝ unitMeasure 1 :=
  ⟨fun _ ↦ Measure.dirac 0,
    IsBoundedYoungMeasure.dirac zero_le_one measurable_const (.of_forall fun _ ↦ by norm_num)⟩

/-- `hadamardCounterYM m` converges narrowly to `diracZeroBoundedYM` in
`BoundedYoungMeasure ℝ unitMeasure 1`. -/
theorem tendsto_hadamardCounterYM :
    Tendsto hadamardCounterYM atTop (𝓝 diracZeroBoundedYM) := by
  rw [BoundedYoungMeasure.tendsto_iff_tendstoNarrowly]
  intro φ g hg
  have hbound : ∀ m x, |stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) x| ≤
      1 / (2 * (m : ℝ) + 1) := fun m x ↦ by
    refine abs_stepGraphFunction_le (by positivity) (fun i ↦ ?_) x
    have hr := hadamardRadius_pos m
    have hlo := (hadamardNode_mem_Ioo m i).1
    have hhi := (hadamardNode_mem_Ioo m i).2
    have h0 : 0 ≤ hadamardNode m i := by linarith [hadamardLow_pos m]
    have h1 : hadamardNode m i ≤ 1 / (2 * (m : ℝ) + 1) := by
      unfold hadamardHigh at hhi; linarith
    rw [abs_of_nonneg h0]; exact h1
  have hrate : Tendsto (fun m : ℕ ↦ 1 / (2 * (m : ℝ) + 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlim
  have hpair : ∀ m x, youngPairing ((hadamardCounterYM m).toFun x) φ =
      φ (stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) x) := fun m x ↦ by
    rw [show (hadamardCounterYM m).toFun x =
        Measure.dirac (stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) x) from rfl,
      youngPairing_apply, integral_dirac]
  have hpair0 : ∀ x, youngPairing (diracZeroBoundedYM.toFun x) φ = φ 0 := fun x ↦ by
    rw [show diracZeroBoundedYM.toFun x = Measure.dirac 0 from rfl, youngPairing_apply,
      integral_dirac]
  simp_rw [hpair, hpair0]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ‖ * |g x|)
    (fun m ↦ ((φ.continuous.measurable.comp (measurable_stepGraphFunction _ _)).aestronglyMeasurable
      ).mul hg.aestronglyMeasurable)
    (hg.abs.const_mul ‖φ‖)
    (fun m ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm _) (abs_nonneg _))
    (.of_forall fun x ↦ ((φ.continuous.tendsto 0).comp
      (squeeze_zero_norm (fun m ↦ by simpa only [Real.norm_eq_abs] using hbound m x) hrate)).mul
      tendsto_const_nhds)

/-- Exact evaluation of `graphonFunctional (hadamardKernel m) hadamardTestBCF` on
`hadamardCounterYM m`, yielding `(2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2`. -/
theorem graphonFunctional_hadamardKernel_eq (m : ℕ) :
    graphonFunctional (hadamardKernel m) hadamardTestBCF (hadamardCounterYM m).toFun =
      (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 := by
  have hn : 0 < 2 ^ (4 * m) := pow_pos (by norm_num) (4 * m)
  rw [show (hadamardCounterYM m).toFun =
      fun x ↦ Measure.dirac (stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) x) from rfl,
    graphonFunctional_dirac]
  have hkern : (fun p : ℝ × ℝ ↦ hadamardKernel m p.1 p.2 *
        hadamardTestBCF (stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) p.1,
          stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) p.2)) =
      fun p ↦ stepGraphonFn (2 ^ (4 * m)) (fun i j ↦ (2 : ℝ) ^ m * hadamard (4 * m) i j) p.1 p.2 *
        hadamardTestBCF (stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) p.1,
          stepGraphFunction (2 ^ (4 * m)) (hadamardNode m) p.2) :=
    funext fun p ↦ by rw [hadamardKernel_def, stepGraphonFn_const_mul]
  rw [hkern, integral_stepGraphonFn_mul_comp hn]
  have hterm : ∀ i j : Fin (2 ^ (4 * m)),
      ((2 : ℝ) ^ m * hadamard (4 * m) i j) *
          hadamardTestBCF (hadamardNode m i, hadamardNode m j) =
        (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 := fun i j ↦ by
    rw [hadamardTestBCF_at_node m i j, mul_assoc, mul_left_comm (hadamard (4 * m) i j),
      hadamard_sq, mul_one]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((2 ^ (4 * m) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hpos]

private lemma add_one_pow_three_le_two_pow (m : ℕ) :
    ((m : ℝ) + 1) ^ 3 ≤ 100 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 4 with hlt | hge
    · interval_cases m <;> norm_num
    · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      have hstep : ((m : ℝ) + 2) ^ 3 ≤ 2 * ((m : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg ((m : ℝ) - 4)]
      calc (((m + 1 : ℕ) : ℝ) + 1) ^ 3 = ((m : ℝ) + 2) ^ 3 := by push_cast; ring
        _ ≤ 2 * ((m : ℝ) + 1) ^ 3 := hstep
        _ ≤ 2 * (100 * (2 : ℝ) ^ m) := by linarith
        _ = 100 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring

/-- Without a uniform `L¹` bound (or nonnegativity `W_n ≥ 0`), `graphonFunctional` in
`\label{lemma: limit 3 pointwise}` diverges to `+∞` along `hadamardKernel m` and
`hadamardCounterYM m`, even though `W_m →_□ 0`, `ν_m → δ_0` narrowly, and `hadamardTestBCF` is
continuous and bounded. -/
theorem not_tendsto_graphonFunctional_hadamardKernel :
    Tendsto (fun m ↦ graphonFunctional (hadamardKernel m) hadamardTestBCF
        (hadamardCounterYM m).toFun) atTop atTop ∧
      ¬ Tendsto (fun m ↦ graphonFunctional (hadamardKernel m) hadamardTestBCF
        (hadamardCounterYM m).toFun) atTop
        (𝓝 (graphonFunctional (fun _ _ ↦ 0) hadamardTestBCF diracZeroBoundedYM.toFun)) := by
  have hdiv : Tendsto (fun m : ℕ ↦ graphonFunctional (hadamardKernel m) hadamardTestBCF
      (hadamardCounterYM m).toFun) atTop atTop := by
    simp_rw [graphonFunctional_hadamardKernel_eq]
    have hlow : ∀ m : ℕ, ((m : ℝ) + 1) / 100 ≤ (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 := fun m ↦ by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity)]
      linarith [add_one_pow_three_le_two_pow m]
    exact tendsto_atTop_mono hlow
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num))
  exact ⟨hdiv, fun hconv ↦ not_tendsto_atTop_of_tendsto_nhds hconv hdiv⟩

end HadamardCounterexample

/-! ### 2. Section 6.3: Narrow Discontinuity -/

section UnboundedDirichletCounterexample

/-- Escaping-mass Young measure `(1 - 1 / (n + 1)) δ_0 + (1 / (n + 1)) δ_{√(n + 1)}` on `(0, 1)`,
witnessing narrow discontinuity of `graphonDirichlet 1` on `YoungMeasureSpace ℝ unitMeasure`. -/
noncomputable def unboundedDirichletCounterexample (n : ℕ) : ℝ → Measure ℝ :=
  fun _ ↦
    ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • Measure.dirac 0 +
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac (Real.sqrt ((n : ℝ) + 1))

/-- Definitional unfolding of `unboundedDirichletCounterexample`. -/
theorem unboundedDirichletCounterexample_apply (n : ℕ) (x : ℝ) :
    unboundedDirichletCounterexample n x =
      ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac (Real.sqrt ((n : ℝ) + 1)) := rfl

private lemma unboundedDirichlet_weights_nonneg (n : ℕ) :
    0 ≤ 1 - 1 / ((n : ℝ) + 1) ∧ 0 ≤ 1 / ((n : ℝ) + 1) := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact ⟨by linarith, by positivity⟩

/-- Every `unboundedDirichletCounterexample n` is a Young measure. -/
theorem isYoungMeasure_unboundedDirichletCounterexample (n : ℕ) :
    IsYoungMeasure (unboundedDirichletCounterexample n) := by
  obtain ⟨hw1, hw2⟩ := unboundedDirichlet_weights_nonneg n
  have : IsProbabilityMeasure (unboundedDirichletCounterexample n 0) :=
    isProbabilityMeasure_two_dirac hw1 hw2 (by ring)
  exact isYoungMeasure_const (unboundedDirichletCounterexample n 0)

/-- `YoungMeasureSpace` packaging of `unboundedDirichletCounterexample n`. -/
noncomputable def unboundedDirichletYM (n : ℕ) : YoungMeasureSpace ℝ unitMeasure :=
  ⟨unboundedDirichletCounterexample n, isYoungMeasure_unboundedDirichletCounterexample n⟩

/-- Constant Dirac Young measure `δ_0` in `YoungMeasureSpace ℝ unitMeasure`. -/
noncomputable def diracZeroYM : YoungMeasureSpace ℝ unitMeasure :=
  ⟨fun _ ↦ Measure.dirac 0, isYoungMeasure_dirac measurable_const⟩

/-- `unboundedDirichletYM n` converges narrowly to `diracZeroYM` in
`YoungMeasureSpace ℝ unitMeasure`. -/
theorem tendsto_unboundedDirichletYM :
    Tendsto unboundedDirichletYM atTop (𝓝 diracZeroYM) := by
  rw [YoungMeasureSpace.tendsto_iff_tendstoNarrowly]
  intro f g _
  have heval_n : ∀ n : ℕ,
      (∫ x, youngPairing ((unboundedDirichletYM n).toFun x) f * g x ∂unitMeasure) =
        ((1 - 1 / ((n : ℝ) + 1)) * f 0 +
          (1 / ((n : ℝ) + 1)) * f (Real.sqrt ((n : ℝ) + 1))) * ∫ x, g x ∂unitMeasure := fun n ↦ by
    obtain ⟨hw1, hw2⟩ := unboundedDirichlet_weights_nonneg n
    have hpt : ∀ x, youngPairing ((unboundedDirichletYM n).toFun x) f =
        (1 - 1 / ((n : ℝ) + 1)) * f 0 +
          (1 / ((n : ℝ) + 1)) * f (Real.sqrt ((n : ℝ) + 1)) := fun x ↦ by
      rw [show (unboundedDirichletYM n).toFun x = unboundedDirichletCounterexample n x from rfl,
        youngPairing_apply, unboundedDirichletCounterexample_apply, integral_two_dirac hw1 hw2 f]
    simp_rw [hpt, integral_const_mul]
  have heval_0 : (∫ x, youngPairing (diracZeroYM.toFun x) f * g x ∂unitMeasure) =
      f 0 * ∫ x, g x ∂unitMeasure := by
    have hpt : ∀ x, youngPairing (diracZeroYM.toFun x) f = f 0 := fun _ ↦ by
      rw [show diracZeroYM.toFun _ = Measure.dirac 0 from rfl, youngPairing_apply, integral_dirac]
    simp_rw [hpt, integral_const_mul]
  simp_rw [heval_n, heval_0]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htail : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * f (Real.sqrt ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [zero_mul] using hinv.mul_const ‖f‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (unboundedDirichlet_weights_nonneg n).2]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _)
      (unboundedDirichlet_weights_nonneg n).2
  have hfirst : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * f 0) atTop (𝓝 (f 0)) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const _
  simpa only [add_zero] using (hfirst.add htail).mul_const (∫ x, g x ∂unitMeasure)

/-- Exact evaluation
`graphonDirichlet 1 (unboundedDirichletCounterexample n) = 2 * (1 - 1 / (n + 1))`. -/
theorem graphonDirichlet_const_one_unbounded (n : ℕ) :
    graphonDirichlet (fun _ _ ↦ 1) (unboundedDirichletCounterexample n) =
      2 * (1 - 1 / ((n : ℝ) + 1)) := by
  obtain ⟨hw1, hw2⟩ := unboundedDirichlet_weights_nonneg n
  have hpt : ∀ p : ℝ × ℝ,
      (1 : ℝ) * ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂((unboundedDirichletCounterexample n p.1).prod
        (unboundedDirichletCounterexample n p.2)) = 2 * (1 - 1 / ((n : ℝ) + 1)) := fun p ↦ by
    rw [unboundedDirichletCounterexample_apply, unboundedDirichletCounterexample_apply,
      integral_prod_two_dirac hw1 hw2 (by ring) hw1 hw2 (by ring) (by fun_prop)]
    have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    calc (1 : ℝ) * ((1 - 1 / ((n : ℝ) + 1)) * ((1 - 1 / ((n : ℝ) + 1)) * (0 - 0) ^ 2 +
            1 / ((n : ℝ) + 1) * (0 - Real.sqrt ((n : ℝ) + 1)) ^ 2) +
          1 / ((n : ℝ) + 1) * ((1 - 1 / ((n : ℝ) + 1)) * (Real.sqrt ((n : ℝ) + 1) - 0) ^ 2 +
            1 / ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt ((n : ℝ) + 1)) ^ 2))
        = 2 * (1 - 1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) ^ 2 := by
          ring
      _ = 2 * (1 - 1 / ((n : ℝ) + 1)) := by rw [hsq]; field_simp [hpos]
  rw [graphonDirichlet_def, graphonFunctional_def]
  simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Discontinuity of `graphonDirichlet (fun _ _ ↦ 1)` on all of `YoungMeasureSpace ℝ unitMeasure`:
`unboundedDirichletYM n → diracZeroYM` narrowly while `graphonDirichlet 1 → 2 ≠ 0`. -/
theorem not_continuous_graphonDirichlet_const_one :
    graphonDirichlet (fun _ _ ↦ 1) diracZeroYM.toFun = 0 ∧
      Tendsto (fun n ↦ graphonDirichlet (fun _ _ ↦ 1) (unboundedDirichletYM n).toFun) atTop
        (𝓝 2) ∧
      ¬ Continuous (fun ν : YoungMeasureSpace ℝ unitMeasure ↦
        graphonDirichlet (fun _ _ ↦ 1) ν.toFun) := by
  have h0 : graphonDirichlet (fun _ _ ↦ 1) diracZeroYM.toFun = 0 := by
    rw [show diracZeroYM.toFun = fun _ ↦ Measure.dirac 0 from rfl, graphonDirichlet_dirac]; simp
  have h2 : Tendsto (fun n ↦ graphonDirichlet (fun _ _ ↦ 1) (unboundedDirichletYM n).toFun)
      atTop (𝓝 2) := by
    rw [show (fun n ↦ graphonDirichlet (fun _ _ ↦ 1) (unboundedDirichletYM n).toFun) =
        fun n : ℕ ↦ 2 * (1 - 1 / ((n : ℝ) + 1)) from
      funext fun n ↦ graphonDirichlet_const_one_unbounded n]
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨h0, h2, fun hcont ↦ ?_⟩
  have hlim := (hcont.tendsto diracZeroYM).comp tendsto_unboundedDirichletYM
  rw [h0] at hlim
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique h2 hlim
  norm_num at heq

end UnboundedDirichletCounterexample

/-! ### 3. Section 6.3: Collapse of Verbatim `E_ε` -/

section DoubleWellPaperCollapse

/-- Constant binary Dirac Young measure `δ_1` in `YoungMeasureSpace ℝ unitMeasure`. -/
noncomputable def diracOneYM : YoungMeasureSpace ℝ unitMeasure :=
  ⟨fun _ ↦ Measure.dirac 1, isYoungMeasure_dirac measurable_const⟩

/-- `diracOneYM` is a binary Young measure. -/
theorem isBinaryYoungMeasure_diracOne : IsBinaryYoungMeasure diracOneYM.toFun := by
  refine ⟨diracOneYM.isYoung, .of_forall fun _ ↦ ?_⟩
  rw [show diracOneYM.toFun _ = Measure.dirac (1 : ℝ) from rfl,
    Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp)) _

/-- `diracZeroYM` is not a binary Young measure. -/
theorem not_isBinaryYoungMeasure_diracZero : ¬ IsBinaryYoungMeasure diracZeroYM.toFun := by
  intro hbin
  have h1 : ∀ x, diracZeroYM.toFun x ({-1, 1} : Set ℝ)ᶜ = 1 := fun _ ↦ by
    rw [show diracZeroYM.toFun _ = Measure.dirac (0 : ℝ) from rfl,
      Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
    exact Set.indicator_of_mem (by norm_num) _
  exact (hbin.2.mono fun x hx ↦ by simp [h1 x] at hx).exists.elim fun _ h ↦ h

/-- Collapse witness on binary (`diracOneYM`) and non-binary (`diracZeroYM`) Young measures:
`doubleWellPaperEreal doubleWell ε` collapses to `⊤` on `diracZeroYM` and is independent of `ε`,
whereas the unconstrained `doubleWellEreal` equals `((1 / ε : ℝ) : EReal)`. -/
theorem doubleWellPaperEreal_collapse_counterexample {ε : ℝ} (hε : 0 < ε) (ε₁ ε₂ : ℝ) :
    doubleWellPaperEreal doubleWell ε diracOneYM = 0 ∧
      doubleWellEreal doubleWell ε diracOneYM = 0 ∧
      doubleWellPaperEreal doubleWell ε diracZeroYM = ⊤ ∧
      doubleWellEreal doubleWell ε diracZeroYM = ((1 / ε : ℝ) : EReal) ∧
      doubleWellPaperEreal doubleWell ε diracZeroYM ≠ doubleWellEreal doubleWell ε diracZeroYM ∧
      doubleWellPaperEreal doubleWell ε₁ = doubleWellPaperEreal doubleWell ε₂ := by
  have hp1 : doubleWellPaperEreal doubleWell ε diracOneYM = 0 := by
    rw [doubleWellPaperEreal_doubleWell_eq_indicatorBinary,
      indicatorBinaryEreal_of_isBinary isBinaryYoungMeasure_diracOne]
  have he1 := doubleWellEreal_eq_zero_of_isBinary doubleWell_one doubleWell_neg_one ε
    isBinaryYoungMeasure_diracOne
  have hp0 := doubleWellPaperEreal_of_not_isBinary doubleWell ε not_isBinaryYoungMeasure_diracZero
  have he0 : doubleWellEreal doubleWell ε diracZeroYM = ((1 / ε : ℝ) : EReal) := by
    rw [doubleWellEreal_def, doubleWellENN_def]
    have hm : Measurable (fun t ↦ ENNReal.ofReal (doubleWell t)) :=
      ENNReal.measurable_ofReal.comp continuous_doubleWell.measurable
    have hinner : ∀ x : ℝ,
        ∫⁻ t, ENNReal.ofReal (doubleWell t) ∂(diracZeroYM.toFun x) = 1 := fun x ↦ by
      rw [show diracZeroYM.toFun x = Measure.dirac (0 : ℝ) from rfl, lintegral_dirac' _ hm,
        doubleWell_def]; norm_num
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (one_div_nonneg.mpr hε.le)]
  have hne : doubleWellPaperEreal doubleWell ε diracZeroYM ≠
      doubleWellEreal doubleWell ε diracZeroYM := by
    rw [hp0, he0]; exact (EReal.coe_ne_top _).symm
  have hconst : doubleWellPaperEreal doubleWell ε₁ = doubleWellPaperEreal doubleWell ε₂ := by
    ext1 ν; simp only [doubleWellPaperEreal_doubleWell_eq_indicatorBinary]
  exact ⟨hp1, he1, hp0, he0, hne, hconst⟩

end DoubleWellPaperCollapse

/-! ### 4. Section 7.1: Constant-Graphon Mean & Oversaturation Discrepancies -/

section ConstantGraphonCounterexamples

/-- Concrete spatial-mean mismatch witness (`p = 1 / 2, ε = 1, c = 1 / 2`) for
`\label{eq: const ym minimizer}` (`constYM₁`) and `\nu^{(2)}` (`constYM₂`): the actual mean is
`(1 / 2) * √(1 / 2) ≠ 1 / 2`. -/
theorem constYM_mean_counterexample :
    IsYoungMeasure (constYM₁ (1 / 2) 1 (1 / 2)) ∧
      IsYoungMeasure (constYM₂ (1 / 2) 1 (1 / 2)) ∧
      ∫ x, ∫ t, t ∂(constYM₁ (1 / 2) 1 (1 / 2) x) ∂unitMeasure = (1 / 2) * Real.sqrt (1 / 2) ∧
      ∫ x, ∫ t, t ∂(constYM₁ (1 / 2) 1 (1 / 2) x) ∂unitMeasure ≠ 1 / 2 ∧
      ∫ x, ∫ t, t ∂(constYM₂ (1 / 2) 1 (1 / 2) x) ∂unitMeasure = (1 / 2) * Real.sqrt (1 / 2) ∧
      ∫ x, ∫ t, t ∂(constYM₂ (1 / 2) 1 (1 / 2) x) ∂unitMeasure ≠ 1 / 2 := by
  have hc : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have h12 : (1 : ℝ) - 1 * (1 / 2) = 1 / 2 := by norm_num
  have hm1 : ∫ x, ∫ t, t ∂(constYM₁ (1 / 2) 1 (1 / 2) x) ∂unitMeasure =
      (1 / 2) * Real.sqrt (1 / 2) := by
    rw [constYM₁_mean hc, h12]
  have hm2 : ∫ x, ∫ t, t ∂(constYM₂ (1 / 2) 1 (1 / 2) x) ∂unitMeasure =
      (1 / 2) * Real.sqrt (1 / 2) := by
    rw [constYM₂_mean hc, h12]
  have hne : (1 / 2 : ℝ) * Real.sqrt (1 / 2) ≠ 1 / 2 := by
    intro h
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = 1 := by linarith
    have hsq : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 ^ 2 := by rw [hsqrt]
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  exact ⟨isYoungMeasure_constYM₁ hc, isYoungMeasure_constYM₂ _ _ _, hm1, hm1 ▸ hne, hm2, hm2 ▸ hne⟩

/-- Oversaturation counterexample (`n = 2, p = 1 / 2, ε = 1`) to
`\label{lem: oversaturation const case}`: both `u ≡ √(1 / 2)` and `u ≡ 1` satisfy the oversaturated
mean constraint `|c| ≥ √(1 - ε p)`, yet `graphGL` is strictly smaller at `c = 1` (`0`) than at
`c = √(1 - ε p)` (`1 / 4`), opposite to the monotonicity of `constRescaledEnergy`. -/
theorem constGL_oversaturated_counterexample :
    let uSat : Fin 2 → ℝ := fun _ ↦ Real.sqrt (1 / 2)
    let uOne : Fin 2 → ℝ := fun _ ↦ 1
    Real.sqrt (1 - 1 * (1 / 2 : ℝ)) = Real.sqrt (1 / 2) ∧
      Real.sqrt (1 / 2 : ℝ) < 1 ∧
      (1 / (2 : ℝ)) * ∑ i : Fin 2, uSat i = Real.sqrt (1 / 2) ∧
      (1 / (2 : ℝ)) * ∑ i : Fin 2, uOne i = 1 ∧
      IsMinOn (graphGL 2 (fun _ _ ↦ 1 / 2) 1)
        {u | (1 / (2 : ℝ)) * ∑ i : Fin 2, u i = Real.sqrt (1 / 2)} uSat ∧
      IsMinOn (graphGL 2 (fun _ _ ↦ 1 / 2) 1)
        {u | (1 / (2 : ℝ)) * ∑ i : Fin 2, u i = 1} uOne ∧
      graphGL 2 (fun _ _ ↦ 1 / 2) 1 uOne = 0 ∧
      graphGL 2 (fun _ _ ↦ 1 / 2) 1 uSat = 1 / 4 ∧
      graphGL 2 (fun _ _ ↦ 1 / 2) 1 uOne < graphGL 2 (fun _ _ ↦ 1 / 2) 1 uSat ∧
      constRescaledEnergy 2 (fun i ↦ uSat i / Real.sqrt (1 - 1 * (1 / 2))) <
        constRescaledEnergy 2 (fun i ↦ uOne i / Real.sqrt (1 - 1 * (1 / 2))) := by
  intro uSat uOne
  have hs_eq : Real.sqrt (1 - 1 * (1 / 2 : ℝ)) = Real.sqrt (1 / 2) := by norm_num
  have hs_lt : Real.sqrt (1 / 2 : ℝ) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsat_bd : Real.sqrt (1 - 1 * (1 / 2 : ℝ)) ≤ |Real.sqrt (1 / 2)| := by
    rw [hs_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hone_bd : Real.sqrt (1 - 1 * (1 / 2 : ℝ)) ≤ |(1 : ℝ)| := by
    rw [hs_eq, abs_one]; exact hs_lt.le
  obtain ⟨hm_sat, he_sat, hmin_sat, _⟩ := isMinOn_constGraphGL_oversaturated (n := 2)
    (by norm_num) (1 / 2) (ε := 1) one_pos (by norm_num) hsat_bd
  obtain ⟨hm_one, he_one, hmin_one, _⟩ := isMinOn_constGraphGL_oversaturated (n := 2)
    (by norm_num) (1 / 2) (ε := 1) one_pos (by norm_num) hone_bd
  have hval_one : graphGL 2 (fun _ _ ↦ 1 / 2) 1 uOne = 0 := by
    simpa [uOne, doubleWell_one] using he_one
  have hval_sat : graphGL 2 (fun _ _ ↦ 1 / 2) 1 uSat = 1 / 4 := by
    rw [he_sat, doubleWell_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hres_lt := constRescaledEnergy_const_lt_of_oversaturated (n := 2) (p := 1 / 2) (ε := 1)
    (c₀ := Real.sqrt (1 / 2)) (c₁ := 1) (by norm_num) (by norm_num)
    (by rw [hs_eq, abs_of_nonneg (Real.sqrt_nonneg _)]) (by rw [hs_eq, abs_one]; exact hs_lt)
  exact ⟨hs_eq, hs_lt, hm_sat, hm_one, hmin_sat, hmin_one, hval_one, hval_sat,
    by linarith, hres_lt⟩

end ConstantGraphonCounterexamples

/-! ### 5. Section 7.2.1: Complete Bipartite SBM Discrepancies -/

section CompleteBipartiteCounterexamples

/-- Two-node subset `S = {0, 1}` of `Fin 6` (`a = 1 / 3`). -/
def bipartiteCounterSet : Finset (Fin 6) := {0, 1}

private lemma bipartiteCounterSet_compl_eq :
    bipartiteCounterSetᶜ = ({2, 3, 4, 5} : Finset (Fin 6)) := by decide

private lemma bipartiteCounterGL_eval (u : Fin 6 → ℝ) :
    graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) u =
      (1 / 3 : ℝ) * ((u 0 ^ 2 - 2 / 3) ^ 2 + (u 1 ^ 2 - 2 / 3) ^ 2) +
        (1 / 3 : ℝ) * ((u 2 ^ 2 - 5 / 6) ^ 2 + (u 3 ^ 2 - 5 / 6) ^ 2 +
          (u 4 ^ 2 - 5 / 6) ^ 2 + (u 5 ^ 2 - 5 / 6) ^ 2) -
        (1 / 9 : ℝ) * (u 0 + u 1) * (u 2 + u 3 + u 4 + u 5) + 7 / 9 := by
  have hcard : bipartiteCounterSet.card = 2 := by decide
  have hS : ∀ w : Fin 6 → ℝ, ∑ i ∈ bipartiteCounterSet, w i = w 0 + w 1 := fun w ↦ by
    change ∑ i ∈ ({0, 1} : Finset (Fin 6)), w i = _
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have hSc : ∀ w : Fin 6 → ℝ, ∑ j ∈ bipartiteCounterSetᶜ, w j =
      w 2 + w 3 + w 4 + w 5 := fun w ↦ by
    rw [bipartiteCounterSet_compl_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [bipartiteGraphGL_eq (by norm_num) bipartiteCounterSet (by norm_num) u,
    hcard, hS, hS, hSc, hSc]
  norm_num

/-- Unconstrained global minimizer `u ≡ 1` vs. zero-mean candidates on
`n = 6, S = {0, 1}, ε = 1 / 2`: `u ≡ 1` attains `0` (disproving `.tex` line 1354); under zero
mean, repaired `±√(2 / 3)` / `±√(5 / 6)` (`7 / 9`) strictly beats both `.tex` line 1489's
`±√(5 / 6)` / `±√(11 / 12)` (`29 / 36`) and `\label{seven-two}`'s `±√(11 / 12)` (`179 / 216`). -/
theorem bipartite_unconstrained_and_zeroMean_counterexample :
    let uConst : Fin 6 → ℝ := fun _ ↦ 1
    let uRepaired : Fin 6 → ℝ := fun i ↦
      if i ∈ bipartiteCounterSet then (if i = 0 then Real.sqrt (2 / 3) else -Real.sqrt (2 / 3))
      else (if i = 2 ∨ i = 3 then Real.sqrt (5 / 6) else -Real.sqrt (5 / 6))
    let uPaperHalf : Fin 6 → ℝ := fun i ↦
      if i ∈ bipartiteCounterSet then (if i = 0 then Real.sqrt (5 / 6) else -Real.sqrt (5 / 6))
      else (if i = 2 ∨ i = 3 then Real.sqrt (11 / 12) else -Real.sqrt (11 / 12))
    let uPaperSevenTwo : Fin 6 → ℝ := fun i ↦
      if i = 0 ∨ i = 2 ∨ i = 3 then Real.sqrt (11 / 12) else -Real.sqrt (11 / 12)
    IsMinOn (graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2)) Set.univ uConst ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uConst = 0 ∧
      (1 / (6 : ℝ)) * ∑ i : Fin 6, uRepaired i = 0 ∧
      (1 / (6 : ℝ)) * ∑ i : Fin 6, uPaperHalf i = 0 ∧
      (1 / (6 : ℝ)) * ∑ i : Fin 6, uPaperSevenTwo i = 0 ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uRepaired = 7 / 9 ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperHalf = 29 / 36 ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperSevenTwo = 179 / 216 ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uConst <
        graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uRepaired ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uRepaired <
        graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperHalf ∧
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperHalf <
        graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperSevenTwo := by
  intro uConst uRepaired uPaperHalf uPaperSevenTwo
  have hS_ne : bipartiteCounterSet.Nonempty := ⟨0, by decide⟩
  have hSc_ne : bipartiteCounterSetᶜ.Nonempty := ⟨2, by decide⟩
  have hmin : IsMinOn (graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2)) Set.univ uConst :=
    (bipartite_unconstrained_isMinOn_iff hS_ne hSc_ne (by norm_num) uConst).mpr (Or.inl fun _ ↦ rfl)
  have h0 : graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uConst = 0 :=
    (bipartiteGraphGL_eq_zero_iff hS_ne hSc_ne (by norm_num) uConst).mpr (Or.inl fun _ ↦ rfl)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hs12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hm_rep : (1 / (6 : ℝ)) * ∑ i : Fin 6, uRepaired i = 0 := by
    rw [Fin.sum_univ_six]; simp [uRepaired, bipartiteCounterSet]
  have hm_half : (1 / (6 : ℝ)) * ∑ i : Fin 6, uPaperHalf i = 0 := by
    rw [Fin.sum_univ_six]; simp [uPaperHalf, bipartiteCounterSet]
  have hm_sev : (1 / (6 : ℝ)) * ∑ i : Fin 6, uPaperSevenTwo i = 0 := by
    rw [Fin.sum_univ_six]; simp [uPaperSevenTwo]
  have he_rep : graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uRepaired = 7 / 9 := by
    rw [bipartiteCounterGL_eval]
    simp [uRepaired, bipartiteCounterSet, div_pow, hs2, hs3, hs5, hs6]
  have he_half : graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperHalf = 29 / 36 := by
    rw [bipartiteCounterGL_eval]
    simp [uPaperHalf, bipartiteCounterSet, div_pow, hs5, hs6, hs11, hs12]; norm_num
  have he_sev :
      graphGL 6 (bipartiteAdj bipartiteCounterSet) (1 / 2) uPaperSevenTwo = 179 / 216 := by
    rw [bipartiteCounterGL_eval]
    simp [uPaperSevenTwo, div_pow, hs11, hs12]; norm_num
  refine ⟨hmin, h0, hm_rep, hm_half, hm_sev, he_rep, he_half, he_sev, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit factor-of-`2` discrepancy in verbatim `\label{above}` (dropping the `(Sᶜ, S)` block)
and missing `(Sᶜ, Sᶜ)` branch in `\label{eq: bipartite graph}` on `n = 6, S = {0, 1}`. -/
theorem bipartite_above_formula_mismatch :
    let uInd : Fin 6 → ℝ := fun i ↦ if i ∈ bipartiteCounterSet then 1 else 0
    graphDirichlet 6 (bipartiteAdj bipartiteCounterSet) uInd = 4 / 9 ∧
      (1 / (6 : ℝ) ^ 2) * ∑ i ∈ bipartiteCounterSet, ∑ j ∈ bipartiteCounterSetᶜ,
        (uInd i - uInd j) ^ 2 = 2 / 9 ∧
      graphDirichlet 6 (bipartiteAdj bipartiteCounterSet) uInd =
        2 * ((1 / (6 : ℝ) ^ 2) * ∑ i ∈ bipartiteCounterSet, ∑ j ∈ bipartiteCounterSetᶜ,
          (uInd i - uInd j) ^ 2) ∧
      graphDirichlet 6 (bipartiteAdj bipartiteCounterSet) uInd ≠
        (1 / (6 : ℝ) ^ 2) * ∑ i ∈ bipartiteCounterSet, ∑ j ∈ bipartiteCounterSetᶜ,
          (uInd i - uInd j) ^ 2 ∧
      bipartiteAdj bipartiteCounterSet 2 3 = 0 := by
  intro uInd
  have h1 : graphDirichlet 6 (bipartiteAdj bipartiteCounterSet) uInd = 4 / 9 := by
    rw [graphDirichlet_def, Fin.sum_univ_six]
    simp [Fin.sum_univ_six, uInd, bipartiteAdj_def, bipartiteCounterSet]; norm_num
  have h2 : (1 / (6 : ℝ) ^ 2) * ∑ i ∈ bipartiteCounterSet, ∑ j ∈ bipartiteCounterSetᶜ,
      (uInd i - uInd j) ^ 2 = 2 / 9 := by
    rw [bipartiteCounterSet_compl_eq, show bipartiteCounterSet = ({0, 1} : Finset (Fin 6)) from rfl]
    simp [Finset.sum_insert, Finset.sum_singleton, uInd, bipartiteCounterSet]; norm_num
  have h3 : bipartiteAdj bipartiteCounterSet 2 3 = 0 := by
    simp [bipartiteAdj_def, bipartiteCounterSet]
  exact ⟨h1, h2, by linarith, by linarith, h3⟩

/-- Parameterized two-scale oscillatory bipartite Young measure assigning `(1/2) δ_{±r₁}` on
`(0, a)` and `(1/2) δ_{±r₂}` on `[a, 1)`. -/
noncomputable def bipartiteTwoScaleYM (a r₁ r₂ x : ℝ) : Measure ℝ :=
  if x < a then
    ENNReal.ofReal (1 / 2) • Measure.dirac r₁ + ENNReal.ofReal (1 / 2) • Measure.dirac (-r₁)
  else
    ENNReal.ofReal (1 / 2) • Measure.dirac r₂ + ENNReal.ofReal (1 / 2) • Measure.dirac (-r₂)

/-- Definitional unfolding of `bipartiteTwoScaleYM`. -/
theorem bipartiteTwoScaleYM_def (a r₁ r₂ x : ℝ) :
    bipartiteTwoScaleYM a r₁ r₂ x = if x < a then
      ENNReal.ofReal (1 / 2) • Measure.dirac r₁ + ENNReal.ofReal (1 / 2) • Measure.dirac (-r₁)
    else
      ENNReal.ofReal (1 / 2) • Measure.dirac r₂ + ENNReal.ofReal (1 / 2) • Measure.dirac (-r₂) :=
  rfl

/-- Verbatim limiting bipartite Young measure from `.tex` lines 1493–1497 (with `1 - ε a / 2` on
`S = (0, a)` and `1 - ε(1 - a) / 2` on `Sᶜ = [a, 1)`). -/
noncomputable def bipartitePaperYM (a ε : ℝ) : ℝ → Measure ℝ :=
  bipartiteTwoScaleYM a (Real.sqrt (1 - ε * a / 2)) (Real.sqrt (1 - ε * (1 - a) / 2))

/-- Swapped limiting bipartite Young measure (`a` and `1 - a` swapped between `(0, a)` and
`[a, 1)`). -/
noncomputable def bipartiteSwappedYM (a ε : ℝ) : ℝ → Measure ℝ :=
  bipartiteTwoScaleYM a (Real.sqrt (1 - ε * a)) (Real.sqrt (1 - ε * (1 - a)))

/-- Every `bipartiteTwoScaleYM a r₁ r₂` is a Young measure with global spatial mean `0`. -/
theorem isYoungMeasure_bipartiteTwoScaleYM (a r₁ r₂ : ℝ) :
    IsYoungMeasure (bipartiteTwoScaleYM a r₁ r₂) ∧
      ∫ x, ∫ t, t ∂(bipartiteTwoScaleYM a r₁ r₂ x) ∂unitMeasure = 0 := by
  refine ⟨⟨fun x ↦ ?_, fun s _ ↦ ?_⟩, ?_⟩
  · rw [bipartiteTwoScaleYM_def]
    split_ifs <;> exact isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  · simp_rw [bipartiteTwoScaleYM_def, apply_ite (fun μ : Measure ℝ ↦ μ s)]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · have hpt : ∀ x, ∫ t, t ∂(bipartiteTwoScaleYM a r₁ r₂ x) = 0 := fun x ↦ by
      rw [bipartiteTwoScaleYM_def]
      split_ifs <;> · rw [integral_two_dirac (by norm_num) (by norm_num) (fun t ↦ t)]; ring
    simp_rw [hpt, integral_zero]

/-- Exact evaluation of `graphonGL (bipartiteGraphon a) ε` on `bipartiteTwoScaleYM a r₁ r₂`. -/
theorem graphonGL_bipartiteTwoScaleYM_eq {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (ε r₁ r₂ : ℝ) :
    graphonGL (bipartiteGraphon a) ε (bipartiteTwoScaleYM a r₁ r₂) =
      2 * a * (1 - a) * (r₁ ^ 2 + r₂ ^ 2) +
        (1 / ε) * (a * (r₁ ^ 2 - 1) ^ 2 + (1 - a) * (r₂ ^ 2 - 1) ^ 2) := by
  let S_cont : Set ℝ := Set.Ioo (0 : ℝ) a; let Sc_cont : Set ℝ := unitOpenInterval \ S_cont
  have hS_meas : MeasurableSet S_cont := measurableSet_Ioo
  have hSc_meas : MeasurableSet Sc_cont := measurableSet_unitOpenInterval.diff hS_meas
  have hm_S : unitMeasure.real S_cont = a := by
    rw [measureReal_def, unitMeasure_def, Measure.restrict_apply hS_meas,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right ha.2), Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ha.1]
  have hm_Sc : unitMeasure.real Sc_cont = 1 - a := by
    have hu := measureReal_union (μ := unitMeasure)
      (disjoint_sdiff_self_left : Disjoint Sc_cont S_cont) hS_meas
    rw [show Sc_cont ∪ S_cont = unitOpenInterval from
        Set.sdiff_union_of_subset (Set.Ioo_subset_Ioo_right ha.2),
      measureReal_def, unitMeasure_unitOpenInterval, ENNReal.toReal_one, hm_S] at hu; linarith
  have hpair_prod : ∀ c₁ c₂ : ℝ,
      ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂(((2⁻¹ : ENNReal) • Measure.dirac c₁ +
          (2⁻¹ : ENNReal) • Measure.dirac (-c₁)).prod
        ((2⁻¹ : ENNReal) • Measure.dirac c₂ +
          (2⁻¹ : ENNReal) • Measure.dirac (-c₂))) = c₁ ^ 2 + c₂ ^ 2 := fun c₁ c₂ ↦ by
    have h2 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) := by simp
    rw [h2, integral_prod_two_dirac (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by fun_prop)]; ring
  have hdir_integrand : ∀ p : ℝ × ℝ, bipartiteGraphon a p.1 p.2 *
      (∫ q, (q.1 - q.2) ^ 2 ∂((bipartiteTwoScaleYM a r₁ r₂ p.1).prod
        (bipartiteTwoScaleYM a r₁ r₂ p.2))) =
      (r₁ ^ 2 + r₂ ^ 2) * ((S_cont ×ˢ Sc_cont).indicator (fun _ ↦ (1 : ℝ)) p +
        (Sc_cont ×ˢ S_cont).indicator (fun _ ↦ (1 : ℝ)) p) := fun p ↦ by
    rw [bipartiteGraphon_def, sbmGraphon_def, bipartiteTwoScaleYM_def, bipartiteTwoScaleYM_def]
    by_cases hp : (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1)
    · by_cases h1 : p.1 < a <;> by_cases h2 : p.2 < a
      · simp [hp, h1, h2, S_cont, Sc_cont, mem_unitOpenInterval]
      · simp [hp, h1, h2, S_cont, Sc_cont, mem_unitOpenInterval, hpair_prod]
      · simp [hp, h1, h2, S_cont, Sc_cont, mem_unitOpenInterval, hpair_prod]; ring
      · simp [hp, h1, h2, S_cont, Sc_cont, mem_unitOpenInterval]
    · have hnot : ∀ A B : Set ℝ, A ⊆ unitOpenInterval → B ⊆ unitOpenInterval → p ∉ A ×ˢ B :=
        fun _ _ hA hB ⟨h1, h2⟩ ↦
          hp ⟨mem_unitOpenInterval.mp (hA h1), mem_unitOpenInterval.mp (hB h2)⟩
      simp [hp, hnot S_cont Sc_cont (Set.Ioo_subset_Ioo_right ha.2) Set.sdiff_subset,
        hnot Sc_cont S_cont Set.sdiff_subset (Set.Ioo_subset_Ioo_right ha.2)]
  have hint_prod : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      Integrable ((A ×ˢ B).indicator (fun _ ↦ (1 : ℝ))) unitProdMeasure := fun hA hB ↦
    (integrable_indicator_iff (hA.prod hB)).mpr
      (integrableOn_const (hs := measure_ne_top unitProdMeasure _))
  have hdir_val : graphonDirichlet (bipartiteGraphon a) (bipartiteTwoScaleYM a r₁ r₂) =
      2 * a * (1 - a) * (r₁ ^ 2 + r₂ ^ 2) := by
    rw [graphonDirichlet_def, graphonFunctional_def]; simp_rw [hdir_integrand]
    rw [integral_const_mul, integral_add (hint_prod hS_meas hSc_meas) (hint_prod hSc_meas hS_meas),
      integral_indicator (hS_meas.prod hSc_meas), integral_indicator (hSc_meas.prod hS_meas),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      unitProdMeasure_def, MeasureTheory.measureReal_prod_prod, MeasureTheory.measureReal_prod_prod,
      hm_S, hm_Sc]; ring
  have hdw_ae : (fun x ↦ youngPairing (bipartiteTwoScaleYM a r₁ r₂ x) doubleWell) =ᵐ[unitMeasure]
      fun x ↦ (r₁ ^ 2 - 1) ^ 2 * S_cont.indicator (fun _ ↦ (1 : ℝ)) x +
        (r₂ ^ 2 - 1) ^ 2 * Sc_cont.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [ae_mem_unitOpenInterval] with x hx
    obtain ⟨hx0, hx1⟩ := mem_unitOpenInterval.mp hx
    rw [youngPairing_apply, bipartiteTwoScaleYM_def]
    by_cases hxa : x < a <;>
      [rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxa h)];
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxa)]] <;>
      rw [integral_two_dirac (by norm_num) (by norm_num) doubleWell, doubleWell_neg,
        doubleWell_def] <;>
      simp [S_cont, Sc_cont, mem_unitOpenInterval, hx0, hx1, hxa] <;> ring
  have hint_s : ∀ {A : Set ℝ}, MeasurableSet A → ∀ c : ℝ,
      Integrable (fun x ↦ c * A.indicator (fun _ ↦ (1 : ℝ)) x) unitMeasure := fun hA _ ↦
    ((integrable_indicator_iff hA).mpr
      (integrableOn_const (hs := measure_ne_top unitMeasure _))).const_mul _
  have hdw_val : graphonDoubleWell doubleWell (bipartiteTwoScaleYM a r₁ r₂) =
      a * (r₁ ^ 2 - 1) ^ 2 + (1 - a) * (r₂ ^ 2 - 1) ^ 2 := by
    rw [graphonDoubleWell_def, integral_congr_ae hdw_ae,
      integral_add (hint_s hS_meas _) (hint_s hSc_meas _), integral_const_mul, integral_const_mul,
      integral_indicator hS_meas, integral_indicator hSc_meas, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hm_S, hm_Sc]; ring
  rw [graphonGL_def, hdir_val, hdw_val]

/-- Continuum limiting Young-measure discrepancy for `bipartiteGraphon (1 / 3)` at `ε = 1 / 2`:
`δ_1` attains `0`, `bipartiteYM (1 / 3) (1 / 2)` attains `7 / 9`, verbatim `bipartitePaperYM`
attains `59 / 72`, and `bipartiteSwappedYM` attains `5 / 6`, with distinct support radii on
`(0, 1 / 3)` vs. `[1 / 3, 1)`. -/
theorem bipartiteYM_counterexample :
    graphonGL (bipartiteGraphon (1 / 3)) (1 / 2) (fun _ ↦ Measure.dirac 1) = 0 ∧
      graphonGL (bipartiteGraphon (1 / 3)) (1 / 2) (bipartiteYM (1 / 3) (1 / 2)) = 7 / 9 ∧
      graphonGL (bipartiteGraphon (1 / 3)) (1 / 2) (bipartitePaperYM (1 / 3) (1 / 2)) = 59 / 72 ∧
      graphonGL (bipartiteGraphon (1 / 3)) (1 / 2) (bipartiteSwappedYM (1 / 3) (1 / 2)) = 5 / 6 ∧
      (0 : ℝ) < 7 / 9 ∧ (7 / 9 : ℝ) < 59 / 72 ∧ (59 / 72 : ℝ) < 5 / 6 ∧
      ∫ t, t ^ 2 ∂(bipartiteYM (1 / 3) (1 / 2) (1 / 6)) = 2 / 3 ∧
      ∫ t, t ^ 2 ∂(bipartiteYM (1 / 3) (1 / 2) (2 / 3)) = 5 / 6 ∧
      ∫ t, t ^ 2 ∂(bipartitePaperYM (1 / 3) (1 / 2) (1 / 6)) = 11 / 12 ∧
      bipartiteYM (1 / 3) (1 / 2) ≠ bipartitePaperYM (1 / 3) (1 / 2) ∧
      bipartiteYM (1 / 3) (1 / 2) ≠ bipartiteSwappedYM (1 / 3) (1 / 2) := by
  have ha13 : (1 / 3 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hlt : (1 / 6 : ℝ) < 1 / 3 := by norm_num
  have hge : ¬ ((2 / 3 : ℝ) < 1 / 3) := by norm_num
  have hmom (c : ℝ) : ∫ t, t ^ 2 ∂(ENNReal.ofReal (1 / 2) • Measure.dirac c +
      ENNReal.ofReal (1 / 2) • Measure.dirac (-c)) = c ^ 2 := by
    rw [integral_two_dirac (by norm_num) (by norm_num) (fun t : ℝ ↦ t ^ 2), neg_sq]; ring
  have hm_lo : ∫ t, t ^ 2 ∂(bipartiteYM (1 / 3) (1 / 2) (1 / 6)) = 2 / 3 := by
    rw [bipartiteYM_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hmom,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hm_pap : ∫ t, t ^ 2 ∂(bipartitePaperYM (1 / 3) (1 / 2) (1 / 6)) = 11 / 12 := by
    rw [bipartitePaperYM, bipartiteTwoScaleYM_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      hmom, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ∀ {ν : ℝ → Measure ℝ}, ∫ t, t ^ 2 ∂(ν (1 / 6)) ≠ 2 / 3 →
      bipartiteYM (1 / 3) (1 / 2) ≠ ν := fun hne heq ↦ hne (by rw [← heq, hm_lo])
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, hm_lo, ?_, hm_pap,
    hne (by rw [hm_pap]; norm_num), hne ?_⟩
  · rw [graphonGL_def, graphonDirichlet_dirac, graphonDoubleWell_dirac, doubleWell_one]; simp
  · rw [graphonGL_bipartiteYM_eq ha13 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [bipartitePaperYM, graphonGL_bipartiteTwoScaleYM_eq ha13, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  · rw [bipartiteSwappedYM, graphonGL_bipartiteTwoScaleYM_eq ha13, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  · rw [bipartiteYM_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hge), hmom,
      Real.sq_sqrt (by norm_num)]; norm_num
  · rw [bipartiteSwappedYM, bipartiteTwoScaleYM_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      hmom, Real.sq_sqrt (by norm_num)]; norm_num

end CompleteBipartiteCounterexamples

/-! ### 6. Section 7.2.2: Equal-Communities SBM Discrepancies -/

section CommunityCounterexamples

/-- One-node community `S = {0}` of `Fin 2` (`|S| = |Sᶜ| = 1`). -/
def communityCounterSet : Finset (Fin 2) := {0}

/-- Concrete `n = 2, S = {0}, ε = 1 / 2` zero-mean counterexample to
`\label{prop: community structure minimizers}`: `![1, -1]` is a global zero-mean minimizer attaining
`graphGL = 0`, strictly smaller than the paper's `±1 / √(1 - ε / 2)` (`2 / 9`) and Case 1's
`±√(1 - (ε / 2)^2)` (`1 / 128`). -/
theorem community_zeroMean_counterexample :
    let uPos : Fin 2 → ℝ := ![1, -1]
    let uPaperComm : Fin 2 → ℝ := fun i ↦
      if i ∈ communityCounterSet then 1 / Real.sqrt (1 - (1 / 2 : ℝ) / 2)
      else -1 / Real.sqrt (1 - (1 / 2 : ℝ) / 2)
    let uPaperCase1 : Fin 2 → ℝ := fun i ↦
      if i ∈ communityCounterSet then Real.sqrt (1 - ((1 / 2 : ℝ) / 2) ^ 2)
      else -Real.sqrt (1 - ((1 / 2 : ℝ) / 2) ^ 2)
    (1 / (2 : ℝ)) * ∑ i : Fin 2, uPos i = 0 ∧
      IsMinOn (graphGL 2 (communityAdj communityCounterSet) (1 / 2))
        {w | (1 / (2 : ℝ)) * ∑ i : Fin 2, w i = 0} uPos ∧
      graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPos = 0 ∧
      (1 / (2 : ℝ)) * ∑ i : Fin 2, uPaperComm i = 0 ∧
      graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPaperComm = 2 / 9 ∧
      graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPaperCase1 = 1 / 128 ∧
      graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPos <
        graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPaperComm ∧
      graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPos <
        graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPaperCase1 := by
  intro uPos uPaperComm uPaperCase1
  have hcard : communityCounterSet.card = communityCounterSetᶜ.card := by decide
  have hS : 0 < communityCounterSet.card := by decide
  have hpos_spec : ((∀ i ∈ communityCounterSet, uPos i = 1) ∧
      (∀ j ∉ communityCounterSet, uPos j = -1)) ∨
      ((∀ i ∈ communityCounterSet, uPos i = -1) ∧
      (∀ j ∉ communityCounterSet, uPos j = 1)) :=
    Or.inl ⟨fun i hi ↦ by rw [show i = 0 by simpa [communityCounterSet] using hi]; rfl,
      fun j hj ↦ by
        have hj0 : j ≠ 0 := by simpa [communityCounterSet] using hj
        rw [show j = 1 by omega]; rfl⟩
  have hchar := (community_zeroMean_equal_isMinOn_iff hcard hS (ε := 1 / 2) (by norm_num) uPos).mpr
    hpos_spec
  have h0 := community_zeroMean_equal_min_eq_zero communityCounterSet (1 / 2) hpos_spec
  have hm_pap : (1 / (2 : ℝ)) * ∑ i : Fin 2, uPaperComm i = 0 := by
    rw [Fin.sum_univ_two]; simp [uPaperComm, communityCounterSet]; ring
  have he_pap : graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPaperComm = 2 / 9 := by
    have hsq : Real.sqrt (1 - (2⁻¹ : ℝ) / 2) ^ 2 = 1 - (2⁻¹ : ℝ) / 2 := Real.sq_sqrt (by norm_num)
    rw [graphGL_def, graphDirichlet_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, communityAdj_def, communityCounterSet, uPaperComm, doubleWell_def,
      div_pow, hsq]; norm_num
  have he_c1 : graphGL 2 (communityAdj communityCounterSet) (1 / 2) uPaperCase1 = 1 / 128 := by
    have hsq : Real.sqrt (1 - (2⁻¹ / 2 : ℝ) ^ 2) ^ 2 = 1 - (2⁻¹ / 2 : ℝ) ^ 2 :=
      Real.sq_sqrt (by norm_num)
    rw [graphGL_def, graphDirichlet_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, communityAdj_def, communityCounterSet, uPaperCase1, doubleWell_def,
      hsq]; norm_num
  refine ⟨hchar.1, hchar.2, h0, hm_pap, he_pap, he_c1, ?_, ?_⟩ <;> linarith

/-- Concrete `n = 2, k = 1, S = {0}, ε = 1 / 2` counterexample showing Case 1 strictly beats Case 2
(`γ = ±c_S`) in the paper's `g_1` and `E_n`. -/
theorem community_paperEn_g1_counterexample :
    let cSsq : ℝ := 1 - (1 / 2 : ℝ) / 2
    let vPeak : Fin 2 → ℝ := fun i ↦
      if i ∈ communityCounterSet then Real.sqrt (1 + (1 / 2 : ℝ) / 4)
      else -Real.sqrt (1 + (1 / 2 : ℝ) / 4)
    let vTilde : Fin 2 → ℝ := fun i ↦ if i ∈ communityCounterSet then 1 else -1
    communityPaperG1 2 1 (1 / 2) (cSsq * (1 + (1 / 2) / 2)) <
        communityPaperG1 2 1 (1 / 2) cSsq ∧
      communityPaperEn communityCounterSet (1 / 2) vPeak <
        communityPaperEn communityCounterSet (1 / 2) vTilde :=
  ⟨communityPaperG1_min_lt (n := 2) (k := 1) (by norm_num) rfl (by norm_num) (by norm_num),
    communityPaperEn_min_lt (by decide : communityCounterSet.card = communityCounterSetᶜ.card)
      (by decide : 0 < communityCounterSet.card) (by norm_num) (by norm_num)⟩

end CommunityCounterexamples

end Papers.arxiv_2408_00422
