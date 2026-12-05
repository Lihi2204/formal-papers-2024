module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonGaussianLimit
public import Papers.arxiv_2410_10334.PoissonizedPermutation

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Poisson Convergence of Random Permutation Cycles and the Logarithmic Condition

This module formalizes Part B of Theorem `\label{cycleindex3}` and Definition `\label{log}` from
Section 2 of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`), re-exporting Part A from
`Papers.arxiv_2410_10334.PoissonizedPermutation`:

1. **Uniform permutation Poisson convergence (`\label{cycleindex3}` Part B)**:
   `tendstoInDistribution_permCycleCount`,
   `tendsto_uniformMeasure_real_forall_permCycleCount_eq`, and
   `tendstoInDistribution_permCycleCount_infinitePi`
   showing $(c_1(\Pi_n), \ldots, c_k(\Pi_n)) \xrightarrow{d}
   \bigotimes_{i=1}^k \mathrm{Poisson}(1 / i)$ and full-sequence convergence on `ℕ → ℕ`.
2. **Logarithmic condition**: `SatisfiesLogarithmicCondition` and the symmetric
   group witness `permCycleCount_satisfiesLogarithmicCondition` with $\theta = 1$ and
   $Z_i \sim \mathrm{Poisson}(1 / i)$.

## Main declarations

* `Papers.arxiv_2410_10334.tendstoInDistribution_permCycleCount`,
  `Papers.arxiv_2410_10334.tendsto_uniformMeasure_real_forall_permCycleCount_eq`,
  `Papers.arxiv_2410_10334.tendstoInDistribution_permCycleCount_infinitePi`.
* `Papers.arxiv_2410_10334.SatisfiesLogarithmicCondition`,
  `Papers.arxiv_2410_10334.permCycleCount_satisfiesLogarithmicCondition`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* Theorem `\label{cycleindex3}` (uniform convergence):
  `tendstoInDistribution_permCycleCount`,
  `tendsto_uniformMeasure_real_forall_permCycleCount_eq`,
  `tendstoInDistribution_permCycleCount_infinitePi`.
* Definition `\label{log}`: `SatisfiesLogarithmicCondition`,
  `permCycleCount_satisfiesLogarithmicCondition`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Finite-Index Reindexing Helpers -/

section Helpers

private lemma sum_fin_eq_sum_Icc' {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j : Fin k, f (j.1 + 1) = ∑ i ∈ Finset.Icc 1 k, f i :=
  Finset.sum_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_eq_prod_Icc' {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ j : Fin k, f (j.1 + 1) = ∏ i ∈ Finset.Icc 1 k, f i :=
  Finset.prod_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma measurable_of_perm' {n : ℕ} {β : Type*} [MeasurableSpace β]
    (f : Equiv.Perm (Fin n) → β) : Measurable f :=
  fun _ _ ↦ trivial

end Helpers

/-! ### 2. Theorem `\label{cycleindex3}` (B): Uniform Permutation Poisson Convergence -/

section PoissonConvergence

private lemma tendsto_joint_factorialMoment_permCycleCount (k : ℕ) (r : Fin k → ℕ) :
    Tendsto (fun n ↦ ∫ π, (∏ j : Fin k,
        (descPochhammer ℝ (r j)).eval (permCycleCount π (j.1 + 1) : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n)) atTop
      (𝓝 (∏ j : Fin k, (Real.toNNReal (1 / ((j.1 : ℝ) + 1)) : ℝ) ^ r j)) := by
  let rExt : ℕ → ℕ := fun i ↦ if h : 1 ≤ i ∧ i ≤ k then r ⟨i - 1, by omega⟩ else 0
  have hmom (n : ℕ) :
      ∫ π, (∏ j : Fin k, (descPochhammer ℝ (r j)).eval (permCycleCount π (j.1 + 1) : ℝ))
          ∂Equiv.Perm.uniformMeasure (Fin n) =
        if ∑ j : Fin k, (j.1 + 1) * r j ≤ n then ∏ j : Fin k, (1 / ((j.1 : ℝ) + 1)) ^ r j
        else 0 := by
    have hprod_eq (π : Equiv.Perm (Fin n)) :
        (∏ j : Fin k, (descPochhammer ℝ (r j)).eval (permCycleCount π (j.1 + 1) : ℝ)) =
          ∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (rExt i)).eval (permCycleCount π i : ℝ) := by
      rw [← prod_fin_eq_prod_Icc']
      exact Finset.prod_congr rfl fun j _ ↦ by
        dsimp only [rExt]; rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
    have hsum_eq : ∑ j : Fin k, (j.1 + 1) * r j = ∑ i ∈ Finset.Icc 1 k, i * rExt i := by
      rw [← sum_fin_eq_sum_Icc']
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [rExt]; rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
    have hrhs_eq : ∏ j : Fin k, (1 / ((j.1 : ℝ) + 1)) ^ r j =
        ∏ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ^ rExt i := by
      rw [← prod_fin_eq_prod_Icc']
      exact Finset.prod_congr rfl fun j _ ↦ by
        dsimp only [rExt]; rw [dite_eq_left ⟨by omega, by omega⟩]; push_cast; rfl
    simp_rw [hprod_eq, hsum_eq, hrhs_eq]
    exact integral_prod_descPochhammer_permCycleCount n k rExt
  simp_rw [hmom]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (∑ j : Fin k, (j.1 + 1) * r j)] with n hn
  rw [ite_eq_left hn]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.coe_toNNReal _ (by positivity)]

/-- **Theorem `\label{cycleindex3}` (B), convergence in distribution**: for every $k$,
$(c_1(\Pi_n), \ldots, c_k(\Pi_n)) \xrightarrow{d} \bigotimes_{i=1}^k \mathrm{Poisson}(1 / i)$
on $\mathrm{Fin}\ k \to \mathbb{R}$. -/
theorem tendstoInDistribution_permCycleCount (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) (π : Equiv.Perm (Fin n)) (j : Fin k) ↦ (permCycleCount π (j.1 + 1) : ℝ))
      atTop id (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (Measure.pi fun j : Fin k ↦
        (poissonMeasure (Real.toNNReal (1 / ((j.1 : ℝ) + 1)))).map Nat.cast) :=
  tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment
    (fun _ ↦ (measurable_of_perm' _).aemeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ Equiv.Perm.integrable_uniformMeasure _)
    (fun r ↦ tendsto_joint_factorialMoment_permCycleCount k r)

/-- **Theorem `\label{cycleindex3}` (B), joint PMF convergence**: for every $k$ and
$q : \mathrm{Fin}\ k \to \mathbb{N}$,
$\mathbb{P}(\forall j,\, c_{j+1}(\Pi_n) = q_j) \to
  \prod_{j=0}^{k-1} \mathrm{Poisson}(1 / (j + 1))\{q_j\}$. -/
theorem tendsto_uniformMeasure_real_forall_permCycleCount_eq (k : ℕ) (q : Fin k → ℕ) :
    Tendsto (fun n ↦ (Equiv.Perm.uniformMeasure (Fin n)).real
        {π | ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j}) atTop
      (𝓝 (∏ j : Fin k, (poissonMeasure (Real.toNNReal (1 / ((j.1 : ℝ) + 1)))).real {q j})) := by
  have h := tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment (κ := Fin k) Finset.univ
    (Z := fun n j π ↦ permCycleCount π (j.1 + 1))
    (y := fun j ↦ Real.toNNReal (1 / ((j.1 : ℝ) + 1)))
    (fun _ _ _ ↦ (measurable_of_perm' _).aemeasurable)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Equiv.Perm.integrable_uniformMeasure _)
    (fun r _ ↦ tendsto_joint_factorialMoment_permCycleCount k r) q
  simpa only [Finset.mem_univ, forall_true_left] using h

/-- **Theorem `\label{cycleindex3}` (B), full sequence convergence on `ℕ → ℕ`**:
$(c_{i+1}(\Pi_n))_{i \in \mathbb{N}} \xrightarrow{d} \bigotimes_{i \in \mathbb{N}}
\mathrm{Poisson}(1 / (i + 1))$ in the product topology on `ℕ → ℕ`. -/
theorem tendstoInDistribution_permCycleCount_infinitePi :
    TendstoInDistribution
      (fun (n : ℕ) (π : Equiv.Perm (Fin n)) (i : ℕ) ↦ permCycleCount π (i + 1))
      atTop id (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (Measure.infinitePi fun i : ℕ ↦
        poissonMeasure (Real.toNNReal (1 / ((i : ℝ) + 1)))) := by
  let X : (n : ℕ) → Equiv.Perm (Fin n) → (ℕ → ℕ) := fun _ π i ↦ permCycleCount π (i + 1)
  let lam : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (1 / ((i : ℝ) + 1))
  let ν : Measure (ℕ → ℕ) := Measure.infinitePi fun i : ℕ ↦ poissonMeasure (lam i)
  let laws : ℕ → ProbabilityMeasure (ℕ → ℕ) := fun n ↦
    ⟨(Equiv.Perm.uniformMeasure (Fin n)).map (X n),
      (Measure.isProbabilityMeasure_map_iff (measurable_of_perm' _).aemeasurable).mpr
        inferInstance⟩
  let lawν : ProbabilityMeasure (ℕ → ℕ) :=
    ⟨ν.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
  let S : Set (Set (ℕ → ℕ)) :=
    {t | ∃ (k : ℕ) (q : Fin k → ℕ), t = {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j}}
  have hS : IsPiSystem S := by
    rintro _ ⟨k₁, q₁, rfl⟩ _ ⟨k₂, q₂, rfl⟩ ⟨y, hy₁, hy₂⟩
    refine ⟨max k₁ k₂, fun j ↦ y j.1, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx₁, hx₂⟩ j
      rcases lt_or_ge j.1 k₁ with h₁ | h₁
      · exact (hx₁ ⟨j.1, h₁⟩).trans (hy₁ ⟨j.1, h₁⟩).symm
      · have h₂ : j.1 < k₂ := by have := j.2; omega
        exact (hx₂ ⟨j.1, h₂⟩).trans (hy₂ ⟨j.1, h₂⟩).symm
    · intro hx
      refine ⟨fun j ↦ (hx ⟨j.1, by omega⟩).trans (hy₁ j),
        fun j ↦ (hx ⟨j.1, by omega⟩).trans (hy₂ j)⟩
  have hS_meas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨k, q, rfl⟩
    have heq : {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} =
        ⋂ j : Fin k, (fun x : ℕ → ℕ ↦ x j.1) ⁻¹' {q j} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton _)
  refine ⟨fun _ ↦ (measurable_of_perm' _).aemeasurable, aemeasurable_id,
    hS.tendsto_probabilityMeasure_of_tendsto_of_mem hS_meas ?_ ?_⟩
  · intro u hu x hx
    obtain ⟨I, V, hV, hIu⟩ := isOpen_pi_iff.mp hu x hx
    let k : ℕ := I.sup (· + 1)
    let q : Fin k → ℕ := fun j ↦ x j.1
    let s : Set (ℕ → ℕ) := {y | ∀ j : Fin k, y j.1 = q j}
    have hs_eq : s = (Finset.range k : Set ℕ).pi (fun i ↦ {x i}) := by
      ext y
      simp only [s, q, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        Set.mem_singleton_iff]
      exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h j ↦ h j.1 j.2⟩
    refine ⟨s, ⟨k, q, rfl⟩, ?_, fun y hy ↦ hIu fun i hi ↦ ?_⟩
    · rw [hs_eq]
      exact (isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _).mem_nhds
        fun _ _ ↦ rfl
    · have hik : i < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
        (Finset.le_sup (f := fun m : ℕ ↦ m + 1) hi)
      simpa only [s, q, Set.mem_ofPred_eq] using (hy ⟨i, hik⟩).symm ▸ (hV i hi).2
  · rintro _ ⟨k, q, rfl⟩
    rw [← NNReal.tendsto_coe]
    have hs_meas := hS_meas _ ⟨k, q, rfl⟩
    have hcoe_n (n : ℕ) : ((laws n {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ) =
        (Equiv.Perm.uniformMeasure (Fin n)).real
          {π | ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j} := by
      rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      change ((Equiv.Perm.uniformMeasure (Fin n)).map (X n)).real
        {x | ∀ j : Fin k, x j.1 = q j} = _
      rw [MeasureTheory.map_measureReal_apply_of_aemeasurable
        (measurable_of_perm' _).aemeasurable hs_meas]
      rfl
    have hcoe_ν : ((lawν {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ) =
        ν.real {x | ∀ j : Fin k, x j.1 = q j} := by
      rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      change (ν.map id).real {x | ∀ j : Fin k, x j.1 = q j} = _
      rw [Measure.map_id]
    have hν_eq : ν.real {x | ∀ j : Fin k, x j.1 = q j} =
        ∏ j : Fin k, (poissonMeasure (lam j.1)).real {q j} := by
      let t : ℕ → Set ℕ := fun i ↦ if hi : i < k then {q ⟨i, hi⟩} else Set.univ
      have hpre : {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} =
          Set.pi (Finset.range k : Set ℕ) t := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
        refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
        · rw [dite_eq_left hi]; exact h ⟨i, hi⟩
        · have hj := h j.1 j.2; rwa [dite_eq_left j.2] at hj
      have hprod_eq : ∏ i ∈ Finset.range k, poissonMeasure (lam i) (t i) =
          ∏ j : Fin k, poissonMeasure (lam j.1) {q j} := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [t]; rw [dite_eq_left j.2]
      rw [Measure.real, hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
        hprod_eq, ENNReal.toReal_prod]
      rfl
    change Tendsto (fun n ↦ ((laws n {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ)) atTop
      (𝓝 ((lawν {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ))
    simp_rw [hcoe_n, hcoe_ν, hν_eq]
    exact tendsto_uniformMeasure_real_forall_permCycleCount_eq k q

end PoissonConvergence

/-! ### 3. Definition `\label{log}`: Logarithmic Condition and Permutation Witness -/

section LogarithmicCondition

/-- **Logarithmic Condition**: a sequence of component-count distributions
`μ n` on `ℕ → ℕ` (with `μ n`-a.e. $\sum_{i=1}^n i\, c_i = n$) satisfies the logarithmic condition
if there exist a probability space `(Ω', P')`, independent random variables `Z : ℕ+ → Ω' → ℕ`,
and $\theta \in (0, \infty)$ such that:
1. For every `n : ℕ`, $\mathbb{P}'(\sum_{i=1}^n i Z_i = n) > 0$ and the conditional law of
   $(Z_1, \ldots, Z_n)$ given $\sum_{i=1}^n i Z_i = n$ equals that of `(c_1, ..., c_n)` under
   `μ n`;
2. $i\,\mathbb{P}'(Z_i = 1) \to \theta$ and $i\,\mathbb{E}'[Z_i] \to \theta$ as $i \to \infty$. -/
def SatisfiesLogarithmicCondition (μ : ℕ → Measure (ℕ → ℕ)) : Prop :=
  (∀ n : ℕ, IsProbabilityMeasure (μ n)) ∧
  (∀ n : ℕ, ∀ᵐ c ∂μ n, ∑ i ∈ Finset.Icc 1 n, i * c i = n) ∧
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Z : ℕ+ → Ω' → ℕ) (θ : ℝ),
    IsProbabilityMeasure P' ∧
    (∀ i : ℕ+, Measurable (Z i)) ∧
    iIndepFun Z P' ∧
    (∀ n : ℕ, 0 < P' {ω | ∑ j : Fin n, (j.1 + 1) * Z ⟨j.1 + 1, Nat.succ_pos j.1⟩ ω = n}) ∧
    (∀ n : ℕ,
      ((P'[|{ω | ∑ j : Fin n, (j.1 + 1) * Z ⟨j.1 + 1, Nat.succ_pos j.1⟩ ω = n}]).map
          (fun ω (j : Fin n) ↦ Z ⟨j.1 + 1, Nat.succ_pos j.1⟩ ω)) =
        (μ n).map (fun c (j : Fin n) ↦ c (j.1 + 1))) ∧
    0 < θ ∧
    Tendsto (fun i : ℕ+ ↦ (i : ℝ) * P'.real {ω | Z i ω = 1}) atTop (𝓝 θ) ∧
    (∀ᶠ i : ℕ+ in atTop, Integrable (fun ω ↦ (Z i ω : ℝ)) P') ∧
    Tendsto (fun i : ℕ+ ↦ (i : ℝ) * ∫ ω, (Z i ω : ℝ) ∂P') atTop (𝓝 θ)

/-- **Permutation witness for the Logarithmic Condition**: the cycle-count spectra of uniformly
random permutations satisfy `SatisfiesLogarithmicCondition` with $\theta = 1$ and
$Z_i \sim \mathrm{Poisson}(1 / i)$. -/
theorem permCycleCount_satisfiesLogarithmicCondition :
    SatisfiesLogarithmicCondition fun n ↦
      (Equiv.Perm.uniformMeasure (Fin n)).map (fun π i ↦ permCycleCount π i) := by
  refine ⟨fun n ↦ ⟨by
      rw [Measure.map_apply (measurable_of_perm' _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩,
    fun n ↦ ?_, ?_⟩
  · have hsum_m : Measurable (fun c : ℕ → ℕ ↦ ∑ i ∈ Finset.Icc 1 n, i * c i) := by fun_prop
    have hset_meas : MeasurableSet {c : ℕ → ℕ | ∑ i ∈ Finset.Icc 1 n, i * c i ≠ n} :=
      hsum_m (MeasurableSet.of_discrete (s := {n}ᶜ))
    rw [ae_iff]; dsimp only
    rw [Measure.map_apply (measurable_of_perm' _) hset_meas]
    have hpre :
        (fun (π : Equiv.Perm (Fin n)) i ↦ permCycleCount π i) ⁻¹'
          {c | ∑ i ∈ Finset.Icc 1 n, i * c i ≠ n} = ∅ := by
      ext π; simp [sum_mul_permCycleCount_eq π]
    rw [hpre, measure_empty]
  · let lam : ℕ+ → ℝ≥0 := fun i ↦ ⟨1 / (i : ℝ), by positivity⟩
    let P' : Measure (ℕ+ → ℕ) := Measure.infinitePi fun i : ℕ+ ↦ poissonMeasure (lam i)
    let Z : ℕ+ → (ℕ+ → ℕ) → ℕ := fun i ω ↦ ω i
    let proj (n : ℕ) (ω : ℕ+ → ℕ) (j : Fin n) : ℕ := ω ⟨j.1 + 1, Nat.succ_pos j.1⟩
    have hproj_meas (n : ℕ) : Measurable (proj n) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hmap_proj (n : ℕ) (q : Fin n → ℕ) :
        P' (proj n ⁻¹' {q}) =
          ∏ j : Fin n, poissonMeasure (lam ⟨j.1 + 1, Nat.succ_pos j.1⟩) {q j} := by
      let s : Finset ℕ+ := Finset.univ.image fun j : Fin n ↦ ⟨j.1 + 1, Nat.succ_pos j.1⟩
      let t : ℕ+ → Set ℕ := fun i ↦
        if h : 1 ≤ i.1 ∧ i.1 ≤ n then {q ⟨i.1 - 1, by omega⟩} else Set.univ
      have hpre : proj n ⁻¹' {q} = Set.pi (s : Set ℕ+) t := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_pi,
          Finset.mem_coe, proj, s, t]
        constructor
        · rintro h i hi
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
          have hj_b : 1 ≤ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ∧
              (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ≤ n := by have := j.2; dsimp; omega
          rw [dite_eq_left hj_b]; simpa using h j
        · intro h j
          have hj := h ⟨j.1 + 1, Nat.succ_pos j.1⟩
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          have hj_b : 1 ≤ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ∧
              (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ≤ n := by have := j.2; dsimp; omega
          rw [dite_eq_left hj_b] at hj; simpa using hj
      rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]; symm
      refine Finset.prod_bij (fun (j : Fin n) _ ↦ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+))
        (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg PNat.val h; dsimp at this; omega))
        (fun i hi ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ by
          dsimp only [t]
          have hj_b : 1 ≤ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ∧
              (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ≤ n := by have := j.2; dsimp; omega
          rw [dite_eq_left hj_b]; rfl)
    refine ⟨ℕ+ → ℕ, inferInstance, P', Z, 1, inferInstance, fun i ↦ measurable_pi_apply i,
      iIndepFun_infinitePi (fun _ ↦ measurable_id), ?_, ?_, one_pos, ?_, ?_, ?_⟩
    · intro n
      cases n with
      | zero => simp
      | succ m =>
        let q₀ : Fin (m + 1) → ℕ := fun j ↦ if j.1 = 0 then m + 1 else 0
        have hsub : proj (m + 1) ⁻¹' {q₀} ⊆
            {ω | ∑ j : Fin (m + 1), (j.1 + 1) * Z ⟨j.1 + 1, Nat.succ_pos j.1⟩ ω = m + 1} := by
          intro ω hω; rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
          change ∑ j : Fin (m + 1), (j.1 + 1) * proj (m + 1) ω j = m + 1
          rw [hω, Finset.sum_eq_single 0 (fun j _ hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
            dsimp only [q₀]; rw [ite_eq_right hj0, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ 0) h)]
          simp [q₀]
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        rw [hmap_proj (m + 1) q₀, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
        intro j _
        exact (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff
          (lam ⟨j.1 + 1, Nat.succ_pos j.1⟩) (q₀ j)).mpr (Or.inl (ne_of_gt
            (show (0 : ℝ≥0) < lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ by
              change (0 : ℝ) < 1 / (((⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+) : ℕ) : ℝ)
              exact div_pos one_pos (Nat.cast_pos.mpr (PNat.pos _)))))
    · intro n
      let S : Set (ℕ+ → ℕ) :=
        {ω | ∑ j : Fin n, (j.1 + 1) * Z ⟨j.1 + 1, Nat.succ_pos j.1⟩ ω = n}
      have hS_meas : MeasurableSet S :=
        hproj_meas n (t := {q : Fin n → ℕ | ∑ j : Fin n, (j.1 + 1) * q j = n})
          MeasurableSet.of_discrete
      let expProd : ℝ≥0∞ :=
        ∏ j : Fin n, ENNReal.ofReal (Real.exp (-(lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℝ)))
      have hterm_q (q : Fin n → ℕ) (hq : ∑ j : Fin n, (j.1 + 1) * q j = n) :
          P' (proj n ⁻¹' {q}) = expProd * ENNReal.ofReal
              ((n ! : ℝ)⁻¹ * (permCountWithCycleCounts n (fun i ↦
                if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0) : ℝ)) := by
        rw [hmap_proj n q]
        let a : ℕ → ℕ := fun i ↦ if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0
        have ha_sum : ∑ i ∈ Finset.Icc 1 n, i * a i = n := by
          refine (sum_fin_eq_sum_Icc' n (fun i ↦ i * a i)).symm.trans
            ((Finset.sum_congr rfl fun j _ ↦ ?_).trans hq)
          dsimp only [a]; rw [dite_eq_left ⟨by omega, by have := j.2; omega⟩]; rfl
        have hcauchy : (permCountWithCycleCounts n a : ℝ) / (n ! : ℝ) =
            (∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ a i * ((a i)! : ℝ))⁻¹ := by
          have h := congrArg (Nat.cast : ℕ → ℝ) (permCountWithCycleCounts_mul_eq_factorial ha_sum)
          push_cast at h
          have hD : (∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ a i * ((a i)! : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
              have := (Finset.mem_Icc.mp hi).1; positivity
          have hfac : (n ! : ℝ) ≠ 0 := by positivity
          rw [div_eq_iff hfac, ← h, mul_comm (permCountWithCycleCounts n a : ℝ),
            inv_mul_cancel_left₀ hD]
        have hprod_p : (∏ j : Fin n, poissonMeasure (lam ⟨j.1 + 1, Nat.succ_pos j.1⟩) {q j}) =
            expProd * ENNReal.ofReal (∏ j : Fin n,
              ((j.1 + 1 : ℝ) ^ q j * ((q j)! : ℝ))⁻¹) := by
          have hfac_j (j : Fin n) :
              poissonMeasure (lam ⟨j.1 + 1, Nat.succ_pos j.1⟩) {q j} =
                ENNReal.ofReal (Real.exp (-(lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℝ))) *
                ENNReal.ofReal (((j.1 + 1 : ℝ) ^ q j * ((q j)! : ℝ))⁻¹) := by
            rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            have hlam_j : ((lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℝ≥0) : ℝ) =
                1 / ((j.1 : ℝ) + 1) := by dsimp [lam]; push_cast; rfl
            rw [hlam_j, one_div, inv_pow]
            ring
          simp_rw [hfac_j]; rw [Finset.prod_mul_distrib]
          change expProd * ∏ j : Fin n, ENNReal.ofReal (((j.1 + 1 : ℝ) ^ q j * ((q j)! : ℝ))⁻¹) = _
          rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
        rw [hprod_p, ← div_eq_inv_mul, hcauchy, ← Finset.prod_inv_distrib,
          ← prod_fin_eq_prod_Icc' n (fun i ↦ ((i : ℝ) ^ a i * ((a i)! : ℝ))⁻¹)]
        congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [a]; rw [dite_eq_left ⟨by omega, by have := j.2; omega⟩]; push_cast; rfl
      have hP_S : P' S = expProd := by
        let V := Finset.univ.filter fun a : Fin n → Fin (n + 1) ↦
          ∑ j : Fin n, (j.1 + 1) * (a j : ℕ) = n
        have hS_union : S = ⋃ a ∈ V, proj n ⁻¹' {fun j ↦ (a j : ℕ)} := by
          ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
            Set.mem_singleton_iff, funext_iff, V, Finset.mem_filter, Finset.mem_univ, true_and,
            proj]
          constructor
          · intro hω
            refine ⟨fun j ↦ ⟨ω ⟨j.1 + 1, Nat.succ_pos j.1⟩, ?_⟩, ?_, fun j ↦ rfl⟩
            · have hle : (j.1 + 1) * ω ⟨j.1 + 1, Nat.succ_pos j.1⟩ ≤ n :=
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hω.le
              nlinarith
            · exact hω
          · rintro ⟨a, ha, hω⟩
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ha
            dsimp only [Z]; rw [hω j]
        rw [hS_union, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
            hab (funext fun j ↦ Fin.ext (by
              have e1 := congrFun h1 j; have e2 := congrFun h2 j; exact e1.symm.trans e2)))
          (fun a _ ↦ (hproj_meas n) (measurableSet_singleton _))]
        have hsum_V : ∑ a ∈ V, P' (proj n ⁻¹' {fun j ↦ (a j : ℕ)}) =
            expProd * ENNReal.ofReal ((n ! : ℝ)⁻¹ * ∑ a ∈ V,
              (permCountWithCycleCounts n (extendCycleVec n a) : ℝ)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun a ha ↦
            hterm_q (fun j ↦ (a j : ℕ)) (Finset.mem_filter.mp ha).2
        have htot_perm :
            ∑ a ∈ V, (permCountWithCycleCounts n (extendCycleVec n a) : ℝ) = (n ! : ℝ) := by
          have h1 : ((n ! : ℕ) : ℝ) =
              ∑ a : Fin n → Fin (n + 1),
                (permCountWithCycleCounts n (extendCycleVec n a) : ℝ) := by
            have hq := congrArg (fun ps ↦ PowerSeries.coeff n ps)
              (permCycleIndexSeries_eq_sum_counts ℚ (fun _ ↦ 1))
            rw [permCycleIndexSeries_const_one, PowerSeries.coeff_mk,
              PowerSeries.coeff_mk] at hq
            simp only [map_div₀, map_one, map_natCast, one_pow,
              Finset.prod_const_one, mul_one] at hq
            have hne : (n ! : ℚ) ≠ 0 := by positivity
            have hq' := congrArg (fun x : ℚ ↦ (n ! : ℚ) * x) hq
            rw [mul_one, ← mul_assoc, mul_one_div_cancel hne, one_mul] at hq'
            have hnat : n ! = ∑ a : Fin n → Fin (n + 1),
                permCountWithCycleCounts n (extendCycleVec n a) := by
              exact_mod_cast hq'
            simpa using congrArg (Nat.cast : ℕ → ℝ) hnat
          rw [← Finset.sum_filter_of_ne
            (p := fun a : Fin n → Fin (n + 1) ↦ ∑ j : Fin n, (j.1 + 1) * (a j : ℕ) = n)
            (fun a _ hnz ↦ by_contra fun hnmem ↦ by
              apply hnz
              have hne : ∑ i ∈ Finset.Icc 1 n, i * extendCycleVec n a i ≠ n := fun heq ↦ by
                apply hnmem
                refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
                  ((sum_fin_eq_sum_Icc' n (fun i ↦ i * extendCycleVec n a i)).trans heq)
                change (j.1 + 1) * (a j : ℕ) = (j.1 + 1) *
                  if h : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n then (a ⟨j.1 + 1 - 1, by omega⟩ : ℕ) else 0
                rw [dite_eq_left ⟨by omega, by have := j.2; omega⟩]; rfl
              rw [permCountWithCycleCounts_eq_zero_of_sum_ne hne, Nat.cast_zero])] at h1
          exact h1.symm
        rw [hsum_V, htot_perm, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
      refine Measure.ext_of_singleton fun q ↦ ?_
      have hq_meas : MeasurableSet ({q} : Set (Fin n → ℕ)) := measurableSet_singleton q
      have hproj_c : Measurable (fun (c : ℕ → ℕ) (j : Fin n) ↦ c (j.1 + 1)) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (j.1 + 1)
      dsimp only
      rw [Measure.map_apply (hproj_meas n) hq_meas, ProbabilityTheory.cond_apply hS_meas,
        Measure.map_apply hproj_c hq_meas,
        Measure.map_apply (measurable_of_perm' _) (hproj_c hq_meas)]
      have hrhs_pre : (fun π i ↦ permCycleCount π i) ⁻¹'
            ((fun c (j : Fin n) ↦ c (j.1 + 1)) ⁻¹' {q}) =
          {π : Equiv.Perm (Fin n) | ∀ j : Fin n, permCycleCount π (j.1 + 1) = q j} := by
        ext π; simp [funext_iff]
      rw [hrhs_pre]
      by_cases hq : ∑ j : Fin n, (j.1 + 1) * q j = n
      · have hinter : S ∩ proj n ⁻¹' {q} = proj n ⁻¹' {q} :=
          Set.inter_eq_right.mpr fun ω hω ↦ by
            rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
            change ∑ j : Fin n, (j.1 + 1) * proj n ω j = n; rw [hω, hq]
        have hexp_pos : 0 < expProd :=
          pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
            (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
        have hexp_top : expProd ≠ ∞ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
        rw [hinter, hP_S, hterm_q q hq, ← mul_assoc, ENNReal.inv_mul_cancel hexp_pos.ne' hexp_top,
          one_mul]
        have heq_set : {π : Equiv.Perm (Fin n) | ∀ j : Fin n, permCycleCount π (j.1 + 1) = q j} =
            {π : Equiv.Perm (Fin n) | ∀ i ∈ Finset.Icc 1 n, permCycleCount π i =
              if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0} := by
          ext π; simp only [Set.mem_ofPred_eq]
          constructor
          · intro h i hi; obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi; rw [dite_eq_left ⟨hi1, hin⟩]
            simpa [Nat.sub_add_cancel hi1] using h ⟨i - 1, by omega⟩
          · intro h j; have hj := h (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            simpa [show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n by omega] using hj
        rw [heq_set, show Equiv.Perm.uniformMeasure (Fin n) {π | ∀ i ∈ Finset.Icc 1 n,
            permCycleCount π i = if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0} =
            ENNReal.ofReal ((Equiv.Perm.uniformMeasure (Fin n)).real {π | ∀ i ∈ Finset.Icc 1 n,
              permCycleCount π i = if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0})
            from (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm,
          Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, div_eq_inv_mul,
          permCountWithCycleCounts_def]
        congr 4; ext π; simp
      · have hinter : S ∩ proj n ⁻¹' {q} = ∅ := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hS hq'; apply hq
          exact (Finset.sum_congr rfl fun j _ ↦ by
            have hj := congrFun hq' j; dsimp only [Z, proj] at hj ⊢; rw [← hj]).trans hS
        have hrhs_empty :
            {π : Equiv.Perm (Fin n) | ∀ j : Fin n, permCycleCount π (j.1 + 1) = q j} = ∅ := by
          ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hπ; apply hq
          exact (Finset.sum_congr rfl fun j _ ↦ congrArg ((j.1 + 1) * ·) (hπ j).symm).trans
            ((sum_fin_eq_sum_Icc' n (fun i ↦ i * permCycleCount π i)).trans
              (sum_mul_permCycleCount_eq π))
        rw [hinter, hrhs_empty, measure_empty, mul_zero, measure_empty]
    · have hfn (i : ℕ+) : (i : ℝ) * P'.real {ω | Z i ω = 1} = Real.exp (-(1 / (i : ℝ))) := by
        have hmap : P'.real {ω | Z i ω = 1} = (poissonMeasure (lam i)).real {1} := by
          have := Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1) (μ := P')
          rw [Measure.infinitePi_map_eval] at this
          rw [Measure.real]; exact congrArg ENNReal.toReal this.symm
        rw [hmap, poissonMeasure_real_singleton]
        have hlam_coe : ((lam i : ℝ≥0) : ℝ) = 1 / (i : ℝ) := rfl
        rw [hlam_coe]
        have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.ne_zero
        rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        field_simp [hi0]
      simp_rw [hfn]
      have htend : Tendsto (fun i : ℕ+ ↦ -(1 / (i : ℝ))) atTop (𝓝 0) := by
        have hcoe : Tendsto (fun i : ℕ+ ↦ (i : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun b ↦
            eventually_atTop.mpr ⟨⟨max b 1, by positivity⟩,
              fun i hi ↦ le_trans (le_max_left b 1) hi⟩)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcoe |>.neg
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp htend
    · refine Eventually.of_forall fun i ↦ ?_
      have hint := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (lam i) zero_le_one
      simp only [Real.rpow_one] at hint
      rw [← Measure.infinitePi_map_eval (fun j : ℕ+ ↦ poissonMeasure (lam j)) i] at hint
      exact (integrable_map_measure (by fun_prop) (measurable_pi_apply i).aemeasurable).mp hint
    · have hfn (i : ℕ+) : (i : ℝ) * ∫ ω, (Z i ω : ℝ) ∂P' = 1 := by
        have hint_eq : ∫ ω, (Z i ω : ℝ) ∂P' = ∫ k : ℕ, (k : ℝ) ∂poissonMeasure (lam i) := by
          have h := integral_map (μ := P') (measurable_pi_apply i).aemeasurable
            AEStronglyMeasurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))
          rw [Measure.infinitePi_map_eval] at h
          exact h.symm
        rw [hint_eq, TauCeti.Probability.integral_natCast_poissonMeasure (lam i)]
        have hlam_coe : ((lam i : ℝ≥0) : ℝ) = 1 / (i : ℝ) := rfl
        rw [hlam_coe]
        exact mul_one_div_cancel (Nat.cast_ne_zero.mpr i.ne_zero)
      simp_rw [hfn]; exact tendsto_const_nhds

end LogarithmicCondition

end Papers.arxiv_2410_10334
