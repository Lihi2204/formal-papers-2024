module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.Compact

/-!
# Multi-Trace Equilibrium Measure and Eigenvalue Ensemble Definitions

This module provides the shared non-`@[expose]` definitions and `@[simp]` / `_def` API lemmas for
Section 3.1 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to
fermions* (`arXiv:2405.05056`). Downstream modules interact with these definitions purely through
their public API lemmas rather than unfolding bodies.

## Main declarations

* `symmAvg`, `permAvg`: symmetric and injective averages over finite tuples, together with
  `integral_pi_empiricalMeasureOfFintype` and `permAvg_permAvg`.
* `uVdm`, `diagonalPairSet`, `energyIntegrand`, `multiTraceEnergy`, `minEnergy`: Vandermonde
  kernel and `EReal`-guarded multi-trace energy functional avoiding `Real.log 0 = 0` artifacts on
  the diagonal.
* `probMix`, `MultiTraceInteractionAssumptions`: convex interpolation of probability measures and
  the standing interaction hypotheses (including the explicit `0 < β` and `2 ≤ k` bounds).
* `eigenvalueAction`, `eigenvalueWeight`, `eigenvaluePartition`, `eigenvalueMeasure`:
  eigenvalue density written with `|x_i - x_j| ^ (β / 2)` so diagonal vanishing is exact, and its
  normalized probability measure when `0 < Z_N < ∞`.
* `tracialObservable`, `aSet`, `fermionicInteraction`, `fermionicInteractionSourceLit`: tracial
  observables, concentration sets `A_{N, η}`, and the fermionic quartic `(0, 1)`-fuzzy model
  interaction (with both `a * x 0 * x 1` and the literal `(a / 2) * x 0 * x 1` variant).

## Source correspondence

* `Notation` (`subsec:existence_of_eq_measure`), Equations `eq:abstract_eigenvalue_model` and
  `eq:def_energy_functional`, Assumption `ass:interaction_requirements`, Proposition
  `prop:our_model_satisfies_assumptions`, and Equation `eq:def_of_A` in
  `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ## Symmetrization and Permutation Averages -/

section SymmPerm

/-- The full symmetric average of `f : (Fin k → ℝ) → ℝ` evaluated on `x : Fin N → ℝ`,
`((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, f (x ∘ ι)`. -/
def symmAvg (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, f (x ∘ ι)

/-- Unapplied definitional equation for `symmAvg`. -/
theorem symmAvg_def :
    symmAvg = fun (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) ↦
      ((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, f (x ∘ ι) := by rfl

@[simp]
theorem symmAvg_apply (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    symmAvg k N f x = ((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, f (x ∘ ι) := by rfl

theorem symmAvg_const {k N : ℕ} (hN : 0 < N ∨ k = 0) (c : ℝ) (x : Fin N → ℝ) :
    symmAvg k N (fun _ ↦ c) x = c := by
  simp only [symmAvg_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hNk : (N : ℝ) ^ k ≠ 0 := by
    rcases hN with hN | rfl
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
    · simp
  rw [← mul_assoc, inv_mul_cancel₀ hNk, one_mul]

theorem symmAvg_add (k N : ℕ) (f g : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    symmAvg k N (fun y ↦ f y + g y) x = symmAvg k N f x + symmAvg k N g x := by
  simp only [symmAvg_apply, Finset.sum_add_distrib, mul_add]

theorem symmAvg_sub (k N : ℕ) (f g : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    symmAvg k N (fun y ↦ f y - g y) x = symmAvg k N f x - symmAvg k N g x := by
  simp only [symmAvg_apply, Finset.sum_sub_distrib, mul_sub]

theorem symmAvg_smul (k N : ℕ) (c : ℝ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    symmAvg k N (fun y ↦ c * f y) x = c * symmAvg k N f x := by
  simp only [symmAvg_apply, ← Finset.mul_sum]; ring

theorem symmAvg_le_symmAvg {k N : ℕ} {f g : (Fin k → ℝ) → ℝ} (hfg : ∀ y, f y ≤ g y)
    (x : Fin N → ℝ) : symmAvg k N f x ≤ symmAvg k N g x := by
  simp only [symmAvg_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hfg _) (by positivity)

theorem symmAvg_nonneg {k N : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Fin N → ℝ) :
    0 ≤ symmAvg k N f x := by
  simp only [symmAvg_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hf _)

theorem abs_symmAvg_le (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    |symmAvg k N f x| ≤ symmAvg k N (fun y ↦ |f y|) x := by
  simp only [symmAvg_apply, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) ^ k)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem symmAvg_comp_perm (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) : symmAvg k N f (x ∘ σ) = symmAvg k N f x := by
  simp only [symmAvg_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ fun _ ↦ rfl

theorem symmAvg_one {N : ℕ} (f : (Fin 1 → ℝ) → ℝ) (x : Fin N → ℝ) :
    symmAvg 1 N f x = (N : ℝ)⁻¹ * ∑ i : Fin N, f (fun _ ↦ x i) := by
  simp only [symmAvg_apply, pow_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun ι ↦ ?_
  congr 1; ext j; rw [Fin.eq_zero j]; rfl

theorem continuous_symmAvg {k N : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (symmAvg k N f) := by
  simp only [symmAvg_def]
  exact continuous_const.mul (continuous_finsetSum _ fun ι _ ↦
    hf.comp (continuous_pi fun i ↦ continuous_apply (ι i)))

theorem measurable_symmAvg {k N : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (symmAvg k N f) := by
  simp only [symmAvg_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun ι _ ↦ hf.comp ?_)
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ι i)

/-- The `k`-fold product of the empirical probability measure of `x : Fin N → ℝ` is the uniform
average of Dirac masses at `x ∘ ι` over all `ι : Fin k → Fin N`. -/
theorem pi_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (k : ℕ) (x : Fin N → ℝ) :
    Measure.pi (fun _ : Fin k ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)) =
      ∑ ι : Fin k → Fin N, ((N : ℝ≥0∞) ^ k)⁻¹ • Measure.dirac (x ∘ ι) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ y : Fin k → ℝ,
      (Set.pi Set.univ s).indicator (1 : (Fin k → ℝ) → ℝ≥0∞) y =
        ∏ i : Fin k, (s i).indicator (1 : ℝ → ℝ≥0∞) (y i) := by
    intro y
    by_cases hy : y ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hy, Pi.one_apply, Finset.prod_eq_one]
      exact fun i _ ↦ Set.indicator_of_mem (hy i trivial) _
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
      rcases hy with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [← Finset.mul_sum, hind, Function.comp_apply]
  rw [← Fintype.prod_sum fun (i : Fin k) (j : Fin N) ↦ (s i).indicator (1 : ℝ → ℝ≥0∞) (x j)]
  have hinv : ((N : ℝ≥0∞) ^ k)⁻¹ = ∏ _ : Fin k, (N : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_const, Finset.card_fin, ENNReal.inv_pow]
  rw [hinv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (hs i), Fintype.card_fin]

/-- Integrating any function `f : (Fin k → ℝ) → ℝ` against the `k`-fold product of the
empirical measure of `x : Fin N → ℝ` equals `symmAvg k N f x`. -/
theorem integral_pi_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (k : ℕ)
    (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    ∫ y : Fin k → ℝ, f y
      ∂(Measure.pi fun _ : Fin k ↦
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)) =
      symmAvg k N f x := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  rw [pi_empiricalMeasureOfFintype]
  have hne : ((N : ℝ≥0∞) ^ k)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hint : ∀ ι ∈ (Finset.univ : Finset (Fin k → Fin N)),
      Integrable f (((N : ℝ≥0∞) ^ k)⁻¹ • Measure.dirac (x ∘ ι)) := fun ι _ ↦
    (integrable_dirac (by simp)).smul_measure hne
  rw [integral_finsetSum_measure hint]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ← Finset.mul_sum, symmAvg_apply]

/-- Lebesgue integration against the `k`-fold product of the empirical measure of `x : Fin N → ℝ`
equals the average over `ι : Fin k → Fin N`. -/
theorem lintegral_pi_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (k : ℕ)
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) (x : Fin N → ℝ) :
    ∫⁻ y : Fin k → ℝ, f y
      ∂(Measure.pi fun _ : Fin k ↦
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)) =
      ((N : ℝ≥0∞) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, f (x ∘ ι) := by
  rw [pi_empiricalMeasureOfFintype, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul, Finset.mul_sum]

/-- The injective (permutation-averaged) average of `f : (Fin k → ℝ) → ℝ` on `x : Fin N → ℝ`,
`((Nat.descFactorial N k : ℕ) : ℝ)⁻¹ * ∑ ι : Fin k ↪ Fin N, f (x ∘ ι)`. -/
def permAvg (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ((Nat.descFactorial N k : ℕ) : ℝ)⁻¹ * ∑ ι : Fin k ↪ Fin N, f (x ∘ ι)

/-- Unapplied definitional equation for `permAvg`. -/
theorem permAvg_def :
    permAvg = fun (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) ↦
      ((Nat.descFactorial N k : ℕ) : ℝ)⁻¹ * ∑ ι : Fin k ↪ Fin N, f (x ∘ ι) := by rfl

@[simp]
theorem permAvg_apply (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N f x = ((Nat.descFactorial N k : ℕ) : ℝ)⁻¹ * ∑ ι : Fin k ↪ Fin N, f (x ∘ ι) := by rfl

theorem permAvg_eq_factorial {k N : ℕ} (hkN : k ≤ N) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N f x =
      ((Nat.factorial (N - k) : ℝ) / (Nat.factorial N : ℝ)) *
        ∑ ι : Fin k ↪ Fin N, f (x ∘ ι) := by
  rw [permAvg_apply]
  congr 1
  have hfac : (Nat.factorial (N - k) : ℝ) * ((Nat.descFactorial N k : ℕ) : ℝ) =
      (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial hkN
  have hN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hdesc : ((Nat.descFactorial N k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkN).ne'
  rw [eq_div_iff hN, inv_mul_eq_iff_eq_mul₀ hdesc, mul_comm]
  exact hfac.symm

theorem permAvg_of_lt {k N : ℕ} (hNk : N < k) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N f x = 0 := by
  rw [permAvg_apply, Nat.descFactorial_eq_zero_iff_lt.mpr hNk]; simp

theorem permAvg_const {k N : ℕ} (hkN : k ≤ N) (c : ℝ) (x : Fin N → ℝ) :
    permAvg k N (fun _ ↦ c) x = c := by
  rw [permAvg_apply, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hpos : ((Nat.descFactorial N k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkN).ne'
  rw [inv_mul_cancel₀ hpos, one_mul]

theorem permAvg_add (k N : ℕ) (f g : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N (fun y ↦ f y + g y) x = permAvg k N f x + permAvg k N g x := by
  simp only [permAvg_apply, Finset.sum_add_distrib, mul_add]

theorem permAvg_sub (k N : ℕ) (f g : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N (fun y ↦ f y - g y) x = permAvg k N f x - permAvg k N g x := by
  simp only [permAvg_apply, Finset.sum_sub_distrib, mul_sub]

theorem permAvg_smul (k N : ℕ) (c : ℝ) (f : (Fin k → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N (fun y ↦ c * f y) x = c * permAvg k N f x := by
  simp only [permAvg_apply, ← Finset.mul_sum]; ring

theorem permAvg_le_permAvg {k N : ℕ} {f g : (Fin k → ℝ) → ℝ} (hfg : ∀ y, f y ≤ g y)
    (x : Fin N → ℝ) : permAvg k N f x ≤ permAvg k N g x := by
  simp only [permAvg_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hfg _) (by positivity)

theorem permAvg_comp_perm (k N : ℕ) (f : (Fin k → ℝ) → ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) : permAvg k N f (x ∘ σ) = permAvg k N f x := by
  simp only [permAvg_apply]
  congr 1
  let e : (Fin k ↪ Fin N) ≃ (Fin k ↪ Fin N) :=
    { toFun := fun ι ↦ ι.trans σ.toEmbedding
      invFun := fun ι ↦ ι.trans σ.symm.toEmbedding
      left_inv := fun ι ↦ by ext i; simp
      right_inv := fun ι ↦ by ext i; simp }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

theorem permAvg_one {N : ℕ} (f : (Fin 1 → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg 1 N f x = symmAvg 1 N f x := by
  simp only [permAvg_apply, symmAvg_apply, Nat.descFactorial_one, pow_one]
  congr 1
  let e : (Fin 1 ↪ Fin N) ≃ (Fin 1 → Fin N) :=
    { toFun := fun ι ↦ ⇑ι
      invFun := fun g ↦ ⟨g, fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩
      left_inv := fun ι ↦ by ext i; rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private def finTwoEmbeddingEquiv (N : ℕ) :
    (Fin 2 ↪ Fin N) ≃ { p : Fin N × Fin N // p.1 ≠ p.2 } where
  toFun ι := ⟨(ι 0, ι 1), fun h ↦ absurd (ι.injective h) (by decide)⟩
  invFun p :=
    ⟨![p.1.1, p.1.2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij p.2
      · exact absurd hij.symm p.2
      · rfl⟩
  left_inv ι := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, hab⟩; rfl

theorem permAvg_two_apply (N : ℕ) (g : (Fin 2 → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg 2 N g x =
      ((N * (N - 1) : ℕ) : ℝ)⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), g ![x p.1, x p.2] := by
  have hdesc : Nat.descFactorial N 2 = N * (N - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  rw [permAvg_apply, hdesc]
  congr 1
  refine (Fintype.sum_equiv (finTwoEmbeddingEquiv N) _
    (fun p : {p : Fin N × Fin N // p.1 ≠ p.2} ↦ g ![x p.1.1, x p.1.2]) fun ι ↦ ?_).trans ?_
  · congr 1; ext i; fin_cases i <;> rfl
  · exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
      (p := fun p : Fin N × Fin N ↦ p.1 ≠ p.2) (fun _ ↦ by simp)
      (fun p : Fin N × Fin N ↦ g ![x p.1, x p.2])).symm

theorem continuous_permAvg {k N : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (permAvg k N f) := by
  simp only [permAvg_def]
  exact continuous_const.mul (continuous_finsetSum _ fun ι _ ↦
    hf.comp (continuous_pi fun i ↦ continuous_apply (ι i)))

theorem measurable_permAvg {k N : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (permAvg k N f) := by
  simp only [permAvg_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun ι _ ↦ hf.comp ?_)
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ι i)

private theorem exists_perm_comp_embedding {m N : ℕ} (τ₁ τ₂ : Fin m ↪ Fin N) :
    ∃ σ : Equiv.Perm (Fin N), τ₁.trans σ.toEmbedding = τ₂ := by
  classical
  let e_img1 : Fin m ≃ Set.range τ₁ := Equiv.ofInjective τ₁ τ₁.injective
  let e_img2 : Fin m ≃ Set.range τ₂ := Equiv.ofInjective τ₂ τ₂.injective
  let e₁ : ↥(Set.range τ₁) ≃ ↥(Set.range τ₂) := e_img1.symm.trans e_img2
  have hcard : Fintype.card ↥(Set.range τ₁)ᶜ = Fintype.card ↥(Set.range τ₂)ᶜ := by
    have hs1 := Fintype.card_congr (Equiv.Set.sumCompl (Set.range τ₁))
    have hs2 := Fintype.card_congr (Equiv.Set.sumCompl (Set.range τ₂))
    simp only [Fintype.card_sum] at hs1 hs2
    have h1 : Fintype.card ↥(Set.range τ₁) = m := by simpa using (Fintype.card_congr e_img1).symm
    have h2 : Fintype.card ↥(Set.range τ₂) = m := by simpa using (Fintype.card_congr e_img2).symm
    omega
  let e₂ : ↥(Set.range τ₁)ᶜ ≃ ↥(Set.range τ₂)ᶜ := Fintype.equivOfCardEq hcard
  let σ : Equiv.Perm (Fin N) :=
    ((Equiv.Set.sumCompl (Set.range τ₁)).symm.trans (Equiv.sumCongr e₁ e₂)).trans
      (Equiv.Set.sumCompl (Set.range τ₂))
  refine ⟨σ, ?_⟩
  ext i
  have hmem : τ₁ i ∈ Set.range τ₁ := ⟨i, rfl⟩
  have hsum : (Equiv.Set.sumCompl (Set.range τ₁)).symm (τ₁ i) = Sum.inl ⟨τ₁ i, hmem⟩ :=
    (Equiv.Set.sumCompl (Set.range τ₁)).symm_apply_eq.mpr rfl
  have he1 : e₁ ⟨τ₁ i, hmem⟩ = ⟨τ₂ i, ⟨i, rfl⟩⟩ := by
    have hpre : e_img1.symm ⟨τ₁ i, hmem⟩ = i := e_img1.symm_apply_eq.mpr rfl
    simp only [e₁, Equiv.trans_apply, hpre, e_img2, Equiv.ofInjective_apply]
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, σ, Equiv.trans_apply,
    hsum, Equiv.sumCongr_apply, Sum.map_inl, he1, Equiv.Set.sumCompl_apply_inl]

/-- Nested permutation averages satisfy `permAvg k N (permAvg m k g) = permAvg m N g` whenever
`m ≤ k ≤ N`. -/
theorem permAvg_permAvg {m k N : ℕ} (hmk : m ≤ k) (hkN : k ≤ N)
    (g : (Fin m → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N (permAvg m k g) x = permAvg m N g x := by
  classical
  have hdesc_mk : Nat.descFactorial k m ≠ 0 := (Nat.descFactorial_pos.mpr hmk).ne'
  have hdesc_kN : Nat.descFactorial N k ≠ 0 := (Nat.descFactorial_pos.mpr hkN).ne'
  have hdesc_mN : Nat.descFactorial N m ≠ 0 := (Nat.descFactorial_pos.mpr (hmk.trans hkN)).ne'
  let Φ : (Fin k ↪ Fin N) × (Fin m ↪ Fin k) → (Fin m ↪ Fin N) := fun p ↦ p.2.trans p.1
  let fiber : (Fin m ↪ Fin N) → Finset ((Fin k ↪ Fin N) × (Fin m ↪ Fin k)) :=
    fun τ ↦ Finset.univ.filter (fun p ↦ Φ p = τ)
  have hfiber_card : ∀ τ₁ τ₂ : Fin m ↪ Fin N, (fiber τ₁).card = (fiber τ₂).card := by
    intro τ₁ τ₂
    obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding τ₁ τ₂
    refine Finset.card_bij (fun p _ ↦ (p.1.trans σ.toEmbedding, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hp ⊢
      refine DFunLike.ext _ _ fun i ↦ ?_
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      exact (congrArg σ (DFunLike.congr_fun hp i)).trans (DFunLike.congr_fun hσ i)
    · intro p₁ _ p₂ _ hp
      refine Prod.ext (DFunLike.ext _ _ fun i ↦ ?_) (Prod.mk.inj hp).2
      have h1 := congrArg (fun q : (Fin k ↪ Fin N) × (Fin m ↪ Fin k) ↦ σ.symm (q.1 i)) hp
      simpa [Function.Embedding.trans_apply] using h1
    · intro q hq
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hq
      refine ⟨(q.1.trans σ.symm.toEmbedding, q.2), ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Φ]
        refine DFunLike.ext _ _ fun i ↦ ?_
        have h1 : q.1 (q.2 i) = σ (τ₁ i) :=
          (DFunLike.congr_fun hq i).trans (DFunLike.congr_fun hσ i).symm
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        exact (congrArg σ.symm h1).trans (σ.symm_apply_apply (τ₁ i))
      · refine Prod.ext (DFunLike.ext _ _ fun i ↦ ?_) rfl
        simp [Function.Embedding.trans_apply]
  let τ₀ : Fin m ↪ Fin N := Fin.castLEEmb (hmk.trans hkN)
  let c : ℕ := (fiber τ₀).card
  have hcount : Nat.descFactorial N m * c = Nat.descFactorial N k * Nat.descFactorial k m := by
    calc Nat.descFactorial N m * c
        = ∑ τ : Fin m ↪ Fin N, (fiber τ).card := by
          simp [hfiber_card _ τ₀, c, Fintype.card_embedding_eq]
      _ = ∑ τ : Fin m ↪ Fin N, ∑ _ ∈ fiber τ, 1 := by simp
      _ = ∑ _ : (Fin k ↪ Fin N) × (Fin m ↪ Fin k), 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      _ = Nat.descFactorial N k * Nat.descFactorial k m := by simp [Fintype.card_embedding_eq]
  have hc_real : (c : ℝ) / ((Nat.descFactorial N k : ℝ) * (Nat.descFactorial k m : ℝ)) =
      ((Nat.descFactorial N m : ℕ) : ℝ)⁻¹ := by
    have hmN' : ((Nat.descFactorial N m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_mN
    have hkN' : ((Nat.descFactorial N k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_kN
    have hmk' : ((Nat.descFactorial k m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_mk
    field_simp [hmN', hkN', hmk']
    exact_mod_cast (mul_comm c _).trans hcount
  calc permAvg k N (permAvg m k g) x
      = ((Nat.descFactorial N k : ℝ) * (Nat.descFactorial k m : ℝ))⁻¹ *
          ∑ p : (Fin k ↪ Fin N) × (Fin m ↪ Fin k), g (x ∘ Φ p) := by
        simp only [permAvg_apply, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, mul_inv, mul_comm ((Nat.descFactorial N k : ℝ)⁻¹)]
        rfl
    _ = ((Nat.descFactorial N k : ℝ) * (Nat.descFactorial k m : ℝ))⁻¹ *
          ∑ τ : Fin m ↪ Fin N, (c : ℝ) * g (x ∘ τ) := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := Φ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hcong : ∑ p ∈ fiber τ, g (x ∘ Φ p) = ∑ _ ∈ fiber τ, g (x ∘ τ) :=
          Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        rw [hcong, Finset.sum_const, nsmul_eq_mul, hfiber_card τ τ₀]
    _ = ((c : ℝ) / ((Nat.descFactorial N k : ℝ) * (Nat.descFactorial k m : ℝ))) *
          ∑ τ : Fin m ↪ Fin N, g (x ∘ τ) := by
        rw [← Finset.mul_sum]; ring
    _ = permAvg m N g x := by rw [hc_real, permAvg_apply]

theorem permAvg_permAvg_two {k N : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N)
    (g : (Fin 2 → ℝ) → ℝ) (x : Fin N → ℝ) :
    permAvg k N (permAvg 2 k g) x = permAvg 2 N g x :=
  permAvg_permAvg hk hkN g x

end SymmPerm

/-! ## Vandermonde Kernel and Guarded `EReal` Energy Functional -/

section Energy

/-- The logarithmic Vandermonde pair kernel `U_{Vdm}(x, y) = (β / 4) * log ((x - y)^2)`. -/
def uVdm (β : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  (β / 4) * Real.log ((p 0 - p 1) ^ 2)

/-- Unapplied definitional equation for `uVdm`. -/
theorem uVdm_def :
    uVdm = fun (β : ℝ) (p : Fin 2 → ℝ) ↦ (β / 4) * Real.log ((p 0 - p 1) ^ 2) := by rfl

@[simp]
theorem uVdm_apply (β : ℝ) (p : Fin 2 → ℝ) :
    uVdm β p = (β / 4) * Real.log ((p 0 - p 1) ^ 2) := by rfl

theorem uVdm_symm (β x y : ℝ) : uVdm β ![y, x] = uVdm β ![x, y] := by
  simp only [uVdm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_sq_comm]

theorem uVdm_translate (β x y t : ℝ) :
    uVdm β ![x + t, y + t] = uVdm β ![x, y] := by
  simp only [uVdm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_add_right_eq_sub]

theorem uVdm_eq_half_log_abs {β : ℝ} {p : Fin 2 → ℝ} (_hp : p 0 ≠ p 1) :
    uVdm β p = (β / 2) * Real.log |p 0 - p 1| := by
  rw [uVdm_apply, ← sq_abs (p 0 - p 1), Real.log_pow]
  simp only [Nat.cast_ofNat]; ring

private theorem sq_sub_le_one_add_sq_mul (x y : ℝ) : (x - y) ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (1 + x * y)]

theorem uVdm_le_log_one_add_sq {β : ℝ} (hβ : 0 ≤ β) {p : Fin 2 → ℝ} (hp : p 0 ≠ p 1) :
    uVdm β p ≤ (β / 4) * Real.log (1 + p 0 ^ 2) + (β / 4) * Real.log (1 + p 1 ^ 2) := by
  have hpos : 0 < (p 0 - p 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hp)
  have h1 : 0 < 1 + p 0 ^ 2 := by positivity
  have h2 : 0 < 1 + p 1 ^ 2 := by positivity
  have hlog : Real.log ((p 0 - p 1) ^ 2) ≤ Real.log ((1 + p 0 ^ 2) * (1 + p 1 ^ 2)) :=
    Real.log_le_log hpos (sq_sub_le_one_add_sq_mul (p 0) (p 1))
  rw [Real.log_mul h1.ne' h2.ne'] at hlog
  rw [uVdm_apply]; nlinarith

theorem measurable_uVdm (β : ℝ) : Measurable (uVdm β) := by
  simp only [uVdm_def]
  exact measurable_const.mul (Real.measurable_log.comp
    (((measurable_pi_apply 0).sub (measurable_pi_apply 1)).pow_const 2))

/-- The diagonal collision set `{x : Fin k → ℝ | ∃ i ≠ j, x i = x j}` where Vandermonde
logarithms diverge. -/
def diagonalPairSet (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∃ i j : Fin k, i ≠ j ∧ x i = x j}

/-- Unapplied definitional equation for `diagonalPairSet`. -/
theorem diagonalPairSet_def (k : ℕ) :
    diagonalPairSet k = {x | ∃ i j : Fin k, i ≠ j ∧ x i = x j} := by rfl

@[simp]
theorem mem_diagonalPairSet_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ diagonalPairSet k ↔ ∃ i j : Fin k, i ≠ j ∧ x i = x j := by rfl

theorem not_mem_diagonalPairSet_iff_injective {k : ℕ} {x : Fin k → ℝ} :
    x ∉ diagonalPairSet k ↔ Function.Injective x := by
  simp only [mem_diagonalPairSet_iff, not_exists, not_and]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ h i j hne hij, fun h i j hij heq ↦ hij (h heq)⟩

theorem diagonalPairSet_eq_empty_of_lt_two {k : ℕ} (hk : k < 2) :
    diagonalPairSet k = ∅ := by
  ext x
  simp only [mem_diagonalPairSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i j; omega

theorem isClosed_diagonalPairSet (k : ℕ) : IsClosed (diagonalPairSet k) := by
  have heq : diagonalPairSet k =
      ⋃ (i : Fin k), ⋃ (j : Fin k), ⋃ (_ : i ≠ j), {x : Fin k → ℝ | x i = x j} := by
    ext x; simp [diagonalPairSet_def]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_eq (continuous_apply i) (continuous_apply j)

theorem measurableSet_diagonalPairSet (k : ℕ) : MeasurableSet (diagonalPairSet k) :=
  (isClosed_diagonalPairSet k).measurableSet

/-- The `EReal`-valued multi-trace energy integrand on `Fin k → ℝ`. On `diagonalPairSet k` (when
`2 ≤ k`), the integrand is explicitly `⊤` (`+∞`) rather than evaluating Mathlib's totalized
`Real.log 0 = 0`. -/
def energyIntegrand (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : EReal :=
  @ite EReal (2 ≤ k ∧ x ∈ diagonalPairSet k) (Classical.propDecidable _) ⊤
    ((U x - permAvg 2 k (uVdm β) x : ℝ) : EReal)

/-- Unapplied definitional equation for `energyIntegrand`. -/
theorem energyIntegrand_def :
    energyIntegrand = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) ↦
      @ite EReal (2 ≤ k ∧ x ∈ diagonalPairSet k) (Classical.propDecidable _) ⊤
        ((U x - permAvg 2 k (uVdm β) x : ℝ) : EReal) := by rfl

@[simp]
theorem energyIntegrand_apply (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    energyIntegrand β k U x =
      @ite EReal (2 ≤ k ∧ x ∈ diagonalPairSet k) (Classical.propDecidable _) ⊤
        ((U x - permAvg 2 k (uVdm β) x : ℝ) : EReal) := by rfl

theorem energyIntegrand_of_mem_diagonal {β : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (U : (Fin k → ℝ) → ℝ) {x : Fin k → ℝ} (hx : x ∈ diagonalPairSet k) :
    energyIntegrand β k U x = ⊤ := by
  rw [energyIntegrand_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hx⟩ h

theorem energyIntegrand_of_not_mem_diagonal {β : ℝ} {k : ℕ}
    (U : (Fin k → ℝ) → ℝ) {x : Fin k → ℝ} (hx : x ∉ diagonalPairSet k) :
    energyIntegrand β k U x = ((U x - permAvg 2 k (uVdm β) x : ℝ) : EReal) := by
  rw [energyIntegrand_apply]
  split_ifs with h
  · exact absurd h.2 hx
  · rfl

theorem energyIntegrand_ne_bot (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    energyIntegrand β k U x ≠ ⊥ := by
  rw [energyIntegrand_apply]
  split_ifs
  · intro h; cases h
  · exact EReal.coe_ne_bot _

theorem measurable_energyIntegrand {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) : Measurable (energyIntegrand β k U) := by
  classical
  have heq : energyIntegrand β k U =
      fun x ↦ if x ∈ {x : Fin k → ℝ | 2 ≤ k ∧ x ∈ diagonalPairSet k} then ⊤
        else ((U x - permAvg 2 k (uVdm β) x : ℝ) : EReal) := by
    ext x
    rw [energyIntegrand_apply]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> rfl
  have hS : MeasurableSet {x : Fin k → ℝ | 2 ≤ k ∧ x ∈ diagonalPairSet k} := by
    by_cases hk : 2 ≤ k
    · have hset : {x : Fin k → ℝ | 2 ≤ k ∧ x ∈ diagonalPairSet k} = diagonalPairSet k := by
        ext x; simp [hk]
      rw [hset]
      exact measurableSet_diagonalPairSet k
    · have hset : {x : Fin k → ℝ | 2 ≤ k ∧ x ∈ diagonalPairSet k} = ∅ := by
        ext x; simp [hk]
      rw [hset]
      exact MeasurableSet.empty
  rw [heq]
  exact Measurable.ite hS measurable_const
    (Measurable.coe_real_ereal (hU.sub (measurable_permAvg (measurable_uVdm β))))

/-- Key pointwise upper bound on the Vandermonde average off the diagonal. -/
theorem permAvg_uVdm_le_avg_log {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 2 ≤ k)
    {x : Fin k → ℝ} (hx : x ∉ diagonalPairSet k) :
    permAvg 2 k (uVdm β) x ≤
      (k : ℝ)⁻¹ * ∑ i : Fin k, (β / 2) * Real.log (1 + x i ^ 2) := by
  rw [permAvg_two_apply]
  have hinj : Function.Injective x := not_mem_diagonalPairSet_iff_injective.mp hx
  let f : Fin k → ℝ := fun i ↦ (β / 4) * Real.log (1 + x i ^ 2)
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2), uVdm β ![x p.1, x p.2] ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2), (f p.1 + f p.2) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hne : (![x p.1, x p.2] : Fin 2 → ℝ) 0 ≠ (![x p.1, x p.2] : Fin 2 → ℝ) 1 := by
      simpa using hinj.ne hpne
    simpa [f] using uVdm_le_log_one_add_sq hβ hne
  have hrow : ∀ i : Fin k, ∑ j : Fin k, (if i ≠ j then f i else 0) =
      ((k - 1 : ℕ) : ℝ) * f i := fun i ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun j : Fin k ↦ i ≠ j)).card = k - 1 := by
      rw [show Finset.univ.filter (fun j : Fin k ↦ i ≠ j) = Finset.univ.erase i by
        ext j; simp [ne_comm]]
      simp
    rw [hc]
  have hsplit :
      ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2), (f p.1 + f p.2) =
        2 * ((k - 1 : ℕ) : ℝ) * ∑ i : Fin k, f i := by
    have hite : ∀ (c : Prop) [Decidable c] (a b : ℝ),
        (if c then a + b else 0) = (if c then a else 0) + (if c then b else 0) :=
      fun c _ a b ↦ by split_ifs <;> ring
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [hite, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then f i else 0) =
        ((k - 1 : ℕ) : ℝ) * ∑ i : Fin k, f i := by
      simp_rw [hrow, ← Finset.mul_sum]
    have hs2 : ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then f j else 0) =
        ((k - 1 : ℕ) : ℝ) * ∑ j : Fin k, f j := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin k, ∑ i : Fin k, (if i ≠ j then f j else 0) =
          ((k - 1 : ℕ) : ℝ) * f j := fun j ↦ by
        simp_rw [ne_comm (b := j)]
        exact hrow j
      simp_rw [hcol, ← Finset.mul_sum]
    rw [hs1, hs2]; ring
  calc ((k * (k - 1) : ℕ) : ℝ)⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2), uVdm β ![x p.1, x p.2]
      ≤ ((k * (k - 1) : ℕ) : ℝ)⁻¹ * (2 * ((k - 1 : ℕ) : ℝ) * ∑ i : Fin k, f i) :=
        mul_le_mul_of_nonneg_left (hsum.trans_eq hsplit) (by positivity)
    _ = (k : ℝ)⁻¹ * ∑ i : Fin k, (β / 2) * Real.log (1 + x i ^ 2) := by
        have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hf2 : 2 * ∑ i : Fin k, f i = ∑ i : Fin k, (β / 2) * Real.log (1 + x i ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [f]; ring
        rw [Nat.cast_mul, mul_inv, mul_assoc ((k : ℝ)⁻¹)]
        congr 1
        rw [← mul_assoc (((k - 1 : ℕ) : ℝ)⁻¹), mul_comm (((k - 1 : ℕ) : ℝ)⁻¹),
          mul_assoc (2 : ℝ), mul_inv_cancel₀ hk1, mul_one, hf2]

/-- Pointwise lower bound on `U x - permAvg 2 k (uVdm β) x` off the diagonal in terms of a
single-variable minorant `u`. -/
theorem sub_permAvg_uVdm_ge {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 2 ≤ k)
    {U : (Fin k → ℝ) → ℝ} {u : ℝ → ℝ} (hUu : ∀ (i : Fin k) (x : Fin k → ℝ), u (x i) ≤ U x)
    {x : Fin k → ℝ} (hx : x ∉ diagonalPairSet k) :
    (k : ℝ)⁻¹ * ∑ i : Fin k, (u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) ≤
      U x - permAvg 2 k (uVdm β) x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hUavg : (k : ℝ)⁻¹ * ∑ i : Fin k, u (x i) ≤ U x := by
    calc (k : ℝ)⁻¹ * ∑ i : Fin k, u (x i)
        ≤ (k : ℝ)⁻¹ * ∑ _ : Fin k, U x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hUu i x) (by positivity)
      _ = U x := by simp [hk0]
  have hvdm := permAvg_uVdm_le_avg_log hβ hk hx
  rw [Finset.sum_sub_distrib, mul_sub]
  linarith

/-- A continuous coercivity minorant `u` with `u x - (max β 2 / 2) * log (1 + x^2) → ∞` is
globally bounded below after subtracting `(β / 2) * log (1 + x^2)`. -/
theorem exists_lower_bound_sub_log {β : ℝ} (_hβ : 0 ≤ β) {u : ℝ → ℝ} (hu : Continuous u)
    (htend : Tendsto (fun x : ℝ ↦ u x - (max β 2 / 2) * Real.log (1 + x ^ 2))
      (cocompact ℝ) atTop) :
    ∃ b : ℝ, ∀ x : ℝ, b ≤ u x - (β / 2) * Real.log (1 + x ^ 2) := by
  let h : ℝ → ℝ := fun x ↦ u x - (max β 2 / 2) * Real.log (1 + x ^ 2)
  have hc : Continuous h := hu.sub (continuous_const.mul (Continuous.log (by fun_prop)
    fun x ↦ by positivity))
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at htend
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp
    (htend.1.eventually (Filter.eventually_ge_atTop (h 0)))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (htend.2.eventually (Filter.eventually_ge_atTop (h 0)))
  let R : ℝ := max 0 (max (-R₁) R₂)
  have hR0 : 0 ≤ R := le_max_left _ _
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn (s := Set.Icc (-R) R) ⟨0, by linarith, hR0⟩ hc.continuousOn
  refine ⟨h x₀, fun x ↦ ?_⟩
  have hx_le : h x₀ ≤ h x := by
    by_cases hxI : x ∈ Set.Icc (-R) R
    · exact hx₀ hxI
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxI
      have h0x : h 0 ≤ h x := by
        rcases hxI with hlt | hgt
        · exact hR₁ x (by linarith [le_max_left (-R₁) R₂, le_max_right 0 (max (-R₁) R₂)])
        · exact hR₂ x (by linarith [le_max_right (-R₁) R₂, le_max_right 0 (max (-R₁) R₂)])
      exact (hx₀ ⟨by linarith, hR0⟩).trans h0x
  have hlog0 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by linarith [sq_nonneg x])
  have hmax : β / 2 ≤ max β 2 / 2 :=
    div_le_div_of_nonneg_right (le_max_left β 2) (by norm_num)
  have hprod : (β / 2) * Real.log (1 + x ^ 2) ≤ (max β 2 / 2) * Real.log (1 + x ^ 2) :=
    mul_le_mul_of_nonneg_right hmax hlog0
  have hle : h x ≤ u x - (β / 2) * Real.log (1 + x ^ 2) := by
    dsimp [h]; linarith
  exact hx_le.trans hle

/-- The `EReal`-valued multi-trace energy functional
`I(μ) = ∫_{ℝ^k} (U(x) - (Per_k U_{Vdm})(x)) dμ^{⊗ k}(x)`, defined via positive and negative
parts in `EReal`. -/
def multiTraceEnergy (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ)
    (μ : ProbabilityMeasure ℝ) : EReal :=
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)
  ((∫⁻ x, (energyIntegrand β k U x).toENNReal ∂μk : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk : ℝ≥0∞) : EReal)

/-- Unapplied definitional equation for `multiTraceEnergy`. -/
theorem multiTraceEnergy_def :
    multiTraceEnergy = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (μ : ProbabilityMeasure ℝ) ↦
      let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)
      ((∫⁻ x, (energyIntegrand β k U x).toENNReal ∂μk : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk : ℝ≥0∞) : EReal) := by
  rfl

@[simp]
theorem multiTraceEnergy_apply (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ)
    (μ : ProbabilityMeasure ℝ) :
    multiTraceEnergy β k U μ =
      ((∫⁻ x, (energyIntegrand β k U x).toENNReal
          ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-energyIntegrand β k U x).toENNReal
          ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) : ℝ≥0∞) : EReal) := by
  rfl

private theorem lintegral_neg_energyIntegrand_lt_top {β : ℝ} {k : ℕ}
    {U : (Fin k → ℝ) → ℝ} (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ∀ x, (b : EReal) ≤ energyIntegrand β k U x) :
    ∫⁻ x, (-energyIntegrand β k U x).toENNReal
        ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) < ⊤ := by
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)
  have hle : ∀ x, (-energyIntegrand β k U x).toENNReal ≤ ENNReal.ofReal (max (-b) 0) := by
    intro x
    have h1 : -energyIntegrand β k U x ≤ ((-b : ℝ) : EReal) := by
      simpa using EReal.neg_le_neg_iff.mpr (hb x)
    have h3 : ((-b : ℝ) : EReal).toENNReal = ENNReal.ofReal (-b) := by
      rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    exact (EReal.toENNReal_le_toENNReal h1).trans
      (h3 ▸ ENNReal.ofReal_le_ofReal (le_max_left _ _))
  calc ∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk
      ≤ ∫⁻ _, ENNReal.ofReal (max (-b) 0) ∂μk := lintegral_mono hle
    _ = ENNReal.ofReal (max (-b) 0) := by simp [μk]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- When `energyIntegrand β k U` is measurable and bounded below by a finite real constant `b`,
`multiTraceEnergy` equals the shifted `ℝ≥0∞`-valued Lebesgue integral plus `b`. -/
theorem multiTraceEnergy_eq_lintegral_sub {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ∀ x, (b : EReal) ≤ energyIntegrand β k U x) :
    multiTraceEnergy β k U μ =
      ((∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal
          ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) : ℝ≥0∞) : EReal) + (b : EReal) := by
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)
  have hf : Measurable (energyIntegrand β k U) := measurable_energyIntegrand hU
  have hneg_lt : ∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk < ⊤ :=
    lintegral_neg_energyIntegrand_lt_top μ hb
  have hm_pos : Measurable (fun x ↦ (energyIntegrand β k U x).toENNReal) := hf.ereal_toENNReal
  have hm_neg : Measurable (fun x ↦ (-energyIntegrand β k U x).toENNReal) := hf.neg.ereal_toENNReal
  have hm_sub : Measurable (fun x ↦ (energyIntegrand β k U x - (b : EReal)).toENNReal) :=
    (hf.sub_const _).ereal_toENNReal
  have hpt : ∀ x,
      (energyIntegrand β k U x - (b : EReal)).toENNReal + (-energyIntegrand β k U x).toENNReal +
          ENNReal.ofReal b =
        (energyIntegrand β k U x).toENNReal + ENNReal.ofReal (-b) := by
    intro x
    have hx_ne : energyIntegrand β k U x ≠ ⊥ := energyIntegrand_ne_bot β k U x
    induction hx : energyIntegrand β k U x using EReal.rec with
    | bot => exact absurd hx hx_ne
    | top => simp
    | coe r =>
        have hbr : b ≤ r := EReal.coe_le_coe_iff.mp (hx ▸ hb x)
        have hsub : ((r : EReal) - (b : EReal)).toENNReal = ENNReal.ofReal (r - b) := by
          rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        have hpos : (r : EReal).toENNReal = ENNReal.ofReal r := by
          rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        have hneg : (-(r : EReal)).toENNReal = ENNReal.ofReal (-r) := by
          rw [← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        rw [hsub, hpos, hneg]
        by_cases hb0 : 0 ≤ b
        · have hr0 : 0 ≤ r := hb0.trans hbr
          rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr0),
            ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hb0), add_zero,
            ← ENNReal.ofReal_add (sub_nonneg.mpr hbr) hb0, sub_add_cancel, add_zero]
        · have hb_neg : b ≤ 0 := le_of_not_ge hb0
          rw [ENNReal.ofReal_of_nonpos hb_neg, add_zero]
          by_cases hr0 : 0 ≤ r
          · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr0), add_zero,
              ← ENNReal.ofReal_add hr0 (neg_nonneg.mpr hb_neg), sub_eq_add_neg]
          · have hr_neg : r ≤ 0 := le_of_not_ge hr0
            rw [ENNReal.ofReal_of_nonpos hr_neg, zero_add,
              ← ENNReal.ofReal_add (sub_nonneg.mpr hbr) (neg_nonneg.mpr hr_neg)]
            congr 1; ring
  have hint_eq :
      (∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal ∂μk) +
          (∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk) + ENNReal.ofReal b =
        (∫⁻ x, (energyIntegrand β k U x).toENNReal ∂μk) + ENNReal.ofReal (-b) := by
    have hconst1 : ∫⁻ _, ENNReal.ofReal b ∂μk = ENNReal.ofReal b := by simp [μk]
    have hconst2 : ∫⁻ _, ENNReal.ofReal (-b) ∂μk = ENNReal.ofReal (-b) := by simp [μk]
    have hadd12 : ∫⁻ x, ((energyIntegrand β k U x - (b : EReal)).toENNReal +
        (-energyIntegrand β k U x).toENNReal) ∂μk =
        (∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal ∂μk) +
          (∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk) :=
      lintegral_add_left hm_sub _
    have hadd123 : ∫⁻ x, ((energyIntegrand β k U x - (b : EReal)).toENNReal +
        (-energyIntegrand β k U x).toENNReal + ENNReal.ofReal b) ∂μk =
        (∫⁻ x, ((energyIntegrand β k U x - (b : EReal)).toENNReal +
          (-energyIntegrand β k U x).toENNReal) ∂μk) + (∫⁻ _, ENNReal.ofReal b ∂μk) :=
      lintegral_add_left (hm_sub.add hm_neg) _
    calc (∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal ∂μk) +
            (∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk) + ENNReal.ofReal b
        = (∫⁻ x, ((energyIntegrand β k U x - (b : EReal)).toENNReal +
            (-energyIntegrand β k U x).toENNReal) ∂μk) + (∫⁻ _, ENNReal.ofReal b ∂μk) := by
          rw [hadd12, hconst1]
      _ = ∫⁻ x, ((energyIntegrand β k U x - (b : EReal)).toENNReal +
            (-energyIntegrand β k U x).toENNReal + ENNReal.ofReal b) ∂μk := hadd123.symm
      _ = ∫⁻ x, ((energyIntegrand β k U x).toENNReal + ENNReal.ofReal (-b)) ∂μk :=
          lintegral_congr hpt
      _ = (∫⁻ x, (energyIntegrand β k U x).toENNReal ∂μk) + ENNReal.ofReal (-b) := by
          rw [lintegral_add_left hm_pos, hconst2]
  rw [multiTraceEnergy_apply]
  set pL : ℝ≥0∞ := ∫⁻ x, (energyIntegrand β k U x).toENNReal ∂μk
  set qL : ℝ≥0∞ := ∫⁻ x, (-energyIntegrand β k U x).toENNReal ∂μk
  set sL : ℝ≥0∞ := ∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal ∂μk
  by_cases hp : pL = ⊤
  · have hs : sL = ⊤ := by
      by_contra hs_ne
      have hlt : sL + qL + ENNReal.ofReal b < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hs_ne, hneg_lt⟩,
          ENNReal.ofReal_lt_top⟩
      rw [hint_eq, hp, top_add] at hlt
      exact absurd hlt (not_lt_of_ge le_rfl)
    rw [hp, hs, EReal.coe_ennreal_top]
    have hq_top : (qL : EReal) ≠ ⊤ := by simp [hneg_lt.ne]
    rw [sub_eq_add_neg, EReal.top_add_of_ne_bot (by simpa using hq_top),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)]
  · have hq_ne : qL ≠ ⊤ := hneg_lt.ne
    have hs_lt : sL < ⊤ := by
      have h1 : sL ≤ pL + ENNReal.ofReal (-b) := by
        calc sL ≤ sL + qL + ENNReal.ofReal b := le_self_add.trans' le_self_add
          _ = pL + ENNReal.ofReal (-b) := hint_eq
      exact h1.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hp, ENNReal.ofReal_lt_top⟩)
    have hs_ne : sL ≠ ⊤ := hs_lt.ne
    have hr_eq : sL.toReal + qL.toReal + (ENNReal.ofReal b).toReal =
        pL.toReal + (ENNReal.ofReal (-b)).toReal := by
      have := congrArg ENNReal.toReal hint_eq
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs_ne, hq_ne⟩) ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hs_ne hq_ne, ENNReal.toReal_add hp ENNReal.ofReal_ne_top] at this
    have hE : ∀ z : ℝ≥0∞, z ≠ ⊤ → (z : EReal) = (z.toReal : EReal) := fun z hz ↦ by
      conv_lhs => rw [← ENNReal.ofReal_toReal hz]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hE pL hp, hE qL hq_ne, hE sL hs_ne, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    by_cases hb0 : 0 ≤ b
    · have hnb : (ENNReal.ofReal (-b)).toReal = 0 := by
        rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hb0), ENNReal.toReal_zero]
      rw [ENNReal.toReal_ofReal hb0, hnb] at hr_eq
      linarith
    · have hb_neg : b ≤ 0 := le_of_not_ge hb0
      have hb0' : (ENNReal.ofReal b).toReal = 0 := by
        rw [ENNReal.ofReal_of_nonpos hb_neg, ENNReal.toReal_zero]
      rw [hb0', ENNReal.toReal_ofReal (neg_nonneg.mpr hb_neg)] at hr_eq
      linarith

theorem le_multiTraceEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ∀ x, (b : EReal) ≤ energyIntegrand β k U x) :
    (b : EReal) ≤ multiTraceEnergy β k U μ := by
  rw [multiTraceEnergy_eq_lintegral_sub hU μ hb]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

theorem multiTraceEnergy_ne_bot {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ∀ x, (b : EReal) ≤ energyIntegrand β k U x) :
    multiTraceEnergy β k U μ ≠ ⊥ := by
  intro hbot
  have hle := le_multiTraceEnergy hU μ hb
  rw [hbot] at hle
  simp at hle

/-- If `2 ≤ k`, `energyIntegrand` is bounded below, and `μ^⊗k` assigns positive mass to the
diagonal, then `multiTraceEnergy β k U μ = ⊤`. -/
theorem multiTraceEnergy_eq_top_of_pos_measure_diagonal {β : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {U : (Fin k → ℝ) → ℝ} (hU : Measurable U) (μ : ProbabilityMeasure ℝ) {b : ℝ}
    (hb : ∀ x, (b : EReal) ≤ energyIntegrand β k U x)
    (hdiag : Measure.pi (fun _ : Fin k ↦ (μ : Measure ℝ)) (diagonalPairSet k) ≠ 0) :
    multiTraceEnergy β k U μ = ⊤ := by
  rw [multiTraceEnergy_eq_lintegral_sub hU μ hb]
  have hinf : ∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal
      ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) = ⊤ := by
    have hge : ∫⁻ _ in diagonalPairSet k, (⊤ : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) ≤
        ∫⁻ x, (energyIntegrand β k U x - (b : EReal)).toENNReal
          ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) := by
      refine le_trans ?_ (setLIntegral_le_lintegral (diagonalPairSet k) _)
      refine setLIntegral_mono' (measurableSet_diagonalPairSet k) fun x hx ↦ ?_
      rw [energyIntegrand_of_mem_diagonal hk U hx]
      simp
    have hdiag_top : ∫⁻ _ in diagonalPairSet k, (⊤ : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) = ⊤ := by
      rw [setLIntegral_const, ENNReal.top_mul hdiag]
    exact eq_top_iff.mpr (hdiag_top ▸ hge)
  rw [hinf]; simp

/-- When `(k < 2 ∨ μ^⊗k (diagonalPairSet k) = 0)` and `U - permAvg 2 k (uVdm β)` is
`μ^⊗k`-integrable, `multiTraceEnergy` equals the Bochner integral cast to `EReal`. -/
theorem multiTraceEnergy_eq_integral_sub {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (μ : ProbabilityMeasure ℝ)
    (hdiag : k < 2 ∨ Measure.pi (fun _ : Fin k ↦ (μ : Measure ℝ)) (diagonalPairSet k) = 0)
    (hint : Integrable (fun x ↦ U x - permAvg 2 k (uVdm β) x)
      (Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ))) :
    multiTraceEnergy β k U μ =
      ((∫ x, (U x - permAvg 2 k (uVdm β) x)
        ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) : ℝ) : EReal) := by
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)
  let g : (Fin k → ℝ) → ℝ := fun x ↦ U x - permAvg 2 k (uVdm β) x
  have hae : ∀ᵐ x ∂μk, energyIntegrand β k U x = (g x : EReal) := by
    rcases hdiag with hk | hd
    · exact Filter.Eventually.of_forall fun x ↦ by
        rw [energyIntegrand_apply]
        split_ifs with h
        · exact absurd h.1 (not_le.mpr hk)
        · rfl
    · have hcompl : ∀ᵐ x ∂μk, x ∉ diagonalPairSet k :=
        ae_iff.mpr (by simp only [not_not, Set.ofPred_mem_eq]; exact hd)
      exact hcompl.mono fun x hx ↦ energyIntegrand_of_not_mem_diagonal U hx
  have hpos_ae : (fun x ↦ (energyIntegrand β k U x).toENNReal) =ᵐ[μk]
      (fun x ↦ ENNReal.ofReal (g x)) := hae.mono fun x hx ↦ by
    dsimp only
    rw [hx, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  have hneg_ae : (fun x ↦ (-energyIntegrand β k U x).toENNReal) =ᵐ[μk]
      (fun x ↦ ENNReal.ofReal (-g x)) := hae.mono fun x hx ↦ by
    dsimp only
    rw [hx, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  rw [multiTraceEnergy_apply, lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae]
  have hpos_lt : ∫⁻ x, ENNReal.ofReal (g x) ∂μk ≠ ⊤ :=
    ((lintegral_mono fun x ↦ by
      dsimp only [g]
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hint.hasFiniteIntegral).ne
  have hneg_lt : ∫⁻ x, ENNReal.ofReal (-g x) ∂μk ≠ ⊤ :=
    ((lintegral_mono fun x ↦ by
      dsimp only [g]
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans_lt hint.hasFiniteIntegral).ne
  have hint_eq := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  have hE : ∀ z : ℝ≥0∞, z ≠ ⊤ → (z : EReal) = (z.toReal : EReal) := fun z hz ↦ by
    conv_lhs => rw [← ENNReal.ofReal_toReal hz]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hint_eq, EReal.coe_sub]
  dsimp only [g, μk]
  congr 1
  · exact hE _ hpos_lt
  · exact hE _ hneg_lt

/-- When `(k < 2 ∨ μ^⊗k (diagonalPairSet k) = 0)` and both `U` and `permAvg 2 k (uVdm β)` are
`μ^⊗k`-integrable, `multiTraceEnergy` splits as `∫ U - ∫ permAvg 2 k (uVdm β)`. -/
theorem multiTraceEnergy_eq_integral {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (μ : ProbabilityMeasure ℝ)
    (hdiag : k < 2 ∨ Measure.pi (fun _ : Fin k ↦ (μ : Measure ℝ)) (diagonalPairSet k) = 0)
    (hU : Integrable U (Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)))
    (hVdm : Integrable (permAvg 2 k (uVdm β)) (Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ))) :
    multiTraceEnergy β k U μ =
      ((∫ x, U x ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) -
        ∫ x, permAvg 2 k (uVdm β) x ∂(Measure.pi fun _ : Fin k ↦ (μ : Measure ℝ)) :
          ℝ) : EReal) := by
  rw [multiTraceEnergy_eq_integral_sub μ hdiag (hU.sub hVdm), integral_sub hU hVdm]

/-- The infimum of `multiTraceEnergy β k U` over all `ProbabilityMeasure ℝ`. -/
def minEnergy (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) : EReal :=
  sInf (Set.range (multiTraceEnergy β k U))

/-- Unapplied definitional equation for `minEnergy`. -/
theorem minEnergy_def :
    minEnergy = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) ↦
      sInf (Set.range (multiTraceEnergy β k U)) := by
  rfl

theorem minEnergy_le (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (μ : ProbabilityMeasure ℝ) :
    minEnergy β k U ≤ multiTraceEnergy β k U μ :=
  sInf_le ⟨μ, rfl⟩

theorem le_minEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ} {e : EReal}
    (he : ∀ μ : ProbabilityMeasure ℝ, e ≤ multiTraceEnergy β k U μ) :
    e ≤ minEnergy β k U :=
  le_sInf fun _ ⟨μ, hμ⟩ ↦ hμ ▸ he μ

theorem isMinimizer_iff_eq_minEnergy {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    {μ : ProbabilityMeasure ℝ} :
    (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) ↔
      multiTraceEnergy β k U μ = minEnergy β k U :=
  ⟨fun h ↦ le_antisymm (le_minEnergy h) (minEnergy_le β k U μ),
   fun h ν ↦ h ▸ minEnergy_le β k U ν⟩

end Energy

/-! ## Convex Interpolation of Probability Measures and Interaction Assumptions -/

section Assumptions

/-- Convex combination `(1 - t) • μ + t • ν` of two probability measures, clamped to `[0, 1]` so
it is unconditionally a `ProbabilityMeasure`. -/
def probMix {α : Type*} [MeasurableSpace α] (μ ν : ProbabilityMeasure α) (t : ℝ) :
    ProbabilityMeasure α :=
  let s : ℝ := max 0 (min 1 t)
  ⟨ENNReal.ofReal (1 - s) • (μ : Measure α) + ENNReal.ofReal s • (ν : Measure α), by
    refine ⟨?_⟩
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hs1) hs0]
    simp⟩

/-- Underlying measure equation for `probMix`. -/
theorem probMix_toMeasure {α : Type*} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) (t : ℝ) :
    (probMix μ ν t : Measure α) =
      ENNReal.ofReal (1 - max 0 (min 1 t)) • (μ : Measure α) +
        ENNReal.ofReal (max 0 (min 1 t)) • (ν : Measure α) := by
  rfl

theorem probMix_toMeasure_of_mem {α : Type*} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (probMix μ ν t : Measure α) =
      ENNReal.ofReal (1 - t) • (μ : Measure α) + ENNReal.ofReal t • (ν : Measure α) := by
  rw [probMix_toMeasure, min_eq_right ht.2, max_eq_right ht.1]

@[simp]
theorem probMix_zero {α : Type*} [MeasurableSpace α] (μ ν : ProbabilityMeasure α) :
    probMix μ ν 0 = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [probMix_toMeasure_of_mem μ ν ⟨le_rfl, zero_le_one⟩]
  simp

@[simp]
theorem probMix_one {α : Type*} [MeasurableSpace α] (μ ν : ProbabilityMeasure α) :
    probMix μ ν 1 = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [probMix_toMeasure_of_mem μ ν ⟨zero_le_one, le_rfl⟩]
  simp

theorem integral_probMix_of_mem {α : Type*} [MeasurableSpace α]
    (μ ν : ProbabilityMeasure α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {f : α → ℝ} (hfμ : Integrable f (μ : Measure α)) (hfν : Integrable f (ν : Measure α)) :
    ∫ x, f x ∂(probMix μ ν t : Measure α) =
      (1 - t) * ∫ x, f x ∂(μ : Measure α) + t * ∫ x, f x ∂(ν : Measure α) := by
  rw [probMix_toMeasure_of_mem μ ν ht, integral_add_measure
      (hfμ.smul_measure ENNReal.ofReal_lt_top.ne) (hfν.smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1]

/-- Standing interaction requirements (`ass:interaction_requirements`) for a multi-trace matrix
interaction `U : (Fin k → ℝ) → ℝ` with Dyson parameter `β`. Includes the explicit positivity and
arity bounds `0 < β` and `2 ≤ k` needed for existence and uniqueness of the equilibrium
measure. -/
structure MultiTraceInteractionAssumptions (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) where
  /-- Positivity of the Dyson repulsion exponent. -/
  β_pos : 0 < β
  /-- Minimum arity `k ≥ 2` so pairwise Vandermonde terms are nontrivial. -/
  k_ge_two : 2 ≤ k
  /-- Continuity of the multi-trace interaction `U`. -/
  continuous_U : Continuous U
  /-- Permutation invariance of `U` under permutations of its `k` arguments. -/
  perm_invariant : ∀ σ : Equiv.Perm (Fin k), ∀ x : Fin k → ℝ, U (x ∘ σ) = U x
  /-- Coercive single-variable minorant `u`. -/
  u : ℝ → ℝ
  /-- Continuity of the single-variable minorant `u`. -/
  continuous_u : Continuous u
  /-- Pointwise domination `u (x i) ≤ U x` for every coordinate `i`. -/
  U_ge_u : ∀ (i : Fin k) (x : Fin k → ℝ), u (x i) ≤ U x
  /-- Growth condition `u x - (max β 2 / 2) * log (1 + x^2) → ∞` as `|x| → ∞`. -/
  tendsto_u_sub_log :
    Tendsto (fun x : ℝ ↦ u x - (max β 2 / 2) * Real.log (1 + x ^ 2)) (cocompact ℝ) atTop
  /-- Candidate set `P_can` of probability measures containing all energy minimizers. -/
  candidateSet : Set (ProbabilityMeasure ℝ)
  /-- Every minimizer of `multiTraceEnergy β k U` lies in `candidateSet`. -/
  minimizer_mem_candidateSet :
    ∀ μ : ProbabilityMeasure ℝ,
      (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) →
      μ ∈ candidateSet
  /-- Convexity of `t ↦ ∫ U d((1 - t)μ + tν)^{⊗ k}` on `[0, 1]` for candidate measures with
  finite energy and integrable interpolations. -/
  convex_integral_U :
    ∀ μ ∈ candidateSet, ∀ ν ∈ candidateSet,
      multiTraceEnergy β k U μ < ⊤ →
      multiTraceEnergy β k U ν < ⊤ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Integrable U (Measure.pi fun _ : Fin k ↦ (probMix μ ν t : Measure ℝ))) →
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t ↦ ∫ x : Fin k → ℝ, U x
          ∂(Measure.pi fun _ : Fin k ↦ (probMix μ ν t : Measure ℝ)))

/-- Construct `MultiTraceInteractionAssumptions` from the coordinate-`0` inequality `u (x 0) ≤ U x`
using permutation invariance of `U`. -/
def MultiTraceInteractionAssumptions.mkOfZero {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (β_pos : 0 < β) (k_ge_two : 2 ≤ k) (continuous_U : Continuous U)
    (perm_invariant : ∀ σ : Equiv.Perm (Fin k), ∀ x : Fin k → ℝ, U (x ∘ σ) = U x)
    (u : ℝ → ℝ) (continuous_u : Continuous u)
    (U_ge_u_zero : ∀ x : Fin k → ℝ, u (x ⟨0, by omega⟩) ≤ U x)
    (tendsto_u_sub_log :
      Tendsto (fun x : ℝ ↦ u x - (max β 2 / 2) * Real.log (1 + x ^ 2)) (cocompact ℝ) atTop)
    (candidateSet : Set (ProbabilityMeasure ℝ))
    (minimizer_mem_candidateSet :
      ∀ μ : ProbabilityMeasure ℝ,
        (∀ ν : ProbabilityMeasure ℝ, multiTraceEnergy β k U μ ≤ multiTraceEnergy β k U ν) →
        μ ∈ candidateSet)
    (convex_integral_U :
      ∀ μ ∈ candidateSet, ∀ ν ∈ candidateSet,
        multiTraceEnergy β k U μ < ⊤ →
        multiTraceEnergy β k U ν < ⊤ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Integrable U (Measure.pi fun _ : Fin k ↦ (probMix μ ν t : Measure ℝ))) →
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
          (fun t ↦ ∫ x : Fin k → ℝ, U x
            ∂(Measure.pi fun _ : Fin k ↦ (probMix μ ν t : Measure ℝ)))) :
    MultiTraceInteractionAssumptions β k U :=
  { β_pos, k_ge_two, continuous_U, perm_invariant, u, continuous_u,
    U_ge_u := fun i x ↦ by
      have h0 : (x ∘ Equiv.swap ⟨0, by omega⟩ i) ⟨0, by omega⟩ = x i := by simp
      simpa [h0, perm_invariant (Equiv.swap ⟨0, by omega⟩ i) x] using
        U_ge_u_zero (x ∘ Equiv.swap ⟨0, by omega⟩ i),
    tendsto_u_sub_log, candidateSet, minimizer_mem_candidateSet, convex_integral_U }

theorem MultiTraceInteractionAssumptions.exists_lower_bound {β : ℝ} {k : ℕ}
    {U : (Fin k → ℝ) → ℝ} (h : MultiTraceInteractionAssumptions β k U) :
    ∃ b : ℝ, ∀ x : Fin k → ℝ, (b : EReal) ≤ energyIntegrand β k U x := by
  have hk_two := h.k_ge_two
  obtain ⟨b, hb⟩ := exists_lower_bound_sub_log h.β_pos.le h.continuous_u h.tendsto_u_sub_log
  refine ⟨b, fun x ↦ ?_⟩
  by_cases hx : x ∈ diagonalPairSet k
  · rw [energyIntegrand_of_mem_diagonal hk_two U hx]
    exact le_top
  · rw [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff]
    refine le_trans ?_ (sub_permAvg_uVdm_ge h.β_pos.le hk_two h.U_ge_u hx)
    have hsum : (k : ℝ) * b ≤ ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hb (x i)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc b = (k : ℝ)⁻¹ * ((k : ℝ) * b) := by field_simp [hk0]
      _ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (h.u (x i) - (β / 2) * Real.log (1 + x i ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)

end Assumptions

/-! ## Eigenvalue Ensemble, Tracial Observables, and Concentration Sets -/

section EigenvalueModel

/-- The multi-trace eigenvalue action off the diagonal:
`N ^ 2 * Sym_N U x - N * (N - 1) * Per_N U_{Vdm} x`. -/
def eigenvalueAction (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (N : ℝ) ^ 2 * symmAvg k N U x - (N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x

/-- Unapplied definitional equation for `eigenvalueAction`. -/
theorem eigenvalueAction_def :
    eigenvalueAction = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) ↦
      (N : ℝ) ^ 2 * symmAvg k N U x - (N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x := by
  rfl

@[simp]
theorem eigenvalueAction_apply (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    eigenvalueAction β k U N x =
      (N : ℝ) ^ 2 * symmAvg k N U x - (N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x := by
  rfl

theorem eigenvalueAction_eq_split (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ)
    (x : Fin N → ℝ) :
    eigenvalueAction β k U N x =
      (N : ℝ) * symmAvg k N U x +
        (N : ℝ) * ((N : ℝ) - 1) * (symmAvg k N U x - permAvg 2 N (uVdm β) x) := by
  rw [eigenvalueAction_apply]; ring

/-- The unnormalized eigenvalue density `exp (-N^2 * Sym_N U x) * ∏_{i ≠ j} |x_i - x_j|^(β / 2)`.
Writing the Vandermonde factor as `|x_i - x_j|^(β / 2)` guarantees it vanishes identically on the
diagonal when `0 < β`, avoiding `exp (Real.log 0) = 1` artifacts. -/
def eigenvalueWeight (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-(N : ℝ) ^ 2 * symmAvg k N U x) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), |x p.1 - x p.2| ^ (β / 2)

/-- Unapplied definitional equation for `eigenvalueWeight`. -/
theorem eigenvalueWeight_def :
    eigenvalueWeight = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) ↦
      Real.exp (-(N : ℝ) ^ 2 * symmAvg k N U x) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
          |x p.1 - x p.2| ^ (β / 2) := by
  rfl

@[simp]
theorem eigenvalueWeight_apply (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    eigenvalueWeight β k U N x =
      Real.exp (-(N : ℝ) ^ 2 * symmAvg k N U x) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
          |x p.1 - x p.2| ^ (β / 2) := by
  rfl

theorem eigenvalueWeight_nonneg (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    0 ≤ eigenvalueWeight β k U N x := by
  rw [eigenvalueWeight_apply]
  exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ by positivity)

theorem eigenvalueWeight_eq_zero_of_mem_diagonal {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (U : (Fin k → ℝ) → ℝ) (N : ℕ) {x : Fin N → ℝ} (hx : x ∈ diagonalPairSet N) :
    eigenvalueWeight β k U N x = 0 := by
  rw [eigenvalueWeight_apply]
  rcases mem_diagonalPairSet_iff.mp hx with ⟨i, j, hij, hxy⟩
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by simp [hij]
  have hzero : |x i - x j| ^ (β / 2) = 0 := by
    rw [hxy, sub_self, abs_zero, Real.zero_rpow (by linarith)]
  rw [Finset.prod_eq_zero hmem hzero, mul_zero]

theorem eigenvalueWeight_pos_of_not_mem_diagonal (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ)
    (N : ℕ) {x : Fin N → ℝ} (hx : x ∉ diagonalPairSet N) :
    0 < eigenvalueWeight β k U N x := by
  rw [eigenvalueWeight_apply]
  have hinj : Function.Injective x := not_mem_diagonalPairSet_iff_injective.mp hx
  refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun p hp ↦ ?_)
  exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_filter.mp hp).2))) _

theorem eigenvalueWeight_eq_exp_neg_action (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ)
    (N : ℕ) {x : Fin N → ℝ} (hx : x ∉ diagonalPairSet N) :
    eigenvalueWeight β k U N x = Real.exp (-eigenvalueAction β k U N x) := by
  rw [eigenvalueWeight_apply, eigenvalueAction_apply]
  have hinj : Function.Injective x := not_mem_diagonalPairSet_iff_injective.mp hx
  have hprod :
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2), |x p.1 - x p.2| ^ (β / 2) =
        Real.exp ((N : ℝ) * ((N : ℝ) - 1) * permAvg 2 N (uVdm β) x) := by
    have hfac : ∀ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        |x p.1 - x p.2| ^ (β / 2) = Real.exp (uVdm β ![x p.1, x p.2]) := fun p hp ↦ by
      have hne : x p.1 ≠ x p.2 := hinj.ne (Finset.mem_filter.mp hp).2
      rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)), uVdm_eq_half_log_abs hne]
      simp [mul_comm]
    rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, permAvg_two_apply]
    congr 1
    by_cases hN : N < 2
    · have hemp : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) = ∅ := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_not]; omega
      have hN01 : (N : ℝ) * ((N : ℝ) - 1) = 0 := by
        rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> norm_num
      rw [hemp, Finset.sum_empty, hN01, zero_mul]
    · have hN2 : 2 ≤ N := not_lt.mp hN
      have hmul : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hnz : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by
        have h1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : (N : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
          exact ne_of_gt (by linarith)
        exact mul_ne_zero h1 h2
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  rw [hprod, ← Real.exp_add]
  congr 1; ring

theorem continuous_eigenvalueWeight {β : ℝ} (hβ : 0 < β) {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Continuous U) (N : ℕ) : Continuous (eigenvalueWeight β k U N) := by
  simp only [eigenvalueWeight_def]
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_symmAvg hU))).mul
    (continuous_finsetProd _ fun p _ ↦ ?_)
  exact ((continuous_abs.comp ((continuous_apply p.1).sub (continuous_apply p.2))).rpow_const
    fun _ ↦ Or.inr (by linarith))

theorem measurable_eigenvalueWeight {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) (N : ℕ) : Measurable (eigenvalueWeight β k U N) := by
  simp only [eigenvalueWeight_def]
  refine (Real.measurable_exp.comp (measurable_const.mul (measurable_symmAvg hU))).mul
    (Finset.measurable_prod _ fun p _ ↦ ?_)
  exact (by fun_prop : Measurable fun x : Fin N → ℝ ↦ |x p.1 - x p.2|).pow_const _

/-- The partition function `Z_N ∈ ℝ≥0∞` of the eigenvalue ensemble on `ℝ^N`. -/
def eigenvaluePartition (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (eigenvalueWeight β k U N x)

/-- Unapplied definitional equation for `eigenvaluePartition`. -/
theorem eigenvaluePartition_def :
    eigenvaluePartition = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) ↦
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (eigenvalueWeight β k U N x) := by
  rfl

@[simp]
theorem eigenvaluePartition_apply (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ) :
    eigenvaluePartition β k U N =
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (eigenvalueWeight β k U N x) := by
  rfl

theorem eigenvaluePartition_eq_integral {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ} {N : ℕ}
    (hint : Integrable (eigenvalueWeight β k U N)) :
    (eigenvaluePartition β k U N).toReal = ∫ x : Fin N → ℝ, eigenvalueWeight β k U N x := by
  rw [eigenvaluePartition_apply,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      (eigenvalueWeight_nonneg β k U N)) hint.aestronglyMeasurable]

/-- The normalized probability measure of the eigenvalue ensemble when `0 < Z_N < ∞`. -/
def eigenvalueMeasure (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ)
    (hZ0 : eigenvaluePartition β k U N ≠ 0)
    (hZtop : eigenvaluePartition β k U N ≠ ⊤) : ProbabilityMeasure (Fin N → ℝ) :=
  ⟨(eigenvaluePartition β k U N)⁻¹ •
      volume.withDensity (fun x ↦ ENNReal.ofReal (eigenvalueWeight β k U N x)), by
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← eigenvaluePartition_apply]
    exact ENNReal.inv_mul_cancel hZ0 hZtop⟩

@[simp]
theorem eigenvalueMeasure_toMeasure (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (N : ℕ)
    (hZ0 : eigenvaluePartition β k U N ≠ 0) (hZtop : eigenvaluePartition β k U N ≠ ⊤) :
    (eigenvalueMeasure β k U N hZ0 hZtop : Measure (Fin N → ℝ)) =
      (eigenvaluePartition β k U N)⁻¹ •
        volume.withDensity (fun x ↦ ENNReal.ofReal (eigenvalueWeight β k U N x)) := by
  rfl

theorem integral_eigenvalueMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) (N : ℕ) (hZ0 : eigenvaluePartition β k U N ≠ 0)
    (hZtop : eigenvaluePartition β k U N ≠ ⊤) (F : (Fin N → ℝ) → ℝ) :
    ∫ x : Fin N → ℝ, F x ∂(eigenvalueMeasure β k U N hZ0 hZtop : Measure (Fin N → ℝ)) =
      (eigenvaluePartition β k U N).toReal⁻¹ *
        ∫ x : Fin N → ℝ, eigenvalueWeight β k U N x * F x := by
  rw [eigenvalueMeasure_toMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  congr 1
  have hm : Measurable (fun x ↦ ENNReal.ofReal (eigenvalueWeight β k U N x)) :=
    (measurable_eigenvalueWeight hU N).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (eigenvalueWeight_nonneg β k U N x)]

theorem lintegral_eigenvalueMeasure {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (hU : Measurable U) (N : ℕ) (hZ0 : eigenvaluePartition β k U N ≠ 0)
    (hZtop : eigenvaluePartition β k U N ≠ ⊤) {F : (Fin N → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x : Fin N → ℝ, F x ∂(eigenvalueMeasure β k U N hZ0 hZtop : Measure (Fin N → ℝ)) =
      (eigenvaluePartition β k U N)⁻¹ *
        ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (eigenvalueWeight β k U N x) * F x := by
  rw [eigenvalueMeasure_toMeasure, lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hm : Measurable (fun x ↦ ENNReal.ofReal (eigenvalueWeight β k U N x)) :=
    (measurable_eigenvalueWeight hU N).ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul volume hm hF

/-- A tracial observable `F_N(x) = f ((Sym_N f_1)(x), ..., (Sym_N f_n)(x))`. -/
def tracialObservable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (m : Fin n → ℕ)
    (constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  f (fun i ↦ symmAvg (m i) N (constituents i) x)

/-- Unapplied definitional equation for `tracialObservable`. -/
theorem tracialObservable_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (m : Fin n → ℕ) :
    tracialObservable f m =
      fun constituents N x ↦ f (fun i ↦ symmAvg (m i) N (constituents i) x) := by
  rfl

@[simp]
theorem tracialObservable_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (m : Fin n → ℕ)
    (constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    tracialObservable f m constituents N x = f (fun i ↦ symmAvg (m i) N (constituents i) x) := by
  rfl

theorem tracialObservable_eq_integral {n : ℕ} (f : (Fin n → ℝ) → ℝ) (m : Fin n → ℕ)
    (constituents : ∀ i : Fin n, (Fin (m i) → ℝ) → ℝ) {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    tracialObservable f m constituents N x =
      f (fun i ↦ ∫ y : Fin (m i) → ℝ, constituents i y
        ∂(Measure.pi fun _ : Fin (m i) ↦
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ))) := by
  rw [tracialObservable_apply]
  congr 1; ext i
  exact (integral_pi_empiricalMeasureOfFintype (m i) (constituents i) x).symm

/-- The concentration set `A_{N, η} = {x ∈ ℝ^N | (∀ i ≠ j, x_i ≠ x_j) ∧ Sym_N U x -
Per_N U_{Vdm} x ≤ E + η}`, with explicit off-diagonal guard. -/
def aSet (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (E η : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i j : Fin N, i ≠ j → x i ≠ x j) ∧
    symmAvg k N U x - permAvg 2 N (uVdm β) x ≤ E + η}

/-- Unapplied definitional equation for `aSet`. -/
theorem aSet_def :
    aSet = fun (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ) (E η : ℝ) (N : ℕ) ↦
      {x : Fin N → ℝ | (∀ i j : Fin N, i ≠ j → x i ≠ x j) ∧
        symmAvg k N U x - permAvg 2 N (uVdm β) x ≤ E + η} := by
  rfl

@[simp]
theorem mem_aSet_iff {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ} {E η : ℝ} {N : ℕ}
    {x : Fin N → ℝ} :
    x ∈ aSet β k U E η N ↔
      (∀ i j : Fin N, i ≠ j → x i ≠ x j) ∧
        symmAvg k N U x - permAvg 2 N (uVdm β) x ≤ E + η := by
  rfl

theorem aSet_subset_compl_diagonalPairSet (β : ℝ) (k : ℕ) (U : (Fin k → ℝ) → ℝ)
    (E η : ℝ) (N : ℕ) : aSet β k U E η N ⊆ (diagonalPairSet N)ᶜ := by
  intro x hx hdiag
  rcases mem_diagonalPairSet_iff.mp hdiag with ⟨i, j, hij, heq⟩
  exact (mem_aSet_iff.mp hx).1 i j hij heq

theorem aSet_mono {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ} {E₁ E₂ η₁ η₂ : ℝ} (N : ℕ)
    (h : E₁ + η₁ ≤ E₂ + η₂) : aSet β k U E₁ η₁ N ⊆ aSet β k U E₂ η₂ N := by
  intro x hx
  rcases mem_aSet_iff.mp hx with ⟨hdiff, hle⟩
  exact mem_aSet_iff.mpr ⟨hdiff, hle.trans h⟩

theorem measurableSet_aSet {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ} (hU : Measurable U)
    (E η : ℝ) (N : ℕ) : MeasurableSet (aSet β k U E η N) := by
  have heq : aSet β k U E η N = (diagonalPairSet N)ᶜ ∩
      {x : Fin N → ℝ | symmAvg k N U x - permAvg 2 N (uVdm β) x ≤ E + η} := by
    ext x; simp [mem_aSet_iff, mem_diagonalPairSet_iff]
  rw [heq]
  exact (measurableSet_diagonalPairSet N).compl.inter
    (measurableSet_le ((measurable_symmAvg hU).sub (measurable_permAvg (measurable_uVdm β)))
      measurable_const)

/-- The quartic fermionic `(0, 1)`-fuzzy interaction `U(x, y)` matching Equation
`eq:fermionic_eigenvalue_model` (`-a (∑ λ_i)^2 = -N^2 Sym_N (a x y)`), with coefficient `a` on
`x 0 * x 1`. -/
def fermionicInteraction (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) -
    (β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) + a * x 0 * x 1

/-- Unapplied definitional equation for `fermionicInteraction`. -/
theorem fermionicInteraction_def :
    fermionicInteraction = fun (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) ↦
      2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) -
        (β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) + a * x 0 * x 1 := by rfl

@[simp]
theorem fermionicInteraction_apply (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) :
    fermionicInteraction g4 g2 β2 m a x =
      2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) -
        (β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) + a * x 0 * x 1 := by rfl

theorem fermionicInteraction_perm_invariant (g4 g2 β2 m a : ℝ) (σ : Equiv.Perm (Fin 2))
    (x : Fin 2 → ℝ) :
    fermionicInteraction g4 g2 β2 m a (x ∘ σ) = fermionicInteraction g4 g2 β2 m a x := by
  simp only [fermionicInteraction_apply, Function.comp_apply]
  rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
    rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · rw [h0, h1]
  · rw [h0, h1, sub_sq_comm]; ring
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

theorem continuous_fermionicInteraction (g4 g2 β2 : ℝ) {m : ℝ} (hm : m ≠ 0) (a : ℝ) :
    Continuous (fermionicInteraction g4 g2 β2 m a) := by
  simp only [fermionicInteraction_def]
  have hlog : Continuous fun x : Fin 2 → ℝ ↦ Real.log (m ^ 2 + (x 0 - x 1) ^ 2) :=
    Continuous.log (by fun_prop) fun x ↦ by
      have := sq_pos_of_ne_zero hm; linarith [sq_nonneg (x 0 - x 1)]
  fun_prop

theorem measurable_fermionicInteraction (g4 g2 β2 m a : ℝ) :
    Measurable (fermionicInteraction g4 g2 β2 m a) := by
  simp only [fermionicInteraction_def]
  have hdiff : Measurable fun x : Fin 2 → ℝ ↦ m ^ 2 + (x 0 - x 1) ^ 2 := by fun_prop
  exact (((measurable_const.mul (hdiff.pow_const 2)).add (measurable_const.mul hdiff)).sub
      (measurable_const.mul (Real.measurable_log.comp hdiff))).add (by fun_prop)

theorem fermionicInteraction_translate (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    fermionicInteraction g4 g2 β2 m a (fun i ↦ x i + t) =
      fermionicInteraction g4 g2 β2 m a x + a * (x 0 + x 1) * t + a * t ^ 2 := by
  simp only [fermionicInteraction_apply, add_sub_add_right_eq_sub]; ring

/-- The literal expression displayed in Proposition `prop:our_model_satisfies_assumptions` of the
source paper, with `(a / 2) * x 0 * x 1` in place of `a * x 0 * x 1`. -/
def fermionicInteractionSourceLit (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) -
    (β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) + (a / 2) * x 0 * x 1

/-- Unapplied definitional equation for `fermionicInteractionSourceLit`. -/
theorem fermionicInteractionSourceLit_def :
    fermionicInteractionSourceLit = fun (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) ↦
      2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) -
        (β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) + (a / 2) * x 0 * x 1 := by rfl

@[simp]
theorem fermionicInteractionSourceLit_apply (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) :
    fermionicInteractionSourceLit g4 g2 β2 m a x =
      2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) -
        (β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) + (a / 2) * x 0 * x 1 := by rfl

theorem fermionicInteractionSourceLit_translate (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) (t : ℝ) :
    fermionicInteractionSourceLit g4 g2 β2 m a (fun i ↦ x i + t) =
      fermionicInteractionSourceLit g4 g2 β2 m a x + (a / 2) * (x 0 + x 1) * t +
        (a / 2) * t ^ 2 := by
  simp only [fermionicInteractionSourceLit_apply, add_sub_add_right_eq_sub]; ring

end EigenvalueModel

end Papers.arxiv_2405_05056
