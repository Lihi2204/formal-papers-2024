module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "On statistical independence
and density independence", arXiv:2411.02357 (v1), https://arxiv.org/abs/2411.02357v1. Original
paper copyright (c) 2024 Milan Paštéka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Multilinear Empirical Forms, Selective $\kappa$-Density, and $\kappa$-Independence

This module formalizes Sections 1 and 2 of Milan Paštéka, *"On statistical independence and
density independence"* (`arXiv:2411.02357v1`), under standard Lean axioms:

1. **Section 1 — Multilinear empirical forms and statistical independence**:
   The joint empirical average $\Delta_N(h_1, \dots, h_m)$ (`seqJointAvg`), the marginal
   empirical product $\delta_N(h_1, \dots, h_m)$ (`seqMarginalProd`), coordinatewise
   multilinearity, monotonicity on nonnegative tuples, the indicator-preimage intersection identity
   (Equation (4)), statistical independence (`IsStatisticallyIndependent`), compact-interval
   `ContinuousOn` characterizations, and reduction to strictly positive continuous observables for
   bounded sequence families.
2. **Section 2 — Selective $\kappa$-density, asymptotic density, uniform distribution, and
   $\mathcal{D}_\kappa$ algebra**:
   Selective $\kappa$-density (`HasKappaDensity`), $\kappa$-measurable subsets
   (`IsKappaMeasurableSet`), totalized $\kappa$-density (`kappaDensity`), equivalence at
   $\kappa = \mathrm{id}$ with `ProbabilityTheory.HasAsymptoticDensity`, Weyl's interval-density
   characterization of `Real.IsEquidistributedModOne` on $[0, 1)$, and the finite-additivity,
   monotonicity, complementation, difference, finite-set, and subsequence algebra of
   $\mathcal{D}_\kappa$.
3. **Section 2 — $\kappa$-measurable sequences, $\kappa$-distribution functions, Helly selection,
   and $\kappa$-independence**:
   $\kappa$-measurable real sequences (`IsKappaMeasurableSeq`), $\kappa$-distribution functions
   (`kappaDistFun`), Helly's selection principle extracting a common strictly increasing
   subsequence $\kappa$ making finitely many sequences $\kappa$-measurable
   (`exists_strictMono_subseq_isKappaMeasurableSeq`,
   `exists_strictMono_isKappaMeasurableSeq`), and $\kappa$-independence in global
   `Set.Iio` form (`IsKappaIndependent`) and compact-interval `Set.Ico` form
   (`IsKappaIndependentOn`), together with endpoint counterexamples.

## Main declarations

- `seqJointAvg`, `seqMarginalProd`, `IsStatisticallyIndependent`,
  `isStatisticallyIndependent_iff_continuousOn_Icc`,
  `isStatisticallyIndependent_iff_continuousOn_Icc_of_ge_one`,
  `tendsto_seqJointAvg_sub_seqMarginalProd_of_sub_const`,
  `isStatisticallyIndependent_of_pos_continuous`: multilinear forms $\Delta_N$ and $\delta_N$,
  multilinearity, monotonicity, indicator intersection, and statistical independence reductions.
- `HasKappaDensity`, `IsKappaMeasurableSet`, `kappaDensity`,
  `hasKappaDensity_id_iff_hasAsymptoticDensity`,
  `isEquidistributedModOne_iff_hasKappaDensity_id_Ico`,
  `not_exists_forall_Icc_hasKappaDensity_id_one`: selective $\kappa$-density, natural-density
  bridge, repaired Weyl equidistribution criterion, and unit-density counterexample.
- `IsKappaMeasurableSeq`, `kappaDistFun`,
  `exists_strictMono_subseq_isKappaMeasurableSeq`,
  `exists_strictMono_isKappaMeasurableSeq`, `IsKappaIndependent`,
  `IsKappaIndependentOn`, `isKappaIndependentOn_iff_isKappaIndependent`,
  `not_hasKappaDensity_Ioo_const_left_endpoint`: $\kappa$-distribution functions, Helly
  selection for sequence tuples, and $\kappa$-independence.

## Source correspondence

In `main.tex` (`arXiv:2411.02357v1`):
- Section 1, Equations `\label{statind}`, `\label{delta}`:
  `seqJointAvg`, `seqMarginalProd`, `seqJointAvg_mono`, `seqMarginalProd_mono`,
  `seqJointAvg_indicator_eq`, `seqJointAvg_indicator_Ico_eq`,
  `IsStatisticallyIndependent`, `isStatisticallyIndependent_iff_continuousOn_Icc`,
  `isStatisticallyIndependent_of_pos_continuous`.
- Section 2, selective density and uniform distribution: `HasKappaDensity`,
  `IsKappaMeasurableSet`, `kappaDensity`,
  `hasKappaDensity_id_iff_hasAsymptoticDensity`,
  `isEquidistributedModOne_iff_hasKappaDensity_id_Ico`,
  `not_exists_forall_Icc_hasKappaDensity_id_one`.
- Section 2, $\kappa$-measurable sequences, Helly selection, and Equation `\label{kappai}`:
  `IsKappaMeasurableSeq`, `kappaDistFun`,
  `exists_strictMono_subseq_isKappaMeasurableSeq`,
  `exists_strictMono_isKappaMeasurableSeq`, `IsKappaIndependent`,
  `IsKappaIndependentOn`, `isKappaIndependentOn_iff_isKappaIndependent`,
  `not_hasKappaDensity_Ioo_const_left_endpoint`.

## Formalization Notes

1. **Uniform distribution modulo $1$ interval density**: Section 2 writes $d(v^{-1}(I)) = 1$ for
   every subinterval $I \subseteq [0, 1]$, which is impossible for disjoint subintervals
   (`not_exists_forall_Icc_hasKappaDensity_id_one`); the intended Weyl criterion sets the
   asymptotic density equal to the interval length $|I|$ on $[0, 1)$
   (`isEquidistributedModOne_iff_hasKappaDensity_id_Ico`).
2. **Left-open vs. left-closed intervals in $\kappa$-independence**: Section 2 alternates between
   $v_i^{-1}((a, x_i))$ in prose and $v_i^{-1}([a, x_i))$ in Equation `\label{kappai}`; when $v_i$
   attains the lower bound $a$, open intervals $(a, x_i)$ miss the mass at $a$ whereas $[a, x_i)$
   matches $F_i(x_i) = d_\kappa(v_i^{-1}((-\infty, x_i)))$
   (`not_hasKappaDensity_Ioo_const_left_endpoint`,
   `IsKappaIndependent.isKappaIndependentOn`). For the converse reduction from
   `Set.Ico a (x i)` to `Set.Iio (x i)`, $b$ must strictly exceed $\sup_{n \ge 1} v_i(n)$ so
   continuity of $F_i$ is automatic above $c < b$
   (`isKappaIndependentOn_iff_isKappaIndependent`).
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2411_02357

/-! ### Section 1: Multilinear Empirical Forms and Statistical Independence -/

/-- Joint empirical average
$\Delta_N(h_1, \dots, h_m) = N^{-1} \sum_{n=1}^N \prod_{i=1}^m h_i(v_i(n))$ for an $m$-tuple of
sequences $v : \mathrm{Fin}\, m \to \mathbb{N} \to \mathbb{R}$ and observables
$h : \mathrm{Fin}\, m \to \mathbb{R} \to \mathbb{R}$ ($0$ at $N = 0$). -/
noncomputable def seqJointAvg {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin m, h i (v i n)

/-- Marginal empirical product $\delta_N(h_1, \dots, h_m) = \prod_{i=1}^m \bigl(N^{-1} \sum_{n=1}^N
h_i(v_i(n))\bigr)$ for an $m$-tuple of sequences $v$ and observables $h$. -/
noncomputable def seqMarginalProd {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (N : ℕ) : ℝ :=
  ∏ i : Fin m, ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, h i (v i n))

/-- Definitional unfolding of `Real.seqJointAvg`. -/
theorem seqJointAvg_def {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (N : ℕ) :
    seqJointAvg v h N = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin m, h i (v i n) :=
  rfl

/-- Definitional unfolding of `Real.seqMarginalProd`. -/
theorem seqMarginalProd_def {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (N : ℕ) :
    seqMarginalProd v h N = ∏ i : Fin m, ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, h i (v i n)) :=
  rfl

@[simp, grind =]
theorem seqJointAvg_zero {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) :
    seqJointAvg v h 0 = 0 := by
  simp [seqJointAvg_def]

/-- For $m > 0$, `Real.seqMarginalProd` vanishes at $N = 0$. -/
@[simp, grind =]
theorem seqMarginalProd_zero_of_pos {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ → ℝ)
    (h : Fin m → ℝ → ℝ) : seqMarginalProd v h 0 = 0 := by
  rw [seqMarginalProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp)

/-- On constant observables $h_i(x) = c_i$, `Real.seqJointAvg` equals $\prod_i c_i$ for
$N \ge 1$. -/
theorem seqJointAvg_const {m : ℕ} (v : Fin m → ℕ → ℝ) (c : Fin m → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    seqJointAvg v (fun i _ ↦ c i) N = ∏ i : Fin m, c i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [seqJointAvg_def, Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- On constant observables $h_i(x) = c_i$, `Real.seqMarginalProd` equals $\prod_i c_i$ for
$N \ge 1$. -/
theorem seqMarginalProd_const {m : ℕ} (v : Fin m → ℕ → ℝ) (c : Fin m → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    seqMarginalProd v (fun i _ ↦ c i) N = ∏ i : Fin m, c i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [seqMarginalProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN0, one_mul]

/-- Pointwise congruence of `Real.seqJointAvg` on values attained at indices
$n \in \{1, \dots, N\}$. -/
theorem seqJointAvg_congr {m : ℕ} {v : Fin m → ℕ → ℝ} {f g : Fin m → ℝ → ℝ} {N : ℕ}
    (hfg : ∀ i, ∀ n ∈ Finset.Icc 1 N, f i (v i n) = g i (v i n)) :
    seqJointAvg v f N = seqJointAvg v g N := by
  rw [seqJointAvg_def, seqJointAvg_def]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ Finset.prod_congr rfl fun i _ ↦ hfg i n hn

/-- Pointwise congruence of `Real.seqMarginalProd` on values attained at indices
$n \in \{1, \dots, N\}$. -/
theorem seqMarginalProd_congr {m : ℕ} {v : Fin m → ℕ → ℝ} {f g : Fin m → ℝ → ℝ} {N : ℕ}
    (hfg : ∀ i, ∀ n ∈ Finset.Icc 1 N, f i (v i n) = g i (v i n)) :
    seqMarginalProd v f N = seqMarginalProd v g N := by
  rw [seqMarginalProd_def, seqMarginalProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ hfg i n hn

private lemma prod_update_apply {m : ℕ} (F : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    (∏ j : Fin m, Function.update F i x j) = x * ∏ j ∈ Finset.univ.erase i, F j := by
  rw [← Finset.mul_prod_erase Finset.univ (Function.update F i x) (Finset.mem_univ i),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) x F

/-- Coordinatewise additivity of `Real.seqJointAvg`. -/
theorem seqJointAvg_update_add {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (i : Fin m)
    (f g : ℝ → ℝ) (N : ℕ) :
    seqJointAvg v (Function.update h i (fun x ↦ f x + g x)) N =
      seqJointAvg v (Function.update h i f) N + seqJointAvg v (Function.update h i g) N := by
  simp only [seqJointAvg_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 := prod_update_apply (fun j ↦ h j (v j n)) i (f (v i n) + g (v i n))
  have h2 := prod_update_apply (fun j ↦ h j (v j n)) i (f (v i n))
  have h3 := prod_update_apply (fun j ↦ h j (v j n)) i (g (v i n))
  have heq1 : (∏ j : Fin m, Function.update h i (fun x ↦ f x + g x) j (v j n)) =
      ∏ j : Fin m, Function.update (fun j ↦ h j (v j n)) i (f (v i n) + g (v i n)) j :=
    Finset.prod_congr rfl fun j _ ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have heq2 : (∏ j : Fin m, Function.update h i f j (v j n)) =
      ∏ j : Fin m, Function.update (fun j ↦ h j (v j n)) i (f (v i n)) j :=
    Finset.prod_congr rfl fun j _ ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have heq3 : (∏ j : Fin m, Function.update h i g j (v j n)) =
      ∏ j : Fin m, Function.update (fun j ↦ h j (v j n)) i (g (v i n)) j :=
    Finset.prod_congr rfl fun j _ ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [heq1, heq2, heq3, h1, h2, h3, add_mul]

/-- Coordinatewise scalar homogeneity of `Real.seqJointAvg`. -/
theorem seqJointAvg_update_const_mul {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (i : Fin m)
    (c : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    seqJointAvg v (Function.update h i (fun x ↦ c * f x)) N =
      c * seqJointAvg v (Function.update h i f) N := by
  have hsum : (∑ n ∈ Finset.Icc 1 N, ∏ j : Fin m, Function.update h i (fun x ↦ c * f x) j (v j n)) =
      c * ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin m, Function.update h i f j (v j n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heq1 : (∏ j : Fin m, Function.update h i (fun x ↦ c * f x) j (v j n)) =
        ∏ j : Fin m, Function.update (fun j ↦ h j (v j n)) i (c * f (v i n)) j :=
      Finset.prod_congr rfl fun j _ ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have heq2 : (∏ j : Fin m, Function.update h i f j (v j n)) =
        ∏ j : Fin m, Function.update (fun j ↦ h j (v j n)) i (f (v i n)) j :=
      Finset.prod_congr rfl fun j _ ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    rw [heq1, heq2, prod_update_apply, prod_update_apply, mul_assoc]
  rw [seqJointAvg_def, seqJointAvg_def, hsum, mul_left_comm]

/-- Coordinatewise subtraction linearity of `Real.seqJointAvg`. -/
theorem seqJointAvg_update_sub {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (i : Fin m)
    (f g : ℝ → ℝ) (N : ℕ) :
    seqJointAvg v (Function.update h i (fun x ↦ f x - g x)) N =
      seqJointAvg v (Function.update h i f) N - seqJointAvg v (Function.update h i g) N := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := funext fun x ↦ by ring
  rw [hsub, seqJointAvg_update_add, seqJointAvg_update_const_mul]
  ring

/-- Coordinatewise finite-sum linearity of `Real.seqJointAvg`. -/
theorem seqJointAvg_update_sum {m : ℕ} {ι : Type*} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ)
    (i : Fin m) (s : Finset ι) (f : ι → ℝ → ℝ) (N : ℕ) :
    seqJointAvg v (Function.update h i (fun x ↦ ∑ a ∈ s, f a x)) N =
      ∑ a ∈ s, seqJointAvg v (Function.update h i (f a)) N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := seqJointAvg_update_const_mul v h i 0 (fun _ ↦ 0) N
    simpa only [Finset.sum_empty, zero_mul] using h0
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, seqJointAvg_update_add, ih, Finset.sum_insert ha]

/-- Coordinatewise additivity of `Real.seqMarginalProd`. -/
theorem seqMarginalProd_update_add {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (i : Fin m)
    (f g : ℝ → ℝ) (N : ℕ) :
    seqMarginalProd v (Function.update h i (fun x ↦ f x + g x)) N =
      seqMarginalProd v (Function.update h i f) N +
        seqMarginalProd v (Function.update h i g) N := by
  simp only [seqMarginalProd_def]
  let avg : (Fin m → ℝ → ℝ) → Fin m → ℝ :=
    fun k j ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, k j (v j n)
  let af : ℝ := avg (Function.update h i f) i
  let ag : ℝ := avg (Function.update h i g) i
  have h1 : avg (Function.update h i (fun x ↦ f x + g x)) =
      Function.update (avg h) i (af + ag) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [avg, af, ag, Finset.sum_add_distrib, mul_add]
    · simp [avg, hj]
  have h2 : avg (Function.update h i f) = Function.update (avg h) i af := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [avg, af, *]
  have h3 : avg (Function.update h i g) = Function.update (avg h) i ag := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [avg, ag, *]
  change (∏ j, avg (Function.update h i (fun x ↦ f x + g x)) j) =
    (∏ j, avg (Function.update h i f) j) + ∏ j, avg (Function.update h i g) j
  rw [h1, h2, h3, prod_update_apply, prod_update_apply, prod_update_apply, add_mul]

/-- Coordinatewise scalar homogeneity of `Real.seqMarginalProd`. -/
theorem seqMarginalProd_update_const_mul {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (i : Fin m)
    (c : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    seqMarginalProd v (Function.update h i (fun x ↦ c * f x)) N =
      c * seqMarginalProd v (Function.update h i f) N := by
  simp only [seqMarginalProd_def]
  let avg : (Fin m → ℝ → ℝ) → Fin m → ℝ :=
    fun k j ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, k j (v j n)
  let af : ℝ := avg (Function.update h i f) i
  have h1 : avg (Function.update h i (fun x ↦ c * f x)) =
      Function.update (avg h) i (c * af) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [avg, af, Function.update_self, ← Finset.mul_sum, mul_left_comm]
    · simp [avg, hj]
  have h2 : avg (Function.update h i f) = Function.update (avg h) i af := by
    ext j; rcases eq_or_ne j i with rfl | hj <;> simp [avg, af, *]
  change (∏ j, avg (Function.update h i (fun x ↦ c * f x)) j) =
    c * ∏ j, avg (Function.update h i f) j
  rw [h1, h2, prod_update_apply, prod_update_apply, mul_assoc]

/-- Coordinatewise subtraction linearity of `Real.seqMarginalProd`. -/
theorem seqMarginalProd_update_sub {m : ℕ} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ) (i : Fin m)
    (f g : ℝ → ℝ) (N : ℕ) :
    seqMarginalProd v (Function.update h i (fun x ↦ f x - g x)) N =
      seqMarginalProd v (Function.update h i f) N -
        seqMarginalProd v (Function.update h i g) N := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := funext fun x ↦ by ring
  rw [hsub, seqMarginalProd_update_add, seqMarginalProd_update_const_mul]
  ring

/-- Coordinatewise finite-sum linearity of `Real.seqMarginalProd`. -/
theorem seqMarginalProd_update_sum {m : ℕ} {ι : Type*} (v : Fin m → ℕ → ℝ) (h : Fin m → ℝ → ℝ)
    (i : Fin m) (s : Finset ι) (f : ι → ℝ → ℝ) (N : ℕ) :
    seqMarginalProd v (Function.update h i (fun x ↦ ∑ a ∈ s, f a x)) N =
      ∑ a ∈ s, seqMarginalProd v (Function.update h i (f a)) N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := seqMarginalProd_update_const_mul v h i 0 (fun _ ↦ 0) N
    simpa only [Finset.sum_empty, zero_mul] using h0
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun, seqMarginalProd_update_add, ih, Finset.sum_insert ha]

/-- Nonnegativity of `Real.seqJointAvg` when each $f_i(v_i(n)) \ge 0$ on $\{1, \dots, N\}$. -/
theorem seqJointAvg_nonneg {m : ℕ} {v : Fin m → ℕ → ℝ} {f : Fin m → ℝ → ℝ} {N : ℕ}
    (hf : ∀ i, ∀ n ∈ Finset.Icc 1 N, 0 ≤ f i (v i n)) :
    0 ≤ seqJointAvg v f N := by
  rw [seqJointAvg_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n hn ↦ Finset.prod_nonneg fun i _ ↦ hf i n hn)

/-- Nonnegativity of `Real.seqMarginalProd` when each $f_i(v_i(n)) \ge 0$ on $\{1, \dots, N\}$. -/
theorem seqMarginalProd_nonneg {m : ℕ} {v : Fin m → ℕ → ℝ} {f : Fin m → ℝ → ℝ} {N : ℕ}
    (hf : ∀ i, ∀ n ∈ Finset.Icc 1 N, 0 ≤ f i (v i n)) :
    0 ≤ seqMarginalProd v f N := by
  rw [seqMarginalProd_def]
  exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n hn ↦ hf i n hn)

/-- Monotonicity of `Real.seqJointAvg` on nonnegative observable tuples: if
$0 \le f_i(v_i(n)) \le g_i(v_i(n))$ for all $i$ and $n \in \{1, \dots, N\}$, then
$\Delta_N(f) \le \Delta_N(g)$. -/
theorem seqJointAvg_mono {m : ℕ} {v : Fin m → ℕ → ℝ} {f g : Fin m → ℝ → ℝ} {N : ℕ}
    (hfg : ∀ i, ∀ n ∈ Finset.Icc 1 N, 0 ≤ f i (v i n) ∧ f i (v i n) ≤ g i (v i n)) :
    seqJointAvg v f N ≤ seqJointAvg v g N := by
  rw [seqJointAvg_def, seqJointAvg_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact Finset.prod_le_prod₀ (fun i _ ↦ (hfg i n hn).1) (fun i _ ↦ (hfg i n hn).2)

/-- Monotonicity of `Real.seqMarginalProd` on nonnegative observable tuples: if
$0 \le f_i(v_i(n)) \le g_i(v_i(n))$ for all $i$ and $n \in \{1, \dots, N\}$, then
$\delta_N(f) \le \delta_N(g)$. -/
theorem seqMarginalProd_mono {m : ℕ} {v : Fin m → ℕ → ℝ} {f g : Fin m → ℝ → ℝ} {N : ℕ}
    (hfg : ∀ i, ∀ n ∈ Finset.Icc 1 N, 0 ≤ f i (v i n) ∧ f i (v i n) ≤ g i (v i n)) :
    seqMarginalProd v f N ≤ seqMarginalProd v g N := by
  rw [seqMarginalProd_def, seqMarginalProd_def]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun n hn ↦ (hfg i n hn).1)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ (hfg i n hn).2)
      (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Indicator-preimage intersection identity for `Real.seqJointAvg`:
$\Delta_N(\mathbf{1}_{I_1}, \dots, \mathbf{1}_{I_m}) = N^{-1} \sum_{n=1}^N
\mathbf{1}_{\bigcap_i v_i^{-1}(I_i)}(n)$. -/
theorem seqJointAvg_indicator_eq {m : ℕ} (v : Fin m → ℕ → ℝ) (I : Fin m → Set ℝ) (N : ℕ) :
    seqJointAvg v (fun i ↦ (I i).indicator 1) N =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (⋂ i : Fin m, (v i) ⁻¹' I i).indicator (1 : ℕ → ℝ) n := by
  rw [seqJointAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ ⋂ i : Fin m, (v i) ⁻¹' I i
  · rw [Set.indicator_of_mem hn, Pi.one_apply]
    exact Finset.prod_eq_one fun i _ ↦ by
      have hi : v i n ∈ I i := Set.mem_iInter.mp hn i
      simp [hi]
  · rw [Set.indicator_of_notMem hn]
    rw [Set.mem_iInter] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hni : v i n ∉ I i := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hni])

/-- Specialization of `Real.seqJointAvg_indicator_eq` to half-open intervals
$I_i = [a, x_i)$. -/
theorem seqJointAvg_indicator_Ico_eq {m : ℕ} (v : Fin m → ℕ → ℝ) (a : ℝ) (x : Fin m → ℝ)
    (N : ℕ) :
    seqJointAvg v (fun i ↦ (Set.Ico a (x i)).indicator 1) N =
      (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          (⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (x i)).indicator (1 : ℕ → ℝ) n :=
  seqJointAvg_indicator_eq v (fun i ↦ Set.Ico a (x i)) N

/-- Statistical independence of an $m$-tuple of real sequences $v_1, \dots, v_m$: for every tuple
of continuous functions $f_1, \dots, f_m : \mathbb{R} \to \mathbb{R}$,
$\lim_{N \to \infty} \bigl(\Delta_N(f_1, \dots, f_m) - \delta_N(f_1, \dots, f_m)\bigr) = 0$. -/
def IsStatisticallyIndependent {m : ℕ} (v : Fin m → ℕ → ℝ) : Prop :=
  ∀ f : Fin m → ℝ → ℝ, (∀ i, Continuous (f i)) →
    Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Real.IsStatisticallyIndependent`. -/
theorem isStatisticallyIndependent_def {m : ℕ} (v : Fin m → ℕ → ℝ) :
    IsStatisticallyIndependent v =
      (∀ f : Fin m → ℝ → ℝ, (∀ i, Continuous (f i)) →
        Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N)
          Filter.atTop (nhds 0)) :=
  rfl

@[simp, grind =]
theorem isStatisticallyIndependent_iff {m : ℕ} {v : Fin m → ℕ → ℝ} :
    IsStatisticallyIndependent v ↔
      ∀ f : Fin m → ℝ → ℝ, (∀ i, Continuous (f i)) →
        Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N)
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- For sequences taking values in $[a, b]$ at all positive indices $n \ge 1$ ($a \le b$),
statistical independence is equivalent to vanishing of $\Delta_N(f) - \delta_N(f)$ for all
functions continuous on $[a, b]$. -/
theorem isStatisticallyIndependent_iff_continuousOn_Icc_of_ge_one {m : ℕ} {v : Fin m → ℕ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hv : ∀ i, ∀ n ≥ 1, v i n ∈ Set.Icc a b) :
    IsStatisticallyIndependent v ↔
      ∀ f : Fin m → ℝ → ℝ, (∀ i, ContinuousOn (f i) (Set.Icc a b)) →
        Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N)
          Filter.atTop (nhds 0) := by
  refine ⟨fun hsi f hf ↦ ?_, fun hon f hf ↦ hon f fun i ↦ (hf i).continuousOn⟩
  let g : Fin m → ℝ → ℝ := fun i ↦ Set.IccExtend hab (f i ∘ Subtype.val)
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦
    ((continuousOn_iff_continuous_domRestrict.mp (hf i)).Icc_extend')
  have hlim := hsi g hg_cont
  refine hlim.congr fun N ↦ ?_
  have hfg : ∀ i, ∀ n ∈ Finset.Icc 1 N, g i (v i n) = f i (v i n) := fun i n hn ↦
    Set.IccExtend_of_mem hab (f i ∘ Subtype.val) (hv i n (Finset.mem_Icc.mp hn).1)
  rw [seqJointAvg_congr hfg, seqMarginalProd_congr hfg]

/-- For sequences taking values in $[a, b]$ at all indices $n \in \mathbb{N}$ ($a \le b$),
statistical independence is equivalent to vanishing of $\Delta_N(f) - \delta_N(f)$ for all
functions continuous on $[a, b]$. -/
theorem isStatisticallyIndependent_iff_continuousOn_Icc {m : ℕ} {v : Fin m → ℕ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hv : ∀ i n, v i n ∈ Set.Icc a b) :
    IsStatisticallyIndependent v ↔
      ∀ f : Fin m → ℝ → ℝ, (∀ i, ContinuousOn (f i) (Set.Icc a b)) →
        Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N)
          Filter.atTop (nhds 0) :=
  isStatisticallyIndependent_iff_continuousOn_Icc_of_ge_one hab fun i n _ ↦ hv i n

/-- Multilinear difference-of-constants expansion for $\Delta_N - \delta_N$: if each $f_i$ equals
$g_i - c_i$ on $\{v_i(n) : n \ge 1\}$ and $\Delta_N(h) - \delta_N(h) \to 0$ whenever every $h_i$
is either $g_i$ or the constant function $c_i$, then $\Delta_N(f) - \delta_N(f) \to 0$. -/
theorem tendsto_seqJointAvg_sub_seqMarginalProd_of_sub_const {m : ℕ} {v : Fin m → ℕ → ℝ}
    {f g : Fin m → ℝ → ℝ} {c : Fin m → ℝ}
    (hfg : ∀ i, ∀ n ≥ 1, f i (v i n) = g i (v i n) - c i)
    (hgc : ∀ s : Finset (Fin m),
      Filter.Tendsto
        (fun N ↦
          seqJointAvg v (fun i ↦ if i ∈ s then g i else fun _ ↦ c i) N -
            seqMarginalProd v (fun i ↦ if i ∈ s then g i else fun _ ↦ c i) N)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N)
      Filter.atTop (nhds 0) := by
  let gcSub : Fin m → ℝ → ℝ := fun i x ↦ g i x - c i
  have heq : ∀ N, seqJointAvg v f N - seqMarginalProd v f N =
      seqJointAvg v gcSub N - seqMarginalProd v gcSub N := fun N ↦ by
    have hcongr : ∀ i, ∀ n ∈ Finset.Icc 1 N, f i (v i n) = gcSub i (v i n) :=
      fun i n hn ↦ hfg i n (Finset.mem_Icc.mp hn).1
    rw [seqJointAvg_congr hcongr, seqMarginalProd_congr hcongr]
  simp_rw [heq]
  suffices hstep : ∀ (t : Finset (Fin m)) (s : Finset (Fin m)), Disjoint t s →
      Filter.Tendsto
        (fun N ↦
          seqJointAvg v
            (fun i ↦ if i ∈ t then gcSub i else if i ∈ s then g i else fun _ ↦ c i) N -
          seqMarginalProd v
            (fun i ↦ if i ∈ t then gcSub i else if i ∈ s then g i else fun _ ↦ c i) N)
        Filter.atTop (nhds 0) by
    simpa only [Finset.mem_univ, ↓reduceIte] using
      hstep Finset.univ ∅ (Finset.disjoint_empty_right _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro s _
    simpa only [Finset.notMem_empty, ↓reduceIte] using hgc s
  | insert i₀ t hi₀ ih =>
    intro s hdisj
    have hi₀s : i₀ ∉ s := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i₀ t)
    have hdisj_t : Disjoint t s := hdisj.mono_left (Finset.subset_insert i₀ t)
    have hdisj_ins : Disjoint t (insert i₀ s) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hi₀, hdisj_t⟩
    let base : Fin m → ℝ → ℝ :=
      fun i ↦ if i ∈ t then gcSub i else if i ∈ s then g i else fun _ ↦ c i
    have h_upd_sub :
        (fun i ↦ if i ∈ insert i₀ t then gcSub i else if i ∈ s then g i else fun _ ↦ c i) =
        Function.update base i₀ (gcSub i₀) := by
      ext i x
      rcases eq_or_ne i i₀ with rfl | hne <;> simp [base, *]
    have h_upd_g :
        (fun i ↦ if i ∈ t then gcSub i else if i ∈ insert i₀ s then g i else fun _ ↦ c i) =
        Function.update base i₀ (g i₀) := by
      ext i x
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [base, hi₀]
      · simp [base, hne]
    have h_upd_c : base = Function.update base i₀ (fun _ ↦ c i₀) := by
      ext i x
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [base, hi₀, hi₀s]
      · simp [base, hne]
    have h1 := ih (insert i₀ s) hdisj_ins
    have h2 := ih s hdisj_t
    have hdiff := h1.sub h2
    rw [sub_zero] at hdiff
    refine hdiff.congr fun N ↦ ?_
    rw [h_upd_sub, h_upd_g]
    dsimp only [gcSub]
    rw [seqJointAvg_update_sub, seqMarginalProd_update_sub, ← h_upd_c]
    ring

/-- For bounded sequence families (`∀ i, Bornology.IsBounded (Set.range (v i))`), statistical
independence reduces to testing strictly positive continuous functions $f_i > 0$. -/
theorem isStatisticallyIndependent_of_pos_continuous {m : ℕ} {v : Fin m → ℕ → ℝ}
    (hbdd : ∀ i, Bornology.IsBounded (Set.range (v i)))
    (hpos : ∀ f : Fin m → ℝ → ℝ, (∀ i, Continuous (f i)) → (∀ i x, 0 < f i x) →
      Filter.Tendsto (fun N ↦ seqJointAvg v f N - seqMarginalProd v f N)
        Filter.atTop (nhds 0)) :
    IsStatisticallyIndependent v := by
  have hex : ∀ i, ∃ R : ℝ, 0 ≤ R ∧ ∀ n, v i n ∈ Set.Icc (-R) R := fun i ↦ by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbdd i)
    refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
    have hmem : v i n ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hle : |v i n| ≤ max R 0 := hmem.trans (le_max_left R 0)
    exact abs_le.mp hle
  choose R hR0 hvR using hex
  let B : ℝ := ∑ i : Fin m, R i
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hR0 i
  have hvB : ∀ i n, v i n ∈ Set.Icc (-B) B := fun i n ↦ by
    have hi : R i ≤ B := Finset.single_le_sum (fun j _ ↦ hR0 j) (Finset.mem_univ i)
    exact ⟨by linarith [(hvR i n).1], by linarith [(hvR i n).2]⟩
  intro f hf
  have hexC : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (-B) B, 0 < f i x + C := fun i ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      (hf i).continuousOn
    refine ⟨|M| + 1, by positivity, fun x hx ↦ ?_⟩
    have hfx : |f i x| ≤ |M| := (Real.norm_eq_abs _ ▸ hM x hx).trans (le_abs_self M)
    linarith [(abs_le.mp hfx).1]
  choose C hC0 hCpos using hexC
  have hab : -B ≤ B := by linarith
  let g : Fin m → ℝ → ℝ :=
    fun i ↦ Set.IccExtend hab (fun x : Set.Icc (-B) B ↦ f i x.1 + C i)
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ by
    have hsub : Continuous (fun x : Set.Icc (-B) B ↦ f i x.1 + C i) :=
      ((hf i).comp continuous_subtype_val).add continuous_const
    exact hsub.Icc_extend'
  have hg_pos : ∀ i x, 0 < g i x := fun i x ↦
    hCpos i (Set.projIcc (-B) B hab x).1 (Set.projIcc (-B) B hab x).2
  refine tendsto_seqJointAvg_sub_seqMarginalProd_of_sub_const (g := g) (c := C)
    (fun i n _ ↦ ?_) (fun s ↦ ?_)
  · have hgi : g i (v i n) = f i (v i n) + C i :=
      Set.IccExtend_of_mem hab (fun x : Set.Icc (-B) B ↦ f i x.1 + C i) (hvB i n)
    linarith
  · refine hpos _ (fun i ↦ ?_) (fun i x ↦ ?_)
    · by_cases hi : i ∈ s <;> simp [hi, hg_cont i, continuous_const]
    · by_cases hi : i ∈ s <;> simp [hi, hg_pos i x, hC0 i]

/-! ### Section 2: Selective $\kappa$-Density, Uniform Distribution, and $\mathcal{D}_\kappa$ -/

/-- Real indicator-sum representation of `Dynamics.prefixCardIcc`:
$|S \cap \{1, \dots, M\}| = \sum_{n=1}^M \mathbf{1}_S(n)$ without decidability assumptions. -/
theorem prefixCardIcc_cast_eq_sum_indicator (S : Set ℕ) (M : ℕ) :
    (Dynamics.prefixCardIcc S M : ℝ) = ∑ n ∈ Finset.Icc 1 M, S.indicator (1 : ℕ → ℝ) n := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ S <;> simp [hn]

/-- Selective $\kappa$-density relation $d_\kappa(S) = d$:
$\lim_{N \to \infty} |S \cap \{1, \dots, k_N\}| / k_N = d$. -/
def HasKappaDensity (k : ℕ → ℕ) (S : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun N ↦ (Dynamics.prefixCardIcc S (k N) : ℝ) / (k N : ℝ)) Filter.atTop (nhds d)

/-- A subset $S \subseteq \mathbb{N}$ is $\kappa$-measurable ($S \in \mathcal{D}_\kappa$) if its
selective $\kappa$-density limit exists in $\mathbb{R}$. -/
def IsKappaMeasurableSet (k : ℕ → ℕ) (S : Set ℕ) : Prop :=
  ∃ d : ℝ, HasKappaDensity k S d

/-- Totalized selective $\kappa$-density $d_\kappa(S) \in \mathbb{R}$, returning the unique
$\kappa$-density when $S \in \mathcal{D}_\kappa$ and $0$ otherwise. -/
noncomputable def kappaDensity (k : ℕ → ℕ) (S : Set ℕ) : ℝ := by
  classical exact if h : IsKappaMeasurableSet k S then h.choose else 0

/-- Definitional unfolding of `Real.HasKappaDensity`. -/
theorem hasKappaDensity_def (k : ℕ → ℕ) (S : Set ℕ) (d : ℝ) :
    HasKappaDensity k S d =
      Filter.Tendsto (fun N ↦ (Dynamics.prefixCardIcc S (k N) : ℝ) / (k N : ℝ))
        Filter.atTop (nhds d) :=
  rfl

@[simp, grind =]
theorem hasKappaDensity_iff {k : ℕ → ℕ} {S : Set ℕ} {d : ℝ} :
    HasKappaDensity k S d ↔
      Filter.Tendsto (fun N ↦ (Dynamics.prefixCardIcc S (k N) : ℝ) / (k N : ℝ))
        Filter.atTop (nhds d) :=
  Iff.rfl

/-- Definitional unfolding of `Real.IsKappaMeasurableSet`. -/
theorem isKappaMeasurableSet_def (k : ℕ → ℕ) (S : Set ℕ) :
    IsKappaMeasurableSet k S = ∃ d : ℝ, HasKappaDensity k S d :=
  rfl

@[simp, grind =]
theorem isKappaMeasurableSet_iff {k : ℕ → ℕ} {S : Set ℕ} :
    IsKappaMeasurableSet k S ↔ ∃ d : ℝ, HasKappaDensity k S d :=
  Iff.rfl

/-- Definitional unfolding of `Real.kappaDensity`. -/
theorem kappaDensity_def (k : ℕ → ℕ) (S : Set ℕ) :
    kappaDensity k S = by classical exact if h : IsKappaMeasurableSet k S then h.choose else 0 :=
  rfl

/-- Uniqueness of selective $\kappa$-density. -/
theorem HasKappaDensity.unique {k : ℕ → ℕ} {S : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasKappaDensity k S d₁) (h₂ : HasKappaDensity k S d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every set admitting a selective $\kappa$-density belongs to $\mathcal{D}_\kappa$. -/
theorem HasKappaDensity.isKappaMeasurableSet {k : ℕ → ℕ} {S : Set ℕ} {d : ℝ}
    (h : HasKappaDensity k S d) : IsKappaMeasurableSet k S :=
  ⟨d, h⟩

/-- If $S$ has selective $\kappa$-density $d$, then `Real.kappaDensity k S = d`. -/
theorem HasKappaDensity.kappaDensity_eq {k : ℕ → ℕ} {S : Set ℕ} {d : ℝ}
    (h : HasKappaDensity k S d) : kappaDensity k S = d := by
  classical
  have hex : IsKappaMeasurableSet k S := ⟨d, h⟩
  rw [kappaDensity_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- Every $\kappa$-measurable set $S \in \mathcal{D}_\kappa$ has selective $\kappa$-density
`Real.kappaDensity k S`. -/
theorem IsKappaMeasurableSet.hasKappaDensity {k : ℕ → ℕ} {S : Set ℕ}
    (h : IsKappaMeasurableSet k S) : HasKappaDensity k S (kappaDensity k S) := by
  rcases h with ⟨d, hd⟩
  rwa [hd.kappaDensity_eq]

/-- Outside $\mathcal{D}_\kappa$, `Real.kappaDensity` takes the default value $0$. -/
theorem kappaDensity_of_not_isKappaMeasurableSet {k : ℕ → ℕ} {S : Set ℕ}
    (h : ¬ IsKappaMeasurableSet k S) : kappaDensity k S = 0 := by
  classical rw [kappaDensity_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Indicator-average characterization of `Real.HasKappaDensity`. -/
theorem hasKappaDensity_iff_tendsto_sum_indicator {k : ℕ → ℕ} {S : Set ℕ} {d : ℝ} :
    HasKappaDensity k S d ↔
      Filter.Tendsto
        (fun N ↦ (k N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (k N), S.indicator (1 : ℕ → ℝ) n)
        Filter.atTop (nhds d) := by
  rw [hasKappaDensity_iff]
  refine Filter.tendsto_congr fun N ↦ ?_
  rw [prefixCardIcc_cast_eq_sum_indicator, div_eq_inv_mul]

/-- If $S$ and $T$ agree on all positive indices $n \ge 1$, their `Dynamics.prefixCardIcc` counts
coincide at every $M \in \mathbb{N}$. -/
theorem prefixCardIcc_congr_of_ge_one {S T : Set ℕ} (hST : ∀ n ≥ 1, n ∈ S ↔ n ∈ T) (M : ℕ) :
    Dynamics.prefixCardIcc S M = Dynamics.prefixCardIcc T M := by
  have heq : (Dynamics.prefixCardIcc S M : ℝ) = (Dynamics.prefixCardIcc T M : ℝ) := by
    rw [prefixCardIcc_cast_eq_sum_indicator, prefixCardIcc_cast_eq_sum_indicator]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hiff := hST n (Finset.mem_Icc.mp hn).1
    by_cases hS : n ∈ S
    · simp [hS, hiff.mp hS]
    · have hT : n ∉ T := fun h ↦ hS (hiff.mpr h)
      simp [hS, hT]
  exact Nat.cast_injective heq

/-- Selective $\kappa$-density depends only on membership at positive indices $n \ge 1$. -/
theorem HasKappaDensity.congr_of_ge_one {k : ℕ → ℕ} {S T : Set ℕ} {d : ℝ}
    (h : HasKappaDensity k S d) (hST : ∀ n ≥ 1, n ∈ S ↔ n ∈ T) :
    HasKappaDensity k T d := by
  rw [hasKappaDensity_iff] at h ⊢
  simpa only [prefixCardIcc_congr_of_ge_one hST] using h

/-- At $\kappa = \mathrm{id}$, `Real.HasKappaDensity id S d` coincides with asymptotic natural
density `ProbabilityTheory.HasAsymptoticDensity S d`. -/
theorem hasKappaDensity_id_iff_hasAsymptoticDensity {S : Set ℕ} {d : ℝ} :
    HasKappaDensity id S d ↔ ProbabilityTheory.HasAsymptoticDensity S d := by
  rw [hasKappaDensity_iff, ProbabilityTheory.hasAsymptoticDensity_iff]
  have hcount : ∀ N : ℕ, ProbabilityTheory.natInitialCount S N = Dynamics.prefixCard S N :=
    fun N ↦ by
      classical
      rw [ProbabilityTheory.natInitialCount_eq_card_filter, Dynamics.prefixCard_eq_card_filter]
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦
        (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) - ProbabilityTheory.natInitialDensity S N)
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simp only [sub_zero, Real.norm_eq_abs, ProbabilityTheory.natInitialDensity_def, hcount]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one S N)
        hNpos.le
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [id_eq, sub_zero, sub_sub_cancel] using h.sub hdiff
  · simpa only [id_eq, add_zero, add_sub_cancel] using h.add hdiff

/-- Repaired Weyl interval-density criterion on $[0, 1)$: for $v : \mathbb{N} \to \mathbb{R}$
satisfying $v(n) \in [0, 1)$ for all $n \in \mathbb{N}$ ($n \ge 1$ suffices), $v$ is uniformly
distributed modulo $1$ if and only if for every $0 \le c \le d \le 1$, the preimage
$v^{-1}([c, d))$ has asymptotic density $d - c$. -/
theorem isEquidistributedModOne_iff_hasKappaDensity_id_Ico {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Set.Ico 0 1) :
    IsEquidistributedModOne v ↔
      ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 → HasKappaDensity id (v ⁻¹' Set.Ico c d) (d - c) := by
  classical
  rw [isEquidistributedModOne_iff_Ico]
  have hfract : ∀ n, Int.fract (v n) = v n := fun n ↦
    Int.fract_eq_self.mpr (hv n)
  have hcard : ∀ (c d : ℝ) (N : ℕ),
      Dynamics.prefixCardIcc (v ⁻¹' Set.Ico c d) N =
        ((Finset.Icc 1 N).filter fun n ↦ c ≤ Int.fract (v n) ∧ Int.fract (v n) < d).card := by
    intro c d N
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    congr 1
    ext n
    simp [hfract]
  refine ⟨fun heq c d hc hcd hd ↦ ?_, fun hk a b ha hab hb ↦ ?_⟩
  · rcases eq_or_lt_of_le hcd with rfl | hlt
    · rw [Set.Ico_self, Set.preimage_empty, sub_self, hasKappaDensity_iff]
      simp [Dynamics.prefixCardIcc_empty]
    · rw [hasKappaDensity_iff]
      simpa only [id_eq, hcard c d] using heq c d hc hlt hd
  · have h := (hasKappaDensity_iff.mp (hk a b ha hab.le hb))
    simpa only [id_eq, hcard a b] using h

/-- No sequence $v : \mathbb{N} \to [0, 1]$ can assign asymptotic density $1$ to the preimage of
every nondegenerate closed subinterval $[c, d] \subseteq [0, 1]$. -/
theorem not_exists_forall_Icc_hasKappaDensity_id_one :
    ¬ ∃ v : ℕ → ℝ, (∀ n, v n ∈ Set.Icc 0 1) ∧
      ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → HasKappaDensity id (v ⁻¹' Set.Icc c d) 1 := by
  rintro ⟨v, _, hv⟩
  have h1 := hasKappaDensity_id_iff_hasAsymptoticDensity.mp
    (hv 0 (1 / 3) le_rfl (by norm_num) (by norm_num))
  have h2 := hasKappaDensity_id_iff_hasAsymptoticDensity.mp
    (hv (2 / 3) 1 (by norm_num) (by norm_num) le_rfl)
  have hdisj : Disjoint (v ⁻¹' Set.Icc (0 : ℝ) (1 / 3)) (v ⁻¹' Set.Icc (2 / 3 : ℝ) 1) := by
    rw [Set.disjoint_left]
    intro n hn1 hn2
    simp only [Set.mem_preimage, Set.mem_Icc] at hn1 hn2
    linarith
  have hunion := h1.union_disjoint hdisj h2
  have hle := hunion.le_one
  linarith

/-- The empty set has selective $\kappa$-density $0$ for every sequence
$k : \mathbb{N} \to \mathbb{N}$. -/
theorem hasKappaDensity_empty (k : ℕ → ℕ) : HasKappaDensity k ∅ 0 := by
  rw [hasKappaDensity_iff]
  simp [Dynamics.prefixCardIcc_empty]

@[simp, grind =]
theorem kappaDensity_empty (k : ℕ → ℕ) : kappaDensity k ∅ = 0 :=
  (hasKappaDensity_empty k).kappaDensity_eq

/-- For any strictly increasing $k : \mathbb{N} \to \mathbb{N}$, `Set.univ` has selective
$\kappa$-density $1$. -/
theorem hasKappaDensity_univ {k : ℕ → ℕ} (hk : StrictMono k) :
    HasKappaDensity k Set.univ 1 := by
  rw [hasKappaDensity_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hkN : 1 ≤ k N := hN.trans (hk.id_le N)
  have hpos : (0 : ℝ) < k N := Nat.cast_pos.mpr hkN
  rw [Dynamics.prefixCardIcc_univ, div_self hpos.ne']

@[simp, grind =]
theorem kappaDensity_univ {k : ℕ → ℕ} (hk : StrictMono k) :
    kappaDensity k Set.univ = 1 :=
  (hasKappaDensity_univ hk).kappaDensity_eq

/-- Every selective $\kappa$-density is nonnegative. -/
theorem HasKappaDensity.nonneg {k : ℕ → ℕ} {S : Set ℕ} {d : ℝ}
    (h : HasKappaDensity k S d) : 0 ≤ d :=
  ge_of_tendsto' h fun N ↦ Dynamics.prefixCardIcc_div_nonneg S (k N)

/-- Every selective $\kappa$-density is at most $1$. -/
theorem HasKappaDensity.le_one {k : ℕ → ℕ} {S : Set ℕ} {d : ℝ}
    (h : HasKappaDensity k S d) : d ≤ 1 :=
  le_of_tendsto' h fun N ↦ Dynamics.prefixCardIcc_div_le_one S (k N)

/-- Totalized selective $\kappa$-density is always nonnegative. -/
theorem kappaDensity_nonneg (k : ℕ → ℕ) (S : Set ℕ) : 0 ≤ kappaDensity k S := by
  by_cases h : IsKappaMeasurableSet k S
  · exact h.hasKappaDensity.nonneg
  · rw [kappaDensity_of_not_isKappaMeasurableSet h]

/-- Totalized selective $\kappa$-density never exceeds $1$. -/
theorem kappaDensity_le_one (k : ℕ → ℕ) (S : Set ℕ) : kappaDensity k S ≤ 1 := by
  by_cases h : IsKappaMeasurableSet k S
  · exact h.hasKappaDensity.le_one
  · rw [kappaDensity_of_not_isKappaMeasurableSet h]; exact zero_le_one

/-- Monotonicity of selective $\kappa$-density under set inclusion $S \subseteq T$. -/
theorem HasKappaDensity.mono {k : ℕ → ℕ} {S T : Set ℕ} {dS dT : ℝ}
    (hsub : S ⊆ T) (hS : HasKappaDensity k S dS) (hT : HasKappaDensity k T dT) :
    dS ≤ dT :=
  le_of_tendsto_of_tendsto' hS hT fun N ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Dynamics.prefixCardIcc_mono hsub (k N)))
      (Nat.cast_nonneg _)

private lemma prefixCardIcc_union_disjoint {S T : Set ℕ} (hdisj : Disjoint S T) (M : ℕ) :
    Dynamics.prefixCardIcc (S ∪ T) M =
      Dynamics.prefixCardIcc S M + Dynamics.prefixCardIcc T M := by
  have heq : (Dynamics.prefixCardIcc (S ∪ T) M : ℝ) =
      (Dynamics.prefixCardIcc S M : ℝ) + (Dynamics.prefixCardIcc T M : ℝ) := by
    simp only [prefixCardIcc_cast_eq_sum_indicator, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ congrFun (Set.indicator_union_of_disjoint hdisj 1) n
  exact Nat.cast_injective (by simpa only [Nat.cast_add] using heq)

private lemma prefixCardIcc_add_compl (S : Set ℕ) (M : ℕ) :
    Dynamics.prefixCardIcc S M + Dynamics.prefixCardIcc Sᶜ M = M := by
  rw [← prefixCardIcc_union_disjoint disjoint_compl_right M, Set.union_compl_self,
    Dynamics.prefixCardIcc_univ]

/-- Disjoint additivity of selective $\kappa$-density. -/
theorem HasKappaDensity.union_disjoint {k : ℕ → ℕ} {S T : Set ℕ} {dS dT : ℝ}
    (hdisj : Disjoint S T) (hS : HasKappaDensity k S dS) (hT : HasKappaDensity k T dT) :
    HasKappaDensity k (S ∪ T) (dS + dT) := by
  rw [hasKappaDensity_iff]
  simpa only [prefixCardIcc_union_disjoint hdisj, Nat.cast_add, add_div] using hS.add hT

/-- Finite pairwise-disjoint additivity of selective $\kappa$-density. -/
theorem hasKappaDensity_biUnion_disjoint {ι : Type*} {k : ℕ → ℕ} (s : Finset ι)
    {B : ι → Set ℕ} {d : ι → ℝ} (hd : (s : Set ι).PairwiseDisjoint B)
    (h : ∀ i ∈ s, HasKappaDensity k (B i) (d i)) :
    HasKappaDensity k (⋃ i ∈ s, B i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have hcons : (⋃ i ∈ Finset.cons a s has, B i) = B a ∪ ⋃ i ∈ s, B i := by ext; simp
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd (Finset.mem_cons_self a s)
        (Finset.mem_cons_of_mem hi) (ne_of_mem_of_not_mem hi has).symm
    rw [hcons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).union_disjoint hdisj
      (ih (hd.subset (Finset.subset_cons _)) fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Complementation rule for selective $\kappa$-density under `StrictMono k`: if $d_\kappa(S) = d$,
then $d_\kappa(S^c) = 1 - d$. -/
theorem HasKappaDensity.compl {k : ℕ → ℕ} (hk : StrictMono k) {S : Set ℕ} {d : ℝ}
    (hS : HasKappaDensity k S d) : HasKappaDensity k Sᶜ (1 - d) := by
  rw [hasKappaDensity_iff]
  refine (tendsto_const_nhds.sub hS).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hkN : 1 ≤ k N := hN.trans (hk.id_le N)
  have hpos : (k N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (Dynamics.prefixCardIcc S (k N) : ℝ) +
      (Dynamics.prefixCardIcc Sᶜ (k N) : ℝ) = (k N : ℝ) := by
    exact_mod_cast prefixCardIcc_add_compl S (k N)
  rw [eq_comm, eq_sub_iff_add_eq, ← add_div, add_comm, hsum, div_self hpos]

/-- Set-difference rule for selective $\kappa$-density: if $S \subseteq T$ have selective
$\kappa$-densities $d_S$ and $d_T$, then $T \setminus S$ has selective $\kappa$-density
$d_T - d_S$. -/
theorem HasKappaDensity.diff {k : ℕ → ℕ} {S T : Set ℕ} {dS dT : ℝ}
    (hsub : S ⊆ T) (hS : HasKappaDensity k S dS) (hT : HasKappaDensity k T dT) :
    HasKappaDensity k (T \ S) (dT - dS) := by
  have hunion : S ∪ (T \ S) = T := Set.union_sdiff_cancel hsub
  have hdisj : Disjoint S (T \ S) := disjoint_sdiff_self_right
  have hcount : ∀ M, (Dynamics.prefixCardIcc (T \ S) M : ℝ) =
      (Dynamics.prefixCardIcc T M : ℝ) - (Dynamics.prefixCardIcc S M : ℝ) := fun M ↦ by
    have hu := prefixCardIcc_union_disjoint hdisj M
    rw [hunion] at hu
    have huR : (Dynamics.prefixCardIcc T M : ℝ) =
        (Dynamics.prefixCardIcc S M : ℝ) + (Dynamics.prefixCardIcc (T \ S) M : ℝ) := by
      exact_mod_cast hu
    linarith
  rw [hasKappaDensity_iff]
  simpa only [hcount, sub_div] using hT.sub hS

/-- Every finite subset $S \subseteq \mathbb{N}$ has selective $\kappa$-density $0$ along any
strictly increasing $k : \mathbb{N} \to \mathbb{N}$. -/
theorem hasKappaDensity_zero_of_finite {k : ℕ → ℕ} (hk : StrictMono k) {S : Set ℕ}
    (hS : S.Finite) : HasKappaDensity k S 0 := by
  rw [hasKappaDensity_iff]
  refine squeeze_zero (fun N ↦ Dynamics.prefixCardIcc_div_nonneg S (k N)) (fun N ↦ ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (S.ncard : ℝ)).comp hk.tendsto_atTop)
  have hle : Dynamics.prefixCardIcc S (k N) ≤ S.ncard := by
    rw [Dynamics.prefixCardIcc_def]
    exact Set.ncard_le_ncard Set.inter_subset_left hS
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

/-- Subsequence invariance of `Real.HasKappaDensity`: passing to $k \circ \varphi$ for a strictly
increasing $\varphi : \mathbb{N} \to \mathbb{N}$ preserves selective density $d$. -/
theorem HasKappaDensity.comp_strictMono {k φ : ℕ → ℕ} {S : Set ℕ} {d : ℝ}
    (h : HasKappaDensity k S d) (hφ : StrictMono φ) :
    HasKappaDensity (k ∘ φ) S d :=
  h.comp hφ.tendsto_atTop

/-- Subsequence invariance of $\kappa$-measurability (`Real.IsKappaMeasurableSet`). -/
theorem IsKappaMeasurableSet.comp_strictMono {k φ : ℕ → ℕ} {S : Set ℕ}
    (h : IsKappaMeasurableSet k S) (hφ : StrictMono φ) :
    IsKappaMeasurableSet (k ∘ φ) S :=
  let ⟨d, hd⟩ := h; ⟨d, hd.comp_strictMono hφ⟩

/-- Subsequence invariance of `Real.kappaDensity` on $\kappa$-measurable sets. -/
theorem IsKappaMeasurableSet.kappaDensity_comp_strictMono {k φ : ℕ → ℕ} {S : Set ℕ}
    (h : IsKappaMeasurableSet k S) (hφ : StrictMono φ) :
    kappaDensity (k ∘ φ) S = kappaDensity k S :=
  (h.hasKappaDensity.comp_strictMono hφ).kappaDensity_eq

/-! ### Section 2: $\kappa$-Distribution Functions, Helly Selection, and $\kappa$-Independence -/

/-- A real sequence $v : \mathbb{N} \to \mathbb{R}$ is $\kappa$-measurable if for every
$x \in \mathbb{R}$, the lower ray $v^{-1}((-\infty, x))$ belongs to $\mathcal{D}_\kappa$. -/
def IsKappaMeasurableSeq (k : ℕ → ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, IsKappaMeasurableSet k (v ⁻¹' Set.Iio x)

/-- The $\kappa$-distribution function $F(x) = d_\kappa(v^{-1}((-\infty, x)))$ of a real sequence
$v : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def kappaDistFun (k : ℕ → ℕ) (v : ℕ → ℝ) (x : ℝ) : ℝ :=
  kappaDensity k (v ⁻¹' Set.Iio x)

/-- Definitional unfolding of `Real.IsKappaMeasurableSeq`. -/
theorem isKappaMeasurableSeq_def (k : ℕ → ℕ) (v : ℕ → ℝ) :
    IsKappaMeasurableSeq k v = ∀ x : ℝ, IsKappaMeasurableSet k (v ⁻¹' Set.Iio x) :=
  rfl

@[simp, grind =]
theorem isKappaMeasurableSeq_iff {k : ℕ → ℕ} {v : ℕ → ℝ} :
    IsKappaMeasurableSeq k v ↔ ∀ x : ℝ, IsKappaMeasurableSet k (v ⁻¹' Set.Iio x) :=
  Iff.rfl

/-- Definitional unfolding of `Real.kappaDistFun`. -/
theorem kappaDistFun_def (k : ℕ → ℕ) (v : ℕ → ℝ) (x : ℝ) :
    kappaDistFun k v x = kappaDensity k (v ⁻¹' Set.Iio x) :=
  rfl

/-- For a $\kappa$-measurable sequence $v$, every lower-ray preimage $v^{-1}((-\infty, x))$ has
selective $\kappa$-density `Real.kappaDistFun k v x`. -/
theorem IsKappaMeasurableSeq.hasKappaDensity_Iio {k : ℕ → ℕ} {v : ℕ → ℝ}
    (hv : IsKappaMeasurableSeq k v) (x : ℝ) :
    HasKappaDensity k (v ⁻¹' Set.Iio x) (kappaDistFun k v x) :=
  (hv x).hasKappaDensity

/-- Passing to $k \circ \varphi$ along a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$
preserves $\kappa$-measurability of sequences. -/
theorem IsKappaMeasurableSeq.comp_strictMono {k φ : ℕ → ℕ} {v : ℕ → ℝ}
    (hv : IsKappaMeasurableSeq k v) (hφ : StrictMono φ) :
    IsKappaMeasurableSeq (k ∘ φ) v :=
  fun x ↦ (hv x).comp_strictMono hφ

/-- Passing to $k \circ \varphi$ along a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$
preserves the $\kappa$-distribution function of a $\kappa$-measurable sequence. -/
theorem IsKappaMeasurableSeq.kappaDistFun_comp_strictMono {k φ : ℕ → ℕ} {v : ℕ → ℝ}
    (hv : IsKappaMeasurableSeq k v) (hφ : StrictMono φ) :
    kappaDistFun (k ∘ φ) v = kappaDistFun k v :=
  funext fun x ↦ (hv x).kappaDensity_comp_strictMono hφ

/-- Nonnegativity of `Real.kappaDistFun`. -/
theorem kappaDistFun_nonneg (k : ℕ → ℕ) (v : ℕ → ℝ) (x : ℝ) :
    0 ≤ kappaDistFun k v x :=
  kappaDensity_nonneg k (v ⁻¹' Set.Iio x)

/-- Upper bound `Real.kappaDistFun k v x ≤ 1`. -/
theorem kappaDistFun_le_one (k : ℕ → ℕ) (v : ℕ → ℝ) (x : ℝ) :
    kappaDistFun k v x ≤ 1 :=
  kappaDensity_le_one k (v ⁻¹' Set.Iio x)

/-- Monotonicity of the $\kappa$-distribution function $F$ of a $\kappa$-measurable sequence $v$. -/
theorem IsKappaMeasurableSeq.monotone_kappaDistFun {k : ℕ → ℕ} {v : ℕ → ℝ}
    (hv : IsKappaMeasurableSeq k v) : Monotone (kappaDistFun k v) :=
  fun x y hxy ↦ (hv.hasKappaDensity_Iio x).mono (Set.preimage_mono (Set.Iio_subset_Iio hxy))
    (hv.hasKappaDensity_Iio y)

/-- Half-open interval density law for a $\kappa$-measurable sequence: for $c \le d$, the preimage
$v^{-1}([c, d))$ has selective $\kappa$-density $F(d) - F(c)$. -/
theorem IsKappaMeasurableSeq.hasKappaDensity_Ico {k : ℕ → ℕ} {v : ℕ → ℝ}
    (hv : IsKappaMeasurableSeq k v) {c d : ℝ} (hcd : c ≤ d) :
    HasKappaDensity k (v ⁻¹' Set.Ico c d) (kappaDistFun k v d - kappaDistFun k v c) := by
  have hdiff : v ⁻¹' Set.Ico c d = (v ⁻¹' Set.Iio d) \ (v ⁻¹' Set.Iio c) := by
    ext n
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_sdiff, Set.mem_Iio, not_lt, and_comm]
  rw [hdiff]
  exact (hv.hasKappaDensity_Iio c).diff (Set.preimage_mono (Set.Iio_subset_Iio hcd))
    (hv.hasKappaDensity_Iio d)

/-- If $a \le v(n)$ for all $n \ge 1$, then $F(x) = 0$ for all $x \le a$. -/
theorem kappaDistFun_eq_zero_of_le (k : ℕ → ℕ) {v : ℕ → ℝ} {a x : ℝ}
    (hv : ∀ n ≥ 1, a ≤ v n) (hx : x ≤ a) : kappaDistFun k v x = 0 := by
  have hd : HasKappaDensity k (v ⁻¹' Set.Iio x) 0 :=
    (hasKappaDensity_empty k).congr_of_ge_one fun n hn ↦ by
      simp only [Set.mem_empty_iff_false, Set.mem_preimage, Set.mem_Iio, false_iff, not_lt]
      exact hx.trans (hv n hn)
  exact hd.kappaDensity_eq

/-- If $a \le v(n)$ for all $n \ge 1$, then `Real.kappaDistFun k v` is continuous at every point
$x < a$ (being identically $0$ on $(-\infty, a)$). -/
theorem continuousAt_kappaDistFun_of_lt_lower (k : ℕ → ℕ) {v : ℕ → ℝ} {a x : ℝ}
    (hv : ∀ n ≥ 1, a ≤ v n) (hx : x < a) : ContinuousAt (kappaDistFun k v) x := by
  refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (kappaDistFun_eq_zero_of_le k hv (Set.mem_Iio.mp hy).le).symm

/-- For strictly increasing $k$, if $v(n) < x$ for all $n \ge 1$, then $F(x) = 1$. -/
theorem kappaDistFun_eq_one_of_forall_lt {k : ℕ → ℕ} (hk : StrictMono k) {v : ℕ → ℝ} {x : ℝ}
    (hv : ∀ n ≥ 1, v n < x) : kappaDistFun k v x = 1 := by
  have hd : HasKappaDensity k (v ⁻¹' Set.Iio x) 1 :=
    (hasKappaDensity_univ hk).congr_of_ge_one fun n hn ↦ by
      simp only [Set.mem_univ, Set.mem_preimage, Set.mem_Iio, true_iff]
      exact hv n hn
  exact hd.kappaDensity_eq

/-- For strictly increasing $k$, if $v(n) \le c$ for all $n \ge 1$, then `Real.kappaDistFun k v`
is continuous at every point $x > c$ (being identically $1$ on $(c, \infty)$). -/
theorem continuousAt_kappaDistFun_of_gt_upper {k : ℕ → ℕ} (hk : StrictMono k) {v : ℕ → ℝ}
    {c x : ℝ} (hv : ∀ n ≥ 1, v n ≤ c) (hx : c < x) : ContinuousAt (kappaDistFun k v) x := by
  refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (kappaDistFun_eq_one_of_forall_lt hk fun n hn ↦
    (hv n hn).trans_lt (Set.mem_Ioi.mp hy)).symm

private lemma exists_strictMono_subseq_isKappaMeasurableSeq_single (u : ℕ → ℝ) {k₀ : ℕ → ℕ}
    (hk₀ : StrictMono k₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k₀ ∘ φ) ∧ IsKappaMeasurableSeq (k₀ ∘ φ) u := by
  let emp : ℕ → ℝ → ℝ :=
    fun N x ↦ (Dynamics.prefixCardIcc (u ⁻¹' Set.Iio x) (k₀ (N + 1)) : ℝ) / (k₀ (N + 1) : ℝ)
  have hemp_mono : ∀ N, Monotone (emp N) := fun N x y hxy ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Dynamics.prefixCardIcc_mono
        (Set.preimage_mono (Set.Iio_subset_Iio hxy)) (k₀ (N + 1))))
      (Nat.cast_nonneg _)
  have hemp_maps : ∀ N, MapsTo (emp N) Set.univ (Set.Icc 0 1) := fun N _ _ ↦
    ⟨Dynamics.prefixCardIcc_div_nonneg _ _, Dynamics.prefixCardIcc_div_le_one _ _⟩
  obtain ⟨ψ, g, hψ, -, -, hconv⟩ := Monotone.exists_subseq_tendsto_of_mapsTo hemp_mono hemp_maps
  let φ : ℕ → ℕ := fun r ↦ ψ r + 1
  have hφ : StrictMono φ := fun r s hrs ↦ Nat.add_lt_add_right (hψ hrs) 1
  exact ⟨φ, hφ, hk₀.comp hφ, fun x ↦ ⟨g x, hconv x⟩⟩

/-- **Helly's selection principle for sequence families**: given $v_1, \dots, v_m : \mathbb{N} \to
\mathbb{R}$ and any strictly increasing sequence $k_0 : \mathbb{N} \to \mathbb{N}$, there exists a
strictly increasing index extraction $\varphi : \mathbb{N} \to \mathbb{N}$ such that every $v_i$ is
$(k_0 \circ \varphi)$-measurable. -/
theorem exists_strictMono_subseq_isKappaMeasurableSeq {m : ℕ} (v : Fin m → ℕ → ℝ)
    {k₀ : ℕ → ℕ} (hk₀ : StrictMono k₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin m, IsKappaMeasurableSeq (k₀ ∘ φ) (v i) := by
  suffices h : ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k₀ ∘ φ) ∧
      ∀ i : Fin m, IsKappaMeasurableSeq (k₀ ∘ φ) (v i) from
    let ⟨φ, hφ, _, hv⟩ := h; ⟨φ, hφ, hv⟩
  induction m generalizing k₀ with
  | zero => exact ⟨id, strictMono_id, hk₀.comp strictMono_id, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨φ₁, hφ₁, hkφ₁, hv_init⟩ := ih (fun j ↦ v j.castSucc) hk₀
    obtain ⟨φ₂, hφ₂, hkφ₂, hv_last⟩ :=
      exists_strictMono_subseq_isKappaMeasurableSeq_single (v (Fin.last m)) hkφ₁
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, hkφ₂, Fin.lastCases ?_ fun j ↦ ?_⟩
    · exact hv_last
    · exact (hv_init j).comp_strictMono hφ₂

/-- Existence of a strictly increasing sequence $\kappa : \mathbb{N} \to \mathbb{N}$ along which
all sequences $v_1, \dots, v_m$ are simultaneously $\kappa$-measurable. -/
theorem exists_strictMono_isKappaMeasurableSeq {m : ℕ} (v : Fin m → ℕ → ℝ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i : Fin m, IsKappaMeasurableSeq k (v i) := by
  obtain ⟨φ, hφ, hv⟩ := exists_strictMono_subseq_isKappaMeasurableSeq v strictMono_id
  exact ⟨φ, hφ, hv⟩

/-- Global $\kappa$-independence of $v_1, \dots, v_m$: for every $x_1, \dots, x_m \in \mathbb{R}$
such that each $\kappa$-distribution function $F_i$ is continuous at $x_i$, the joint lower-ray
intersection $\bigcap_{i=1}^m v_i^{-1}((-\infty, x_i))$ has selective $\kappa$-density
$\prod_{i=1}^m F_i(x_i)$. -/
def IsKappaIndependent {m : ℕ} (k : ℕ → ℕ) (v : Fin m → ℕ → ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, ContinuousAt (kappaDistFun k (v i)) (x i)) →
    HasKappaDensity k (⋂ i : Fin m, (v i) ⁻¹' Set.Iio (x i))
      (∏ i : Fin m, kappaDistFun k (v i) (x i))

/-- Compact-interval $\kappa$-independence of $v_1, \dots, v_m$ on $[a, b]$: for every
$x_1, \dots, x_m \in [a, b]$ at which each $F_i$ is continuous, the half-open preimage
intersection $\bigcap_{i=1}^m v_i^{-1}([a, x_i))$ has selective $\kappa$-density
$\prod_{i=1}^m F_i(x_i)$. -/
def IsKappaIndependentOn {m : ℕ} (a b : ℝ) (k : ℕ → ℕ) (v : Fin m → ℕ → ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc a b) →
    (∀ i, ContinuousAt (kappaDistFun k (v i)) (x i)) →
    HasKappaDensity k (⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (x i))
      (∏ i : Fin m, kappaDistFun k (v i) (x i))

/-- Definitional unfolding of `Real.IsKappaIndependent`. -/
theorem isKappaIndependent_def {m : ℕ} (k : ℕ → ℕ) (v : Fin m → ℕ → ℝ) :
    IsKappaIndependent k v =
      (∀ x : Fin m → ℝ, (∀ i, ContinuousAt (kappaDistFun k (v i)) (x i)) →
        HasKappaDensity k (⋂ i : Fin m, (v i) ⁻¹' Set.Iio (x i))
          (∏ i : Fin m, kappaDistFun k (v i) (x i))) :=
  rfl

@[simp, grind =]
theorem isKappaIndependent_iff {m : ℕ} {k : ℕ → ℕ} {v : Fin m → ℕ → ℝ} :
    IsKappaIndependent k v ↔
      ∀ x : Fin m → ℝ, (∀ i, ContinuousAt (kappaDistFun k (v i)) (x i)) →
        HasKappaDensity k (⋂ i : Fin m, (v i) ⁻¹' Set.Iio (x i))
          (∏ i : Fin m, kappaDistFun k (v i) (x i)) :=
  Iff.rfl

/-- Definitional unfolding of `Real.IsKappaIndependentOn`. -/
theorem isKappaIndependentOn_def {m : ℕ} (a b : ℝ) (k : ℕ → ℕ) (v : Fin m → ℕ → ℝ) :
    IsKappaIndependentOn a b k v =
      (∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc a b) →
        (∀ i, ContinuousAt (kappaDistFun k (v i)) (x i)) →
        HasKappaDensity k (⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (x i))
          (∏ i : Fin m, kappaDistFun k (v i) (x i))) :=
  rfl

@[simp, grind =]
theorem isKappaIndependentOn_iff {m : ℕ} {a b : ℝ} {k : ℕ → ℕ} {v : Fin m → ℕ → ℝ} :
    IsKappaIndependentOn a b k v ↔
      ∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc a b) →
        (∀ i, ContinuousAt (kappaDistFun k (v i)) (x i)) →
        HasKappaDensity k (⋂ i : Fin m, (v i) ⁻¹' Set.Ico a (x i))
          (∏ i : Fin m, kappaDistFun k (v i) (x i)) :=
  Iff.rfl

/-- When $a \le v_i(n)$ for all $i$ and $n \ge 1$, global $\kappa$-independence implies
compact-interval $\kappa$-independence on $[a, b]$. -/
theorem IsKappaIndependent.isKappaIndependentOn {m : ℕ} {a b : ℝ} {k : ℕ → ℕ}
    {v : Fin m → ℕ → ℝ} (hki : IsKappaIndependent k v)
    (hva : ∀ i, ∀ n ≥ 1, a ≤ v i n) : IsKappaIndependentOn a b k v := by
  intro x _ hcont
  refine (hki x hcont).congr_of_ge_one fun n hn ↦ ?_
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico]
  exact forall_congr' fun i ↦ ⟨fun hlt ↦ ⟨hva i n hn, hlt⟩, And.right⟩

/-- Equivalence between compact-interval $\kappa$-independence on $[a, b]$ and global
$\kappa$-independence whenever $k$ is strictly increasing and all sequences lie in $[a, c]$ at
positive indices for some $c < b$. -/
theorem isKappaIndependentOn_iff_isKappaIndependent {m : ℕ} {a b : ℝ} {k : ℕ → ℕ}
    (hk : StrictMono k) {v : Fin m → ℕ → ℝ}
    (hv_bound : ∃ c < b, ∀ i, ∀ n ≥ 1, v i n ∈ Set.Icc a c) :
    IsKappaIndependentOn a b k v ↔ IsKappaIndependent k v := by
  obtain ⟨c, hcb, hvc⟩ := hv_bound
  refine ⟨fun hon x hcont ↦ ?_, fun hki ↦ hki.isKappaIndependentOn fun i n hn ↦ (hvc i n hn).1⟩
  by_cases hlt : ∃ i, x i ≤ a
  · obtain ⟨i₀, hi₀⟩ := hlt
    have hF0 : kappaDistFun k (v i₀) (x i₀) = 0 :=
      kappaDistFun_eq_zero_of_le k (fun n hn ↦ (hvc i₀ n hn).1) hi₀
    have hprod0 : (∏ i : Fin m, kappaDistFun k (v i) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hF0
    rw [hprod0]
    refine (hasKappaDensity_empty k).congr_of_ge_one fun n hn ↦ ?_
    simp only [Set.mem_empty_iff_false, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio,
      false_iff, not_forall, not_lt]
    exact ⟨i₀, hi₀.trans (hvc i₀ n hn).1⟩
  · push Not at hlt
    let y : Fin m → ℝ := fun i ↦ min (x i) b
    have hy_mem : ∀ i, y i ∈ Set.Icc a b := fun i ↦
      ⟨le_min (hlt i).le ((hvc i 1 le_rfl).1.trans ((hvc i 1 le_rfl).2.trans hcb.le)),
        min_le_right _ _⟩
    have hy_cont : ∀ i, ContinuousAt (kappaDistFun k (v i)) (y i) := fun i ↦ by
      rcases le_or_gt (x i) b with hxb | hbx
      · simpa only [y, min_eq_left hxb] using hcont i
      · simpa only [y, min_eq_right hbx.le] using
          continuousAt_kappaDistFun_of_gt_upper hk (fun n hn ↦ (hvc i n hn).2) hcb
    have hprod_eq : (∏ i : Fin m, kappaDistFun k (v i) (y i)) =
        ∏ i : Fin m, kappaDistFun k (v i) (x i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases le_or_gt (x i) b with hxb | hbx
      · simp [y, min_eq_left hxb]
      · have hy1 : kappaDistFun k (v i) (y i) = 1 := by
          rw [show y i = b from min_eq_right hbx.le]
          exact kappaDistFun_eq_one_of_forall_lt hk fun n hn ↦ (hvc i n hn).2.trans_lt hcb
        have hx1 : kappaDistFun k (v i) (x i) = 1 :=
          kappaDistFun_eq_one_of_forall_lt hk fun n hn ↦
            ((hvc i n hn).2.trans_lt hcb).trans hbx
        rw [hy1, hx1]
    rw [← hprod_eq]
    refine (hon y hy_mem hy_cont).congr_of_ge_one fun n hn ↦ ?_
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ico, Set.mem_Iio, y, lt_min_iff]
    refine forall_congr' fun i ↦ ?_
    have han : a ≤ v i n := (hvc i n hn).1
    have hbn : v i n < b := (hvc i n hn).2.trans_lt hcb
    exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨han, h, hbn⟩⟩

/-- Left-endpoint counterexample comparing open $(0, x_i)$ and half-open $[0, x_i)$ intervals: for
the constant sequence $v \equiv 0$ on $[0, 1]$ and continuity point $x_0 = 1/2$, $F_0(1/2) = 1$
matches $d(v_0^{-1}([0, 1/2))) = 1$, whereas $v_0^{-1}((0, 1/2)) = \emptyset$ has density
$0 \ne 1$. -/
theorem not_hasKappaDensity_Ioo_const_left_endpoint :
    let v : Fin 1 → ℕ → ℝ := fun _ _ ↦ 0
    let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ContinuousAt (kappaDistFun id (v 0)) (x 0) ∧
      HasKappaDensity id (⋂ i : Fin 1, (v i) ⁻¹' Set.Ico 0 (x i))
        (∏ i : Fin 1, kappaDistFun id (v i) (x i)) ∧
      ¬ HasKappaDensity id (⋂ i : Fin 1, (v i) ⁻¹' Set.Ioo 0 (x i))
        (∏ i : Fin 1, kappaDistFun id (v i) (x i)) := by
  intro v x
  have hcont : ContinuousAt (kappaDistFun id (v 0)) (x 0) :=
    continuousAt_kappaDistFun_of_gt_upper strictMono_id (c := 0) (fun _ _ ↦ le_rfl) (by norm_num)
  have hF1 : kappaDistFun id (v 0) (x 0) = 1 :=
    kappaDistFun_eq_one_of_forall_lt strictMono_id fun _ _ ↦ by norm_num [v, x]
  have hprod : (∏ i : Fin 1, kappaDistFun id (v i) (x i)) = 1 := by
    rw [Fin.prod_univ_one, hF1]
  have hIco : (⋂ i : Fin 1, (v i) ⁻¹' Set.Ico 0 (x i)) = Set.univ := by
    ext n
    simp [v, x]
  have hIoo : (⋂ i : Fin 1, (v i) ⁻¹' Set.Ioo 0 (x i)) = ∅ := by
    ext n
    simp [v, x]
  refine ⟨hcont, ?_, ?_⟩
  · rw [hIco, hprod]
    exact hasKappaDensity_univ strictMono_id
  · rw [hIoo, hprod]
    intro h1
    have h01 := (hasKappaDensity_empty id).unique h1
    norm_num at h01

end Papers.arxiv_2411_02357
