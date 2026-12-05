module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Fixed-Point Iteration, Pseudo-Time-Stepping, and Perturbation Series

Formalization of the fixed-point iteration, pseudo-time-stepping, and regular perturbation series
analysis from Section 3.4 and Appendix B ("Small nonlinearity") of Frame and Towne
(`arXiv:2411.13531`, 2025-10-30): fixed-point iteration and pseudo-time-stepping, index
compositions, formal multilinear perturbation series, and convergence to $O(\varepsilon^{i+1})$.

## Main declarations

- `Papers.arxiv_2411_13531.fixedPointIter`, `Papers.arxiv_2411_13531.IsFixedPoint`,
  `Papers.arxiv_2411_13531.pseudoTimeVectorField`, `Papers.arxiv_2411_13531.eulerStep`,
  `Papers.arxiv_2411_13531.eulerStep_one`,
  `Papers.arxiv_2411_13531.hasDerivAt_const_pseudoTimeVectorField_iff`.
- `Papers.arxiv_2411_13531.finsetIndexCompositions`,
  `Papers.arxiv_2411_13531.card_finsetIndexCompositions_le`,
  `Papers.arxiv_2411_13531.pertSeriesCoeff`, `Papers.arxiv_2411_13531.pertFixedPointIter`,
  `Papers.arxiv_2411_13531.summable_pertSeriesCoeff_term`,
  `Papers.arxiv_2411_13531.pertFixedPointIter_sub_sum_bound`,
  `Papers.arxiv_2411_13531.pertFixedPointIter_sub_sum_isBigO`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section `\label{sec:nonlinear:solve}` (lines 633–662): `\eqref{eq:nonlinear:solve:abstract_form}`
  (`Papers.arxiv_2411_13531.IsFixedPoint`), `\eqref{eq:nonlinear:solving:iteration}`
  (`Papers.arxiv_2411_13531.fixedPointIter`,
  `Papers.arxiv_2411_13531.fixedPointIter_one_of_map_zero`),
  `\eqref{eq:nonlinear:solving:pseudotime}`
  (`Papers.arxiv_2411_13531.pseudoTimeVectorField`, `Papers.arxiv_2411_13531.eulerStep`,
  `Papers.arxiv_2411_13531.eulerStep_one`,
  `Papers.arxiv_2411_13531.hasDerivAt_const_pseudoTimeVectorField_iff`).
- Appendix `\label{app:solution_analysis}` (lines 954–1031):
  - Small nonlinearity (`\eqref{eq:app:sol:system_analytic}`–`\eqref{eq:app:sol:theorem}`):
    `Papers.arxiv_2411_13531.finsetIndexCompositions`,
    `Papers.arxiv_2411_13531.pertSeriesCoeff`, `Papers.arxiv_2411_13531.pertFixedPointIter`,
    `Papers.arxiv_2411_13531.summable_pertSeriesCoeff_term`,
    `Papers.arxiv_2411_13531.pertFixedPointIter_sub_sum_bound`,
    `Papers.arxiv_2411_13531.pertFixedPointIter_sub_sum_isBigO`.

## Formalization Notes

None.
-/

public section

open Filter Topology

open scoped Asymptotics NNReal ENNReal

namespace Papers.arxiv_2411_13531

/-! ### 1. Fixed-Point Iteration and Pseudo-Time-Stepping -/

section FixedPointAlgebra

section AddZero

variable {E : Type*} [AddMonoid E]

/-- Fixed-point iteration sequence $a^{0} = 0$, $a^{i+1} = c + w(a^i)$ for $a = c + w(a)$. -/
def fixedPointIter (c : E) (w : E → E) : ℕ → E := Nat.rec 0 fun _ a ↦ c + w a

/-- Definitional formula for `Papers.arxiv_2411_13531.fixedPointIter`. -/
theorem fixedPointIter_def (c : E) (w : E → E) :
    fixedPointIter c w = Nat.rec 0 fun _ a ↦ c + w a := by rfl

@[simp, grind =]
theorem fixedPointIter_zero (c : E) (w : E → E) : fixedPointIter c w 0 = 0 := by rfl

@[simp, grind =]
theorem fixedPointIter_succ (c : E) (w : E → E) (i : ℕ) :
    fixedPointIter c w (i + 1) = c + w (fixedPointIter c w i) := by rfl

/-- If $w(0) = 0$, then the first fixed-point iterate equals the constant term $c$. -/
theorem fixedPointIter_one_of_map_zero (c : E) {w : E → E} (hw : w 0 = 0) :
    fixedPointIter c w 1 = c := by simp [hw]

/-- Fixed-point predicate $x = c + w(x)$ for the abstract nonlinear system. -/
def IsFixedPoint (c : E) (w : E → E) (x : E) : Prop := x = c + w x

/-- Definitional unfolding of `Papers.arxiv_2411_13531.IsFixedPoint`. -/
theorem isFixedPoint_def (c : E) (w : E → E) (x : E) :
    IsFixedPoint c w x ↔ x = c + w x := by rfl

@[simp, grind =]
theorem isFixedPoint_iff (c : E) (w : E → E) (x : E) :
    IsFixedPoint c w x ↔ x = c + w x := by rfl

/-- Once a fixed point is reached, all subsequent fixed-point iterates remain equal to it. -/
theorem fixedPointIter_succ_eq_self_of_isFixedPoint {c : E} {w : E → E} {i : ℕ}
    (h : IsFixedPoint c w (fixedPointIter c w i)) :
    fixedPointIter c w (i + 1) = fixedPointIter c w i := by
  rw [fixedPointIter_succ, ← (isFixedPoint_iff c w _).mp h]

end AddZero

section AddGroup

variable {E : Type*} [AddCommGroup E]

/-- Pseudo-time vector field $a \mapsto c + w(a) - a$ governing the pseudo-time ODE. -/
def pseudoTimeVectorField (c : E) (w : E → E) (a : E) : E := c + w a - a

/-- Definitional formula for `Papers.arxiv_2411_13531.pseudoTimeVectorField`. -/
theorem pseudoTimeVectorField_def (c : E) (w : E → E) (a : E) :
    pseudoTimeVectorField c w a = c + w a - a := by rfl

@[simp, grind =]
theorem pseudoTimeVectorField_apply (c : E) (w : E → E) (a : E) :
    pseudoTimeVectorField c w a = c + w a - a := by rfl

/-- A point is a fixed point of $x \mapsto c + w(x)$ iff the pseudo-time vector field vanishes. -/
theorem isFixedPoint_iff_pseudoTimeVectorField_eq_zero (c : E) (w : E → E) (a : E) :
    IsFixedPoint c w a ↔ pseudoTimeVectorField c w a = 0 := by
  rw [isFixedPoint_iff, pseudoTimeVectorField_apply, sub_eq_zero, eq_comm]

end AddGroup

section PseudoTimeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Explicit Euler step $a + \Delta\tau \cdot (c + w(a) - a)$ for the pseudo-time ODE. -/
noncomputable def eulerStep (c : E) (w : E → E) (Δτ : ℝ) (a : E) : E := a + Δτ • (c + w a - a)

/-- Definitional formula for `Papers.arxiv_2411_13531.eulerStep`. -/
theorem eulerStep_def (c : E) (w : E → E) (Δτ : ℝ) (a : E) :
    eulerStep c w Δτ a = a + Δτ • (c + w a - a) := by rfl

@[grind =]
theorem eulerStep_apply (c : E) (w : E → E) (Δτ : ℝ) (a : E) :
    eulerStep c w Δτ a = a + Δτ • (c + w a - a) := by rfl

@[simp]
theorem eulerStep_one (c : E) (w : E → E) (a : E) : eulerStep c w 1 a = c + w a := by
  simp [eulerStep_def]

/-- Explicit Euler integration with $\Delta\tau = 1$ coincides with one fixed-point step. -/
theorem eulerStep_one_fixedPointIter (c : E) (w : E → E) (i : ℕ) :
    eulerStep c w 1 (fixedPointIter c w i) = fixedPointIter c w (i + 1) := by simp

/-- A constant trajectory $\tau \mapsto a$ solves the pseudo-time ODE iff $a = c + w(a)$. -/
theorem hasDerivAt_const_pseudoTimeVectorField_iff (c : E) (w : E → E) (a : E) (τ : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ a) (pseudoTimeVectorField c w a) τ ↔ IsFixedPoint c w a := by
  rw [isFixedPoint_iff_pseudoTimeVectorField_eq_zero]
  exact ⟨fun h ↦ h.unique (hasDerivAt_const τ a), fun h ↦ h ▸ hasDerivAt_const τ a⟩

end PseudoTimeNormed

end FixedPointAlgebra

/-! ### 2. Small Nonlinearity: Perturbation Series vs. Fixed-Point Iteration -/

section IndexCompositions

/-- Finite set of all `k`-tuples in `Fin (d + 1)` whose entries sum to `d`. -/
def finsetIndexCompositions (k d : ℕ) : Finset (Fin k → Fin (d + 1)) :=
  Finset.univ.filter fun p ↦ (∑ m : Fin k, (p m : ℕ)) = d

/-- Definitional formula for `Papers.arxiv_2411_13531.finsetIndexCompositions`. -/
theorem finsetIndexCompositions_def (k d : ℕ) :
    finsetIndexCompositions k d =
      Finset.univ.filter fun p : Fin k → Fin (d + 1) ↦ (∑ m : Fin k, (p m : ℕ)) = d := by rfl

@[simp, grind =]
theorem mem_finsetIndexCompositions {k d : ℕ} {p : Fin k → Fin (d + 1)} :
    p ∈ finsetIndexCompositions k d ↔ (∑ m : Fin k, (p m : ℕ)) = d := by
  simp [finsetIndexCompositions_def]

@[simp]
theorem finsetIndexCompositions_zero (k : ℕ) : finsetIndexCompositions k 0 = Finset.univ := by
  ext p
  simp only [mem_finsetIndexCompositions, Finset.mem_univ, iff_true]
  exact Finset.sum_eq_zero fun m _ ↦ Fin.val_eq_zero (p m)

/-- In any composition of `d` into `k` nonnegative parts, at most `d` coordinates are nonzero. -/
theorem card_support_le_of_mem_finsetIndexCompositions {k d : ℕ} {p : Fin k → Fin (d + 1)}
    (hp : p ∈ finsetIndexCompositions k d) :
    (Finset.univ.filter fun m : Fin k ↦ (p m : ℕ) ≠ 0).card ≤ d := by
  calc
    (Finset.univ.filter fun m : Fin k ↦ (p m : ℕ) ≠ 0).card
      = ∑ _m ∈ Finset.univ.filter (fun m : Fin k ↦ (p m : ℕ) ≠ 0), 1 := by simp
    _ ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ (p m : ℕ) ≠ 0), (p m : ℕ) :=
        Finset.sum_le_sum fun m hm ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hm).2
    _ ≤ ∑ m : Fin k, (p m : ℕ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin k ↦ (p m : ℕ) ≠ 0)]
        exact Nat.le_add_right _ _
    _ = d := mem_finsetIndexCompositions.mp hp

/-- The number of weak compositions of `d` into `k` nonnegative integers is bounded by `k ^ d`. -/
theorem card_finsetIndexCompositions_le (k d : ℕ) : (finsetIndexCompositions k d).card ≤ k ^ d := by
  induction d with
  | zero => simp [finsetIndexCompositions_zero]
  | succ j ih =>
    let incAt : Fin k × (Fin k → Fin (j + 1)) → (Fin k → Fin (j + 2)) :=
      fun ⟨m₀, q⟩ m ↦ ⟨if m = m₀ then (q m : ℕ) + 1 else (q m : ℕ), by
        have := (q m).isLt; split_ifs <;> omega⟩
    have hsurj : Set.SurjOn incAt
        (((Finset.univ : Finset (Fin k)) ×ˢ finsetIndexCompositions k j : Finset _) :
          Set (Fin k × (Fin k → Fin (j + 1))))
        (finsetIndexCompositions k (j + 1) : Set (Fin k → Fin (j + 2))) := by
      intro p hp
      have hsum : (∑ m : Fin k, (p m : ℕ)) = j + 1 := mem_finsetIndexCompositions.mp hp
      have hex : ∃ m₀ : Fin k, 0 < (p m₀ : ℕ) := by
        by_contra hno
        have h0 : ∀ m : Fin k, (p m : ℕ) = 0 :=
          fun m ↦ Nat.eq_zero_of_not_pos fun h ↦ hno ⟨m, h⟩
        have hsum0 : (∑ m : Fin k, (p m : ℕ)) = 0 := Finset.sum_eq_zero fun m _ ↦ h0 m
        omega
      obtain ⟨m₀, hm₀⟩ := hex
      let q : Fin k → Fin (j + 1) := fun m ↦ ⟨if m = m₀ then (p m : ℕ) - 1 else (p m : ℕ), by
        split_ifs with hm
        · have := (p m).isLt; omega
        · have hsub : ({m, m₀} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          have hpair : (p m : ℕ) + (p m₀ : ℕ) =
              ∑ t ∈ ({m, m₀} : Finset (Fin k)), (p t : ℕ) :=
            (Finset.sum_pair (f := fun t : Fin k ↦ (p t : ℕ)) hm).symm
          have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin k ↦ (p t : ℕ)) hsub
          omega⟩
      have hupd : Function.update (fun m ↦ (p m : ℕ)) m₀ ((p m₀ : ℕ) - 1) =
          fun m ↦ (q m : ℕ) := by
        ext m; by_cases hm : m = m₀ <;> simp [q, hm, Function.update]
      have hq_mem : q ∈ finsetIndexCompositions k j := by
        rw [mem_finsetIndexCompositions, ← hupd,
          Finset.sum_update_of_mem (Finset.mem_univ m₀), Finset.sdiff_singleton_eq_erase]
        have hsplit := Finset.add_sum_erase Finset.univ (fun m ↦ (p m : ℕ)) (Finset.mem_univ m₀)
        omega
      refine ⟨(m₀, q), by simp [hq_mem], ?_⟩
      ext m; by_cases hm : m = m₀ <;> simp [incAt, q, hm]; omega
    calc
      (finsetIndexCompositions k (j + 1)).card
        ≤ ((Finset.univ : Finset (Fin k)) ×ˢ finsetIndexCompositions k j).card :=
          Finset.card_le_card_of_surjOn incAt hsurj
      _ = k * (finsetIndexCompositions k j).card := by simp [Finset.card_product]
      _ ≤ k * k ^ j := Nat.mul_le_mul_left k ih
      _ = k ^ (j + 1) := by rw [pow_succ']

end IndexCompositions

section PerturbationSeries

section PertDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Regular perturbation series coefficients $x_i$ solving
$x = c + \varepsilon \sum_{k \ge k_0} f_k(x, \dots, x)$: $x_0 = c$ and
$x_{i+1} = \sum_{k \ge k_0} \sum_{i_1 + \dots + i_k = i} f_k(x_{i_1}, \dots, x_{i_k})$. -/
noncomputable def pertSeriesCoeff (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E) :
    ℕ → E
  | 0 => c
  | i + 1 =>
    ∑' k : {k : ℕ // k₀ ≤ k}, ∑ p ∈ finsetIndexCompositions k.1 i,
      f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))
termination_by i => i
decreasing_by exact (p m).isLt

@[simp]
theorem pertSeriesCoeff_zero (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E) :
    pertSeriesCoeff k₀ f c 0 = c := by rw [pertSeriesCoeff]

/-- Recursive formula for the $(i + 1)$-st perturbation series coefficient
`Papers.arxiv_2411_13531.pertSeriesCoeff`. -/
theorem pertSeriesCoeff_succ (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E) (i : ℕ) :
    pertSeriesCoeff k₀ f c (i + 1) =
      ∑' k : {k : ℕ // k₀ ≤ k}, ∑ p ∈ finsetIndexCompositions k.1 i,
        f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) := by rw [pertSeriesCoeff]

/-- Analytic fixed-point iteration $x^0 = c$,
$x^{i+1} = c + \varepsilon \sum_{k \ge k_0} f_k(x^i, \dots, x^i)$. -/
noncomputable def pertFixedPointIter (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E)
    (ε : ℝ) : ℕ → E :=
  Nat.rec c fun _ a ↦ c + ε • ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ a)

/-- Definitional formula for `Papers.arxiv_2411_13531.pertFixedPointIter`. -/
theorem pertFixedPointIter_def (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E) (ε : ℝ) :
    pertFixedPointIter k₀ f c ε =
      Nat.rec c fun _ a ↦ c + ε • ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ a) := by rfl

@[simp]
theorem pertFixedPointIter_zero (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E) (ε : ℝ) :
    pertFixedPointIter k₀ f c ε 0 = c := by rfl

/-- Step recurrence for `Papers.arxiv_2411_13531.pertFixedPointIter`. -/
theorem pertFixedPointIter_succ (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E) (ε : ℝ)
    (i : ℕ) :
    pertFixedPointIter k₀ f c ε (i + 1) =
      c + ε • ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i) := by
  rfl

/-- When $k_0 \ge 1$, `Papers.arxiv_2411_13531.pertFixedPointIter` at index $i$ agrees with
`Papers.arxiv_2411_13531.fixedPointIter`
at index $i + 1$ for $x \mapsto \varepsilon \sum_{k \ge k_0} f_k(x, \dots, x)$. -/
theorem pertFixedPointIter_eq_fixedPointIter_succ {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (f : FormalMultilinearSeries ℂ E E) (c : E) (ε : ℝ) (i : ℕ) :
    pertFixedPointIter k₀ f c ε i =
      fixedPointIter c (fun x ↦ ε • ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ x)) (i + 1) := by
  induction i with
  | zero =>
    let w : E → E := fun x ↦ ε • ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ x)
    have hw0 : w 0 = 0 := by
      have hterm : ∀ k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ (0 : E)) = 0 :=
        fun k ↦ (f k.1).map_coord_zero ⟨0, hk₀.trans k.2⟩ rfl
      simp [w, hterm]
    simpa [pertFixedPointIter_zero, w] using (fixedPointIter_one_of_map_zero c hw0).symm
  | succ i ih => rw [pertFixedPointIter_succ, fixedPointIter_succ, ih]

/-- If `‖c‖₊ < f.radius`, there exists `M > ‖c‖` such that `∑ ‖f k‖ * M ^ k` converges. -/
theorem exists_summable_norm_mul_pow_of_nnnorm_lt_radius (f : FormalMultilinearSeries ℂ E E) {c : E}
    (hc : (‖c‖₊ : ℝ≥0∞) < f.radius) :
    ∃ M > ‖c‖, Summable fun k : ℕ ↦ ‖f k‖ * M ^ k := by
  obtain ⟨M, hMc, hMf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  exact ⟨M, mod_cast hMc, f.summable_norm_mul_pow hMf⟩

private lemma real_smul_eq_complex_smul (a : ℝ) (v : E) : a • v = ((a : ℂ) • v) := by
  rw [← Complex.coe_smul]

private lemma summable_norm_pertFixedPointIter_term_of_norm_le (k₀ : ℕ)
    (f : FormalMultilinearSeries ℂ E E) {M : ℝ} (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k)
    {x : E} (hx : ‖x‖ ≤ M) :
    Summable fun k : {k : ℕ // k₀ ≤ k} ↦ ‖f k.1 (fun _ ↦ x)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hf.subtype fun k ↦ k₀ ≤ k)
  simpa using (f k.1).le_opNorm_mul_pow_of_le (b := M) (by
    rw [pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans hx)]; exact fun _ ↦ hx)

private lemma multilinear_sum_expansion (k n : ℕ)
    (g : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (x : ℕ → E) (ε : ℝ) :
    g (fun _ ↦ ∑ j ∈ Finset.range (n + 1), (ε ^ j) • x j) -
        ∑ d ∈ Finset.range (n + 1), (ε ^ d) •
          ∑ p ∈ finsetIndexCompositions k d, g (fun m ↦ x (p m : ℕ)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → Fin (n + 1) ↦
          n + 1 ≤ ∑ m : Fin k, (p m : ℕ)),
        (ε ^ (∑ m : Fin k, (p m : ℕ))) • g (fun m ↦ x (p m : ℕ)) := by
  have hLHS : g (fun _ ↦ ∑ j ∈ Finset.range (n + 1), (ε ^ j) • x j) =
      ∑ p : Fin k → Fin (n + 1),
        (ε ^ (∑ m : Fin k, (p m : ℕ))) • g (fun m ↦ x (p m : ℕ)) := by
    have harg : (fun _ : Fin k ↦ ∑ j ∈ Finset.range (n + 1), (ε ^ j) • x j) =
        fun _ : Fin k ↦ ∑ j : Fin (n + 1), (ε ^ (j : ℕ)) • x (j : ℕ) := by
      ext1 _; exact (Fin.sum_univ_eq_sum_range (fun j ↦ (ε ^ j) • x j) (n + 1)).symm
    rw [harg, g.map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsmul : (fun m : Fin k ↦ (ε ^ (p m : ℕ)) • x (p m : ℕ)) =
        fun m : Fin k ↦ ((ε ^ (p m : ℕ) : ℝ) : ℂ) • x (p m : ℕ) := by
      ext1 m; exact real_smul_eq_complex_smul _ _
    rw [hsmul, g.map_smul_univ]
    have hprod : (∏ m : Fin k, ((ε ^ (p m : ℕ) : ℝ) : ℂ)) =
        (((ε ^ (∑ m : Fin k, (p m : ℕ)) : ℝ) : ℂ)) := by
      norm_cast; exact Finset.prod_pow_eq_pow_sum Finset.univ (fun m ↦ (p m : ℕ)) ε
    rw [hprod, ← real_smul_eq_complex_smul]
  rw [hLHS]
  let F : (Fin k → Fin (n + 1)) → E :=
    fun p ↦ (ε ^ (∑ m : Fin k, (p m : ℕ))) • g (fun m ↦ x (p m : ℕ))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin k → Fin (n + 1) ↦ ∑ m : Fin k, (p m : ℕ) ≤ n) F]
  have hnot : (Finset.univ.filter fun p : Fin k → Fin (n + 1) ↦
      ¬ (∑ m : Fin k, (p m : ℕ) ≤ n)) =
      Finset.univ.filter fun p : Fin k → Fin (n + 1) ↦ n + 1 ≤ ∑ m : Fin k, (p m : ℕ) := by
    ext p; simp
  rw [hnot]
  have hle_eq :
      ∑ d ∈ Finset.range (n + 1), (ε ^ d) •
          ∑ p ∈ finsetIndexCompositions k d, g (fun m ↦ x (p m : ℕ)) =
        ∑ p ∈ Finset.univ.filter
          (fun p : Fin k → Fin (n + 1) ↦ ∑ m : Fin k, (p m : ℕ) ≤ n), F p := by
    have hmaps : ∀ p ∈ Finset.univ.filter
        (fun p : Fin k → Fin (n + 1) ↦ ∑ m : Fin k, (p m : ℕ) ≤ n),
        (∑ m : Fin k, (p m : ℕ)) ∈ Finset.range (n + 1) := fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_lt : d < n + 1 := Finset.mem_range.mp hd
    have hd_le : d + 1 ≤ n + 1 := Nat.succ_le_of_lt hd_lt
    rw [Finset.smul_sum]
    refine Finset.sum_nbij (fun (p : Fin k → Fin (d + 1)) m ↦ Fin.castLE hd_le (p m))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castLE,
        mem_finsetIndexCompositions.mp hp, and_true, true_and]
      exact Nat.le_of_lt_succ hd_lt
    · intro p₁ _ p₂ _ h
      funext m; exact Fin.ext (congr_arg (Fin.val : Fin (n + 1) → ℕ) (congr_fun h m))
    · intro q hq
      have hq_sum : ∑ t : Fin k, (q t : ℕ) = d := (Finset.mem_filter.mp hq).2
      refine ⟨fun m ↦ ⟨(q m : ℕ), ?_⟩, ?_, by ext m; rfl⟩
      · have hle := Finset.single_le_sum (f := fun t : Fin k ↦ (q t : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
        omega
      · simp [hq_sum]
    · intro p hp
      simp only [F, Fin.val_castLE, mem_finsetIndexCompositions.mp hp]
  rw [← hle_eq, add_sub_cancel_left]

private lemma pertIter_step_pieceA_le {k : ℕ} (g : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    {x y : E} {r₀ C₀ a : ℝ} (hr₀ : 0 < r₀) (hx : ‖x‖ ≤ r₀) (hy : ‖y‖ ≤ r₀)
    (hxy : ‖x - y‖ ≤ C₀ * a) :
    ‖g (fun _ ↦ x) - g (fun _ ↦ y)‖ ≤ ((k : ℝ) * ‖g‖ * r₀ ^ k / r₀ * C₀) * a := by
  have hlip := g.norm_image_sub_le (fun _ ↦ x) (fun _ ↦ y)
  rw [Fintype.card_fin] at hlip
  have hpi₁ : ‖(fun _ : Fin k ↦ x)‖ ≤ r₀ := (pi_norm_le_iff_of_nonneg hr₀.le).mpr fun _ ↦ hx
  have hpi₂ : ‖(fun _ : Fin k ↦ y)‖ ≤ r₀ := (pi_norm_le_iff_of_nonneg hr₀.le).mpr fun _ ↦ hy
  have hmax : max ‖(fun _ : Fin k ↦ x)‖ ‖(fun _ : Fin k ↦ y)‖ ≤ r₀ := max_le hpi₁ hpi₂
  have hdiff : ‖(fun _ : Fin k ↦ x) - (fun _ : Fin k ↦ y)‖ ≤ C₀ * a :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl).trans hxy
  have hk_pow : (k : ℝ) * r₀ ^ (k - 1) ≤ (k : ℝ) * r₀ ^ k / r₀ := by
    rcases k with _ | k'
    · simp
    · rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr₀.ne']
  have hC₀a : 0 ≤ C₀ * a := (norm_nonneg _).trans hxy
  calc
    ‖g (fun _ ↦ x) - g (fun _ ↦ y)‖
      ≤ ‖g‖ * k * max ‖(fun _ : Fin k ↦ x)‖ ‖(fun _ : Fin k ↦ y)‖ ^ (k - 1) *
          ‖(fun _ : Fin k ↦ x) - (fun _ : Fin k ↦ y)‖ := hlip
    _ ≤ ‖g‖ * k * r₀ ^ (k - 1) * (C₀ * a) := by gcongr
    _ = ‖g‖ * ((k : ℝ) * r₀ ^ (k - 1)) * (C₀ * a) := by ring
    _ ≤ ‖g‖ * ((k : ℝ) * r₀ ^ k / r₀) * (C₀ * a) := by gcongr
    _ = ((k : ℝ) * ‖g‖ * r₀ ^ k / r₀ * C₀) * a := by ring

private lemma pertIter_step_pieceB_le {k i : ℕ}
    (g : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (x : ℕ → E) {ε θ M : ℝ}
    (hθ : 0 < θ) (hεθ : |ε| ≤ θ)
    (hS : ∑ j : Fin (i + 1), θ ^ (j : ℕ) * ‖x (j : ℕ)‖ ≤ M) :
    ‖g (fun _ ↦ ∑ j ∈ Finset.range (i + 1), (ε ^ j) • x j) -
        ∑ d ∈ Finset.range (i + 1), (ε ^ d) •
          ∑ p ∈ finsetIndexCompositions k d, g (fun m ↦ x (p m : ℕ))‖ ≤
      ((θ ^ (i + 1))⁻¹ * (‖g‖ * M ^ k)) * |ε| ^ (i + 1) := by
  rw [multilinear_sum_expansion k i g x ε]
  let H_k := Finset.univ.filter fun p : Fin k → Fin (i + 1) ↦ i + 1 ≤ ∑ m : Fin k, (p m : ℕ)
  have hnorm_sum :
      ‖∑ p ∈ H_k, (ε ^ (∑ m : Fin k, (p m : ℕ))) • g (fun m ↦ x (p m : ℕ))‖ ≤
        ∑ p ∈ H_k, |ε| ^ (∑ m : Fin k, (p m : ℕ)) * ‖g (fun m ↦ x (p m : ℕ))‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow])
  have hpow_ratio : ∀ p ∈ H_k, |ε| ^ (∑ m : Fin k, (p m : ℕ)) ≤
      (θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1) * θ ^ (∑ m : Fin k, (p m : ℕ)) := fun p hp ↦ by
    have hle := pow_le_pow_of_le_one (div_nonneg (abs_nonneg ε) hθ.le) ((div_le_one hθ).mpr hεθ)
      (Finset.mem_filter.mp hp).2
    have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hθ.le (∑ m : Fin k, (p m : ℕ)))
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hθ.ne'), div_pow] at hmul
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
  have hsub_le :
      ∑ p ∈ H_k, |ε| ^ (∑ m : Fin k, (p m : ℕ)) * ‖g (fun m ↦ x (p m : ℕ))‖ ≤
        ((θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1)) * (‖g‖ *
          ∑ p : Fin k → Fin (i + 1), ∏ m : Fin k, (θ ^ (p m : ℕ) * ‖x (p m : ℕ)‖)) := by
    calc
      ∑ p ∈ H_k, |ε| ^ (∑ m : Fin k, (p m : ℕ)) * ‖g (fun m ↦ x (p m : ℕ))‖
        ≤ ∑ p ∈ H_k, ((θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1)) *
            (θ ^ (∑ m : Fin k, (p m : ℕ)) * (‖g‖ * ∏ m : Fin k, ‖x (p m : ℕ)‖)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have := mul_le_mul (hpow_ratio p hp) (g.le_opNorm (fun m ↦ x (p m : ℕ)))
              (norm_nonneg _) (by positivity)
            exact this.trans_eq (by ring)
      _ ≤ ∑ p : Fin k → Fin (i + 1), ((θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1)) *
            (θ ^ (∑ m : Fin k, (p m : ℕ)) * (‖g‖ * ∏ m : Fin k, ‖x (p m : ℕ)‖)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H_k) (fun _ _ _ ↦ by positivity)
      _ = ((θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1)) * (‖g‖ *
            ∑ p : Fin k → Fin (i + 1), ∏ m : Fin k, (θ ^ (p m : ℕ) * ‖x (p m : ℕ)‖)) := by
          rw [← Finset.mul_sum]
          simp_rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, mul_left_comm _ ‖g‖,
            ← Finset.mul_sum]
          ring
  have hpow_sum :
      ∑ p : Fin k → Fin (i + 1), ∏ m : Fin k, (θ ^ (p m : ℕ) * ‖x (p m : ℕ)‖) =
        (∑ j : Fin (i + 1), θ ^ (j : ℕ) * ‖x (j : ℕ)‖) ^ k := by
    simpa [Fintype.card_fin] using
      (Finset.sum_pow' (Finset.univ : Finset (Fin (i + 1)))
        (fun j ↦ θ ^ (j : ℕ) * ‖x (j : ℕ)‖) k).symm
  have hS_nn : 0 ≤ ∑ j : Fin (i + 1), θ ^ (j : ℕ) * ‖x (j : ℕ)‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    ‖∑ p ∈ H_k, (ε ^ (∑ m : Fin k, (p m : ℕ))) • g (fun m ↦ x (p m : ℕ))‖
      ≤ _ := hnorm_sum
    _ ≤ ((θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1)) *
          (‖g‖ * (∑ j : Fin (i + 1), θ ^ (j : ℕ) * ‖x (j : ℕ)‖) ^ k) := by
        rwa [hpow_sum] at hsub_le
    _ ≤ ((θ ^ (i + 1))⁻¹ * |ε| ^ (i + 1)) * (‖g‖ * M ^ k) := by gcongr
    _ = ((θ ^ (i + 1))⁻¹ * (‖g‖ * M ^ k)) * |ε| ^ (i + 1) := by ring

private lemma summable_natCast_pow_mul_norm_mul_pow (f : FormalMultilinearSeries ℂ E E)
    {r M : ℝ} (hr : 0 ≤ r) (hrM : r < M) (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) (i : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ i * ‖f k‖ * r ^ k := by
  have hM : 0 < M := hr.trans_lt hrM
  obtain ⟨C, hC⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one i (div_nonneg hr hM.le)
    ((div_lt_one hM).mpr hrM)).bddAbove_range
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hf.mul_left C)
  have hk_le : (k : ℝ) ^ i * (r / M) ^ k ≤ C := hC ⟨k, rfl⟩
  calc
    (k : ℝ) ^ i * ‖f k‖ * r ^ k
      = ‖f k‖ * M ^ k * ((k : ℝ) ^ i * (r / M) ^ k) := by rw [div_pow]; field_simp [hM.ne']
    _ ≤ ‖f k‖ * M ^ k * C := by gcongr
    _ = C * (‖f k‖ * M ^ k) := mul_comm _ _

private lemma summable_norm_pertSeriesCoeff_term_of_lt (k₀ : ℕ)
    (f : FormalMultilinearSeries ℂ E E) (c : E) {M : ℝ} (hMc : ‖c‖ < M)
    (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) (i : ℕ) :
    Summable fun k : {k : ℕ // k₀ ≤ k} ↦
      ∑ p ∈ finsetIndexCompositions k.1 i, ‖f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖ := by
  obtain ⟨r, hcr, hrM⟩ := exists_between hMc
  have hr : 0 < r := (norm_nonneg c).trans_lt hcr
  let B : ℝ := r + ∑ j ∈ Finset.range (i + 1), ‖pertSeriesCoeff k₀ f c j‖
  have hrB : r ≤ B := by
    have hnn := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (i + 1)) ↦
      norm_nonneg (pertSeriesCoeff k₀ f c j)
    dsimp only [B]; linarith
  have hbound_j : ∀ j ∈ Finset.range (i + 1), ‖pertSeriesCoeff k₀ f c j‖ ≤ B := fun j hj ↦ by
    have hle := Finset.single_le_sum (fun t _ ↦ norm_nonneg (pertSeriesCoeff k₀ f c t)) hj
    dsimp only [B]; linarith
  let D : ℝ := (B / r) ^ i
  have hBr1 : 1 ≤ B / r := (one_le_div hr).mpr hrB
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (((summable_natCast_pow_mul_norm_mul_pow f hr.le hrM hf i).mul_left D).subtype _)
  have hterm : ∀ p ∈ finsetIndexCompositions k.1 i,
      ‖f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖ ≤ D * (‖f k.1‖ * r ^ k.1) := by
    intro p hp
    let S : Finset (Fin k.1) := Finset.univ.filter fun m : Fin k.1 ↦ (p m : ℕ) ≠ 0
    have hprod_S : ∏ m ∈ S, ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖ ≤ B ^ S.card := by
      calc
        ∏ m ∈ S, ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖ ≤ ∏ _m ∈ S, B := by
          gcongr with m
          exact hbound_j (p m : ℕ) (Finset.mem_range.mpr (p m).isLt)
        _ = B ^ S.card := Finset.prod_const _
    have hprod_Sc : ∏ m ∈ Sᶜ, ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖ ≤ r ^ Sᶜ.card := by
      calc
        ∏ m ∈ Sᶜ, ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖ ≤ ∏ _m ∈ Sᶜ, r := by
          gcongr with m hm
          have hm0 : (p m : ℕ) = 0 := by simpa [S] using hm
          rw [hm0, pertSeriesCoeff_zero]; exact hcr.le
        _ = r ^ Sᶜ.card := Finset.prod_const _
    have hcard_add : S.card + Sᶜ.card = k.1 := by
      simp [Fintype.card_fin]
    have hprod_all : ∏ m : Fin k.1, ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖ ≤ D * r ^ k.1 := by
      rw [← Finset.prod_mul_prod_compl S (fun m ↦ ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖)]
      calc
        (∏ m ∈ S, _) * (∏ m ∈ Sᶜ, _) ≤ B ^ S.card * r ^ Sᶜ.card :=
          mul_le_mul hprod_S hprod_Sc (by positivity) (by positivity)
        _ = (B / r) ^ S.card * (r ^ S.card * r ^ Sᶜ.card) := by
            rw [div_pow]; field_simp [hr.ne']
        _ = (B / r) ^ S.card * r ^ k.1 := by rw [← pow_add, hcard_add]
        _ ≤ D * r ^ k.1 := by
            gcongr; exact pow_le_pow_right₀ hBr1 (card_support_le_of_mem_finsetIndexCompositions hp)
    calc
      ‖f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖
        ≤ ‖f k.1‖ * ∏ m : Fin k.1, ‖pertSeriesCoeff k₀ f c (p m : ℕ)‖ := (f k.1).le_opNorm _
      _ ≤ ‖f k.1‖ * (D * r ^ k.1) := by gcongr
      _ = D * (‖f k.1‖ * r ^ k.1) := by ring
  calc
    ∑ p ∈ finsetIndexCompositions k.1 i, ‖f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖
      ≤ ∑ _p ∈ finsetIndexCompositions k.1 i, (D * (‖f k.1‖ * r ^ k.1)) := Finset.sum_le_sum hterm
    _ = ((finsetIndexCompositions k.1 i).card : ℝ) * (D * (‖f k.1‖ * r ^ k.1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k.1 : ℝ) ^ i * (D * (‖f k.1‖ * r ^ k.1)) := by
        gcongr; exact_mod_cast card_finsetIndexCompositions_le k.1 i
    _ = D * ((k.1 : ℝ) ^ i * ‖f k.1‖ * r ^ k.1) := by ring

private lemma exists_theta_partialSum_le (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E)
    {r₀ : ℝ} (hcr₀ : ‖c‖ < r₀) (i : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∑ j : Fin (i + 1), θ ^ (j : ℕ) * ‖pertSeriesCoeff k₀ f c (j : ℕ)‖ ≤ r₀ := by
  let A : ℝ := ∑ j ∈ Finset.range i, ‖pertSeriesCoeff k₀ f c (j + 1)‖
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let θ : ℝ := min 1 ((r₀ - ‖c‖) / (A + 1))
  have hθ_pos : 0 < θ := lt_min one_pos (div_pos (sub_pos.mpr hcr₀) (by linarith))
  have hθ_le_one : θ ≤ 1 := min_le_left _ _
  have hθ_bound : θ * A ≤ r₀ - ‖c‖ := by
    have hdiv : A / (A + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    calc
      θ * A ≤ ((r₀ - ‖c‖) / (A + 1)) * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA_nn
      _ = (r₀ - ‖c‖) * (A / (A + 1)) := by ring
      _ ≤ (r₀ - ‖c‖) * 1 := mul_le_mul_of_nonneg_left hdiv (sub_pos.mpr hcr₀).le
      _ = r₀ - ‖c‖ := mul_one _
  refine ⟨θ, hθ_pos, hθ_le_one, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, pertSeriesCoeff_zero, Fin.val_succ]
  have htail : ∑ j : Fin i, θ ^ ((j : ℕ) + 1) * ‖pertSeriesCoeff k₀ f c ((j : ℕ) + 1)‖ ≤
      θ * A := by
    calc
      ∑ j : Fin i, θ ^ ((j : ℕ) + 1) * ‖pertSeriesCoeff k₀ f c ((j : ℕ) + 1)‖
        ≤ ∑ j : Fin i, θ * ‖pertSeriesCoeff k₀ f c ((j : ℕ) + 1)‖ := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            simpa using pow_le_pow_of_le_one hθ_pos.le hθ_le_one (Nat.le_add_left 1 (j : ℕ))
      _ = θ * A := by
          rw [← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun j ↦ ‖pertSeriesCoeff k₀ f c (j + 1)‖) i]
  linarith

end PertDefs

section PertConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- For any formal multilinear series converging on a disk strictly larger than `‖c‖`, the
infinite series defining the $i$-th perturbation coefficient
`Papers.arxiv_2411_13531.pertSeriesCoeff` converges
absolutely for every $i$. -/
theorem summable_pertSeriesCoeff_term (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E)
    (hconv : ∃ M > ‖c‖, Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) (i : ℕ) :
    Summable fun k : {k : ℕ // k₀ ≤ k} ↦
      ∑ p ∈ finsetIndexCompositions k.1 i, f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) := by
  obtain ⟨M, hMc, hf⟩ := hconv
  exact Summable.of_norm_bounded (summable_norm_pertSeriesCoeff_term_of_lt k₀ f c hMc hf i)
    fun k ↦ norm_sum_le _ _

/-- Vector summability of `∑' k : {k // k₀ ≤ k}, f k (fun _ ↦ x)` when `‖x‖ ≤ M` and
`∑ ‖f k‖ * M ^ k` converges. -/
theorem summable_pertFixedPointIter_term_of_norm_le (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E)
    {M : ℝ} (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) {x : E} (hx : ‖x‖ ≤ M) :
    Summable fun k : {k : ℕ // k₀ ≤ k} ↦ f k.1 (fun _ ↦ x) := by
  refine Summable.of_norm_bounded (hf.subtype fun k ↦ k₀ ≤ k) fun k ↦ ?_
  simpa using (f k.1).le_opNorm_mul_pow_of_le (b := M) (by
    rw [pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans hx)]; exact fun _ ↦ hx)

private lemma pertSeriesCoeff_partialSum_eq (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E)
    (c : E) {M : ℝ} (hMc : ‖c‖ < M) (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k)
    (i : ℕ) (ε : ℝ) :
    ∑ j ∈ Finset.range (i + 2), (ε ^ j) • pertSeriesCoeff k₀ f c j =
      c + ε • ∑' k : {k : ℕ // k₀ ≤ k}, ∑ d ∈ Finset.range (i + 1),
        (ε ^ d) • ∑ p ∈ finsetIndexCompositions k.1 d,
          f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) := by
  have hsum_d : ∀ d ∈ Finset.range (i + 1),
      Summable fun k : {k : ℕ // k₀ ≤ k} ↦ (ε ^ d) •
        ∑ p ∈ finsetIndexCompositions k.1 d, f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) :=
    fun d _ ↦ (summable_pertSeriesCoeff_term k₀ f c ⟨M, hMc, hf⟩ d).const_smul (ε ^ d)
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_smul, pertSeriesCoeff_zero, add_comm _ c]
  congr 1
  have hpull :
      ∑ d ∈ Finset.range (i + 1), (ε ^ (d + 1)) • pertSeriesCoeff k₀ f c (d + 1) =
        ε • ∑ d ∈ Finset.range (i + 1), (ε ^ d) • pertSeriesCoeff k₀ f c (d + 1) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_succ', mul_smul]
  rw [hpull]
  congr 1
  calc
    ∑ d ∈ Finset.range (i + 1), (ε ^ d) • pertSeriesCoeff k₀ f c (d + 1)
      = ∑ d ∈ Finset.range (i + 1), ∑' k : {k : ℕ // k₀ ≤ k}, (ε ^ d) •
          ∑ p ∈ finsetIndexCompositions k.1 d,
            f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) :=
          Finset.sum_congr rfl fun d _ ↦ by
            rw [pertSeriesCoeff_succ]
            exact ((summable_pertSeriesCoeff_term k₀ f c ⟨M, hMc, hf⟩ d).tsum_const_smul
              (ε ^ d)).symm
    _ = ∑' k : {k : ℕ // k₀ ≤ k}, ∑ d ∈ Finset.range (i + 1),
          (ε ^ d) • ∑ p ∈ finsetIndexCompositions k.1 d,
            f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) :=
        (Summable.tsum_finsetSum hsum_d).symm

private lemma pertFixedPointIter_sub_sum_bound_aux (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E)
    (c : E) {M r₀ : ℝ} (hcr₀ : ‖c‖ < r₀) (hr₀M : r₀ < M)
    (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) (i : ℕ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ δ →
      (∀ j ≤ i, ‖pertFixedPointIter k₀ f c ε j‖ ≤ r₀) ∧
      ‖pertFixedPointIter k₀ f c ε i -
        ∑ j ∈ Finset.range (i + 1), (ε ^ j) • pertSeriesCoeff k₀ f c j‖ ≤ C * |ε| ^ (i + 1) := by
  have hr₀ : 0 < r₀ := (norm_nonneg c).trans_lt hcr₀
  have hMc : ‖c‖ < M := hcr₀.trans hr₀M
  induction i with
  | zero =>
    refine ⟨1, one_pos, 0, le_rfl, fun ε _ ↦ ⟨?_, by simp⟩⟩
    intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; simpa using hcr₀.le
  | succ i ih =>
    obtain ⟨δ₀, hδ₀, C₀, hC₀, hIH⟩ := ih
    let K_f : ℝ := ∑' k : ℕ, ‖f k‖ * M ^ k
    have hK_f_nn : 0 ≤ K_f :=
      tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (hr₀.le.trans hr₀M.le) k)
    have hsum_A : Summable fun k : ℕ ↦ (k : ℝ) * ‖f k‖ * r₀ ^ k / r₀ := by
      simpa [pow_one] using (summable_natCast_pow_mul_norm_mul_pow f hr₀.le hr₀M hf 1).div_const r₀
    let K_A : ℝ := ∑' k : ℕ, (k : ℝ) * ‖f k‖ * r₀ ^ k / r₀
    have hK_A_nn : 0 ≤ K_A := tsum_nonneg fun k ↦ by positivity
    obtain ⟨θ, hθ_pos, _, hS_theta⟩ := exists_theta_partialSum_le k₀ f c hcr₀ i
    let δ₁ : ℝ := (r₀ - ‖c‖) / (K_f + 1)
    let δ : ℝ := min δ₀ (min θ δ₁)
    let C : ℝ := K_A * C₀ + (θ ^ (i + 1))⁻¹ * K_f
    refine ⟨δ, lt_min hδ₀ (lt_min hθ_pos (div_pos (sub_pos.mpr hcr₀) (by linarith))),
      C, by positivity, fun ε hε ↦ ?_⟩
    have hε₀ : |ε| ≤ δ₀ := hε.trans (min_le_left _ _)
    have hεθ : |ε| ≤ θ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεδ₁ : |ε| ≤ δ₁ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hiter_le, hIH_err⟩ := hIH ε hε₀
    have hxi_le : ‖pertFixedPointIter k₀ f c ε i‖ ≤ r₀ := hiter_le i le_rfl
    have hsum_iter := summable_pertFixedPointIter_term_of_norm_le k₀ f hf (hxi_le.trans hr₀M.le)
    have hsum_norm_iter :=
      summable_norm_pertFixedPointIter_term_of_norm_le k₀ f hf (hxi_le.trans hr₀M.le)
    have hnorm_sum_iter :
        ‖∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖ ≤ K_f := by
      have hle : ∀ k : {k : ℕ // k₀ ≤ k},
          ‖f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖ ≤ ‖f k.1‖ * M ^ k.1 := fun k ↦ by
        simpa using (f k.1).le_opNorm_mul_pow_of_le (b := M) (by
          rw [pi_norm_le_iff_of_nonneg (hr₀.le.trans hr₀M.le)]
          exact fun _ ↦ hxi_le.trans hr₀M.le)
      calc
        ‖∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖
          ≤ ∑' k : {k : ℕ // k₀ ≤ k}, ‖f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖ :=
              norm_tsum_le_tsum_norm hsum_norm_iter
        _ ≤ ∑' k : {k : ℕ // k₀ ≤ k}, ‖f k.1‖ * M ^ k.1 :=
              hsum_norm_iter.tsum_le_tsum hle (hf.subtype fun k ↦ k₀ ≤ k)
        _ ≤ K_f := hf.tsum_subtype_le (fun k ↦ ‖f k‖ * M ^ k) {k : ℕ | k₀ ≤ k}
              (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (hr₀.le.trans hr₀M.le) k))
    have hxsucc_le : ‖pertFixedPointIter k₀ f c ε (i + 1)‖ ≤ r₀ := by
      rw [pertFixedPointIter_succ]
      have hdiv : K_f / (K_f + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      calc
        ‖c + ε • ∑' k : {k : ℕ // k₀ ≤ k}, f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖
          ≤ ‖c‖ + ‖ε • ∑' k : {k : ℕ // k₀ ≤ k},
              f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖ := norm_add_le c _
        _ = ‖c‖ + |ε| * ‖∑' k : {k : ℕ // k₀ ≤ k},
              f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖c‖ + δ₁ * K_f := by gcongr
        _ = ‖c‖ + (r₀ - ‖c‖) * (K_f / (K_f + 1)) := by dsimp only [δ₁]; ring
        _ ≤ ‖c‖ + (r₀ - ‖c‖) * 1 := by gcongr
        _ = r₀ := by ring
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
      · exact hxsucc_le
      · exact hiter_le j (Nat.lt_succ_iff.mp hjlt)
    · let S_i : E := ∑ j ∈ Finset.range (i + 1), (ε ^ j) • pertSeriesCoeff k₀ f c j
      have hS_i_norm : ‖S_i‖ ≤ r₀ := by
        dsimp only [S_i]
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (ε ^ j) • pertSeriesCoeff k₀ f c j) (i + 1)]
        calc
          ‖∑ j : Fin (i + 1), (ε ^ (j : ℕ)) • pertSeriesCoeff k₀ f c (j : ℕ)‖
            ≤ ∑ j : Fin (i + 1), |ε| ^ (j : ℕ) * ‖pertSeriesCoeff k₀ f c (j : ℕ)‖ :=
                (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
                  rw [norm_smul, Real.norm_eq_abs, abs_pow])
          _ ≤ ∑ j : Fin (i + 1), θ ^ (j : ℕ) * ‖pertSeriesCoeff k₀ f c (j : ℕ)‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_; gcongr
          _ ≤ r₀ := hS_theta
      have hsum_d : ∀ d ∈ Finset.range (i + 1),
          Summable fun k : {k : ℕ // k₀ ≤ k} ↦ (ε ^ d) •
            ∑ p ∈ finsetIndexCompositions k.1 d, f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)) :=
        fun d _ ↦ (summable_pertSeriesCoeff_term k₀ f c ⟨M, hMc, hf⟩ d).const_smul (ε ^ d)
      have hterm_bound : ∀ k : {k : ℕ // k₀ ≤ k},
          ‖f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i) -
            ∑ d ∈ Finset.range (i + 1), (ε ^ d) • ∑ p ∈ finsetIndexCompositions k.1 d,
              f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖ ≤
            ((k.1 : ℝ) * ‖f k.1‖ * r₀ ^ k.1 / r₀ * C₀ +
              (θ ^ (i + 1))⁻¹ * (‖f k.1‖ * M ^ k.1)) * |ε| ^ (i + 1) := fun k ↦
        (norm_sub_le_norm_sub_add_norm_sub _ (f k.1 (fun _ ↦ S_i)) _).trans
          ((add_le_add (pertIter_step_pieceA_le (f k.1) hr₀ hxi_le hS_i_norm hIH_err)
            (pertIter_step_pieceB_le (f k.1) (pertSeriesCoeff k₀ f c) hθ_pos hεθ
              (hS_theta.trans hr₀M.le))).trans_eq (by ring))
      have hsum_maj : Summable fun k : ℕ ↦
          ((k : ℝ) * ‖f k‖ * r₀ ^ k / r₀ * C₀ +
            (θ ^ (i + 1))⁻¹ * (‖f k‖ * M ^ k)) * |ε| ^ (i + 1) :=
        ((hsum_A.mul_right C₀).add (hf.mul_left (θ ^ (i + 1))⁻¹)).mul_right (|ε| ^ (i + 1))
      have hsum_norm_diff : Summable fun k : {k : ℕ // k₀ ≤ k} ↦
          ‖f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i) -
            ∑ d ∈ Finset.range (i + 1), (ε ^ d) • ∑ p ∈ finsetIndexCompositions k.1 d,
              f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound
          (hsum_maj.subtype fun k ↦ k₀ ≤ k)
      have htsum_bound :
          ‖∑' k : {k : ℕ // k₀ ≤ k},
              (f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i) -
                ∑ d ∈ Finset.range (i + 1), (ε ^ d) • ∑ p ∈ finsetIndexCompositions k.1 d,
                  f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ)))‖ ≤ C * |ε| ^ (i + 1) := by
        calc
          ‖∑' k : {k : ℕ // k₀ ≤ k}, _‖
            ≤ ∑' k : {k : ℕ // k₀ ≤ k},
                ‖f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε i) -
                  ∑ d ∈ Finset.range (i + 1), (ε ^ d) • ∑ p ∈ finsetIndexCompositions k.1 d,
                    f k.1 (fun m ↦ pertSeriesCoeff k₀ f c (p m : ℕ))‖ :=
                norm_tsum_le_tsum_norm hsum_norm_diff
          _ ≤ ∑' k : {k : ℕ // k₀ ≤ k}, ((k.1 : ℝ) * ‖f k.1‖ * r₀ ^ k.1 / r₀ * C₀ +
                  (θ ^ (i + 1))⁻¹ * (‖f k.1‖ * M ^ k.1)) * |ε| ^ (i + 1) :=
                hsum_norm_diff.tsum_le_tsum hterm_bound (hsum_maj.subtype fun k ↦ k₀ ≤ k)
          _ ≤ ∑' k : ℕ, ((k : ℝ) * ‖f k‖ * r₀ ^ k / r₀ * C₀ +
                  (θ ^ (i + 1))⁻¹ * (‖f k‖ * M ^ k)) * |ε| ^ (i + 1) :=
                hsum_maj.tsum_subtype_le (fun k : ℕ ↦ ((k : ℝ) * ‖f k‖ * r₀ ^ k / r₀ * C₀ +
                  (θ ^ (i + 1))⁻¹ * (‖f k‖ * M ^ k)) * |ε| ^ (i + 1)) {k : ℕ | k₀ ≤ k}
                  (fun k : ℕ ↦ mul_nonneg (add_nonneg
                    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k)
                      (norm_nonneg (f k))) (pow_nonneg hr₀.le k)) hr₀.le) hC₀)
                    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ_pos.le _))
                      (mul_nonneg (norm_nonneg (f k)) (pow_nonneg (hr₀.le.trans hr₀M.le) k))))
                    (pow_nonneg (abs_nonneg ε) _))
          _ = C * |ε| ^ (i + 1) := by
                rw [tsum_mul_right,
                  Summable.tsum_add (hsum_A.mul_right C₀) (hf.mul_left (θ ^ (i + 1))⁻¹),
                  tsum_mul_right, tsum_mul_left]
      rw [pertFixedPointIter_succ, pertSeriesCoeff_partialSum_eq k₀ f c hMc hf i ε,
        add_sub_add_left_eq_sub, ← smul_sub, ← hsum_iter.tsum_sub (summable_sum hsum_d),
        norm_smul, Real.norm_eq_abs]
      calc
        |ε| * ‖∑' k : {k : ℕ // k₀ ≤ k}, _‖ ≤ |ε| * (C * |ε| ^ (i + 1)) := by gcongr
        _ = C * |ε| ^ (i + 2) := by rw [pow_succ']; ring

/-- For every order `i`, there exist `δ > 0` and `C ≥ 0` such that whenever `|ε| ≤ δ`, all
fixed-point iterates up to `i` stay strictly inside radius `M` (with convergent series at each
step) and the `i`-th iterate matches the `i`-th partial perturbation series up to
`C * |ε| ^ (i + 1)`. -/
theorem pertFixedPointIter_sub_sum_bound (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E)
    {M : ℝ} (hMc : ‖c‖ < M) (hf : Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) (i : ℕ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ δ →
      (∀ j ≤ i, ‖pertFixedPointIter k₀ f c ε j‖ < M) ∧
      (∀ j ≤ i, Summable fun k : {k : ℕ // k₀ ≤ k} ↦
        f k.1 (fun _ ↦ pertFixedPointIter k₀ f c ε j)) ∧
      ‖pertFixedPointIter k₀ f c ε i -
        ∑ j ∈ Finset.range (i + 1), (ε ^ j) • pertSeriesCoeff k₀ f c j‖ ≤ C * |ε| ^ (i + 1) := by
  obtain ⟨r₀, hcr₀, hr₀M⟩ := exists_between hMc
  obtain ⟨δ, hδ, C, hC, hbound⟩ := pertFixedPointIter_sub_sum_bound_aux k₀ f c hcr₀ hr₀M hf i
  refine ⟨δ, hδ, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hiter, herr⟩ := hbound ε hε
  exact ⟨fun j hj ↦ (hiter j hj).trans_lt hr₀M,
    fun j hj ↦ summable_pertFixedPointIter_term_of_norm_le k₀ f hf ((hiter j hj).trans hr₀M.le),
    herr⟩

/-- Asymptotic agreement between the $i$-th fixed-point iterate and the $i$-th partial sum of the
regular perturbation series as $\varepsilon \to 0$: the remainder is $O(\varepsilon^{i+1})$. -/
theorem pertFixedPointIter_sub_sum_isBigO (k₀ : ℕ) (f : FormalMultilinearSeries ℂ E E) (c : E)
    (hconv : ∃ M > ‖c‖, Summable fun k : ℕ ↦ ‖f k‖ * M ^ k) (i : ℕ) :
    (fun ε : ℝ ↦ pertFixedPointIter k₀ f c ε i -
      ∑ j ∈ Finset.range (i + 1), (ε ^ j) • pertSeriesCoeff k₀ f c j) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ (i + 1)) := by
  obtain ⟨M, hMc, hf⟩ := hconv
  obtain ⟨δ, hδ, C, _, hbound⟩ := pertFixedPointIter_sub_sum_bound k₀ f c hMc hf i
  refine Asymptotics.isBigO_iff.mpr ⟨C, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun ε hε ↦ ?_⟩⟩
  have habs : |ε| ≤ δ := by simpa [Real.dist_eq, sub_zero] using hε.le
  simpa [Real.norm_eq_abs, abs_pow] using (hbound ε habs).2.2

end PertConvergence

end PerturbationSeries

end Papers.arxiv_2411_13531

