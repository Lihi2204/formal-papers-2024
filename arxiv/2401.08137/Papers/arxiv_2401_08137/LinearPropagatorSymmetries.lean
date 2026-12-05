module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.GeneralizedSignStrata
public import PaperLib.Analysis.ODE.ParametricLinear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Monoid

/-!
# Small-Dimension Sign Symmetries and Linear ODE Propagator Bridge

This module provides the symmetry transformations (`-δ` time-reversal conjugation and `reversePerm`
index-reversal conjugation), small-dimension (`n = 1, 2`) edge lemmas, and the two-parameter
`TauCeti.linearPropagator` solution bridge for nonautonomous linear cyclic ODEs `x'(t) = A(t) x(t)`
on compact intervals `[c, d]`.

## Main declarations

- `Papers.«arxiv-2401.08137».eq_of_isStronglyTwoPositiveWith_two`,
  `Papers.«arxiv-2401.08137».isStrictPrevTwoPositiveWith_strictPrevPerturbWith'`,
  `Papers.«arxiv-2401.08137».mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith'`: unified
  perturbation and $\Lambda_\delta$ characterization valid for all $n \ge 1$.
- `Papers.«arxiv-2401.08137».isStrictPrevTwoPositiveWith_neg`,
  `Papers.«arxiv-2401.08137».sigmaMinWith_neg_feedback`,
  `Papers.«arxiv-2401.08137».sigmaMaxWith_neg_feedback`,
  `Papers.«arxiv-2401.08137».sigmaMinWith_comp_reversePerm`,
  `Papers.«arxiv-2401.08137».sigmaMaxWith_comp_reversePerm`: sign-negation and reversal-permutation
  symmetries for extremal sign variations.
- `Papers.«arxiv-2401.08137».linearPropagatorSol`,
  `Papers.«arxiv-2401.08137».hasDerivAt_linearPropagatorSol`,
  `Papers.«arxiv-2401.08137».eq_linearPropagatorSol_of_hasDerivAt`,
  `Papers.«arxiv-2401.08137».ne_zero_of_linearODE_Icc`,
  `Papers.«arxiv-2401.08137».tendsto_linearPropagatorSol_perturb`: existence, uniqueness,
  nonvanishing, and continuous parameter/matrix dependence for linear ODE solutions.

## Source correspondence

Supports the linear ODE monotonicity analysis in Section 3 (`\label{th-monotone of NmM}`,
`\label{linear system large-constant}`, `main.tex` L403–462, L620–867).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology
open scoped Matrix Matrix.Norms.Operator

section SmallDimAndSymmetries

variable {n : ℕ} [NeZero n]

private lemma eq_or_cyclicPrev_eq_next_two (hn : n = 2) (i : Fin n) :
    ODE.cyclicPrev i = ODE.cyclicNext i := by
  ext
  rw [ODE.cyclicPrev_val, ODE.cyclicNext_val]
  have hi : i.val < n := i.isLt
  have hmod : ∀ a m : ℕ, m = 2 → a < m → (a + m - 1) % m = (a + 1) % m := by
    rintro a m rfl ha; omega
  exact hmod i.val n hn hi

/-- For `n = 2`, strong `2`-positivity with `δ i ∈ {1, -1}` forces `δ` to be constant. -/
theorem eq_of_isStronglyTwoPositiveWith_two (hn : n = 2) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsStronglyTwoPositiveWith δ A) (i j : Fin n) : δ i = δ j := by
  by_contra hne
  have hdiff_prev : ∀ a b m : ℕ, m = 2 → a < m → b < m → a ≠ b → b = (a + m - 1) % m := by
    rintro a b m rfl ha hb hab; omega
  have hij : j = ODE.cyclicPrev i := by
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (congrArg δ (Fin.ext h))
    ext; rw [ODE.cyclicPrev_val]; exact hdiff_prev i.val j.val n hn i.isLt j.isLt hval_ne
  have hj_next : j = ODE.cyclicNext i := hij.trans (eq_or_cyclicPrev_eq_next_two hn i)
  have hopp : δ j = -δ i := by
    rcases hδ i with hi | hi <;> rcases hδ j with hj | hj
    · exact absurd (hi.trans hj.symm) hne
    · linarith
    · linarith
    · exact absurd (hi.trans hj.symm) hne
  have hopp' : δ i = -δ j := by linarith
  have h2 : IsTwoPositiveWith δ A := by
    rcases (isStronglyTwoPositiveWith_def δ A ▸ hA) with hp | hnx
    · exact (isStrictPrevTwoPositiveWith_iff.mp hp).1
    · exact (isStrictNextTwoPositiveWith_iff.mp hnx).1
  have hA0 : A i j = 0 := by
    have hp := (isTwoPositiveWith_iff.mp h2).2.1 i
    have hnx := (isTwoPositiveWith_iff.mp h2).2.2 i
    rw [← hij] at hp
    rw [← hj_next, hopp] at hnx
    have hz : δ i * A i j = 0 := by linarith
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 (by rcases hδ i with h1 | h1 <;> norm_num [h1])
    · exact h0
  have hA1 : A j i = 0 := by
    have hji_p : i = ODE.cyclicPrev j := by
      have hval_ne : j.val ≠ i.val := fun h ↦ hne (congrArg δ (Fin.ext h)).symm
      ext; rw [ODE.cyclicPrev_val]; exact hdiff_prev j.val i.val n hn j.isLt i.isLt hval_ne
    have hji_n : i = ODE.cyclicNext j := hji_p.trans (eq_or_cyclicPrev_eq_next_two hn j)
    have hp := (isTwoPositiveWith_iff.mp h2).2.1 j
    have hnx := (isTwoPositiveWith_iff.mp h2).2.2 j
    rw [← hji_p] at hp
    rw [← hji_n, hopp'] at hnx
    have hz : δ j * A j i = 0 := by linarith
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 (by rcases hδ j with h1 | h1 <;> norm_num [h1])
    · exact h0
  rcases (isStronglyTwoPositiveWith_def δ A ▸ hA) with hprev | hnext
  · have := (isStrictPrevTwoPositiveWith_iff.mp hprev).2 i
    rw [← hij, hA0, mul_zero] at this; exact lt_irrefl 0 this
  · have := (isStrictNextTwoPositiveWith_iff.mp hnext).2 i
    rw [← hj_next, hA0, mul_zero] at this; exact lt_irrefl 0 this

/-- Unified strict subdiagonal perturbation valid for every `n ≥ 1` (assuming `δ` is constant
when `n = 2`). -/
theorem isStrictPrevTwoPositiveWith_strictPrevPerturbWith' {δ : Fin n → ℝ}
    (hn2 : n = 2 → ∀ i j : Fin n, δ i = δ j) (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTwoPositiveWith δ A) {ε : ℝ} (hε : 0 < ε) :
    IsStrictPrevTwoPositiveWith δ (strictPrevPerturbWith δ A ε) := by
  have hprev : ∀ i : Fin n,
      0 < δ i * strictPrevPerturbWith δ A ε i (ODE.cyclicPrev i) := fun i ↦ by
    rw [strictPrevPerturbWith_apply]
    simp only [↓reduceIte]
    have hsq : δ i * δ i = 1 := by rcases hδ i with h | h <;> simp [h]
    have hmul : δ i * (A i (ODE.cyclicPrev i) + ε * δ i) =
        δ i * A i (ODE.cyclicPrev i) + ε := by
      calc δ i * (A i (ODE.cyclicPrev i) + ε * δ i)
          = δ i * A i (ODE.cyclicPrev i) + ε * (δ i * δ i) := by ring
        _ = δ i * A i (ODE.cyclicPrev i) + ε := by rw [hsq, mul_one]
    rw [hmul]; linarith [(isTwoPositiveWith_iff.mp hA).2.1 i]
  refine isStrictPrevTwoPositiveWith_iff.mpr
    ⟨isTwoPositiveWith_iff.mpr ⟨?_, fun i ↦ (hprev i).le, ?_⟩, hprev⟩
  · intro i j hne hp hnx
    rw [strictPrevPerturbWith_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), add_zero]
    exact (isTwoPositiveWith_iff.mp hA).1 i j hne hp hnx
  · intro i
    rcases Nat.lt_trichotomy n 2 with hn1 | hn2_eq | hn3
    · have hnx_eq : ODE.cyclicNext i = i := by
        ext; have := (ODE.cyclicNext i).isLt; have := NeZero.pos n; omega
      have hp_eq : ODE.cyclicPrev i = i := by
        ext; have := (ODE.cyclicPrev i).isLt; have := NeZero.pos n; omega
      rw [hnx_eq]; exact (hp_eq ▸ hprev i).le
    · have hnx_eq : ODE.cyclicNext i = ODE.cyclicPrev i :=
        (eq_or_cyclicPrev_eq_next_two hn2_eq i).symm
      rw [hnx_eq, ← hn2 hn2_eq i (ODE.cyclicPrev i)]
      exact (hprev i).le
    · rw [strictPrevPerturbWith_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (cyclicNext_ne_cyclicPrev hn3 i)), add_zero]
      exact (isTwoPositiveWith_iff.mp hA).2.2 i

/-- Unified characterization `x ∈ lambdaSetWith δ ↔ sigmaMinWith δ x = sigmaMaxWith δ x` for
all `n ≥ 1` (assuming `δ` is constant when `n = 2`). -/
theorem mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith' {δ : Fin n → ℝ}
    (hn2 : n = 2 → ∀ i j : Fin n, δ i = δ j) (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    x ∈ lambdaSetWith δ ↔ sigmaMinWith δ x = sigmaMaxWith δ x := by
  rcases Nat.lt_trichotomy n 2 with hn1 | hn2_eq | hn3
  · have hn1_eq : n = 1 := by have := NeZero.pos n; omega
    have hx_lam : x ∈ lambdaSetWith δ := by
      rw [mem_lambdaSetWith_iff]; intro i hxi
      exfalso; apply hx; ext j
      have hj : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
      rw [hj, hxi]; rfl
    exact ⟨fun _ ↦ by
      rw [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hx_lam,
        sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hx_lam], fun _ ↦ hx_lam⟩
  · constructor
    · intro hlam
      rw [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hlam,
        sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam]
    · intro heq; by_contra hnot
      rw [mem_lambdaSetWith_iff] at hnot; push Not at hnot
      obtain ⟨k, hk0, hkn⟩ := hnot
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
      change x j₀ ≠ 0 at hj₀
      have hne_pk : ODE.cyclicPrev k ≠ k := cyclicPrev_ne_self (by omega) k
      have hpk_eq_j₀ : ODE.cyclicPrev k = j₀ := by
        ext; have := k.isLt; have := j₀.isLt; have := (ODE.cyclicPrev k).isLt
        have h1 : (ODE.cyclicPrev k).val ≠ k.val := fun h ↦ hne_pk (Fin.ext h)
        have h2 : j₀.val ≠ k.val := fun h ↦ hj₀ (hk0 ▸ congrArg x (Fin.ext h))
        omega
      have hkprev : x (ODE.cyclicPrev k) ≠ 0 := hpk_eq_j₀ ▸ hj₀
      have hnx_eq : ODE.cyclicNext k = ODE.cyclicPrev k :=
        (eq_or_cyclicPrev_eq_next_two hn2_eq k).symm
      have hδne : ∀ i : Fin n, δ i ≠ 0 := fun i ↦ by rcases hδ i with h | h <;> norm_num [h]
      have hδconst := hn2 hn2_eq
      let y₁ : Fin n → ℝ := fun j ↦ if j = k then δ k * x (ODE.cyclicPrev k) else x j
      let y₂ : Fin n → ℝ := fun j ↦ if j = k then -(δ k * x (ODE.cyclicPrev k)) else x j
      have hy_O : ∀ s : ℝ, s ≠ 0 →
          (fun j : Fin n ↦ if j = k then s else x j) ∈ nonZeroSet := fun s hs ↦
        mem_nonZeroSet_iff.mpr fun j ↦ by
          by_cases hj : j = k
          · subst hj; simpa
          · have hjk : j = ODE.cyclicPrev k := by
              have := j.isLt; have := k.isLt; have := (ODE.cyclicPrev k).isLt
              have h1 : (ODE.cyclicPrev k).val ≠ k.val := fun h ↦ hne_pk (Fin.ext h)
              have h2 : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
              exact Fin.ext (by omega)
            simp only [hj, ↓reduceIte]
            exact hjk ▸ hkprev
      have hy_pres : ∀ s : ℝ,
          PreservesNonzeroSigns x (fun j : Fin n ↦ if j = k then s else x j) := fun s ↦
        preservesNonzeroSigns_iff.mpr fun j hj ↦ by
          have hjk : j ≠ k := fun h ↦ hj (h ▸ hk0)
          simp only [hjk, ↓reduceIte]; exact mul_self_pos.mpr hj
      have hy₁_O := hy_O _ (mul_ne_zero (hδne k) hkprev)
      have hy₂_O := hy_O _ (neg_ne_zero.mpr (mul_ne_zero (hδne k) hkprev))
      have hy₁_pres := hy_pres (δ k * x (ODE.cyclicPrev k))
      have hy₂_pres := hy_pres (-(δ k * x (ODE.cyclicPrev k)))
      have hy₁_k : y₁ k = δ k * x (ODE.cyclicPrev k) := by simp [y₁]
      have hy₁_p : y₁ (ODE.cyclicPrev k) = x (ODE.cyclicPrev k) := by simp [y₁, hne_pk]
      have hy₂_k : y₂ k = -(δ k * x (ODE.cyclicPrev k)) := by simp [y₂]
      have hy₂_p : y₂ (ODE.cyclicPrev k) = x (ODE.cyclicPrev k) := by simp [y₂, hne_pk]
      have hsq_δ : δ k * δ k = 1 := by rcases hδ k with h | h <;> simp [h]
      have hsig1 : sigmaWith δ y₁ = 0 := by
        rw [sigmaWith_eq_card_le_zero_of_mem_nonZeroSet δ hy₁_O hδne, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro j _
        have hjk : j = k ∨ j = ODE.cyclicPrev k := by
          have := j.isLt; have := k.isLt; have := (ODE.cyclicPrev k).isLt
          have h1 : (ODE.cyclicPrev k).val ≠ k.val := fun h ↦ hne_pk (Fin.ext h)
          rw [Fin.ext_iff, Fin.ext_iff]; omega
        rcases hjk with hjk | hjk
        · rw [hjk]
          change ¬ (δ k * y₁ k * y₁ (ODE.cyclicPrev k) ≤ 0)
          rw [hy₁_k, hy₁_p]
          have heq_mul : δ k * (δ k * x (ODE.cyclicPrev k)) * x (ODE.cyclicPrev k) =
              x (ODE.cyclicPrev k) ^ 2 := by
            calc _ = (δ k * δ k) * (x (ODE.cyclicPrev k) * x (ODE.cyclicPrev k)) := by ring
              _ = x (ODE.cyclicPrev k) ^ 2 := by rw [hsq_δ, one_mul, pow_two]
          rw [heq_mul]; exact not_le.mpr (sq_pos_of_ne_zero hkprev)
        · rw [hjk]
          change ¬ (δ (ODE.cyclicPrev k) * y₁ (ODE.cyclicPrev k) *
              y₁ (ODE.cyclicPrev (ODE.cyclicPrev k)) ≤ 0)
          have hpp : ODE.cyclicPrev (ODE.cyclicPrev k) = k := by
            rw [← hnx_eq, ODE.cyclicPrev_cyclicNext]
          rw [hpp, hy₁_p, hy₁_k, hδconst (ODE.cyclicPrev k) k]
          have heq_mul : δ k * x (ODE.cyclicPrev k) * (δ k * x (ODE.cyclicPrev k)) =
              x (ODE.cyclicPrev k) ^ 2 := by
            calc _ = (δ k * δ k) * (x (ODE.cyclicPrev k) * x (ODE.cyclicPrev k)) := by ring
              _ = x (ODE.cyclicPrev k) ^ 2 := by rw [hsq_δ, one_mul, pow_two]
          rw [heq_mul]; exact not_le.mpr (sq_pos_of_ne_zero hkprev)
      have hsig2 : 0 < sigmaWith δ y₂ := by
        rw [sigmaWith_eq_card_le_zero_of_mem_nonZeroSet δ hy₂_O hδne, Finset.card_pos]
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
        change δ k * y₂ k * y₂ (ODE.cyclicPrev k) ≤ 0
        rw [hy₂_k, hy₂_p]
        have heq_mul : δ k * -(δ k * x (ODE.cyclicPrev k)) * x (ODE.cyclicPrev k) =
            -(x (ODE.cyclicPrev k) ^ 2) := by
          calc _ = -(δ k * δ k) * (x (ODE.cyclicPrev k) * x (ODE.cyclicPrev k)) := by ring
            _ = -(x (ODE.cyclicPrev k) ^ 2) := by rw [hsq_δ]; ring
        rw [heq_mul]; linarith [sq_pos_of_ne_zero hkprev]
      have h1 : sigmaMinWith δ x ≤ sigmaWith δ y₁ :=
        sigmaMinWith_le_sigmaWith_of_preservesNonzeroSigns (δ := δ) hy₁_O hy₁_pres
      have h2 : sigmaWith δ y₂ ≤ sigmaMaxWith δ x :=
        sigmaWith_le_sigmaMaxWith_of_preservesNonzeroSigns (δ := δ) hy₂_O hy₂_pres
      omega
  · exact mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith hn3 hδ hx

theorem isTwoPositiveWith_neg (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTwoPositiveWith (-δ) (-A) ↔ IsTwoPositiveWith δ A := by
  simp [isTwoPositiveWith_iff]

theorem isStrictPrevTwoPositiveWith_neg (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictPrevTwoPositiveWith (-δ) (-A) ↔ IsStrictPrevTwoPositiveWith δ A := by
  simp [isStrictPrevTwoPositiveWith_iff]

theorem isStrictNextTwoPositiveWith_neg (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictNextTwoPositiveWith (-δ) (-A) ↔ IsStrictNextTwoPositiveWith δ A := by
  simp [isStrictNextTwoPositiveWith_iff]

@[simp]
theorem isStronglyTwoPositiveWith_neg (δ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyTwoPositiveWith (-δ) (-A) ↔ IsStronglyTwoPositiveWith δ A := by
  simp [isStronglyTwoPositiveWith_def]

@[simp]
theorem lambdaSetWith_neg (δ : Fin n → ℝ) :
    lambdaSetWith (-δ) = lambdaSetWith δ := by
  ext x
  simp [mem_lambdaSetWith_iff]

theorem sigmaWith_neg_feedback_of_mem_nonZeroSet {δ : Fin n → ℝ}
    (hδne : ∀ i : Fin n, δ i ≠ 0) {x : Fin n → ℝ} (hx : x ∈ nonZeroSet) :
    sigmaWith (-δ) x + sigmaWith δ x = n := by
  classical
  rw [sigmaWith_def, sigmaWith_def]
  have hz : Finset.univ.filter (fun i : Fin n ↦ x i = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ mem_nonZeroSet_iff.mp hx i
  rw [hz, Finset.card_empty, add_zero, add_zero]
  have hcomp :
      Finset.univ.filter (fun i : Fin n ↦ (-δ) i * x i * x (ODE.cyclicPrev i) < 0) =
        (Finset.univ.filter fun i : Fin n ↦ δ i * x i * x (ODE.cyclicPrev i) < 0)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Pi.neg_apply,
      neg_mul, neg_lt_zero, not_lt]
    have hne : δ i * x i * x (ODE.cyclicPrev i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hδne i) (mem_nonZeroSet_iff.mp hx i))
        (mem_nonZeroSet_iff.mp hx (ODE.cyclicPrev i))
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hne.symm⟩
  rw [hcomp, Finset.card_compl, Fintype.card_fin]
  have hle : (Finset.univ.filter fun i : Fin n ↦
      δ i * x i * x (ODE.cyclicPrev i) < 0).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

theorem sigmaWith_neg_feedback_of_mem_lambdaSetWith {δ : Fin n → ℝ}
    (hδne : ∀ i : Fin n, δ i ≠ 0) {x : Fin n → ℝ} (hx : x ∈ lambdaSetWith δ) :
    sigmaWith (-δ) x + sigmaWith δ x = n := by
  have hx' : x ∈ lambdaSetWith (-δ) := (lambdaSetWith_neg δ).symm ▸ hx
  rw [← sigmaWith_perturbToO_eq hx (ε := 1) one_ne_zero,
    ← sigmaWith_perturbToO_eq hx' (ε := 1) one_ne_zero]
  exact sigmaWith_neg_feedback_of_mem_nonZeroSet hδne (mem_nonZeroSet_perturbToO x one_ne_zero)

private lemma sigmaMinMaxWith_neg_feedback_aux {δ : Fin n → ℝ}
    (hδne : ∀ i : Fin n, δ i ≠ 0) (x : Fin n → ℝ) :
    sigmaMinWith (-δ) x = n - sigmaMaxWith δ x ∧
      sigmaMaxWith (-δ) x = n - sigmaMinWith δ x := by
  obtain ⟨r₁, hr₁, hb1, ha1⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨r₂, hr₂, hb2, ha2⟩ := exists_ball_sigmaMinWith_sigmaMaxWith (-δ) x
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨y₁, hy₁_m, hy₁_eq⟩ := (ha1 r hr).1
  obtain ⟨y₂, hy₂_m, hy₂_eq⟩ := (ha1 r hr).2
  obtain ⟨z₁, hz₁_m, hz₁_eq⟩ := (ha2 r hr).1
  obtain ⟨z₂, hz₂_m, hz₂_eq⟩ := (ha2 r hr).2
  have h1 := hb1 z₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hz₁_m.1,
    (lambdaSetWith_neg δ) ▸ hz₁_m.2⟩
  have h2 := hb1 z₂ ⟨Metric.ball_subset_ball (min_le_left _ _) hz₂_m.1,
    (lambdaSetWith_neg δ) ▸ hz₂_m.2⟩
  have h3 := hb2 y₁ ⟨Metric.ball_subset_ball (min_le_right _ _) hy₁_m.1,
    (lambdaSetWith_neg δ).symm ▸ hy₁_m.2⟩
  have h4 := hb2 y₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hy₂_m.1,
    (lambdaSetWith_neg δ).symm ▸ hy₂_m.2⟩
  have hs_y₁ := sigmaWith_neg_feedback_of_mem_lambdaSetWith hδne hy₁_m.2
  have hs_y₂ := sigmaWith_neg_feedback_of_mem_lambdaSetWith hδne hy₂_m.2
  have hs_z₁ := sigmaWith_neg_feedback_of_mem_lambdaSetWith hδne ((lambdaSetWith_neg δ) ▸ hz₁_m.2)
  have hs_z₂ := sigmaWith_neg_feedback_of_mem_lambdaSetWith hδne ((lambdaSetWith_neg δ) ▸ hz₂_m.2)
  have hb_min := (sigmaMinWith_le_sigmaMaxWith δ x).trans (sigmaMaxWith_le_n δ x)
  have hb_max := sigmaMaxWith_le_n δ x
  omega

theorem sigmaMinWith_neg_feedback {δ : Fin n → ℝ} (hδne : ∀ i : Fin n, δ i ≠ 0)
    (x : Fin n → ℝ) : sigmaMinWith (-δ) x = n - sigmaMaxWith δ x :=
  (sigmaMinMaxWith_neg_feedback_aux hδne x).1

theorem sigmaMaxWith_neg_feedback {δ : Fin n → ℝ} (hδne : ∀ i : Fin n, δ i ≠ 0)
    (x : Fin n → ℝ) : sigmaMaxWith (-δ) x = n - sigmaMinWith δ x :=
  (sigmaMinMaxWith_neg_feedback_aux hδne x).2

private lemma sigmaMinMaxWith_comp_reversePerm (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMinWith (reverseFeedback δ) (x ∘ reversePerm n) = sigmaMinWith δ x ∧
      sigmaMaxWith (reverseFeedback δ) (x ∘ reversePerm n) = sigmaMaxWith δ x := by
  have hdist : ∀ u v : Fin n → ℝ, dist (u ∘ reversePerm n) (v ∘ reversePerm n) = dist u v := by
    intro u v
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v _)
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_)
    simpa using dist_le_pi_dist (u ∘ reversePerm n) (v ∘ reversePerm n) (reversePerm n i)
  obtain ⟨r₁, hr₁, hb1, ha1⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨r₂, hr₂, hb2, ha2⟩ :=
    exists_ball_sigmaMinWith_sigmaMaxWith (reverseFeedback δ) (x ∘ reversePerm n)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨y₁, hy₁_m, hy₁_eq⟩ := (ha1 r hr).1
  obtain ⟨y₂, hy₂_m, hy₂_eq⟩ := (ha1 r hr).2
  obtain ⟨z₁, hz₁_m, hz₁_eq⟩ := (ha2 r hr).1
  obtain ⟨z₂, hz₂_m, hz₂_eq⟩ := (ha2 r hr).2
  have h_min_le : sigmaMinWith δ x ≤ sigmaMinWith (reverseFeedback δ) (x ∘ reversePerm n) := by
    have hz1_b : dist (z₁ ∘ reversePerm n) x < r₁ := by
      have hd : dist (z₁ ∘ reversePerm n) x = dist z₁ (x ∘ reversePerm n) := by
        calc dist (z₁ ∘ reversePerm n) x
            = dist ((z₁ ∘ reversePerm n) ∘ reversePerm n) (x ∘ reversePerm n) := (hdist _ _).symm
          _ = dist z₁ (x ∘ reversePerm n) := by congr 1; ext i; simp
      rw [hd]; exact (Metric.mem_ball.mp hz₁_m.1).trans_le (min_le_left _ _)
    have hz1_l : (z₁ ∘ reversePerm n) ∈ lambdaSetWith δ := by
      rw [← mem_lambdaSetWith_comp_reversePerm_iff (δ := δ)]
      have heq : (z₁ ∘ reversePerm n) ∘ reversePerm n = z₁ := by ext i; simp
      rw [heq]; exact hz₁_m.2
    have hsig' : sigmaWith (reverseFeedback δ) z₁ = sigmaWith δ (z₁ ∘ reversePerm n) := by
      rw [← sigmaWith_comp_reversePerm δ (z₁ ∘ reversePerm n)]
      have heq : (z₁ ∘ reversePerm n) ∘ reversePerm n = z₁ := by ext i; simp
      rw [heq]
    rw [← hz₁_eq, hsig']
    exact (hb1 (z₁ ∘ reversePerm n) ⟨hz1_b, hz1_l⟩).1
  have h_min_ge : sigmaMinWith (reverseFeedback δ) (x ∘ reversePerm n) ≤ sigmaMinWith δ x := by
    have hy1_b : dist (y₁ ∘ reversePerm n) (x ∘ reversePerm n) < r₂ := by
      rw [hdist]; exact (Metric.mem_ball.mp hy₁_m.1).trans_le (min_le_right _ _)
    have hy1_l : (y₁ ∘ reversePerm n) ∈ lambdaSetWith (reverseFeedback δ) :=
      (mem_lambdaSetWith_comp_reversePerm_iff δ).mpr hy₁_m.2
    rw [← hy₁_eq, ← sigmaWith_comp_reversePerm δ y₁]
    exact (hb2 (y₁ ∘ reversePerm n) ⟨hy1_b, hy1_l⟩).1
  have h_max_le : sigmaMaxWith (reverseFeedback δ) (x ∘ reversePerm n) ≤ sigmaMaxWith δ x := by
    have hz2_b : dist (z₂ ∘ reversePerm n) x < r₁ := by
      have hd : dist (z₂ ∘ reversePerm n) x = dist z₂ (x ∘ reversePerm n) := by
        calc dist (z₂ ∘ reversePerm n) x
            = dist ((z₂ ∘ reversePerm n) ∘ reversePerm n) (x ∘ reversePerm n) := (hdist _ _).symm
          _ = dist z₂ (x ∘ reversePerm n) := by congr 1; ext i; simp
      rw [hd]; exact (Metric.mem_ball.mp hz₂_m.1).trans_le (min_le_left _ _)
    have hz2_l : (z₂ ∘ reversePerm n) ∈ lambdaSetWith δ := by
      rw [← mem_lambdaSetWith_comp_reversePerm_iff (δ := δ)]
      have heq : (z₂ ∘ reversePerm n) ∘ reversePerm n = z₂ := by ext i; simp
      rw [heq]; exact hz₂_m.2
    have hsig' : sigmaWith (reverseFeedback δ) z₂ = sigmaWith δ (z₂ ∘ reversePerm n) := by
      rw [← sigmaWith_comp_reversePerm δ (z₂ ∘ reversePerm n)]
      have heq : (z₂ ∘ reversePerm n) ∘ reversePerm n = z₂ := by ext i; simp
      rw [heq]
    rw [← hz₂_eq, hsig']
    exact (hb1 (z₂ ∘ reversePerm n) ⟨hz2_b, hz2_l⟩).2
  have h_max_ge : sigmaMaxWith δ x ≤ sigmaMaxWith (reverseFeedback δ) (x ∘ reversePerm n) := by
    have hy2_b : dist (y₂ ∘ reversePerm n) (x ∘ reversePerm n) < r₂ := by
      rw [hdist]; exact (Metric.mem_ball.mp hy₂_m.1).trans_le (min_le_right _ _)
    have hy2_l : (y₂ ∘ reversePerm n) ∈ lambdaSetWith (reverseFeedback δ) :=
      (mem_lambdaSetWith_comp_reversePerm_iff δ).mpr hy₂_m.2
    rw [← hy₂_eq, ← sigmaWith_comp_reversePerm δ y₂]
    exact (hb2 (y₂ ∘ reversePerm n) ⟨hy2_b, hy2_l⟩).2
  exact ⟨le_antisymm h_min_ge h_min_le, le_antisymm h_max_le h_max_ge⟩

theorem sigmaMinWith_comp_reversePerm (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMinWith (reverseFeedback δ) (x ∘ reversePerm n) = sigmaMinWith δ x :=
  (sigmaMinMaxWith_comp_reversePerm δ x).1

theorem sigmaMaxWith_comp_reversePerm (δ : Fin n → ℝ) (x : Fin n → ℝ) :
    sigmaMaxWith (reverseFeedback δ) (x ∘ reversePerm n) = sigmaMaxWith δ x :=
  (sigmaMinMaxWith_comp_reversePerm δ x).2

end SmallDimAndSymmetries

section LinearODEPropagator

private noncomputable def evalMatrixCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma evalMatrixCLM_apply (n : ℕ) (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    evalMatrixCLM n i j M = M i j := rfl

private lemma hasDerivAt_mulVec_of_matrix {n : ℕ} {Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hΦ : HasDerivAt Φ M' t) (x₀ : Fin n → ℝ) :
    HasDerivAt (fun τ ↦ (Φ τ).mulVec x₀) (M'.mulVec x₀) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j τ ↦ evalMatrixCLM n i j (Φ τ) * x₀ j)
    (A' := fun j ↦ evalMatrixCLM n i j M' * x₀ j)
    fun j _ ↦ ((evalMatrixCLM n i j).hasFDerivAt.comp_hasDerivAt t hΦ).mul_const (x₀ j)
  simpa [evalMatrixCLM_apply] using hsum

/-- Linear ODE solution on `ℝ` generated from initial data `(t₀, x₀)` by clamping `A` to
`[c, d]` via `TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A)`. -/
noncomputable def linearPropagatorSol {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (c d : ℝ) (hcd : c ≤ d) (t₀ t : ℝ) (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  (TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) t t₀).mulVec x₀

theorem linearPropagatorSol_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (c d : ℝ) (hcd : c ≤ d) (t₀ t : ℝ) (x₀ : Fin n → ℝ) :
    linearPropagatorSol A c d hcd t₀ t x₀ =
      (TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) t t₀).mulVec x₀ := (rfl)

theorem linearPropagatorSol_self {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {c d : ℝ} (hcd : c ≤ d) (hA : ContinuousOn A (Icc c d)) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    linearPropagatorSol A c d hcd t₀ t₀ x₀ = x₀ := by
  rw [linearPropagatorSol_def,
    TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn hcd hA),
    Matrix.one_mulVec]

theorem hasDerivAt_linearPropagatorSol {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {c d : ℝ} (hcd : c ≤ d) (hA : ContinuousOn A (Icc c d)) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Icc c d) (x₀ : Fin n → ℝ) :
    HasDerivAt (fun τ ↦ linearPropagatorSol A c d hcd t₀ τ x₀)
      ((A t).mulVec (linearPropagatorSol A c d hcd t₀ t x₀)) t := by
  have hΦ := TauCeti.hasDerivAt_linearPropagator_extendIcc_left hcd hA ht t₀
  have hmv := hasDerivAt_mulVec_of_matrix hΦ x₀
  simpa only [linearPropagatorSol_def, Matrix.mulVec_mulVec] using hmv

theorem continuous_linearPropagatorSol_param {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {c d : ℝ} (hcd : c ≤ d) (hA : ContinuousOn A (Icc c d)) :
    Continuous (fun p : (Fin n → ℝ) × ℝ × ℝ ↦
      linearPropagatorSol A c d hcd p.2.2 p.2.1 p.1) := by
  have hΦ : Continuous (fun q : ℝ × ℝ ↦
      TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) q.1 q.2) :=
    TauCeti.continuous_linearPropagator (TauCeti.continuous_extendIcc_of_continuousOn hcd hA)
  rw [continuous_pi_iff]
  intro i
  simp only [linearPropagatorSol_def, Matrix.mulVec, dotProduct]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hcomp : Continuous (fun p : (Fin n → ℝ) × ℝ × ℝ ↦
      TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) p.2.1 p.2.2) :=
    hΦ.comp continuous_snd
  have hentry : Continuous (fun p : (Fin n → ℝ) × ℝ × ℝ ↦
      TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) p.2.1 p.2.2 i j) :=
    (evalMatrixCLM n i j).continuous.comp hcomp
  exact hentry.mul ((continuous_apply j).comp continuous_fst)

/-- Uniqueness on `[c, d]`: any curve `y` continuous on `[c, d]` solving `y'(t) = A(t) y(t)` on
`(c, d)` agrees on `[c, d]` with `linearPropagatorSol A c d hcd t₀ · (y t₀)`. -/
theorem eq_linearPropagatorSol_of_hasDerivAt {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {c d : ℝ} (hcd : c ≤ d) (hA : ContinuousOn A (Icc c d)) {y : ℝ → Fin n → ℝ}
    (hy_cont : ContinuousOn y (Icc c d))
    (hy_deriv : ∀ t ∈ Ioo c d, HasDerivAt y ((A t).mulVec (y t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc c d) :
    EqOn y (fun t ↦ linearPropagatorSol A c d hcd t₀ t (y t₀)) (Icc c d) := by
  let Φ := fun t ↦ TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) t₀ t
  let w : ℝ → Fin n → ℝ := fun t ↦ (Φ t).mulVec (y t)
  have hΦ_cont : Continuous Φ :=
    (TauCeti.continuous_linearPropagator (TauCeti.continuous_extendIcc_of_continuousOn hcd hA)).comp
      (continuous_const.prodMk continuous_id)
  have hw_cont : ContinuousOn w (Icc c d) := by
    rw [continuousOn_pi]; intro i
    simp only [w, Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((evalMatrixCLM n i j).continuous.comp hΦ_cont).continuousOn.mul
      ((continuous_apply j).comp_continuousOn hy_cont)
  have hw_deriv : ∀ t ∈ Ioo c d, HasDerivAt w 0 t := by
    intro t ht
    have hΦ_d := TauCeti.hasDerivAt_linearPropagator_extendIcc_right hcd hA t₀
      (Ioo_subset_Icc_self ht)
    have hy_d := hy_deriv t ht
    rw [hasDerivAt_pi]; intro i
    simp only [w, Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin n, evalMatrixCLM n i j (Φ τ) * y τ j)
        (∑ j : Fin n,
          (evalMatrixCLM n i j (-(Φ t * A t)) * y t j +
            evalMatrixCLM n i j (Φ t) * ((A t).mulVec (y t) j))) t :=
      HasDerivAt.fun_sum fun j _ ↦
        ((evalMatrixCLM n i j).hasFDerivAt.comp_hasDerivAt t hΦ_d).mul
          (hasDerivAt_pi.mp hy_d j)
    refine hsum.congr_deriv ?_
    simp only [evalMatrixCLM_apply, Matrix.neg_apply, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hmul_assoc : (∑ j : Fin n, (Φ t * A t) i j * y t j) =
        ∑ j : Fin n, Φ t i j * ((A t).mulVec (y t) j) := by
      have hl : (Φ t * A t).mulVec (y t) i = ∑ j : Fin n, (Φ t * A t) i j * y t j := rfl
      have hr : (Φ t).mulVec ((A t).mulVec (y t)) i =
          ∑ j : Fin n, Φ t i j * ((A t).mulVec (y t) j) := rfl
      rw [← hl, ← hr, Matrix.mulVec_mulVec]
    linarith
  have hw_const : ∀ t ∈ Icc c d, w t = w t₀ := fun t ht ↦ by
    ext i
    have hwi_cont : ContinuousOn (fun τ ↦ w τ i) (Icc c d) :=
      (continuous_apply i).comp_continuousOn hw_cont
    have hwi_deriv : ∀ s ∈ Ioo c d, HasDerivAt (fun τ ↦ w τ i) 0 s := fun s hs ↦ by
      simpa using (hasDerivAt_pi.mp (hw_deriv s hs)) i
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · obtain ⟨s, _, hs_eq⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ w τ i) (fun _ ↦ 0) hlt
        (hwi_cont.mono (Icc_subset_Icc ht.1 ht₀.2))
        fun s hs ↦ hwi_deriv s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 ht₀.2⟩
      have hsub : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h0 : w t₀ i - w t i = 0 := by
        have := hs_eq.symm
        rwa [div_eq_zero_iff, or_iff_left hsub] at this
      exact (sub_eq_zero.mp h0).symm
    · rfl
    · obtain ⟨s, _, hs_eq⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ w τ i) (fun _ ↦ 0) hgt
        (hwi_cont.mono (Icc_subset_Icc ht₀.1 ht.2))
        fun s hs ↦ hwi_deriv s ⟨lt_of_le_of_lt ht₀.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have h0 : w t i - w t₀ i = 0 := by
        have := hs_eq.symm
        rwa [div_eq_zero_iff, or_iff_left hsub] at this
      exact sub_eq_zero.mp h0
  intro t ht
  have hw_t₀ : w t₀ = y t₀ := by
    dsimp [w, Φ]
    rw [TauCeti.linearPropagator_self (TauCeti.continuous_extendIcc_of_continuousOn hcd hA),
      Matrix.one_mulVec]
  have hwt := hw_const t ht
  rw [hw_t₀] at hwt
  calc y t
      = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (y t) := (Matrix.one_mulVec (y t)).symm
    _ = (TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) t t₀ * Φ t).mulVec (y t) := by
          rw [TauCeti.linearPropagator_mul_swap
            (TauCeti.continuous_extendIcc_of_continuousOn hcd hA)]
    _ = (TauCeti.linearPropagator (TauCeti.extendIcc c d hcd A) t t₀).mulVec (w t) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = linearPropagatorSol A c d hcd t₀ t (y t₀) := by rw [hwt]; rfl

theorem ne_zero_of_linearODE_Icc {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {c d : ℝ} (hcd : c ≤ d) (hA : ContinuousOn A (Icc c d)) {y : ℝ → Fin n → ℝ}
    (hy_cont : ContinuousOn y (Icc c d))
    (hy_deriv : ∀ t ∈ Ioo c d, HasDerivAt y ((A t).mulVec (y t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc c d) (hy₀ : y t₀ ≠ 0) {t : ℝ} (ht : t ∈ Icc c d) :
    y t ≠ 0 := by
  intro hyt
  have h1 := eq_linearPropagatorSol_of_hasDerivAt hcd hA hy_cont hy_deriv ht ht₀
  dsimp only at h1
  rw [linearPropagatorSol_def, hyt, Matrix.mulVec_zero] at h1
  exact hy₀ h1

theorem tendsto_linearPropagatorSol_perturb {n : ℕ} [NeZero n] (δ : Fin n → ℝ)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hA : ContinuousOn A (Icc c d)) (t₀ : ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    Tendsto
      (fun k : ℕ ↦ linearPropagatorSol (fun τ ↦ strictPrevPerturbWith δ (A τ) (1 / (k + 1 : ℝ)))
        c d hcd t₀ t x₀)
      atTop (𝓝 (linearPropagatorSol A c d hcd t₀ t x₀)) := by
  let M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε τ ↦ strictPrevPerturbWith δ (A τ) ε
  have hM : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (Set.univ ×ˢ Icc c d) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ fun i j ↦ M p.1 p.2 i j) (Set.univ ×ˢ Icc c d)
    rw [continuousOn_pi]; intro i
    rw [continuousOn_pi]; intro j
    simp only [M, strictPrevPerturbWith_apply]
    have hAij : ContinuousOn (fun p : ℝ × ℝ ↦ A p.2 i j) (Set.univ ×ˢ Icc c d) :=
      (evalMatrixCLM n i j).continuous.comp_continuousOn
        (hA.comp continuousOn_snd fun _ h ↦ h.2)
    refine hAij.add ?_
    split_ifs
    · exact continuousOn_fst.mul continuousOn_const
    · exact continuousOn_const
  have hprop := TauCeti.continuousOn_parametric_linearPropagator_extendIcc hcd hM
  have hcont : Continuous (fun ε : ℝ ↦
      (TauCeti.linearPropagator (TauCeti.extendIcc c d hcd (M ε)) t t₀).mulVec x₀) := by
    rw [continuous_pi_iff]; intro i
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hslice : Continuous (fun ε : ℝ ↦
        TauCeti.linearPropagator (TauCeti.extendIcc c d hcd (M ε)) t t₀) := by
      have hmap : Continuous (fun ε : ℝ ↦ (ε, t, t₀)) :=
        continuous_id.prodMk continuous_const
      exact hprop.comp_continuous hmap fun ε ↦ ⟨Set.mem_univ ε, Set.mem_univ _⟩
    exact ((evalMatrixCLM n i j).continuous.comp hslice).mul continuous_const
  have hzero : (fun τ ↦ strictPrevPerturbWith δ (A τ) 0) = A := by
    ext τ i j
    simp [strictPrevPerturbWith_apply]
  have hev : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend := (hcont.tendsto 0).comp hev
  dsimp only [Function.comp_def, M] at htend
  simpa only [linearPropagatorSol_def, hzero] using htend

end LinearODEPropagator

end Papers.arxiv_2401_08137
