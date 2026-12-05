module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranab Sarkar, Pratik Majhi, Madan Mohan
   Panja, Benoy Talukdar, "Inverse variational problem for equations in the Riccati chain",
   arXiv:2406.17529 (v1), https://arxiv.org/abs/2406.17529v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FormalAdjoint
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic

/-!
# Self-Adjointness of Even-Order Linear ODEs and Combinatorial Closed Form

Formalizes the reverse-indexed `2n`-th order linear ODE operator, self-adjointness recurrence,
combinatorial closed form (`oddEvenCompositions`), specializations (`n = 1, 2, 3`), appendix typo
counterexample, and non-vacuity witnesses under standard Lean axioms (`arXiv:2406.17529v1`).

## Main declarations
* `evenRevCoeff`, `evenOrderLinearOp`, `evenOrderLinearOp_eq_nthOrderLinearOp`: reverse-indexed
  `2n`-th order linear ODE operator and bridge to `ODE.nthOrderLinearOp`.
* `oddCoeffRecurrenceRHS`, `evenOrder_isSelfAdjointOn_iff_oddRecurrence`: odd-implies-even formal
  self-adjointness recurrence characterization on open `S ⊆ ℝ`.
* `oddEvenCompositions`, `selfAdjointComboWeight`, `selfAdjointComboWeight_recurrence`,
  `oddCoeffClosedForm`, `evenOrder_isSelfAdjointOn_iff_oddClosedForm`: combinatorial index set
  and explicit closed-form self-adjointness characterization.
* `evenOrder_selfAdjoint_two_iff`, `evenOrderLinearOp_two_eq_divergence`,
  `selfAdjointComboWeight_three`, `erratum_appendix_recurrence_last_coeff_counterexample`,
  `witness_evenOrder_selfAdjoint`: `n = 1, 2, 3` checks, erratum counterexample, and witnesses.

## Source correspondence (`apstemplate.tex`, `arXiv:2406.17529v1`)
* `\label{psbtrhdrafteq21}`–`25`: `evenOrder_selfAdjoint_two_iff`,
  `evenOrderLinearOp_two_eq_divergence`.
* `\label{psbtrhdraftappendixeq3}`–`6`: `evenRevCoeff`, `evenOrderLinearOp`,
  `oddCoeffRecurrenceRHS`, `evenOrder_isSelfAdjointOn_iff_oddRecurrence`, `oddEvenCompositions`,
  `selfAdjointComboWeight`, `oddCoeffClosedForm`, `selfAdjointComboWeight_recurrence`,
  `evenOrder_isSelfAdjointOn_iff_oddClosedForm`.

## Formalization Notes
* `\label{psbtrhdraftappendixeq4}` (`apstemplate.tex:308,312`): condition (i) requires `r_i ∈
  C^{2n - i}` and the final binomial is `\binom{2n - 2k}{2n - 2k - 1}`, proved via
  `erratum_appendix_recurrence_last_coeff_counterexample` on `y^(4) + x y'' + y'`.
-/

@[expose] public section

namespace Papers.arxiv_2406_17529

open Filter Set Topology

/-! ### Private Helpers -/

private lemma contDiffAt_iteratedDeriv_le {N k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ N f x) (hk : k ≤ N) :
    ContDiffAt ℝ (N - k : ℕ) (iteratedDeriv k f) x := by
  induction k generalizing N f with | zero => simpa using hf | succ k ih =>
    rw [iteratedDeriv_succ', show (N - (k + 1) : ℕ) = (N - 1) - k by omega]
    exact ih (hf.derivWithin (by norm_cast; omega)) (by omega)

private lemma iteratedDeriv_add_nat (p q : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv (p + q) f t = iteratedDeriv p (iteratedDeriv q f) t := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private lemma neg_one_pow_two_mul_sub {n i : ℕ} (hi : i ≤ 2 * n) :
    (-1 : ℝ) ^ (2 * n - i) = (-1 : ℝ) ^ i := by
  have h1 : (-1 : ℝ) ^ (2 * n - i) * (-1 : ℝ) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi, pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-1 : ℝ) ^ i * h1 - (-1 : ℝ) ^ (2 * n - i) * h2

private lemma sum_fin_two_mul_succ {k : ℕ} (f : Fin (2 * k + 1) → ℝ) :
    ∑ i : Fin (2 * k + 1), f i =
      (∑ j : Fin (k + 1), f ⟨2 * j.1, by omega⟩) + ∑ s : Fin k, f ⟨2 * s.1 + 1, by omega⟩ := by
  let e : Fin (k + 1) ⊕ Fin k ≃ Fin (2 * k + 1) :=
    ⟨Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun s ↦ ⟨2 * s.1 + 1, by omega⟩),
     fun i ↦ if h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by have := i.isLt; omega⟩
       else Sum.inr ⟨i.1 / 2, by have := i.isLt; omega⟩,
     fun x ↦ by rcases x with j | s <;> dsimp <;> split_ifs with h <;>
       [exact congrArg Sum.inl (Fin.ext (by dsimp; omega)); omega; omega;
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))],
     fun i ↦ by dsimp; split_ifs with h <;> exact Fin.ext (by dsimp; omega)⟩
  rw [← Fintype.sum_equiv e (f ∘ e) f (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl

/-! ### 1. Reverse-Indexed Even-Order Linear ODE Operator -/

/-- Reverse-indexed coefficient vector converting `∑ i, r_i y^{(2n-i)}` to `nthOrderLinearOp`. -/
def evenRevCoeff (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) (k : Fin (2 * n + 1)) (x : ℝ) : ℝ :=
  r ⟨2 * n - k.1, by omega⟩ x

theorem evenRevCoeff_def (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) (k : Fin (2 * n + 1)) :
    evenRevCoeff n r k = fun x ↦ r ⟨2 * n - k.1, by omega⟩ x := rfl

@[simp, grind =] theorem evenRevCoeff_apply (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (k : Fin (2 * n + 1)) (x : ℝ) : evenRevCoeff n r k x = r ⟨2 * n - k.1, by omega⟩ x := rfl

/-- Double reversal identity recovering `r i x` from `evenRevCoeff n r ⟨2 * n - i.1, _⟩ x`. -/
theorem evenRevCoeff_rev (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) (i : Fin (2 * n + 1))
    (x : ℝ) : evenRevCoeff n r ⟨2 * n - i.1, by omega⟩ x = r i x := by
  simp only [evenRevCoeff_apply]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Reverse-indexed `2n`-th order linear differential operator `∑ r_i y^{(2n - i)}`. -/
noncomputable def evenOrderLinearOp (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (y : ℝ → ℝ) (x : ℝ) : ℝ := ∑ i : Fin (2 * n + 1), r i x * iteratedDeriv (2 * n - i.1) y x

theorem evenOrderLinearOp_def (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) (y : ℝ → ℝ) :
    evenOrderLinearOp n r y = fun x ↦ ∑ i : Fin (2 * n + 1),
      r i x * iteratedDeriv (2 * n - i.1) y x := rfl

@[simp, grind =] theorem evenOrderLinearOp_apply (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (y : ℝ → ℝ) (x : ℝ) : evenOrderLinearOp n r y x =
      ∑ i : Fin (2 * n + 1), r i x * iteratedDeriv (2 * n - i.1) y x := rfl

/-- Bridge identifying `evenOrderLinearOp n r` with `ODE.nthOrderLinearOp (2 * n)`. -/
theorem evenOrderLinearOp_eq_nthOrderLinearOp (n : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (y : ℝ → ℝ) (x : ℝ) :
    evenOrderLinearOp n r y x = ODE.nthOrderLinearOp (2 * n) (evenRevCoeff n r) y x := by
  rw [evenOrderLinearOp_apply, ODE.nthOrderLinearOp_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp [evenRevCoeff_apply, Fin.val_rev, show 2 * n - (2 * n - i.1) = i.1 by omega]

private lemma contDiffAt_evenRevCoeff_iff {n : ℕ} {r : Fin (2 * n + 1) → ℝ → ℝ} {x : ℝ} :
    (∀ k : Fin (2 * n + 1), ContDiffAt ℝ (k.1 : ℕ) (evenRevCoeff n r k) x) ↔
      ∀ i : Fin (2 * n + 1), ContDiffAt ℝ (2 * n - i.1 : ℕ) (r i) x := by
  constructor
  · exact fun h i ↦ (show evenRevCoeff n r ⟨2 * n - i.1, by omega⟩ = r i from
      funext (evenRevCoeff_rev n r i)) ▸ h ⟨2 * n - i.1, by omega⟩
  · intro h k; have hk := h ⟨2 * n - k.1, by omega⟩; dsimp only at hk
    rw [show 2 * n - (2 * n - k.1) = k.1 by omega] at hk; rw [evenRevCoeff_def]; exact hk

/-! ### 2. Self-Adjointness Recurrence and Odd-Implies-Even Theorem -/

/-- Self-adjointness recurrence RHS expressing `r_{2k+1}` in terms of `r_0, …, r_{2k}`. -/
noncomputable def oddCoeffRecurrenceRHS (n k : ℕ) (hk : k < n)
    (r : Fin (2 * n + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (2 * k + 1), (-1 : ℝ) ^ i.1 *
    (Nat.choose (2 * n - i.1) (2 * n - 2 * k - 1) : ℝ) *
    iteratedDeriv (2 * k + 1 - i.1) (r ⟨i.1, by omega⟩) x

theorem oddCoeffRecurrenceRHS_def (n k : ℕ) (hk : k < n) (r : Fin (2 * n + 1) → ℝ → ℝ) :
    oddCoeffRecurrenceRHS n k hk r = fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin (2 * k + 1),
      (-1 : ℝ) ^ i.1 * (Nat.choose (2 * n - i.1) (2 * n - 2 * k - 1) : ℝ) *
        iteratedDeriv (2 * k + 1 - i.1) (r ⟨i.1, by omega⟩) x := rfl

@[simp, grind =] theorem oddCoeffRecurrenceRHS_apply (n k : ℕ) (hk : k < n)
    (r : Fin (2 * n + 1) → ℝ → ℝ) (x : ℝ) :
    oddCoeffRecurrenceRHS n k hk r x = (1 / 2 : ℝ) * ∑ i : Fin (2 * k + 1),
      (-1 : ℝ) ^ i.1 * (Nat.choose (2 * n - i.1) (2 * n - 2 * k - 1) : ℝ) *
        iteratedDeriv (2 * k + 1 - i.1) (r ⟨i.1, by omega⟩) x := rfl

/-- Expansion of `ODE.nthOrderAdjointCoeff` at an odd reverse index `m = 2n - (2k + 1)`. -/
theorem nthOrderAdjointCoeff_evenRev_odd {n k : ℕ} (hk : k < n)
    (r : Fin (2 * n + 1) → ℝ → ℝ) (x : ℝ) :
    ODE.nthOrderAdjointCoeff (2 * n) (evenRevCoeff n r) ⟨2 * n - (2 * k + 1), by omega⟩ x =
      2 * oddCoeffRecurrenceRHS n k hk r x - r ⟨2 * k + 1, by omega⟩ x := by
  rw [ODE.nthOrderAdjointCoeff_apply, oddCoeffRecurrenceRHS_apply, ← Finset.sum_filter]
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ 2 * n - (2 * k + 1) ≤ j.1),
      (-1 : ℝ) ^ j.1 * (Nat.choose j.1 (2 * n - (2 * k + 1)) : ℝ) *
        iteratedDeriv (j.1 - (2 * n - (2 * k + 1))) (evenRevCoeff n r j) x =
      ∑ m : Fin (2 * k + 2), (-1 : ℝ) ^ m.1 * (Nat.choose (2 * n - m.1) (2 * n - 2 * k - 1) :
        ℝ) * iteratedDeriv (2 * k + 1 - m.1) (r ⟨m.1, by omega⟩) x := by
    symm; refine Finset.sum_bij (fun m _ ↦ ⟨2 * n - m.1, by omega⟩)
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun m₁ _ m₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨2 * n - j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩) fun m _ ↦ ?_
    rw [neg_one_pow_two_mul_sub (by omega : m.1 ≤ 2 * n), show 2 * n - (2 * k + 1) =
      2 * n - 2 * k - 1 by omega, show evenRevCoeff n r ⟨2 * n - m.1, by omega⟩ =
      r ⟨m.1, by omega⟩ from funext (evenRevCoeff_rev n r ⟨m.1, by omega⟩)]
    dsimp only; rw [show 2 * n - m.1 - (2 * n - 2 * k - 1) = 2 * k + 1 - m.1 by omega]
  rw [hbij, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, show 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 by
    omega, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, mul_one]
  rw [pow_add, pow_mul]; norm_num; ring

private lemma nthOrderAdjointCoeff_sub {N : ℕ} {a b : Fin (N + 1) → ℝ → ℝ} {x : ℝ}
    (ha : ∀ j : Fin (N + 1), ContDiffAt ℝ (j.1 : ℕ) (a j) x)
    (hb : ∀ j : Fin (N + 1), ContDiffAt ℝ (j.1 : ℕ) (b j) x) (m : Fin (N + 1)) :
    ODE.nthOrderAdjointCoeff N (fun j t ↦ a j t - b j t) m x =
      ODE.nthOrderAdjointCoeff N a m x - ODE.nthOrderAdjointCoeff N b m x := by
  simp only [ODE.nthOrderAdjointCoeff_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hmj <;> [skip; ring]
  rw [show (fun t ↦ a j t - b j t) = a j - b j from rfl, iteratedDeriv_sub
    ((ha j).of_le (by exact_mod_cast Nat.sub_le j.1 m.1))
    ((hb j).of_le (by exact_mod_cast Nat.sub_le j.1 m.1))]; ring

/-- **Odd-implies-even formal self-adjointness theorem** on open `S ⊆ ℝ`. -/
theorem evenOrder_isSelfAdjointOn_iff_oddRecurrence {n : ℕ} {r : Fin (2 * n + 1) → ℝ → ℝ}
    {S : Set ℝ} (hs : IsOpen S)
    (hr : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S) :
    ODE.IsSelfAdjointLinearOpOn (2 * n) (evenRevCoeff n r) S ↔ ∀ k : Fin n, ∀ x ∈ S,
      r ⟨2 * k.1 + 1, by omega⟩ x = oddCoeffRecurrenceRHS n k.1 k.2 r x := by
  have ha : ∀ k : Fin (2 * n + 1), ∀ x ∈ S, ContDiffAt ℝ (k.1 : ℕ) (evenRevCoeff n r k) x :=
    fun k x hx ↦ contDiffAt_evenRevCoeff_iff.mpr (fun i ↦ (hr i).contDiffAt (hs.mem_nhds hx)) k
  rw [ODE.isSelfAdjointLinearOpOn_iff_coeff]; constructor
  · rintro ⟨_, hcoeff⟩ k x hx; have hm := hcoeff ⟨2 * n - (2 * k.1 + 1), by omega⟩ x hx
    rw [nthOrderAdjointCoeff_evenRev_odd k.isLt, evenRevCoeff_rev n r ⟨2 * k.1 + 1, by omega⟩]
      at hm; linarith
  · intro hodd; refine ⟨ha, fun m x hx ↦ ?_⟩
    let d : Fin (2 * n + 1) → ℝ → ℝ := fun j t ↦
      evenRevCoeff n r j t - ODE.nthOrderAdjointCoeff (2 * n) (evenRevCoeff n r) j t
    have hd_zero : ∀ t : ℕ, ∀ m : Fin (2 * n + 1), 2 * n - m.1 = t → ∀ y ∈ S, d m y = 0 := by
      intro t; induction t using Nat.strong_induction_on with | ind t ih =>
        intro m htm y hy
        have hskew : ODE.nthOrderAdjointCoeff (2 * n) d m y = -d m y := by
          rw [nthOrderAdjointCoeff_sub (fun j ↦ ha j y hy) (fun j ↦
            ODE.contDiffAt_nthOrderAdjointCoeff (fun i ↦ ha i y hy) j) m,
            ODE.nthOrderAdjointCoeff_invol (fun j ↦ ha j y hy) m]; simp [d]
        have hsum : ODE.nthOrderAdjointCoeff (2 * n) d m y = (-1 : ℝ) ^ m.1 * d m y := by
          rw [ODE.nthOrderAdjointCoeff_apply, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
          · simp
          · intro j _ hjm; split_ifs with hmj <;> [skip; rfl]
            have hev : d j =ᶠ[𝓝 y] fun _ ↦ 0 := Filter.eventuallyEq_of_mem (hs.mem_nhds hy)
              (ih (2 * n - j.1) (by have := Fin.val_ne_of_ne hjm; omega) j rfl)
            rw [hev.iteratedDeriv_eq, iteratedDeriv_const]; simp
        rcases Nat.even_or_odd m.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h1 : (-1 : ℝ) ^ m.1 = 1 := by rw [hq, ← two_mul, pow_mul]; norm_num
          rw [h1, one_mul] at hsum; linarith
        · let k : Fin n := ⟨(2 * n - m.1 - 1) / 2, by omega⟩
          have hmk : m = ⟨2 * n - (2 * k.1 + 1), by omega⟩ := Fin.ext (by dsimp [k]; omega)
          have hrec := hodd k y hy; have hexp := nthOrderAdjointCoeff_evenRev_odd k.2 r y
          have hval := evenRevCoeff_rev n r ⟨2 * k.1 + 1, by omega⟩ y
          dsimp only [d]; rw [hmk]; dsimp only at hexp hval ⊢; linarith
    have hdm := hd_zero (2 * n - m.1) m rfl x hx; dsimp only [d] at hdm; linarith

/-! ### 3. Combinatorial Index Set and Closed-Form Solution -/

/-- Index set `I_l^m` of length-`l` (`l ≥ 2`) odd-first, positive-even compositions of `m`. -/
def oddEvenCompositions (l m : ℕ) : Finset (Fin l → Fin (m + 1)) :=
  if hl : 2 ≤ l then Finset.univ.filter fun κ ↦
    (κ ⟨0, Nat.lt_of_lt_of_le (by decide) hl⟩ : ℕ) % 2 = 1 ∧
    (κ ⟨0, Nat.lt_of_lt_of_le (by decide) hl⟩ : ℕ) < m ∧
    (∀ i : Fin l, i ≠ ⟨0, Nat.lt_of_lt_of_le (by decide) hl⟩ →
      0 < (κ i : ℕ) ∧ (κ i : ℕ) % 2 = 0) ∧ (∑ i : Fin l, (κ i : ℕ)) = m
  else ∅

/-- For `l < 2`, the length-`l` composition index set `oddEvenCompositions l m` is empty. -/
theorem oddEvenCompositions_lt_two {l m : ℕ} (hl : l < 2) : oddEvenCompositions l m = ∅ := by
  simp [oddEvenCompositions, Nat.not_le_of_lt hl]

@[simp, grind =] theorem mem_oddEvenCompositions_iff (l m : ℕ) (κ : Fin l → Fin (m + 1)) :
    κ ∈ oddEvenCompositions l m ↔
      ∃ hl : 2 ≤ l, Odd (κ ⟨0, Nat.lt_of_lt_of_le (by decide) hl⟩ : ℕ) ∧
        (κ ⟨0, Nat.lt_of_lt_of_le (by decide) hl⟩ : ℕ) < m ∧
        (∀ i : Fin l, i ≠ ⟨0, Nat.lt_of_lt_of_le (by decide) hl⟩ →
          0 < (κ i : ℕ) ∧ Even (κ i : ℕ)) ∧ (∑ i : Fin l, (κ i : ℕ)) = m := by
  rw [oddEvenCompositions]; split_ifs with hl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff, Nat.even_iff]
    exact ⟨fun h ↦ ⟨hl, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hl]

private lemma oddEvenCompositions_bounds {l m : ℕ} {κ : Fin l → Fin (m + 1)}
    (hκ : κ ∈ oddEvenCompositions l m) : Odd m ∧ l ≤ (m + 1) / 2 := by
  rcases (mem_oddEvenCompositions_iff l m κ).mp hκ with ⟨hl, h0odd, _, hrest, hsum⟩
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hlb : 2 * (l' + 1) ≤ ∑ j : Fin (l' + 1), (κ j.succ : ℕ) := by
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun (j : Fin (l' + 1)) _ ↦
      show 2 ≤ (κ j.succ : ℕ) by
        obtain ⟨q, hq⟩ := (hrest j.succ (Fin.succ_ne_zero j)).2
        have := (hrest j.succ (Fin.succ_ne_zero j)).1; omega
  have h0pos : 1 ≤ (κ ⟨0, Nat.zero_lt_succ _⟩ : ℕ) := by obtain ⟨q, hq⟩ := h0odd; omega
  have hsum' : (κ ⟨0, Nat.zero_lt_succ _⟩ : ℕ) + ∑ j : Fin (l' + 1), (κ j.succ : ℕ) = m :=
    (Fin.sum_univ_succ (fun i ↦ (κ i : ℕ))).symm ▸ hsum
  exact ⟨hsum' ▸ Odd.add_even h0odd (Finset.even_sum _ fun j _ ↦
    (hrest j.succ (Fin.succ_ne_zero j)).2), by omega⟩

private lemma oddEvenCompositions_eq_empty_of_gt {l m : ℕ} (hl : (m + 1) / 2 < l) :
    oddEvenCompositions l m = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hκ ↦
  absurd (oddEvenCompositions_bounds hκ).2 (Nat.not_le_of_gt hl)

private noncomputable def compWeight (M l m : ℕ) (κ : Fin l → Fin (m + 1)) : ℝ :=
  ∏ i : Fin l, (Nat.choose (M - ∑ t ∈ Finset.univ.filter (· < i), (κ t : ℕ)) (κ i : ℕ) : ℝ)

/-- Combinatorial weight `W(M, m)` multiplying `r_{2j}^{(m)}` in the closed-form solution. -/
noncomputable def selfAdjointComboWeight (M m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Nat.choose M m : ℝ) +
    ∑ l ∈ Finset.Icc 2 ((m + 1) / 2), ((-1 : ℝ) ^ (l - 1) / (2 : ℝ) ^ l) *
      ∑ κ ∈ oddEvenCompositions l m,
        ∏ i : Fin l, (Nat.choose (M - ∑ t ∈ Finset.univ.filter (· < i), (κ t : ℕ)) (κ i : ℕ) : ℝ)

theorem selfAdjointComboWeight_def (M m : ℕ) :
    selfAdjointComboWeight M m = (1 / 2 : ℝ) * (Nat.choose M m : ℝ) +
      ∑ l ∈ Finset.Icc 2 ((m + 1) / 2), ((-1 : ℝ) ^ (l - 1) / (2 : ℝ) ^ l) *
        ∑ κ ∈ oddEvenCompositions l m, ∏ i : Fin l,
          (Nat.choose (M - ∑ t ∈ Finset.univ.filter (· < i), (κ t : ℕ)) (κ i : ℕ) : ℝ) := rfl

private lemma compWeight_two (M m : ℕ) (κ : Fin 2 → Fin (m + 1)) :
    compWeight M 2 m κ =
      (Nat.choose M (κ 0 : ℕ) : ℝ) * (Nat.choose (M - (κ 0 : ℕ)) (κ 1 : ℕ) : ℝ) := by
  rw [compWeight, Fin.prod_univ_two, show Finset.univ.filter (· < (0 : Fin 2)) = ∅ by
    ext i; fin_cases i <;> simp, show Finset.univ.filter (· < (1 : Fin 2)) = {0} by
    ext i; fin_cases i <;> simp, Finset.sum_empty, Finset.sum_singleton, Nat.sub_zero]

private lemma sum_oddEvenCompositions_two (M : ℕ) {m : ℕ} (hm : Odd m) :
    ∑ κ ∈ oddEvenCompositions 2 m, compWeight M 2 m κ =
      ∑ s ∈ Finset.range ((m - 1) / 2), (Nat.choose M (2 * s + 1) : ℝ) *
        (Nat.choose (M - (2 * s + 1)) (m - (2 * s + 1)) : ℝ) := by
  symm; refine Finset.sum_bij (fun s hs i ↦ if i = 0 then
      ⟨2 * s + 1, by rw [Finset.mem_range] at hs; omega⟩
      else ⟨m - (2 * s + 1), by rw [Finset.mem_range] at hs; omega⟩)
    (fun s hs ↦ by
      rw [Finset.mem_range] at hs; obtain ⟨q, rfl⟩ := hm
      refine (mem_oddEvenCompositions_iff _ _ _).mpr ⟨le_rfl, ⟨s, rfl⟩, by simp; omega,
        fun i hi ↦ ?_, by simp [Fin.sum_univ_two]; omega⟩
      have hi' : i ≠ 0 := hi; simp only [hi', ↓reduceIte, Fin.val_mk]
      exact ⟨by omega, ⟨q - s, by omega⟩⟩)
    (fun _ _ _ _ h ↦ by
      have h0 := congrFun h 0; simp only [↓reduceIte, Fin.ext_iff] at h0; omega)
    (fun κ hκ ↦ ?_) (fun _ _ ↦ by rw [compWeight_two]; simp)
  · rcases (mem_oddEvenCompositions_iff 2 m κ).mp hκ with ⟨_, ⟨s, hs0⟩, _, _, hsum⟩
    have hs0' : (κ 0 : ℕ) = 2 * s + 1 := by simpa [two_mul] using hs0
    obtain ⟨q, rfl⟩ := hm; refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩; ext i; fin_cases i
    · simp; omega
    · have hsum2 : (κ 0 : ℕ) + (κ 1 : ℕ) = 2 * q + 1 := by simpa [Fin.sum_univ_two] using hsum
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.val_mk]; omega

private lemma compWeight_snoc {M l' m s : ℕ} (hs : 2 * s + 1 < m)
    (κ' : Fin l' → Fin (2 * s + 2)) (hsum : (∑ i : Fin l', (κ' i : ℕ)) = 2 * s + 1) :
    compWeight M (l' + 1) m (Fin.snoc (fun i ↦ ⟨(κ' i : ℕ), by have := (κ' i).isLt; omega⟩)
        ⟨m - (2 * s + 1), by omega⟩) =
      compWeight M l' (2 * s + 1) κ' * (Nat.choose (M - (2 * s + 1)) (m - (2 * s + 1)) : ℝ) := by
  let κ : Fin (l' + 1) → Fin (m + 1) :=
    Fin.snoc (fun i ↦ ⟨(κ' i : ℕ), by have := (κ' i).isLt; omega⟩) ⟨m - (2 * s + 1), by omega⟩
  change compWeight M (l' + 1) m κ = _
  rw [compWeight, Fin.prod_univ_castSucc, compWeight]; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hf : Finset.univ.filter (· < i.castSucc) = (Finset.univ.filter (· < i)).map
        Fin.castSuccEmb := by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.lt_def]; exact ⟨fun h ↦
        ⟨⟨t.1, lt_trans h i.isLt⟩, h, rfl⟩, fun ⟨u, hu, hu'⟩ ↦ hu' ▸ hu⟩
    rw [hf, Finset.sum_map]; simp [κ]
  · have hf : Finset.univ.filter (· < Fin.last l') = Finset.univ.map Fin.castSuccEmb := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, Fin.ext rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.isLt⟩
    rw [show (κ (Fin.last l') : ℕ) = m - (2 * s + 1) by simp [κ], show ∑ t ∈ Finset.univ.filter
      (· < Fin.last l'), (κ t : ℕ) = 2 * s + 1 by rw [hf, Finset.sum_map]; simpa [κ] using hsum]

private lemma sum_oddEvenCompositions_succ (M : ℕ) {l' m : ℕ} (hl' : 2 ≤ l') (hm : Odd m) :
    ∑ κ ∈ oddEvenCompositions (l' + 1) m, compWeight M (l' + 1) m κ =
      ∑ s ∈ Finset.range ((m - 1) / 2), (Nat.choose (M - (2 * s + 1)) (m - (2 * s + 1)) : ℝ) *
        ∑ κ' ∈ oddEvenCompositions l' (2 * s + 1), compWeight M l' (2 * s + 1) κ' := by
  let R := Finset.range ((m - 1) / 2)
  let c : ℕ → ℝ := fun s ↦ (Nat.choose (M - (2 * s + 1)) (m - (2 * s + 1)) : ℝ)
  rw [show ∑ s ∈ R, c s * ∑ κ' ∈ oddEvenCompositions l' (2 * s + 1),
        compWeight M l' (2 * s + 1) κ' =
      ∑ p ∈ R.sigma (fun s ↦ oddEvenCompositions l' (2 * s + 1)),
        compWeight M l' (2 * p.1 + 1) p.2 * c p.1 by
    rw [Finset.sum_sigma]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  symm; refine Finset.sum_bij (fun p hp ↦
      have hps : p.1 < (m - 1) / 2 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      Fin.snoc (fun i ↦ ⟨(p.2 i : ℕ), by have := (p.2 i).isLt; omega⟩)
        ⟨m - (2 * p.1 + 1), by omega⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun κ hκ ↦ ?_) (fun p hp ↦ ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨hs, hκ'⟩; rw [Finset.mem_range] at hs
    rcases (mem_oddEvenCompositions_iff l' (2 * p.1 + 1) p.2).mp hκ' with ⟨_, h0, _, hr, hsum⟩
    have hz : (⟨0, by omega⟩ : Fin (l' + 1)) = (⟨0, by omega⟩ : Fin l').castSucc := rfl
    refine (mem_oddEvenCompositions_iff _ _ _).mpr ⟨by omega,
      by rw [hz, Fin.snoc_castSucc]; exact h0,
      by rw [hz, Fin.snoc_castSucc]; dsimp only [Fin.val_mk]; omega, fun j hj ↦ ?_, by
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsum]; omega⟩
    induction j using Fin.lastCases with
    | last => obtain ⟨q, rfl⟩ := hm; exact (by
        simp only [Fin.snoc_last, Fin.val_mk]; exact ⟨by omega, ⟨q - p.1, by omega⟩⟩)
    | cast j => simpa using hr j (fun h ↦ hj (by ext; simpa using congrArg Fin.val h))
  · have h₁ : p₁.1 < (m - 1) / 2 := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1
    have h₂ : p₂.1 < (m - 1) / 2 := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1
    have hlast := congrFun heq (Fin.last l'); simp only [Fin.snoc_last, Fin.ext_iff] at hlast
    have hf : p₁.1 = p₂.1 := by omega
    rcases p₁ with ⟨_, _⟩; rcases p₂ with ⟨_, _⟩; dsimp only at hf; subst hf
    congr 1; funext i; simpa [Fin.ext_iff] using congrFun heq i.castSucc
  · rcases (mem_oddEvenCompositions_iff (l' + 1) m κ).mp hκ with ⟨_, h0, _, hr, hsum⟩
    obtain ⟨hlast_pos, q', _⟩ := hr (Fin.last l') (by simp [Fin.ext_iff]; omega)
    have hsum_split : (∑ i : Fin l', (κ i.castSucc : ℕ)) + (κ (Fin.last l') : ℕ) = m := by
      simpa [Fin.sum_univ_castSucc] using hsum
    obtain ⟨q, rfl⟩ := hm
    have hs : ∑ i : Fin l', (κ i.castSucc : ℕ) = 2 * (q - q') + 1 := by omega
    let κ' : Fin l' → Fin (2 * (q - q') + 2) := fun i ↦ ⟨(κ i.castSucc : ℕ), by
      have := Finset.single_le_sum (f := fun j : Fin l' ↦ (κ j.castSucc : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega⟩
    have := (hr (⟨1, by omega⟩ : Fin l').castSucc (by simp [Fin.ext_iff])).1
    have hpair := Finset.sum_le_sum_of_subset (f := fun i : Fin l' ↦ (κ i.castSucc : ℕ))
      (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩})
    rw [Finset.sum_pair (by simp [Fin.ext_iff])] at hpair
    refine ⟨⟨q - q', κ'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      (mem_oddEvenCompositions_iff _ _ _).mpr ⟨hl', h0, by
        change (κ (⟨0, by omega⟩ : Fin l').castSucc : ℕ) < 2 * (q - q') + 1; omega,
        fun i hi ↦ by simpa [κ'] using hr i.castSucc (fun h ↦ hi (Fin.ext (by
          simpa using congrArg Fin.val h))), by simp [κ', hs]⟩⟩, ?_⟩
    ext j; induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.val_mk]; omega
    | cast i => simp [κ']
  · rcases Finset.mem_sigma.mp hp with ⟨hs, hκ'⟩; rw [Finset.mem_range] at hs
    exact (compWeight_snoc (by omega) p.2
      ((mem_oddEvenCompositions_iff l' (2 * p.1 + 1) p.2).mp hκ').2.2.2.2).symm

/-- **One-step combinatorial recurrence** for `selfAdjointComboWeight M m` when `m` is odd. -/
theorem selfAdjointComboWeight_recurrence (M : ℕ) {m : ℕ} (hm : Odd m) :
    selfAdjointComboWeight M m = (1 / 2 : ℝ) * (Nat.choose M m : ℝ) -
      (1 / 2 : ℝ) * ∑ s ∈ Finset.range ((m - 1) / 2),
        (Nat.choose (M - (2 * s + 1)) (m - (2 * s + 1)) : ℝ) *
          selfAdjointComboWeight M (2 * s + 1) := by
  have heq_cw (m') : selfAdjointComboWeight M m' = (1 / 2 : ℝ) * (Nat.choose M m' : ℝ) +
      ∑ l ∈ Finset.Icc 2 ((m' + 1) / 2), ((-1 : ℝ) ^ (l - 1) / (2 : ℝ) ^ l) *
        ∑ κ ∈ oddEvenCompositions l m', compWeight M l m' κ := rfl
  rw [heq_cw]; by_cases hm1 : m = 1; · subst hm1; simp
  have hm3 : 3 ≤ m := by obtain ⟨q, rfl⟩ := hm; omega
  let R := Finset.range ((m - 1) / 2)
  let c : ℕ → ℝ := fun s ↦ (Nat.choose (M - (2 * s + 1)) (m - (2 * s + 1)) : ℝ)
  let T : ℕ → ℕ → ℝ := fun l s ↦ ((-1 : ℝ) ^ (l - 1) / (2 : ℝ) ^ l) *
    ∑ κ ∈ oddEvenCompositions l (2 * s + 1), compWeight M l (2 * s + 1) κ
  rw [show Finset.Icc 2 ((m + 1) / 2) = insert 2 (Finset.Icc 3 ((m + 1) / 2)) from by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hl2 : ((-1 : ℝ) ^ (2 - 1) / (2 : ℝ) ^ 2) * ∑ κ ∈ oddEvenCompositions 2 m,
      compWeight M 2 m κ = -(1 / 4 : ℝ) * ∑ s ∈ R, (Nat.choose M (2 * s + 1) : ℝ) * c s := by
    rw [sum_oddEvenCompositions_two M hm]; dsimp only [R, c]; norm_num
  have hshift : ∑ l ∈ Finset.Icc 3 ((m + 1) / 2), ((-1 : ℝ) ^ (l - 1) / (2 : ℝ) ^ l) *
      ∑ κ ∈ oddEvenCompositions l m, compWeight M l m κ =
      ∑ l' ∈ Finset.Icc 2 ((m - 1) / 2), ((-1 : ℝ) ^ l' / (2 : ℝ) ^ (l' + 1)) *
        ∑ κ ∈ oddEvenCompositions (l' + 1) m, compWeight M (l' + 1) m κ := by
    symm; refine Finset.sum_bij (fun l' _ ↦ l' + 1) (fun l' hl' ↦ Finset.mem_Icc.mpr
      (by rw [Finset.mem_Icc] at hl'; omega)) (fun _ _ _ _ h ↦ by omega) (fun l hl ↦
      ⟨l - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl; omega), by
        rw [Finset.mem_Icc] at hl; omega⟩) fun _ _ ↦ rfl
  have htail : ∑ l' ∈ Finset.Icc 2 ((m - 1) / 2), ((-1 : ℝ) ^ l' / (2 : ℝ) ^ (l' + 1)) *
      ∑ κ ∈ oddEvenCompositions (l' + 1) m, compWeight M (l' + 1) m κ =
      -(1 / 2 : ℝ) * ∑ s ∈ R, c s * ∑ l' ∈ Finset.Icc 2 ((2 * s + 1 + 1) / 2), T l' s := by
    rw [Finset.sum_congr rfl fun l' hl' ↦ by
        rw [sum_oddEvenCompositions_succ M (Finset.mem_Icc.mp hl').1 hm, Finset.mul_sum],
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs
    have hsub : Finset.Icc 2 ((2 * s + 1 + 1) / 2) ⊆ Finset.Icc 2 ((m - 1) / 2) :=
      fun l' hl' ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hl'; omega)
    rw [← Finset.sum_subset hsub]
    · rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun l' hl' ↦ ?_
      have hl2' := (Finset.mem_Icc.mp hl').1
      have hpow : (-1 : ℝ) ^ l' / (2 : ℝ) ^ (l' + 1) = -(1 / 2 : ℝ) * ((-1 : ℝ) ^ (l' - 1) /
          (2 : ℝ) ^ l') := by rw [show l' = (l' - 1) + 1 by omega, pow_succ (-1 : ℝ),
        show l' - 1 + 1 = l' by omega, pow_succ (2 : ℝ) l']; ring
      dsimp only [T]; rw [hpow]; ring
    · intro l' hl' hnot; rw [Finset.mem_Icc] at hl' hnot
      simp [oddEvenCompositions_eq_empty_of_gt (by omega : (2 * s + 1 + 1) / 2 < l')]
  rw [hl2, hshift, htail]; dsimp only [T]; simp_rw [heq_cw, mul_add, Finset.sum_add_distrib]
  rw [show -(1 / 4 : ℝ) * ∑ s ∈ R, (Nat.choose M (2 * s + 1) : ℝ) * c s = -(1 / 2 : ℝ) *
    ∑ s ∈ R, c s * ((1 / 2 : ℝ) * (Nat.choose M (2 * s + 1) : ℝ)) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  dsimp only [c]; ring

/-- Closed-form expression for `r_{2k+1}` in terms of even coefficients `r_{2j}`. -/
noncomputable def oddCoeffClosedForm (n k : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (k + 1), if hj : j.1 < n then
    selfAdjointComboWeight (2 * n - 2 * j.1) (2 * k + 1 - 2 * j.1) *
      iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x else 0

theorem oddCoeffClosedForm_def (n k : ℕ) (r : Fin (2 * n + 1) → ℝ → ℝ) :
    oddCoeffClosedForm n k r = fun x ↦ ∑ j : Fin (k + 1), if hj : j.1 < n then
      selfAdjointComboWeight (2 * n - 2 * j.1) (2 * k + 1 - 2 * j.1) *
        iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x else 0 := rfl

/-- Simplified form of `oddCoeffClosedForm` dropping the `j < n` guard when `k < n`. -/
theorem oddCoeffClosedForm_eq_of_lt {n k : ℕ} (hk : k < n) (r : Fin (2 * n + 1) → ℝ → ℝ)
    (x : ℝ) : oddCoeffClosedForm n k r x = ∑ j : Fin (k + 1),
      selfAdjointComboWeight (2 * n - 2 * j.1) (2 * k + 1 - 2 * j.1) *
        iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x := by
  rw [oddCoeffClosedForm]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [rfl; omega]

/-- Closed-form specialization `selfAdjointComboWeight M 1 = (1 / 2) * M`. -/
@[simp, grind =] theorem selfAdjointComboWeight_one (M : ℕ) :
    selfAdjointComboWeight M 1 = (1 / 2 : ℝ) * (M : ℝ) := by simp [selfAdjointComboWeight_def]

private lemma oddCoeffRecurrenceRHS_eq_oddCoeffClosedForm_of_lt {n k : ℕ} (hk : k < n)
    {r : Fin (2 * n + 1) → ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S)
    (hr : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S)
    (hprev : ∀ s, ∀ hs : s < k, ∀ x ∈ S,
      r ⟨2 * s + 1, by omega⟩ x = oddCoeffClosedForm n s r x) :
    ∀ x ∈ S, oddCoeffRecurrenceRHS n k hk r x = oddCoeffClosedForm n k r x := by
  intro x hx
  rw [oddCoeffRecurrenceRHS_apply, oddCoeffClosedForm_eq_of_lt hk, sum_fin_two_mul_succ]
  let w := selfAdjointComboWeight; let C : ℕ → ℕ → ℝ := fun a b ↦ (Nat.choose a b : ℝ)
  let oTerm (s : Fin k) : ℝ := (-1 : ℝ) ^ (2 * s.1 + 1) * C (2 * n - (2 * s.1 + 1))
    (2 * n - 2 * k - 1) * iteratedDeriv (2 * k + 1 - (2 * s.1 + 1)) (r ⟨2 * s.1 + 1, by omega⟩) x
  have heven : ∑ j : Fin (k + 1), (-1 : ℝ) ^ (2 * j.1) * C (2 * n - 2 * j.1) (2 * n - 2 * k - 1) *
        iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x =
      ∑ j : Fin (k + 1), C (2 * n - 2 * j.1) (2 * k + 1 - 2 * j.1) *
        iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hch := (Nat.choose_symm (show 2 * n - 2 * k - 1 ≤ 2 * n - 2 * j.1 by omega)).symm
      rw [show 2 * n - 2 * j.1 - (2 * n - 2 * k - 1) = 2 * k + 1 - 2 * j.1 by omega] at hch
      simp [C, pow_mul, hch]
  have hodd_term (s : Fin k) : oTerm s = -∑ j : Fin k, if j.1 ≤ s.1 then
      C (2 * n - (2 * s.1 + 1)) (2 * k - 2 * s.1) * w (2 * n - 2 * j.1) (2 * s.1 + 1 - 2 * j.1) *
        iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x else 0 := by
    have hch := (Nat.choose_symm (show 2 * n - 2 * k - 1 ≤ 2 * n - (2 * s.1 + 1) by omega)).symm
    rw [show 2 * n - (2 * s.1 + 1) - (2 * n - 2 * k - 1) = 2 * k - 2 * s.1 by omega] at hch
    have hder : iteratedDeriv (2 * k + 1 - (2 * s.1 + 1)) (r ⟨2 * s.1 + 1, by omega⟩) x =
        ∑ j : Fin (s.1 + 1), w (2 * n - 2 * j.1) (2 * s.1 + 1 - 2 * j.1) *
          iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x := by
      rw [(Filter.eventuallyEq_of_mem (hs.mem_nhds hx) (hprev s.1 s.isLt)).iteratedDeriv_eq,
        show oddCoeffClosedForm n s.1 r = ∑ j : Fin (s.1 + 1), fun y ↦ w (2 * n - 2 * j.1)
          (2 * s.1 + 1 - 2 * j.1) * iteratedDeriv (2 * s.1 + 1 - 2 * j.1)
          (r ⟨2 * j.1, by omega⟩) y from funext fun y ↦ by
          simp only [oddCoeffClosedForm_eq_of_lt (lt_trans s.isLt hk), Finset.sum_apply]; rfl,
        iteratedDeriv_sum fun j _ ↦ contDiffAt_const.mul ((contDiffAt_iteratedDeriv_le
          ((hr ⟨2 * j.1, by omega⟩).contDiffAt (hs.mem_nhds hx))
          (by omega : 2 * s.1 + 1 - 2 * j.1 ≤ 2 * n - 2 * j.1)).of_le (by exact_mod_cast (by
            omega : 2 * k + 1 - (2 * s.1 + 1) ≤ 2 * n - 2 * j.1 - (2 * s.1 + 1 - 2 * j.1))))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [iteratedDeriv_const_mul_field,
        ← iteratedDeriv_add_nat, show 2 * k + 1 - (2 * s.1 + 1) + (2 * s.1 + 1 - 2 * j.1) =
          2 * k + 1 - 2 * j.1 by omega]
    have hpad : ∑ j : Fin (s.1 + 1), w (2 * n - 2 * j.1) (2 * s.1 + 1 - 2 * j.1) *
          iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x =
        ∑ j : Fin k, if j.1 ≤ s.1 then w (2 * n - 2 * j.1) (2 * s.1 + 1 - 2 * j.1) *
          iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x else 0 := by
      rw [← Finset.sum_filter]; exact Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le
          (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun _ _ ↦ rfl
    dsimp only [oTerm]; simp only [C, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul,
      hch, hder, hpad, Finset.mul_sum, neg_one_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [ring; simp]
  have hodd_swap : ∑ s : Fin k, oTerm s = -∑ j : Fin k, (∑ u ∈ Finset.range (k - j.1),
      C (2 * n - 2 * j.1 - (2 * u + 1)) (2 * k + 1 - 2 * j.1 - (2 * u + 1)) *
        w (2 * n - 2 * j.1) (2 * u + 1)) *
      iteratedDeriv (2 * k + 1 - 2 * j.1) (r ⟨2 * j.1, by omega⟩) x := by
    rw [Finset.sum_congr rfl (fun s _ ↦ hodd_term s), Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_bij (fun s _ ↦ s.1 - j.1)
      (fun s hs ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hs).2; omega))
      (fun s₁ hs₁ s₂ hs₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hs₁).2; have := (Finset.mem_filter.mp hs₂).2; omega))
      (fun u hu ↦ ⟨⟨j.1 + u, by rw [Finset.mem_range] at hu; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right j.1 u⟩, by simp⟩) fun s hs ↦ ?_
    have hjs : j.1 ≤ s.1 := (Finset.mem_filter.mp hs).2
    rw [show 2 * n - 2 * j.1 - (2 * (s.1 - j.1) + 1) = 2 * n - (2 * s.1 + 1) by omega,
      show 2 * k + 1 - 2 * j.1 - (2 * (s.1 - j.1) + 1) = 2 * k - 2 * s.1 by omega,
      show 2 * (s.1 - j.1) + 1 = 2 * s.1 + 1 - 2 * j.1 by omega]
  change (1 / 2 : ℝ) * (_ + ∑ s : Fin k, oTerm s) = _
  dsimp only [C] at heven; rw [heven, hodd_swap, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [mul_add, mul_add, mul_neg, add_right_comm, ← sub_eq_add_neg]; congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw := selfAdjointComboWeight_recurrence (2 * n - 2 * j.1) (m := 2 * k + 1 - 2 * j.1)
      ⟨k - j.1, by omega⟩
    rw [show (2 * k + 1 - 2 * j.1 - 1) / 2 = k - j.1 by omega] at hw
    simp only [C, w, Fin.val_castSucc]; rw [hw]; ring
  · simp only [Fin.val_last, show 2 * k + 1 - 2 * k = 1 by omega,
      selfAdjointComboWeight_one, Nat.choose_one_right, mul_assoc]

/-- **Explicit closed-form characterization of formal self-adjointness** on open `S ⊆ ℝ`. -/
theorem evenOrder_isSelfAdjointOn_iff_oddClosedForm {n : ℕ} {r : Fin (2 * n + 1) → ℝ → ℝ}
    {S : Set ℝ} (hs : IsOpen S)
    (hr : ∀ i : Fin (2 * n + 1), ContDiffOn ℝ (2 * n - i.1) (r i) S) :
    ODE.IsSelfAdjointLinearOpOn (2 * n) (evenRevCoeff n r) S ↔
      ∀ k : Fin n, ∀ x ∈ S, r ⟨2 * k.1 + 1, by omega⟩ x = oddCoeffClosedForm n k.1 r x := by
  rw [evenOrder_isSelfAdjointOn_iff_oddRecurrence hs hr]
  refine ⟨fun hrec ↦ ?_, fun hclo k x hx ↦ ?_⟩
  · have hstrong : ∀ k, ∀ hk : k < n, ∀ x ∈ S, r ⟨2 * k + 1, by omega⟩ x =
        oddCoeffClosedForm n k r x := fun k ↦ Nat.strong_induction_on k fun k ih hk x hx ↦
      (hrec ⟨k, hk⟩ x hx).trans (oddCoeffRecurrenceRHS_eq_oddCoeffClosedForm_of_lt hk hs hr
        (fun s hsk y hy ↦ ih s hsk (by omega) y hy) x hx)
    exact fun k x hx ↦ hstrong k.1 k.2 x hx
  · rw [hclo k x hx]; exact (oddCoeffRecurrenceRHS_eq_oddCoeffClosedForm_of_lt k.2 hs hr
      (fun s hsk y hy ↦ hclo ⟨s, by omega⟩ y hy) x hx).symm

/-! ### 4. Specializations (`n = 1, 2, 3`) and Erratum Counterexample -/

/-- Exact evaluation of `selfAdjointComboWeight M 3`. -/
theorem selfAdjointComboWeight_three_eq (M : ℕ) :
    selfAdjointComboWeight M 3 = (1 / 2 : ℝ) * (Nat.choose M 3 : ℝ) -
      (1 / 4 : ℝ) * (Nat.choose (M - 1) 2 : ℝ) * (M : ℝ) := by
  rw [selfAdjointComboWeight_recurrence M (m := 3) ⟨1, rfl⟩]
  simp only [show (3 - 1) / 2 = 1 by decide, Finset.sum_range_one, mul_zero, zero_add,
    show 3 - 1 = 2 by decide, selfAdjointComboWeight_one]; ring

/-- Exact evaluation of `selfAdjointComboWeight M 5`. -/
theorem selfAdjointComboWeight_five_eq (M : ℕ) :
    selfAdjointComboWeight M 5 = (1 / 2 : ℝ) * (Nat.choose M 5 : ℝ) -
      (1 / 4 : ℝ) * (Nat.choose (M - 1) 4 : ℝ) * (M : ℝ) -
      (1 / 2 : ℝ) * (Nat.choose (M - 3) 2 : ℝ) * selfAdjointComboWeight M 3 := by
  rw [selfAdjointComboWeight_recurrence M (m := 5) ⟨2, rfl⟩]
  simp only [show (5 - 1) / 2 = 2 by decide, Finset.sum_range_succ, mul_zero, zero_add,
    mul_one, show 2 + 1 = 3 by decide, show 5 - 1 = 4 by decide, show 5 - 3 = 2 by decide,
    selfAdjointComboWeight_one]; ring

/-- Fourth-order (`n = 2`) specialization of formal self-adjointness on an open set `S`:
`r_1 = 2 r_0'` and `r_3 = -r_0''' + r_2'` on `S`. -/
theorem evenOrder_selfAdjoint_two_iff {r : Fin 5 → ℝ → ℝ} {S : Set ℝ} (hs : IsOpen S)
    (hr : ∀ i : Fin 5, ContDiffOn ℝ (4 - i.1) (r i) S) :
    ODE.IsSelfAdjointLinearOpOn 4 (evenRevCoeff 2 r) S ↔
      ∀ x ∈ S, r 1 x = 2 * deriv (r 0) x ∧ r 3 x = -iteratedDeriv 3 (r 0) x + deriv (r 2) x := by
  change ODE.IsSelfAdjointLinearOpOn (2 * 2) (evenRevCoeff 2 r) S ↔ _
  rw [evenOrder_isSelfAdjointOn_iff_oddClosedForm hs hr]
  have h0 (x) : oddCoeffClosedForm 2 0 r x = 2 * deriv (r 0) x := by
    rw [oddCoeffClosedForm_eq_of_lt (by decide : 0 < 2), Fin.sum_univ_one]
    simp [selfAdjointComboWeight_one, iteratedDeriv_one]; norm_num
  have h1 (x) : oddCoeffClosedForm 2 1 r x = -iteratedDeriv 3 (r 0) x + deriv (r 2) x := by
    rw [oddCoeffClosedForm_eq_of_lt (by decide : 1 < 2), Fin.sum_univ_two]
    simp [selfAdjointComboWeight_three_eq, selfAdjointComboWeight_one, iteratedDeriv_one]
    norm_num [Nat.choose]
  exact ⟨fun h x hx ↦ ⟨by simpa [h0 x] using h 0 x hx, by simpa [h1 x] using h 1 x hx⟩,
    fun h k x hx ↦ by
      fin_cases k <;> [simpa [h0 x] using (h x hx).1; simpa [h1 x] using (h x hx).2]⟩

/-- Divergence representation of a self-adjoint fourth-order operator (`q = r_2 - r_0''`). -/
theorem evenOrderLinearOp_two_eq_divergence {r : Fin 5 → ℝ → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hr₀ : ContDiffAt ℝ 3 (r 0) x) (hr₂ : ContDiffAt ℝ 1 (r 2) x) (hy : ContDiffAt ℝ 4 y x)
    (h1 : r 1 x = 2 * deriv (r 0) x)
    (h3 : r 3 x = deriv (fun s ↦ r 2 s - iteratedDeriv 2 (r 0) s) x) :
    evenOrderLinearOp 2 r y x = iteratedDeriv 2 (fun s ↦ r 0 s * iteratedDeriv 2 y s) x +
      deriv (fun s ↦ (r 2 s - iteratedDeriv 2 (r 0) s) * deriv y s) x + r 4 x * y x := by
  let q : ℝ → ℝ := fun s ↦ r 2 s - iteratedDeriv 2 (r 0) s
  have ht1 : iteratedDeriv 2 (fun s ↦ r 0 s * iteratedDeriv 2 y s) x = iteratedDeriv 2 (r 0) x *
      iteratedDeriv 2 y x + 2 * deriv (r 0) x * iteratedDeriv 3 y x +
      r 0 x * iteratedDeriv 4 y x := by
    rw [show (fun s ↦ r 0 s * iteratedDeriv 2 y s) = r 0 * iteratedDeriv 2 y from rfl,
      iteratedDeriv_mul (hr₀.of_le (by norm_num)) (contDiffAt_iteratedDeriv_le hy
        (by decide : 2 ≤ 4)), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      iteratedDeriv_zero, iteratedDeriv_one, ← iteratedDeriv_add_nat]; norm_num; ring
  have ht2 : deriv (fun s ↦ q s * deriv y s) x =
      deriv q x * deriv y x + q x * iteratedDeriv 2 y x := by
    rw [(((hr₂.sub (contDiffAt_iteratedDeriv_le hr₀ (by decide : 2 ≤ 3))).differentiableAt
      (by decide)).hasDerivAt.fun_mul ((iteratedDeriv_one (f := y) ▸
      contDiffAt_iteratedDeriv_le hy (by decide : 1 ≤ 4)).differentiableAt
      (by decide)).hasDerivAt).deriv, ← iteratedDeriv_one (f := y), ← iteratedDeriv_succ]
  rw [evenOrderLinearOp_apply, Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).1 = 3
    by rfl, show (4 : Fin 5).1 = 4 by rfl, Nat.reduceMul, Nat.reduceSub, iteratedDeriv_zero,
    iteratedDeriv_one]; rw [ht1, ht2, h1, h3]; dsimp only [q]; ring

/-- Sixth-order (`n = 3`) closed-form checks for `k = 1` and `k = 2`. -/
theorem selfAdjointComboWeight_three (r : Fin 7 → ℝ → ℝ) (x : ℝ) :
    oddCoeffClosedForm 3 1 r x = -5 * iteratedDeriv 3 (r 0) x + 2 * deriv (r 2) x ∧
      oddCoeffClosedForm 3 2 r x =
        3 * iteratedDeriv 5 (r 0) x - iteratedDeriv 3 (r 2) x + deriv (r 4) x := by
  have hw63 : selfAdjointComboWeight 6 3 = -5 := by
    rw [selfAdjointComboWeight_three_eq]; norm_num [Nat.choose]
  refine ⟨?_, ?_⟩
  · rw [oddCoeffClosedForm_eq_of_lt (by decide : 1 < 3), Fin.sum_univ_two]
    simp [hw63, selfAdjointComboWeight_one, iteratedDeriv_one]; norm_num
  · rw [oddCoeffClosedForm_eq_of_lt (by decide : 2 < 3), Fin.sum_univ_three]
    simp [selfAdjointComboWeight_five_eq, selfAdjointComboWeight_three_eq, hw63,
      selfAdjointComboWeight_one, iteratedDeriv_one]; norm_num [Nat.choose]; ring

/-- Typographical appendix recurrence RHS replacing `\binom{2n-2k}{2n-2k-1}` with `1`. -/
noncomputable def oddCoeffRecurrenceTypoRHS (n k : ℕ) (hk : k < n)
    (r : Fin (2 * n + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (2 * k + 1), (-1 : ℝ) ^ i.1 *
    (Nat.choose (if i.1 = 2 * k then 2 * n - 2 * k - 1 else 2 * n - i.1)
      (2 * n - 2 * k - 1) : ℝ) * iteratedDeriv (2 * k + 1 - i.1) (r ⟨i.1, by omega⟩) x

/-- Counterexample to the typographical last binomial coefficient on the formally self-adjoint
fourth-order operator `y^(4) + x y'' + y'` (`r₀ ≡ 1 ≠ 0`). -/
theorem erratum_appendix_recurrence_last_coeff_counterexample :
    let r : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, 0, id, fun _ ↦ 1, 0]
    r 0 0 ≠ 0 ∧
      ODE.IsSelfAdjointLinearOp 4 (evenRevCoeff 2 r) ∧
      oddCoeffRecurrenceRHS 2 1 (by decide) r 0 = r 3 0 ∧
      oddCoeffRecurrenceTypoRHS 2 1 (by decide) r 0 = (1 / 2 : ℝ) ∧
      oddCoeffRecurrenceTypoRHS 2 1 (by decide) r 0 ≠ r 3 0 := by
  intro r
  refine ⟨by simp [r], ?_,
    by simp [oddCoeffRecurrenceRHS_apply, Fin.sum_univ_three, r, iteratedDeriv_const],
    by simp [oddCoeffRecurrenceTypoRHS, Fin.sum_univ_three, r, iteratedDeriv_const],
    by simp [oddCoeffRecurrenceTypoRHS, Fin.sum_univ_three, r, iteratedDeriv_const]⟩
  rw [ODE.isSelfAdjointLinearOp_iff_on_univ, evenOrder_selfAdjoint_two_iff isOpen_univ (fun i ↦ by
    fin_cases i <;> first | exact contDiff_zero_fun.contDiffOn |
      exact contDiffOn_id | exact contDiffOn_const)]
  intro x _; simp [r, iteratedDeriv_const]

/-- Positive and negative non-vacuity witnesses for fourth- and sixth-order self-adjointness. -/
theorem witness_evenOrder_selfAdjoint :
    (let r₂ : Fin 5 → ℝ → ℝ :=
      ![fun x ↦ 1 + x ^ 2, fun x ↦ 4 * x, fun x ↦ x ^ 3, fun x ↦ 3 * x ^ 2, fun _ ↦ 1]
    ODE.IsSelfAdjointLinearOp 4 (evenRevCoeff 2 r₂)) ∧
    (let r₃ : Fin 7 → ℝ → ℝ :=
      ![fun _ ↦ 1, fun _ ↦ 0, fun x ↦ x ^ 2, fun x ↦ 4 * x, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
    ODE.IsSelfAdjointLinearOp 6 (evenRevCoeff 3 r₃)) ∧
    (let rbad : Fin 5 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
    ¬ ODE.IsSelfAdjointLinearOp 4 (evenRevCoeff 2 rbad)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₂
    rw [ODE.isSelfAdjointLinearOp_iff_on_univ, evenOrder_selfAdjoint_two_iff isOpen_univ
      (fun i ↦ by fin_cases i <;> first | exact contDiff_const.contDiffOn |
        exact (contDiff_const.mul contDiff_id).contDiffOn | exact (contDiff_id.pow 3).contDiffOn |
        exact (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn |
        exact (contDiff_const.add (contDiff_id.pow 2)).contDiffOn)]
    intro x _
    have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ 1 + t ^ 2) x = 0 := by
      rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ 1 + t ^ 2) = fun t ↦ 2 * t from
        funext fun t ↦ by simp, iteratedDeriv_succ', show deriv (fun t : ℝ ↦ 2 * t) =
        fun _ ↦ 2 from funext fun t ↦ by simp, iteratedDeriv_one, deriv_const']
    simp [r₂, hd3]; ring
  · intro r₃; rw [ODE.isSelfAdjointLinearOp_iff_on_univ]
    change ODE.IsSelfAdjointLinearOpOn (2 * 3) (evenRevCoeff 3 r₃) Set.univ
    rw [evenOrder_isSelfAdjointOn_iff_oddClosedForm isOpen_univ (fun i ↦ by
      fin_cases i <;> first | exact contDiff_const.contDiffOn |
        exact (contDiff_id.pow 2).contDiffOn | exact (contDiff_const.mul contDiff_id).contDiffOn)]
    intro k x _; have hc := selfAdjointComboWeight_three r₃ x; fin_cases k
    · simp [oddCoeffClosedForm_eq_of_lt (by decide : 0 < 3), r₃,
        selfAdjointComboWeight_one, iteratedDeriv_const]
    · change r₃ 3 x = oddCoeffClosedForm 3 1 r₃ x; rw [hc.1]; simp [r₃, iteratedDeriv_const]
      ring
    · change r₃ 5 x = oddCoeffClosedForm 3 2 r₃ x; rw [hc.2]; simp [r₃, iteratedDeriv_const]
  · intro rbad h; rw [ODE.isSelfAdjointLinearOp_iff_on_univ, evenOrder_selfAdjoint_two_iff
      isOpen_univ (fun i ↦ by fin_cases i <;> exact contDiff_const.contDiffOn)] at h
    have h0 := (h 0 (Set.mem_univ 0)).1; simp [rbad, deriv_const'] at h0

end Papers.arxiv_2406_17529

end
