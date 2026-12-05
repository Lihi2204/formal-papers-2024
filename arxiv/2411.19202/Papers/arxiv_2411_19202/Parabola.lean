module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2411_19202.AffineDirections
public import Papers.arxiv_2411_19202.CharacterSums
public import Papers.arxiv_2411_19202.QuadraticResidueSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Points Below a Parabola in Affine Planes of Prime Order

This module formalizes Section 3.1–3.2 of Sam Adriaensen and Zsuzsa Weiner,
*"Points below a parabola in affine planes of prime order"* (`arXiv:2411.19202v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Point sets `belowGraph`, `belowOrOnGraph`, `aboveGraph`, `aboveOrOnGraph` and their parabola
  specializations `belowParabola`, `belowOrOnParabola`, `aboveParabola`, `aboveOrOnParabola`.
- **Theorem 3.1 (`Thm:Parabola`)**: Cyclic shift identity
  `projFn (belowParabola α β γ) (some d) b = projFn (belowParabola α β γ) (some 1) ...`
  for all `d ≠ 0`, step-difference formula via the quadratic character of the discriminant, and
  consecutive-integer interval structure of the image of `projFn (belowParabola α β γ) (some d)`
  with length bounds `(1 / (2 * Real.pi)) * Real.sqrt p` and `Real.sqrt p * Real.log p`.
- **Remark 3.2 (`Rmk:Parabola`)**: Affine equivalence reduction of `belowParabola α β γ` to
  `belowParabola α' 0 γ'` with `α' ∈ {1, α₀}`.
- **Theorem 3.3 (`Thm:SizeS`) & Remark 3.4**: Divisibility of `(belowParabola α β γ).card` by `p`
  for primes `p > 3`, cardinality bounds `| |S| - p(p - 1)/2 | ≤ c_p p √p ln p`, and the sharper
  bound `(c_p - 1) p √p ln p` (with exact equality `p(p - 1)/2` for `p ≡ 1 (mod 4)`) when
  `β = γ = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

open scoped BigOperators

section PointSets

/-- The set of points `(x, y) ∈ (ZMod p)²` strictly below the graph `y = g(x)`, i.e.
`nu p y < nu p (g x)`. -/
def belowGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun P ↦ nu p P.2 < nu p (g P.1)

/-- The set of points `(x, y) ∈ (ZMod p)²` on or below the graph `y = g(x)`, i.e.
`nu p y ≤ nu p (g x)`. -/
def belowOrOnGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun P ↦ nu p P.2 ≤ nu p (g P.1)

/-- The set of points `(x, y) ∈ (ZMod p)²` strictly above the graph `y = g(x)`, i.e.
`nu p (g x) < nu p y`. -/
def aboveGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun P ↦ nu p (g P.1) < nu p P.2

/-- The set of points `(x, y) ∈ (ZMod p)²` on or above the graph `y = g(x)`, i.e.
`nu p (g x) ≤ nu p y`. -/
def aboveOrOnGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun P ↦ nu p (g P.1) ≤ nu p P.2

/-- The set of points `(x, y) ∈ (ZMod p)²` strictly below the parabola
`y = α * x ^ 2 + β * x + γ`. -/
def belowParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) : Finset (ZMod p × ZMod p) :=
  belowGraph fun x ↦ α * x ^ 2 + β * x + γ

/-- The set of points `(x, y) ∈ (ZMod p)²` on or below the parabola
`y = α * x ^ 2 + β * x + γ`. -/
def belowOrOnParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) : Finset (ZMod p × ZMod p) :=
  belowOrOnGraph fun x ↦ α * x ^ 2 + β * x + γ

/-- The set of points `(x, y) ∈ (ZMod p)²` strictly above the parabola
`y = α * x ^ 2 + β * x + γ`. -/
def aboveParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) : Finset (ZMod p × ZMod p) :=
  aboveGraph fun x ↦ α * x ^ 2 + β * x + γ

/-- The set of points `(x, y) ∈ (ZMod p)²` on or above the parabola
`y = α * x ^ 2 + β * x + γ`. -/
def aboveOrOnParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) : Finset (ZMod p × ZMod p) :=
  aboveOrOnGraph fun x ↦ α * x ^ 2 + β * x + γ

/-- Membership characterization for `belowGraph`. -/
@[simp]
theorem mem_belowGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) (P : ZMod p × ZMod p) :
    P ∈ belowGraph g ↔ nu p P.2 < nu p (g P.1) := by
  simp [belowGraph]

/-- Membership characterization for `belowOrOnGraph`. -/
@[simp]
theorem mem_belowOrOnGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) (P : ZMod p × ZMod p) :
    P ∈ belowOrOnGraph g ↔ nu p P.2 ≤ nu p (g P.1) := by
  simp [belowOrOnGraph]

/-- Membership characterization for `aboveGraph`. -/
@[simp]
theorem mem_aboveGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) (P : ZMod p × ZMod p) :
    P ∈ aboveGraph g ↔ nu p (g P.1) < nu p P.2 := by
  simp [aboveGraph]

/-- Membership characterization for `aboveOrOnGraph`. -/
@[simp]
theorem mem_aboveOrOnGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) (P : ZMod p × ZMod p) :
    P ∈ aboveOrOnGraph g ↔ nu p (g P.1) ≤ nu p P.2 := by
  simp [aboveOrOnGraph]

/-- Membership characterization for `belowParabola`. -/
@[simp]
theorem mem_belowParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) (P : ZMod p × ZMod p) :
    P ∈ belowParabola α β γ ↔ nu p P.2 < nu p (α * P.1 ^ 2 + β * P.1 + γ) := by
  simp [belowParabola]

/-- Membership characterization for `belowOrOnParabola`. -/
@[simp]
theorem mem_belowOrOnParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) (P : ZMod p × ZMod p) :
    P ∈ belowOrOnParabola α β γ ↔ nu p P.2 ≤ nu p (α * P.1 ^ 2 + β * P.1 + γ) := by
  simp [belowOrOnParabola]

/-- Membership characterization for `aboveParabola`. -/
@[simp]
theorem mem_aboveParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) (P : ZMod p × ZMod p) :
    P ∈ aboveParabola α β γ ↔ nu p (α * P.1 ^ 2 + β * P.1 + γ) < nu p P.2 := by
  simp [aboveParabola]

/-- Membership characterization for `aboveOrOnParabola`. -/
@[simp]
theorem mem_aboveOrOnParabola {p : ℕ} [NeZero p] (α β γ : ZMod p) (P : ZMod p × ZMod p) :
    P ∈ aboveOrOnParabola α β γ ↔ nu p (α * P.1 ^ 2 + β * P.1 + γ) ≤ nu p P.2 := by
  simp [aboveOrOnParabola]

/-- The complement of `belowGraph g` in `(ZMod p)²` is `aboveOrOnGraph g`. -/
theorem compl_belowGraph_eq_aboveOrOnGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) :
    Finset.univ \ belowGraph g = aboveOrOnGraph g := by
  ext P
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_belowGraph, mem_aboveOrOnGraph]
  omega

/-- The complement of `belowOrOnGraph g` in `(ZMod p)²` is `aboveGraph g`. -/
theorem compl_belowOrOnGraph_eq_aboveGraph {p : ℕ} [NeZero p] (g : ZMod p → ZMod p) :
    Finset.univ \ belowOrOnGraph g = aboveGraph g := by
  ext P
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_belowOrOnGraph, mem_aboveGraph]
  omega

/-- The vertical projection of `belowGraph g` on `X + b = 0` has cardinality `nu p (g (-b))`. -/
theorem projFn_belowGraph_none {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) (b : ZMod p) :
    projFn (belowGraph g) none b = nu p (g (-b)) := by
  rw [projFn_none]
  have heq : (Finset.univ.filter fun y : ZMod p ↦ (-b, y) ∈ belowGraph g).card =
      (Finset.range (nu p (g (-b)))).card := by
    refine Finset.card_bij (fun (y : ZMod p) _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_belowGraph, nu_def] at hy
      exact Finset.mem_range.mpr hy
    · intro y₁ _ y₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt_nu : nu p (g (-b)) < p := nu_lt p (g (-b))
      rw [nu_def] at hk hlt_nu
      have hlt : k < p := lt_trans hk hlt_nu
      refine ⟨(k : ZMod p), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_belowGraph, nu_def]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact hk
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simpa using heq

/-- The vertical projection of `belowOrOnGraph g` on `X + b = 0` has cardinality
`nu p (g (-b)) + 1`. -/
theorem projFn_belowOrOnGraph_none {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) (b : ZMod p) :
    projFn (belowOrOnGraph g) none b = nu p (g (-b)) + 1 := by
  rw [projFn_none]
  have heq : (Finset.univ.filter fun y : ZMod p ↦ (-b, y) ∈ belowOrOnGraph g).card =
      (Finset.range (nu p (g (-b)) + 1)).card := by
    refine Finset.card_bij (fun (y : ZMod p) _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_belowOrOnGraph, nu_def] at hy
      rw [nu_def]
      exact Finset.mem_range.mpr (by omega)
    · intro y₁ _ y₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt_nu : nu p (g (-b)) < p := nu_lt p (g (-b))
      rw [nu_def] at hk hlt_nu
      have hlt : k < p := by omega
      refine ⟨(k : ZMod p), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_belowOrOnGraph, nu_def]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        omega
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simpa using heq

/-- The total cardinality of `belowGraph g` equals `∑ x : ZMod p, nu p (g x)`. -/
theorem card_belowGraph_eq_sum_nu {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    (belowGraph g).card = ∑ x : ZMod p, nu p (g x) := by
  rw [← sum_projFn_eq_card (belowGraph g) none]
  simp_rw [projFn_belowGraph_none]
  refine Finset.sum_bij (fun b _ ↦ -b) ?_ ?_ ?_ ?_
  · intro b _; exact Finset.mem_univ _
  · intro b₁ _ b₂ _ h; exact neg_injective h
  · intro x _; exact ⟨-x, Finset.mem_univ _, neg_neg x⟩
  · intro _ _; rfl

/-- The total cardinality of `belowParabola α β γ` equals
`∑ x : ZMod p, nu p (α * x ^ 2 + β * x + γ)`. -/
theorem card_belowParabola_eq_sum_nu {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) :
    (belowParabola α β γ).card = ∑ x : ZMod p, nu p (α * x ^ 2 + β * x + γ) :=
  card_belowGraph_eq_sum_nu _

end PointSets

section ParabolaProjection

private lemma two_zmod_ne_zero {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at hcast
  exact Nat.not_dvd_of_pos_of_lt two_pos hp hcast

private lemma four_zmod_ne_zero {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (4 : ZMod p) ≠ 0 := by
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero (two_zmod_ne_zero hp) (two_zmod_ne_zero hp)

private def shiftedBelowFiber {p : ℕ} [Fact p.Prime] (α β γ d b : ZMod p) : Finset (ZMod p) :=
  let δ : ZMod p → ZMod p := fun x ↦
    (d - 1) * x + (d - 1) ^ 2 / (4 * α) + β * (d - 1) / (2 * α)
  Finset.univ.filter fun x ↦
    nu p (x + b + δ x) < nu p (α * x ^ 2 + β * x + γ + δ x)

private lemma projFn_belowParabola_shift_eq_card_fiber {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ d b : ZMod p) :
    projFn (belowParabola α β γ) (some d) (b + (β - (d + 1) / 2) * (d - 1) / (2 * α)) =
      (shiftedBelowFiber α β γ d b).card := by
  have h2 : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero hp
  have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [projFn_some]
  refine Finset.card_bij (fun x _ ↦ x - (d - 1) / (2 * α)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_belowParabola,
      shiftedBelowFiber] at hx ⊢
    have hlhs : (x - (d - 1) / (2 * α)) + b +
        ((d - 1) * (x - (d - 1) / (2 * α)) + (d - 1) ^ 2 / (4 * α) +
          β * (d - 1) / (2 * α)) =
        d * x + (b + (β - (d + 1) / 2) * (d - 1) / (2 * α)) := by
      rw [h4eq]
      field_simp [hα, h2]
      ring
    have hrhs : α * (x - (d - 1) / (2 * α)) ^ 2 + β * (x - (d - 1) / (2 * α)) + γ +
        ((d - 1) * (x - (d - 1) / (2 * α)) + (d - 1) ^ 2 / (4 * α) +
          β * (d - 1) / (2 * α)) =
        α * x ^ 2 + β * x + γ := by
      rw [h4eq]
      field_simp [hα, h2]
      ring
    rw [hlhs, hrhs]
    exact hx
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro x' hx'
    simp only [shiftedBelowFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    refine ⟨x' + (d - 1) / (2 * α), ?_, add_sub_cancel_right x' _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_belowParabola]
    have hlhs : d * (x' + (d - 1) / (2 * α)) +
        (b + (β - (d + 1) / 2) * (d - 1) / (2 * α)) =
        x' + b + ((d - 1) * x' + (d - 1) ^ 2 / (4 * α) + β * (d - 1) / (2 * α)) := by
      rw [h4eq]
      field_simp [hα, h2]
      ring
    have hrhs : α * (x' + (d - 1) / (2 * α)) ^ 2 + β * (x' + (d - 1) / (2 * α)) + γ =
        α * x' ^ 2 + β * x' + γ +
          ((d - 1) * x' + (d - 1) ^ 2 / (4 * α) + β * (d - 1) / (2 * α)) := by
      rw [h4eq]
      field_simp [hα, h2]
      ring
    rw [hlhs, hrhs]
    exact hx'

private lemma nu_add_one_lt_iff_sdiff {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    (nu p (u + 1) < nu p v ∧ ¬ nu p u < nu p v ↔ u = -1 ∧ v ≠ 0) ∧
    (nu p u < nu p v ∧ ¬ nu p (u + 1) < nu p v ↔ u + 1 = v ∧ v ≠ 0) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1val : nu p 1 = 1 := nu_one p hp
  constructor
  · by_cases hu : u + 1 = 0
    · have hu_neg : u = -1 := eq_neg_of_add_eq_zero_left hu
      have hu_val : nu p u = p - 1 := by
        rw [hu_neg, nu_neg p one_ne_zero, h1val]
      have hv_lt : nu p v < p := nu_lt p v
      rw [hu, nu_zero]
      constructor
      · rintro ⟨hv0, _⟩
        refine ⟨hu_neg, ?_⟩
        rintro rfl
        simp at hv0
      · rintro ⟨_, hvne⟩
        refine ⟨?_, by omega⟩
        rw [nu_def]
        exact ZMod.val_pos.mpr hvne
    · rw [nu_add_one p hu]
      constructor
      · intro h; omega
      · rintro ⟨rfl, _⟩
        exact absurd (neg_add_cancel 1) hu
  · by_cases hu : u + 1 = 0
    · have hu_neg : u = -1 := eq_neg_of_add_eq_zero_left hu
      have hu_val : nu p u = p - 1 := by
        rw [hu_neg, nu_neg p one_ne_zero, h1val]
      have hv_lt : nu p v < p := nu_lt p v
      constructor
      · intro h; omega
      · rintro ⟨huv, hvne⟩
        exact absurd (hu.symm.trans huv) hvne.symm
    · rw [nu_add_one p hu]
      constructor
      · rintro ⟨hlt, hnlt⟩
        have hveq : nu p v = nu p (u + 1) := by
          rw [nu_add_one p hu]
          omega
        have huv : u + 1 = v := (ZMod.val_injective p hveq).symm
        exact ⟨huv, huv ▸ hu⟩
      · rintro ⟨huv, _⟩
        rw [← huv, nu_add_one p hu]
        omega

private lemma shiftedBelowFiber_step_diff {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ : ZMod p) {d : ZMod p} (hd : d ≠ 0) (b : ZMod p) :
    ((shiftedBelowFiber α β γ d (b + 1)).card : ℤ) - (shiftedBelowFiber α β γ d b).card =
      -(quadraticChar (ZMod p) ((β - 1) ^ 2 + 4 * α * (b + 1 - γ))) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero hp
  have h4 : (4 : ZMod p) ≠ 0 := four_zmod_ne_zero hp
  set δ : ZMod p → ZMod p := fun x ↦
    (d - 1) * x + (d - 1) ^ 2 / (4 * α) + β * (d - 1) / (2 * α)
  set f : ZMod p → ZMod p := fun x ↦ α * x ^ 2 + β * x + γ
  set N1 := shiftedBelowFiber α β γ d (b + 1)
  set N0 := shiftedBelowFiber α β γ d b
  have hcard_diff : (N1.card : ℤ) - (N0.card : ℤ) =
      ((N1 \ N0).card : ℤ) - ((N0 \ N1).card : ℤ) := by
    have h1 : N1.card = (N1 \ N0).card + (N1 ∩ N0).card :=
      (Finset.card_sdiff_add_card_inter N1 N0).symm
    have h0 : N0.card = (N0 \ N1).card + (N0 ∩ N1).card :=
      (Finset.card_sdiff_add_card_inter N0 N1).symm
    rw [Finset.inter_comm] at h0
    omega
  have hsdiff1 : N1 \ N0 = Finset.univ.filter fun x ↦
      x + b + δ x = -1 ∧ f x + δ x ≠ 0 := by
    ext x
    simp only [N1, N0, shiftedBelowFiber, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hadd : x + (b + 1) + δ x = (x + b + δ x) + 1 := by ring
    rw [hadd]
    exact (nu_add_one_lt_iff_sdiff (x + b + δ x) (f x + δ x)).1
  have hsdiff0 : N0 \ N1 = Finset.univ.filter fun x ↦
      x + b + 1 = f x ∧ f x + δ x ≠ 0 := by
    ext x
    simp only [N1, N0, shiftedBelowFiber, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hadd : x + (b + 1) + δ x = (x + b + δ x) + 1 := by ring
    rw [hadd]
    have hiff := (nu_add_one_lt_iff_sdiff (x + b + δ x) (f x + δ x)).2
    have heq : (x + b + δ x) + 1 = f x + δ x ↔ x + b + 1 = f x := by
      constructor <;> intro h <;> linear_combination h
    rw [heq] at hiff
    exact hiff
  let x₀ : ZMod p := d⁻¹ * (-1 - b - (d - 1) ^ 2 / (4 * α) - β * (d - 1) / (2 * α))
  have hx₀_iff : ∀ x : ZMod p, x + b + δ x = -1 ↔ x = x₀ := by
    intro x
    have hlin : x + b + δ x = d * x + b + (d - 1) ^ 2 / (4 * α) + β * (d - 1) / (2 * α) := by
      dsimp [δ]; ring
    rw [hlin]
    constructor
    · intro h
      dsimp [x₀]
      have hmul : d * x = -1 - b - (d - 1) ^ 2 / (4 * α) - β * (d - 1) / (2 * α) := by
        linear_combination h
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    · rintro rfl
      dsimp [x₀]
      have hmul : d * (d⁻¹ * (-1 - b - (d - 1) ^ 2 / (4 * α) - β * (d - 1) / (2 * α))) =
          -1 - b - (d - 1) ^ 2 / (4 * α) - β * (d - 1) / (2 * α) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      linear_combination hmul
  set R := Finset.univ.filter fun x : ZMod p ↦ x + b + 1 = f x
  have hdiff_R : (N1.card : ℤ) - (N0.card : ℤ) = 1 - (R.card : ℤ) := by
    rw [hcard_diff]
    by_cases hx₀_zero : f x₀ + δ x₀ = 0
    · have hc1 : (N1 \ N0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [hsdiff1, Finset.mem_filter] at hx
        have hxx₀ : x = x₀ := (hx₀_iff x).mp hx.2.1
        exact hx.2.2 (hxx₀ ▸ hx₀_zero)
      have hx₀_mem_R : x₀ ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        have hx₀_eq := (hx₀_iff x₀).mpr rfl
        linear_combination hx₀_eq - hx₀_zero
      have hR_eq : N0 \ N1 = R.erase x₀ := by
        ext x
        simp only [hsdiff0, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h1⟩, fun ⟨hne, h1⟩ ↦ ⟨h1, ?_⟩⟩
        · rintro rfl; exact h2 hx₀_zero
        · intro hzero
          apply hne
          rw [← hx₀_iff]
          linear_combination h1 + hzero
      rw [hc1, hR_eq, Finset.card_erase_of_mem hx₀_mem_R]
      have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨x₀, hx₀_mem_R⟩
      omega
    · have hN1_eq : N1 \ N0 = {x₀} := by
        ext x
        simp only [hsdiff1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hx₀_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx₀_zero⟩⟩
      have hN0_eq : N0 \ N1 = R := by
        ext x
        simp only [hsdiff0, R, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        intro hzero
        apply hx₀_zero
        have hxx₀ : x = x₀ := (hx₀_iff x).mp (by linear_combination h + hzero)
        exact hxx₀ ▸ hzero
      rw [hN1_eq, hN0_eq, Finset.card_singleton]
      omega
  set Δ : ZMod p := (β - 1) ^ 2 + 4 * α * (b + 1 - γ)
  have hR_sq : R.card = (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = Δ).card := by
    refine Finset.card_bij (fun x _ ↦ 2 * α * x + β - 1) ?_ ?_ ?_
    · intro x hx
      simp only [R, f, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      dsimp [Δ]
      have hquad : 4 * α * (α * x ^ 2 + β * x + γ - (x + b + 1)) = 0 := by
        rw [← hx]; ring
      linear_combination hquad
    · intro x₁ _ x₂ _ h
      have hmul : (2 * α) * x₁ = (2 * α) * x₂ := by linear_combination h
      exact mul_left_cancel₀ (mul_ne_zero h2 hα) hmul
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(y - β + 1) * (2 * α)⁻¹, ?_, ?_⟩
      · simp only [R, f, Finset.mem_filter, Finset.mem_univ, true_and]
        have h2α : 2 * α ≠ 0 := mul_ne_zero h2 hα
        have hsub : (2 * α * ((y - β + 1) * (2 * α)⁻¹) + β - 1) ^ 2 - Δ = 0 := by
          have hlin : 2 * α * ((y - β + 1) * (2 * α)⁻¹) + β - 1 = y := by
            calc 2 * α * ((y - β + 1) * (2 * α)⁻¹) + β - 1
                = (2 * α * (2 * α)⁻¹) * (y - β + 1) + β - 1 := by ring
              _ = y := by rw [mul_inv_cancel₀ h2α, one_mul]; ring
          rw [hlin, hy, sub_self]
        have h4α : 4 * α ≠ 0 := mul_ne_zero h4 hα
        apply mul_left_cancel₀ h4α
        calc 4 * α * (((y - β + 1) * (2 * α)⁻¹) + b + 1)
            = 4 * α * (α * ((y - β + 1) * (2 * α)⁻¹) ^ 2 +
                β * ((y - β + 1) * (2 * α)⁻¹) + γ) -
              ((2 * α * ((y - β + 1) * (2 * α)⁻¹) + β - 1) ^ 2 - Δ) := by
              dsimp [Δ]; ring
          _ = 4 * α * (α * ((y - β + 1) * (2 * α)⁻¹) ^ 2 +
                β * ((y - β + 1) * (2 * α)⁻¹) + γ) := by rw [hsub, sub_zero]
      · have h2α : 2 * α ≠ 0 := mul_ne_zero h2 hα
        calc 2 * α * ((y - β + 1) * (2 * α)⁻¹) + β - 1
            = (2 * α * (2 * α)⁻¹) * (y - β + 1) + β - 1 := by ring
          _ = y := by rw [mul_inv_cancel₀ h2α, one_mul]; ring
  rw [hdiff_R, hR_sq]
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0]
    have hfilter0 : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (0 : ZMod p)) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sq_eq_zero_iff]
    rw [hfilter0, Finset.card_singleton, quadraticChar_zero]
    norm_num
  · by_cases hΔsq : IsSquare Δ
    · obtain ⟨r, hr⟩ := hΔsq
      have hr0 : r ≠ 0 := by
        rintro rfl; exact hΔ0 (by simpa using hr)
      have hr_neg : r ≠ -r := by
        intro h
        have h2r : 2 * r = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2r with h20 | hr0'
        · exact h2 h20
        · exact hr0 hr0'
      have hfilter2 : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = Δ) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilter2, Finset.card_pair hr_neg,
        (quadraticChar_one_iff_isSquare hΔ0).mpr ⟨r, hr⟩]
      norm_num
    · have hfilter_empty : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = Δ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hΔsq ⟨y, by rw [← sq, hy]⟩
      rw [hfilter_empty, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hΔsq]
      norm_num

/-- **Theorem 3.1 (Cyclic shift of parabolic projections, `Thm:Parabola`)**: For a prime `p > 2`,
`α ≠ 0`, and `d ≠ 0`, the projection function of `belowParabola α β γ` from direction `some d`
is a cyclic shift of the projection function from direction `some 1`. -/
theorem projFn_belowParabola_cyclic_shift {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ : ZMod p) {d : ZMod p} (hd : d ≠ 0) (b : ZMod p) :
    projFn (belowParabola α β γ) (some d) b =
      projFn (belowParabola α β γ) (some 1) (b - (β - (d + 1) / 2) * (d - 1) / (2 * α)) := by
  suffices h : ∀ u : ZMod p,
      (shiftedBelowFiber α β γ d u).card = (shiftedBelowFiber α β γ 1 u).card by
    set u : ZMod p := b - (β - (d + 1) / 2) * (d - 1) / (2 * α)
    have hb : b = u + (β - (d + 1) / 2) * (d - 1) / (2 * α) := by
      dsimp [u]; ring
    have hu1 : u = u + (β - ((1 : ZMod p) + 1) / 2) * ((1 : ZMod p) - 1) / (2 * α) := by
      ring
    rw [hb, projFn_belowParabola_shift_eq_card_fiber hp hα β γ d u, h u,
      ← projFn_belowParabola_shift_eq_card_fiber hp hα β γ 1 u, ← hu1]
  have hstep : ∀ u : ZMod p,
      ((shiftedBelowFiber α β γ d (u + 1)).card : ℤ) - (shiftedBelowFiber α β γ 1 (u + 1)).card =
      ((shiftedBelowFiber α β γ d u).card : ℤ) - (shiftedBelowFiber α β γ 1 u).card := by
    intro u
    have hd_step := shiftedBelowFiber_step_diff hp hα β γ hd u
    have h1_step := shiftedBelowFiber_step_diff hp hα β γ one_ne_zero u
    linarith
  have hconst : ∀ u : ZMod p,
      ((shiftedBelowFiber α β γ d u).card : ℤ) - (shiftedBelowFiber α β γ 1 u).card =
      ((shiftedBelowFiber α β γ d 0).card : ℤ) - (shiftedBelowFiber α β γ 1 0).card := by
    intro u
    have hnat : ∀ n : ℕ,
        ((shiftedBelowFiber α β γ d (n : ZMod p)).card : ℤ) -
          (shiftedBelowFiber α β γ 1 (n : ZMod p)).card =
        ((shiftedBelowFiber α β γ d 0).card : ℤ) - (shiftedBelowFiber α β γ 1 0).card := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [hstep, ih]
    simpa [ZMod.natCast_zmod_val] using hnat u.val
  have hsum_d : ∑ u : ZMod p, (shiftedBelowFiber α β γ d u).card =
      (belowParabola α β γ).card := by
    rw [← sum_projFn_eq_card (belowParabola α β γ) (some d)]
    refine Finset.sum_bij (fun u _ ↦ u + (β - (d + 1) / 2) * (d - 1) / (2 * α))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact add_right_cancel h
    · intro y _
      refine ⟨y - (β - (d + 1) / 2) * (d - 1) / (2 * α), Finset.mem_univ _, by ring⟩
    · intro u _
      exact (projFn_belowParabola_shift_eq_card_fiber hp hα β γ d u).symm
  have hsum_1 : ∑ u : ZMod p, (shiftedBelowFiber α β γ 1 u).card =
      (belowParabola α β γ).card := by
    rw [← sum_projFn_eq_card (belowParabola α β γ) (some 1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu1 : u = u + (β - ((1 : ZMod p) + 1) / 2) * ((1 : ZMod p) - 1) / (2 * α) := by ring
    conv_rhs => rw [hu1]
    exact (projFn_belowParabola_shift_eq_card_fiber hp hα β γ 1 u).symm
  have hsum_diff : (p : ℤ) *
      (((shiftedBelowFiber α β γ d 0).card : ℤ) - (shiftedBelowFiber α β γ 1 0).card) = 0 := by
    calc (p : ℤ) *
          (((shiftedBelowFiber α β γ d 0).card : ℤ) - (shiftedBelowFiber α β γ 1 0).card)
        = ∑ _u : ZMod p,
            (((shiftedBelowFiber α β γ d 0).card : ℤ) - (shiftedBelowFiber α β γ 1 0).card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ u : ZMod p,
            (((shiftedBelowFiber α β γ d u).card : ℤ) - (shiftedBelowFiber α β γ 1 u).card) := by
          refine Finset.sum_congr rfl fun u _ ↦ (hconst u).symm
      _ = (∑ u : ZMod p, ((shiftedBelowFiber α β γ d u).card : ℤ)) -
            (∑ u : ZMod p, ((shiftedBelowFiber α β γ 1 u).card : ℤ)) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by
          have hd' : ∑ u : ZMod p, ((shiftedBelowFiber α β γ d u).card : ℤ) =
              ((belowParabola α β γ).card : ℤ) := by exact_mod_cast hsum_d
          have h1' : ∑ u : ZMod p, ((shiftedBelowFiber α β γ 1 u).card : ℤ) =
              ((belowParabola α β γ).card : ℤ) := by exact_mod_cast hsum_1
          rw [hd', h1', sub_self]
  have hp_ne : (p : ℤ) ≠ 0 := by omega
  have h0 : ((shiftedBelowFiber α β γ d 0).card : ℤ) - (shiftedBelowFiber α β γ 1 0).card = 0 :=
    (mul_eq_zero.mp hsum_diff).resolve_left hp_ne
  intro u
  have hu := hconst u
  omega

/-- **Theorem 3.1 (Step-difference formula, `Thm:Parabola`)**: For a prime `p > 2`, `α ≠ 0`, and
`d ≠ 0`, the consecutive difference `pr_{S, d}(b + 1) - pr_{S, d}(b)` equals
`-quadraticChar (ZMod p) ((β - 1) ^ 2 + 4 * α * (b + 1 - γ) - (2 * β - d - 1) * (d - 1))`. -/
theorem projFn_belowParabola_step_diff {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ : ZMod p) {d : ZMod p} (hd : d ≠ 0) (b : ZMod p) :
    ((projFn (belowParabola α β γ) (some d) (b + 1) : ℤ) -
      projFn (belowParabola α β γ) (some d) b) =
      -(quadraticChar (ZMod p)
        ((β - 1) ^ 2 + 4 * α * (b + 1 - γ) - (2 * β - d - 1) * (d - 1))) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero hp
  let c : ZMod p := (β - (d + 1) / 2) * (d - 1) / (2 * α)
  have hb1 : (b + 1 - c) + c = b + 1 := sub_add_cancel (b + 1) c
  have hb0 : (b - c) + c = b := sub_add_cancel b c
  have h1 : projFn (belowParabola α β γ) (some d) (b + 1) =
      (shiftedBelowFiber α β γ d (b + 1 - c)).card := by
    conv_lhs => rw [← hb1]
    exact projFn_belowParabola_shift_eq_card_fiber hp hα β γ d (b + 1 - c)
  have h0 : projFn (belowParabola α β γ) (some d) b =
      (shiftedBelowFiber α β γ d (b - c)).card := by
    conv_lhs => rw [← hb0]
    exact projFn_belowParabola_shift_eq_card_fiber hp hα β γ d (b - c)
  have hsub : b + 1 - c = (b - c) + 1 := by ring
  rw [h1, h0, hsub, shiftedBelowFiber_step_diff hp hα β γ hd (b - c)]
  congr 2
  dsimp [c]
  field_simp [hα, h2]
  ring

private lemma projFn_belowParabola_one_step_diff {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ b : ZMod p) :
    ((projFn (belowParabola α β γ) (some 1) (b + 1) : ℤ) -
      projFn (belowParabola α β γ) (some 1) b) =
      -(quadraticChar (ZMod p) ((β - 1) ^ 2 + 4 * α * (b + 1 - γ))) := by
  have h := projFn_belowParabola_step_diff hp hα β γ one_ne_zero b
  simpa using h

private lemma discrete_ivt {s : ℕ → ℕ} (n : ℕ) (hstep : ∀ r < n, s (r + 1) ≤ s r + 1)
    {k : ℕ} (hk0 : s 0 ≤ k) (hkn : k ≤ s n) :
    ∃ r ≤ n, s r = k := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    by_cases hkm : k ≤ s m
    · obtain ⟨r, hr, hsr⟩ := ih (fun r hr' ↦ hstep r (Nat.lt_succ_of_lt hr')) hkm
      exact ⟨r, Nat.le_succ_of_le hr, hsr⟩
    · have hm_lt : s m < k := by omega
      have hsm1 : s (m + 1) ≤ s m + 1 := hstep m (Nat.lt_succ_self m)
      exact ⟨m + 1, le_rfl, by omega⟩

/-- **Theorem 3.1 (Interval image and length bounds, `Thm:Parabola`)**: For a prime `p > 2`,
`α ≠ 0`, and `d ≠ 0`, the image of `projFn (belowParabola α β γ) (some d)` is an interval of
consecutive integers whose length lies between `Real.sqrt p / (2 * Real.pi)` and
`Real.sqrt p * Real.log p`. -/
theorem projFn_belowParabola_interval {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ : ZMod p) {d : ZMod p} (hd : d ≠ 0) :
    let img := Finset.univ.image (projFn (belowParabola α β γ) (some d))
    let hne : img.Nonempty := Finset.univ_nonempty.image _
    img = Finset.Icc (img.min' hne) (img.max' hne) ∧
    (1 / (2 * Real.pi)) * Real.sqrt p ≤ (img.max' hne : ℝ) - (img.min' hne : ℝ) ∧
    (img.max' hne : ℝ) - (img.min' hne : ℝ) ≤ Real.sqrt p * Real.log p ∧
    (img.card : ℝ) ≤ Real.sqrt p * Real.log p + 1 := by
  intro img hne
  have himg_shift : img = Finset.univ.image (projFn (belowParabola α β γ) (some 1)) := by
    ext y
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b - (β - (d + 1) / 2) * (d - 1) / (2 * α),
        (projFn_belowParabola_cyclic_shift hp hα β γ hd b).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨u + (β - (d + 1) / 2) * (d - 1) / (2 * α), ?_⟩
      rw [projFn_belowParabola_cyclic_shift hp hα β γ hd]
      congr 1
      ring
  set f : ZMod p → ℕ := projFn (belowParabola α β γ) (some 1)
  set m : ℕ := img.min' hne
  set M : ℕ := img.max' hne
  have hm_mem : m ∈ img := Finset.min'_mem img hne
  have hM_mem : M ∈ img := Finset.max'_mem img hne
  have hm_mem1 : m ∈ Finset.univ.image f := himg_shift ▸ hm_mem
  have hM_mem1 : M ∈ Finset.univ.image f := himg_shift ▸ hM_mem
  obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp hm_mem1
  obtain ⟨b₁, _, hb₁⟩ := Finset.mem_image.mp hM_mem1
  have hm_le_M : m ≤ M := Finset.min'_le img M hM_mem
  have himg_eq : img = Finset.Icc m M := by
    ext k
    simp only [Finset.mem_Icc]
    refine ⟨fun hk ↦ ⟨Finset.min'_le img k hk, Finset.le_max' img k hk⟩, ?_⟩
    rintro ⟨hmk, hkM⟩
    let s : ℕ → ℕ := fun r ↦ f (b₀ + (r : ZMod p))
    have hstep : ∀ r < (b₁ - b₀).val, s (r + 1) ≤ s r + 1 := by
      intro r _
      dsimp [s, f]
      push_cast
      rw [← add_assoc]
      have hdiff := projFn_belowParabola_one_step_diff hp hα β γ (b₀ + (r : ZMod p))
      have hquad := quadraticChar_isQuadratic (ZMod p)
        ((β - 1) ^ 2 + 4 * α * (b₀ + (r : ZMod p) + 1 - γ))
      rcases hquad with h0 | h1 | hm1 <;> omega
    have hs0 : s 0 = m := by simpa [s] using hb₀
    have hsn : s (b₁ - b₀).val = M := by
      dsimp [s]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
      exact hb₁
    obtain ⟨r, _, hsr⟩ := discrete_ivt (b₁ - b₀).val hstep (hs0 ▸ hmk) (hsn ▸ hkM)
    rw [himg_shift]
    exact Finset.mem_image.mpr ⟨b₀ + (r : ZMod p), Finset.mem_univ _, hsr⟩
  have h4 : (4 : ZMod p) ≠ 0 := four_zmod_ne_zero hp
  have h4α : 4 * α ≠ 0 := mul_ne_zero h4 hα
  let u₀ : ZMod p := (β - 1) ^ 2 * (4 * α)⁻¹ + 1 - γ
  have hdisc : ∀ x : ZMod p, (β - 1) ^ 2 + 4 * α * (x + 1 - γ) = 4 * α * (u₀ + x) := by
    intro x
    dsimp [u₀]
    calc (β - 1) ^ 2 + 4 * α * (x + 1 - γ)
        = (4 * α * (4 * α)⁻¹) * (β - 1) ^ 2 + 4 * α * (x + 1 - γ) := by
          rw [mul_inv_cancel₀ h4α, one_mul]
      _ = 4 * α * ((β - 1) ^ 2 * (4 * α)⁻¹ + 1 - γ + x) := by ring
  have htele : ∀ (a : ZMod p) (r : ℕ),
      |(f (a + (r : ZMod p)) : ℝ) - (f a : ℝ)| =
        |∑ j ∈ Finset.range r, quadChar p (u₀ + a + (j : ZMod p))| := by
    intro a r
    have hsum : (f (a + (r : ZMod p)) : ℝ) - (f a : ℝ) =
        -(quadChar p (4 * α)) * ∑ j ∈ Finset.range r, quadChar p (u₀ + a + (j : ZMod p)) := by
      induction r with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ← ih]
        have hstep := projFn_belowParabola_one_step_diff hp hα β γ (a + (k : ZMod p))
        have hstepR : (f (a + (k : ZMod p) + 1) : ℝ) - (f (a + (k : ZMod p)) : ℝ) =
            -(quadChar p ((β - 1) ^ 2 + 4 * α * (a + (k : ZMod p) + 1 - γ))) := by
          dsimp [f]
          rw [quadChar_def]
          exact_mod_cast hstep
        have hmul_char : quadChar p ((β - 1) ^ 2 + 4 * α * (a + (k : ZMod p) + 1 - γ)) =
            quadChar p (4 * α) * quadChar p (u₀ + a + (k : ZMod p)) := by
          rw [hdisc, quadChar_mul]
          congr 2
          ring
        push_cast
        rw [← add_assoc]
        linarith
    rw [hsum, abs_mul, abs_neg]
    have hq4α : |quadChar p (4 * α)| = 1 := by
      have hsq := quadChar_sq_eq_one p h4α
      nlinarith [abs_nonneg (quadChar p (4 * α)), sq_abs (quadChar p (4 * α))]
    rw [hq4α, one_mul]
  have hupper_pair : ∀ (a : ZMod p) (r : ℕ),
      |(f (a + (r : ZMod p)) : ℝ) - (f a : ℝ)| ≤ Real.sqrt p * Real.log p := by
    intro a r
    rw [htele]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
      have hlog_pos : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      exact mul_nonneg (Real.sqrt_nonneg p) hlog_pos
    · set w : ZMod p := u₀ + a
      have hIcc : ∑ j ∈ Finset.range r, quadChar p (w + (j : ZMod p)) =
          ∑ x ∈ Finset.Icc (w.val : ℤ) ((w.val : ℤ) + (r : ℤ) - 1), quadCharInt p x := by
        refine Finset.sum_bij (fun (j : ℕ) _ ↦ (w.val : ℤ) + (j : ℤ)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro j₁ _ j₂ _ h
          exact Int.ofNat.inj (add_left_cancel h)
        · intro x hx
          rw [Finset.mem_Icc] at hx
          refine ⟨(x - (w.val : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
          omega
        · intro j _
          simp only [quadCharInt_def]
          congr 1
          push_cast
          rw [ZMod.natCast_zmod_val]
      rw [hIcc]
      exact polya_vinogradov_bound hp (w.val : ℤ) ((w.val : ℤ) + (r : ℤ) - 1)
  have hupper : (M : ℝ) - (m : ℝ) ≤ Real.sqrt p * Real.log p := by
    have hdiff_eq : (M : ℝ) - (m : ℝ) =
        |(f (b₀ + ((b₁ - b₀).val : ZMod p)) : ℝ) - (f b₀ : ℝ)| := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel, hb₁, hb₀, abs_of_nonneg]
      have hmM_real : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_le_M
      linarith
    rw [hdiff_eq]
    exact hupper_pair b₀ (b₁ - b₀).val
  have hlower : (1 / (2 * Real.pi)) * Real.sqrt p ≤ (M : ℝ) - (m : ℝ) := by
    obtain ⟨c, hc⟩ := csikvari_lower_bound hp
    have hIcc : ∑ x ∈ Finset.Icc (1 : ℤ) (c.val : ℤ), quadCharInt p x =
        ∑ j ∈ Finset.range c.val, quadChar p ((1 : ZMod p) + (j : ZMod p)) := by
      symm
      refine Finset.sum_bij (fun (j : ℕ) _ ↦ (1 : ℤ) + (j : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h
        exact Int.ofNat.inj (add_left_cancel h)
      · intro x hx
        rw [Finset.mem_Icc] at hx
        refine ⟨(x - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro j _
        simp only [quadCharInt_def]
        congr 1
        push_cast
        ring
    let a : ZMod p := 1 - u₀
    have hua : u₀ + a = 1 := by dsimp [a]; ring
    have htele_c := htele a c.val
    rw [hua, ← hIcc] at htele_c
    have ha_mem : f a ∈ img := by
      rw [himg_shift]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have har_mem : f (a + (c.val : ZMod p)) ∈ img := by
      rw [himg_shift]
      exact Finset.mem_image.mpr ⟨a + (c.val : ZMod p), Finset.mem_univ _, rfl⟩
    have ha_bounds : (m : ℝ) ≤ (f a : ℝ) ∧ (f a : ℝ) ≤ (M : ℝ) :=
      ⟨Nat.cast_le.mpr (Finset.min'_le img _ ha_mem),
       Nat.cast_le.mpr (Finset.le_max' img _ ha_mem)⟩
    have har_bounds : (m : ℝ) ≤ (f (a + (c.val : ZMod p)) : ℝ) ∧
        (f (a + (c.val : ZMod p)) : ℝ) ≤ (M : ℝ) :=
      ⟨Nat.cast_le.mpr (Finset.min'_le img _ har_mem),
       Nat.cast_le.mpr (Finset.le_max' img _ har_mem)⟩
    have habs_le : |(f (a + (c.val : ZMod p)) : ℝ) - (f a : ℝ)| ≤ (M : ℝ) - (m : ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    linarith [hc, htele_c]
  have hcard_bound : (img.card : ℝ) ≤ Real.sqrt p * Real.log p + 1 := by
    have hcard_nat : img.card = M + 1 - m := by
      rw [himg_eq, Nat.card_Icc]
    have hcard_real : (img.card : ℝ) = (M : ℝ) - (m : ℝ) + 1 := by
      rw [hcard_nat, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    linarith
  exact ⟨himg_eq, hlower, hupper, hcard_bound⟩

end ParabolaProjection

section AffineReduction

private def horzAffineEquiv {F : Type*} [Field F] (a b : F) (ha : a ≠ 0) :
    (F × F) ≃ᵃ[F] (F × F) :=
  ((LinearEquiv.smulOfNeZero F F a ha).prodCongr (LinearEquiv.refl F F)).toAffineEquiv.trans
    (AffineEquiv.vaddConst F (b, (0 : F)))

private lemma horzAffineEquiv_apply {F : Type*} [Field F] (a b : F) (ha : a ≠ 0) (P : F × F) :
    horzAffineEquiv a b ha P = (a * P.1 + b, P.2) := by
  ext <;> simp [horzAffineEquiv, smul_eq_mul, add_comm]

/-- **Remark 3.2 (Horizontal affine equivalence on `belowGraph`, `Rmk:Parabola`)**: If
`f₁ x = f₂ (a * x + b)` with `a ≠ 0`, then the affine equivalence `(x, y) ↦ (a * x + b, y)` maps
`belowGraph f₁` onto `belowGraph f₂`. -/
theorem affineEquiv_belowGraph_subst {p : ℕ} [Fact p.Prime]
    (f₁ f₂ : ZMod p → ZMod p) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p)
    (hf : ∀ x : ZMod p, f₁ x = f₂ (a * x + b)) :
    ∃ φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p),
      (∀ P : ZMod p × ZMod p, φ P = (a * P.1 + b, P.2)) ∧
      (belowGraph f₁).image φ = belowGraph f₂ := by
  refine ⟨horzAffineEquiv a b ha, horzAffineEquiv_apply a b ha, ?_⟩
  ext ⟨u, y⟩
  simp only [Finset.mem_image, mem_belowGraph]
  constructor
  · rintro ⟨⟨x, y'⟩, hx, hφ⟩
    rw [horzAffineEquiv_apply, Prod.mk.injEq] at hφ
    rcases hφ with ⟨rfl, rfl⟩
    rw [← hf x]
    exact hx
  · intro hu
    refine ⟨(a⁻¹ * (u - b), y), ?_, ?_⟩
    · have harg : a * (a⁻¹ * (u - b)) + b = u := by
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
      rw [hf, harg]
      exact hu
    · rw [horzAffineEquiv_apply]
      ext
      · dsimp
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
      · rfl

/-- **Remark 3.2 (Reduction of parabolas to `α' * X^2 + γ'`, `Rmk:Parabola`)**: For a prime
`p > 2`, `α ≠ 0`, and any nonsquare `α₀ ∈ nonSquares p`, `belowParabola α β γ` is affinely
equivalent to `belowParabola α' 0 γ'` for some `α' ∈ {1, α₀}` and `γ' : ZMod p`. -/
theorem belowParabola_affine_reduced_form {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ : ZMod p) {α₀ : ZMod p} (hα₀ : α₀ ∈ nonSquares p) :
    ∃ (α' : ZMod p) (γ' : ZMod p) (φ : (ZMod p × ZMod p) ≃ᵃ[ZMod p] (ZMod p × ZMod p)),
      α' ∈ ({1, α₀} : Finset (ZMod p)) ∧
      (belowParabola α β γ).image φ = belowParabola α' 0 γ' := by
  have h2 : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero hp
  have h4eq : (4 : ZMod p) = 2 * 2 := by norm_num
  let γ' : ZMod p := γ - β ^ 2 / (4 * α)
  by_cases hα_sq : IsSquare α
  · obtain ⟨c, hc⟩ := hα_sq
    have hc0 : c ≠ 0 := by
      rintro rfl; exact hα (by simpa using hc)
    obtain ⟨φ, _, hφ⟩ := affineEquiv_belowGraph_subst
      (fun x ↦ α * x ^ 2 + β * x + γ) (fun x ↦ 1 * x ^ 2 + 0 * x + γ') hc0 (β / (2 * c))
      (fun x ↦ by
        dsimp [γ']
        rw [hc, h4eq]
        field_simp [hc0, h2]
        ring)
    exact ⟨1, γ', φ, by simp, hφ⟩
  · have hα₀_nsq : ¬ IsSquare α₀ := (mem_nonSquares p).mp hα₀
    have hα₀_ne : α₀ ≠ 0 := by
      rintro rfl; exact hα₀_nsq IsSquare.zero
    have hratio_ne : α / α₀ ≠ 0 := div_ne_zero hα hα₀_ne
    have hratio_sq : IsSquare (α / α₀) := by
      rw [← quadChar_eq_one_iff p hratio_ne, div_eq_mul_inv, quadChar_mul,
        (quadChar_eq_neg_one_iff p).mpr hα_sq]
      have hinv_nsq : ¬ IsSquare α₀⁻¹ := by
        rintro ⟨r, hr⟩
        apply hα₀_nsq
        refine ⟨r⁻¹, ?_⟩
        have hinv := congr_arg Inv.inv hr
        rw [inv_inv, mul_inv] at hinv
        exact hinv
      rw [(quadChar_eq_neg_one_iff p).mpr hinv_nsq]
      norm_num
    obtain ⟨c, hc⟩ := hratio_sq
    have hc0 : c ≠ 0 := by
      rintro rfl; exact hratio_ne (by simpa using hc)
    have hα_eq : α = α₀ * (c * c) := by
      rw [← hc, mul_div_cancel₀ α hα₀_ne]
    obtain ⟨φ, _, hφ⟩ := affineEquiv_belowGraph_subst
      (fun x ↦ α * x ^ 2 + β * x + γ) (fun x ↦ α₀ * x ^ 2 + 0 * x + γ') hc0
      (β / (2 * α₀ * c))
      (fun x ↦ by
        dsimp [γ']
        rw [hα_eq, h4eq]
        field_simp [hα₀_ne, hc0, h2]
        ring)
    exact ⟨α₀, γ', φ, by simp, hφ⟩

end AffineReduction

section SizeBounds

/-- The constant `c_p` appearing in Theorem 3.3 (`Thm:SizeS`): `1` if `p ≡ 1 (mod 4)`, `2` if
`p ≡ 7 (mod 8)`, and `4 / 3` if `p ≡ 3 (mod 8)`. -/
noncomputable def sizeConst (p : ℕ) : ℝ :=
  if p % 4 = 1 then 1 else if p % 8 = 7 then 2 else 4 / 3

/-- **Theorem 3.3 (Prime divisibility, `Thm:SizeS`)**: For any prime `p > 3` and any
`α β γ : ZMod p`, `p` divides `(belowParabola α β γ).card` (note that for `p = 3` and `α ≠ 0`,
`∑ x : ZMod 3, x ^ 2 = 2 ≠ 0` so `3` does not divide the cardinality). -/
theorem card_belowParabola_dvd_prime {p : ℕ} [Fact p.Prime] (hp : 3 < p) (α β γ : ZMod p) :
    p ∣ (belowParabola α β γ).card := by
  rw [← ZMod.natCast_eq_zero_iff, card_belowParabola_eq_sum_nu, Nat.cast_sum]
  have hcast : ∀ x : ZMod p, ((nu p (α * x ^ 2 + β * x + γ) : ℕ) : ZMod p) =
      α * x ^ 2 + β * x + γ :=
    fun x ↦ ZMod.natCast_zmod_val _
  simp_rw [hcast, Finset.sum_add_distrib]
  have h2 : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero (by omega)
  have hsum_x : ∑ x : ZMod p, x = 0 := by
    have hneg : ∑ x : ZMod p, (-x) = ∑ x : ZMod p, x :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x ↦ x)
    have h2sum : (2 : ZMod p) * ∑ x : ZMod p, x = 0 := by
      calc (2 : ZMod p) * ∑ x : ZMod p, x
          = ∑ x : ZMod p, x + ∑ x : ZMod p, (-x) := by rw [hneg]; ring
        _ = ∑ x : ZMod p, (x + -x) := (Finset.sum_add_distrib).symm
        _ = 0 := by simp
    exact (mul_eq_zero.mp h2sum).resolve_left h2
  have hsum_sq : ∑ x : ZMod p, x ^ 2 = 0 := by
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h
      have hcast3 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at hcast3
      exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp hcast3
    have h2sq : ∑ x : ZMod p, (2 * x) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
      Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x ↦ x ^ 2)
    have h3sum : (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0 := by
      calc (3 : ZMod p) * ∑ x : ZMod p, x ^ 2
          = ∑ x : ZMod p, (4 * x ^ 2 - x ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        _ = ∑ x : ZMod p, (2 * x) ^ 2 - ∑ x : ZMod p, x ^ 2 := by
            rw [Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = 0 := by rw [h2sq, sub_self]
    exact (mul_eq_zero.mp h3sum).resolve_left h3
  have hsum_const : ∑ _x : ZMod p, γ = 0 := by simp [ZMod.card]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_sq, hsum_x, hsum_const]
  ring

private lemma sum_squares_add_nonsquares_nu {p : ℕ} [Fact p.Prime] :
    ∑ y ∈ nonZeroSquares p, nu p y + ∑ y ∈ nonSquares p, nu p y = p * (p - 1) / 2 := by
  have h1 : ∑ y ∈ nonZeroSquares p ∪ nonSquares p, nu p y = ∑ y : ZMod p, nu p y := by
    rw [nonZeroSquares_union_nonSquares,
      ← Finset.add_sum_erase Finset.univ (fun y : ZMod p ↦ nu p y) (Finset.mem_univ 0),
      nu_zero, zero_add]
  have h2 : ∑ y : ZMod p, nu p y = ∑ i ∈ Finset.range p, i := by
    refine Finset.sum_bij (fun (y : ZMod p) _ ↦ y.val) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_range.mpr (ZMod.val_lt y)
    · intro y₁ _ y₂ _ h; exact ZMod.val_injective p h
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨(i : ZMod p), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩
    · intro _ _; rfl
  rw [← Finset.sum_union (disjoint_nonZeroSquares_nonSquares p), h1, h2, Finset.sum_range_id]

private lemma card_belowParabola_zero_beta_decomp {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    let T := if IsSquare α then nonZeroSquares p else nonSquares p
    let I := Finset.univ.filter fun y : ZMod p ↦ p - nu p γ ≤ nu p y
    ((belowParabola α 0 γ).card : ℝ) =
      2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) +
      (p : ℝ) * ((nu p γ : ℝ) - 2 * ((T ∩ I).card : ℝ)) ∧
    |((nu p γ : ℝ) - 2 * ((T ∩ I).card : ℝ))| ≤ Real.sqrt p * Real.log p := by
  intro T I
  have h2 : (2 : ZMod p) ≠ 0 := two_zmod_ne_zero hp
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hT_card : T.card = (p - 1) / 2 := by
    dsimp [T]
    split_ifs
    · exact card_nonZeroSquares p hp
    · exact card_nonSquares p hp
  have h2T : 2 * T.card + 1 = p := by omega
  have hT_ne0 : ∀ y ∈ T, y ≠ 0 := by
    intro y hy
    dsimp [T] at hy
    split_ifs at hy
    · exact ((mem_nonZeroSquares p).mp hy).1
    · rintro rfl; exact (mem_nonSquares p).mp hy IsSquare.zero
  have hsum_quad : ∑ x ∈ Finset.univ.erase (0 : ZMod p), nu p (α * x ^ 2 + γ) =
      2 * ∑ y ∈ T, nu p (y + γ) := by
    have hfib : ∀ y ∈ T,
        ((Finset.univ.erase (0 : ZMod p)).filter fun x : ZMod p ↦ α * x ^ 2 = y).card = 2 := by
      intro y hy
      have hy0 : y ≠ 0 := hT_ne0 y hy
      have hy_div_sq : IsSquare (y / α) := by
        dsimp [T] at hy
        split_ifs at hy with hsq
        · rcases ((mem_nonZeroSquares p).mp hy).2 with ⟨r, hr⟩
          rcases hsq with ⟨s, hs⟩
          refine ⟨r * s⁻¹, ?_⟩
          rw [div_eq_mul_inv, hr, hs, mul_inv]; ring
        · rw [← quadChar_eq_one_iff p (div_ne_zero hy0 hα), div_eq_mul_inv, quadChar_mul,
            (quadChar_eq_neg_one_iff p).mpr ((mem_nonSquares p).mp hy)]
          have hinv_nsq : ¬ IsSquare α⁻¹ := by
            rintro ⟨r, hr⟩
            apply hsq
            refine ⟨r⁻¹, ?_⟩
            have hinv := congr_arg Inv.inv hr
            rw [inv_inv, mul_inv] at hinv
            exact hinv
          rw [(quadChar_eq_neg_one_iff p).mpr hinv_nsq]
          norm_num
      obtain ⟨r, hr⟩ := hy_div_sq
      have hr0 : r ≠ 0 := by rintro rfl; exact div_ne_zero hy0 hα (by simpa using hr)
      have hr_neg : r ≠ -r := by
        intro h
        have h2r : 2 * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2r).elim h2 hr0
      have hr_sq : α * r ^ 2 = y := by
        calc α * r ^ 2 = α * (r * r) := by ring
          _ = α * (y / α) := by rw [← hr]
          _ = y := mul_div_cancel₀ y hα
      have hset : ((Finset.univ.erase (0 : ZMod p)).filter fun x : ZMod p ↦ α * x ^ 2 = y) =
          {r, -r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, hx⟩ ↦
            sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hα (hx.trans hr_sq.symm)),
          fun hx ↦ ?_⟩
        · rcases hx with rfl | rfl
          · exact ⟨hr0, hr_sq⟩
          · exact ⟨neg_ne_zero.mpr hr0, by linear_combination hr_sq⟩
      rw [hset, Finset.card_pair hr_neg]
    have hmaps : ∀ x ∈ Finset.univ.erase (0 : ZMod p), α * x ^ 2 ∈ T := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hprod0 : α * x ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 hx0)
      dsimp [T]
      split_ifs with hsq
      · exact (mem_nonZeroSquares p).mpr ⟨hprod0, hsq.mul ⟨x, sq x⟩⟩
      · rw [mem_nonSquares, ← quadraticChar_neg_one_iff_not_isSquare, map_mul,
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
          (quadraticChar_one_iff_isSquare (pow_ne_zero 2 hx0)).mpr ⟨x, sq x⟩]
        norm_num
    rw [← Finset.sum_fiberwise_of_maps_to hmaps fun x ↦ nu p (α * x ^ 2 + γ)]
    have hcongr : ∑ y ∈ T, ∑ x ∈ (Finset.univ.erase (0 : ZMod p)).filter
        (fun x ↦ α * x ^ 2 = y), nu p (α * x ^ 2 + γ) =
        ∑ y ∈ T, 2 * nu p (y + γ) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hterm : ∑ x ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun x ↦ α * x ^ 2 = y),
          nu p (α * x ^ 2 + γ) =
          ∑ _x ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun x ↦ α * x ^ 2 = y),
            nu p (y + γ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hterm, Finset.sum_const, hfib y hy, smul_eq_mul]
    rw [hcongr, ← Finset.mul_sum]
  have hS_nat : (belowParabola α 0 γ).card = nu p γ + 2 * ∑ y ∈ T, nu p (y + γ) := by
    rw [card_belowParabola_eq_sum_nu,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    have hsimp : ∑ x ∈ Finset.univ.erase (0 : ZMod p), nu p (α * x ^ 2 + 0 * x + γ) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), nu p (α * x ^ 2 + γ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2; ring
    rw [hsimp, hsum_quad]
  have hshift_sum : ∑ y ∈ T, nu p (y + γ) + p * (T ∩ I).card =
      ∑ y ∈ T, nu p y + T.card * nu p γ := by
    have hsplit : ∑ y ∈ T, nu p (y + γ) =
        ∑ y ∈ T.filter (fun y ↦ y ∈ I), nu p (y + γ) +
        ∑ y ∈ T.filter (fun y ↦ y ∉ I), nu p (y + γ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hTI_eq : T.filter (fun y ↦ y ∈ I) = T ∩ I := by
      ext y; simp [Finset.mem_inter]
    have hIn : ∀ y ∈ T.filter (fun y ↦ y ∈ I), nu p (y + γ) + p = nu p y + nu p γ := by
      intro y hy
      have hyI : p - nu p γ ≤ nu p y := by
        have hy2 := (Finset.mem_filter.mp hy).2
        dsimp only [I] at hy2
        exact (Finset.mem_filter.mp hy2).2
      have hylt : nu p y < p := nu_lt p y
      have hγlt : nu p γ < p := nu_lt p γ
      simp only [nu_def] at hyI hylt hγlt ⊢
      rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hOut : ∀ y ∈ T.filter (fun y ↦ y ∉ I), nu p (y + γ) = nu p y + nu p γ := by
      intro y hy
      have hyI : ¬ (p - nu p γ ≤ nu p y) := by
        intro h
        exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hγlt : nu p γ < p := nu_lt p γ
      simp only [nu_def] at hyI hγlt ⊢
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    have hsum1 : ∑ y ∈ T.filter (fun y ↦ y ∈ I), nu p (y + γ) + p * (T ∩ I).card =
        ∑ y ∈ T.filter (fun y ↦ y ∈ I), (nu p y + nu p γ) := by
      calc ∑ y ∈ T.filter (fun y ↦ y ∈ I), nu p (y + γ) + p * (T ∩ I).card
          = ∑ y ∈ T.filter (fun y ↦ y ∈ I), (nu p (y + γ) + p) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hTI_eq, smul_eq_mul, mul_comm]
        _ = ∑ y ∈ T.filter (fun y ↦ y ∈ I), (nu p y + nu p γ) :=
            Finset.sum_congr rfl hIn
    have hsum2 : ∑ y ∈ T.filter (fun y ↦ y ∉ I), nu p (y + γ) =
        ∑ y ∈ T.filter (fun y ↦ y ∉ I), (nu p y + nu p γ) :=
      Finset.sum_congr rfl hOut
    have htotal : ∑ y ∈ T.filter (fun y ↦ y ∈ I), (nu p y + nu p γ) +
        ∑ y ∈ T.filter (fun y ↦ y ∉ I), (nu p y + nu p γ) =
        ∑ y ∈ T, nu p y + T.card * nu p γ := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_add_distrib, Finset.sum_const,
        smul_eq_mul]
    omega
  have hformula : ((belowParabola α 0 γ).card : ℝ) =
      2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) +
      (p : ℝ) * ((nu p γ : ℝ) - 2 * ((T ∩ I).card : ℝ)) := by
    have hnat_eq : (belowParabola α 0 γ).card + 2 * (p * (T ∩ I).card) =
        2 * ∑ y ∈ T, nu p y + p * nu p γ := by
      have hmul_γ : (2 * T.card + 1) * nu p γ = p * nu p γ := congrArg (· * nu p γ) h2T
      have hmul2 := congrArg (2 * ·) hshift_sum
      have hdist : (2 * T.card + 1) * nu p γ = 2 * (T.card * nu p γ) + nu p γ := by ring
      omega
    have hreal_eq : ((belowParabola α 0 γ).card : ℝ) + 2 * ((p : ℝ) * ((T ∩ I).card : ℝ)) =
        2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) + (p : ℝ) * (nu p γ : ℝ) := by
      exact_mod_cast hnat_eq
    linarith
  have hI_card : I.card = nu p γ := by
    have hbij : I.card = (Finset.Ico (p - nu p γ) p).card := by
      refine Finset.card_bij (fun (y : ZMod p) _ ↦ y.val) ?_ ?_ ?_
      · intro y hy
        dsimp only [I] at hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_Ico.mpr ⟨hy.2, ZMod.val_lt y⟩
      · intro y₁ _ y₂ _ h
        exact ZMod.val_injective p h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨(k : ZMod p), ?_, ?_⟩
        · dsimp only [I]
          rw [Finset.mem_filter, nu_def, nu_def, ZMod.val_natCast, Nat.mod_eq_of_lt hk.2]
          exact ⟨Finset.mem_univ _, hk.1⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.2]
    rw [hbij, Nat.card_Ico]
    have hγle : nu p γ ≤ p := (nu_lt p γ).le
    omega
  have hchar_I : ∑ y ∈ I, quadChar p y =
      -(quadChar p α) * ((nu p γ : ℝ) - 2 * ((T ∩ I).card : ℝ)) := by
    have hsplit_I : ∑ y ∈ I, quadChar p y =
        ∑ y ∈ I.filter (fun y ↦ y ∈ T), quadChar p y +
        ∑ y ∈ I.filter (fun y ↦ y ∉ T), quadChar p y :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hIT_eq : I.filter (fun y ↦ y ∈ T) = T ∩ I := by
      ext y; simp [Finset.mem_inter, and_comm]
    have hcard_split : (I.filter (fun y ↦ y ∈ T)).card + (I.filter (fun y ↦ y ∉ T)).card =
        nu p γ := by
      have h1 : (I.filter (fun y ↦ y ∈ T)).card + (I.filter (fun y ↦ y ∉ T)).card = I.card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have hones : ∑ a ∈ I, ((if a ∈ T then 1 else 0) + (if a ∉ T then 1 else 0)) =
            ∑ _a ∈ I, 1 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a ∈ T <;> simp [ha]
        rw [hones, Finset.sum_const, smul_eq_mul, mul_one]
      exact h1.trans hI_card
    have hIn_char : ∀ y ∈ I.filter (fun y ↦ y ∈ T), quadChar p y = quadChar p α := by
      intro y hy
      have hyT : y ∈ T := (Finset.mem_filter.mp hy).2
      have hy0 : y ≠ 0 := hT_ne0 y hyT
      dsimp [T] at hyT
      split_ifs at hyT with hsq
      · rw [(quadChar_eq_one_iff p hy0).mpr ((mem_nonZeroSquares p).mp hyT).2,
          (quadChar_eq_one_iff p hα).mpr hsq]
      · rw [(quadChar_eq_neg_one_iff p).mpr ((mem_nonSquares p).mp hyT),
          (quadChar_eq_neg_one_iff p).mpr hsq]
    have hOut_char : ∀ y ∈ I.filter (fun y ↦ y ∉ T), quadChar p y = -(quadChar p α) := by
      intro y hy
      have hy_mem := Finset.mem_filter.mp hy
      have hy1 := hy_mem.1
      dsimp only [I] at hy1
      have hyI : p - nu p γ ≤ nu p y := (Finset.mem_filter.mp hy1).2
      have hγlt : nu p γ < p := nu_lt p γ
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [nu_zero] at hyI
        omega
      have hyT : y ∉ T := hy_mem.2
      dsimp [T] at hyT
      split_ifs at hyT with hsq
      · rw [mem_nonZeroSquares, not_and] at hyT
        rw [(quadChar_eq_neg_one_iff p).mpr (hyT hy0),
          (quadChar_eq_one_iff p hα).mpr hsq]
      · rw [mem_nonSquares, not_not] at hyT
        rw [(quadChar_eq_one_iff p hy0).mpr hyT,
          (quadChar_eq_neg_one_iff p).mpr hsq, neg_neg]
    rw [hsplit_I, Finset.sum_congr rfl hIn_char, Finset.sum_congr rfl hOut_char,
      Finset.sum_const, Finset.sum_const, hIT_eq, nsmul_eq_mul, nsmul_eq_mul]
    rw [hIT_eq] at hcard_split
    have hcard_real : ((T ∩ I).card : ℝ) + ((I.filter (fun y ↦ y ∉ T)).card : ℝ) =
        (nu p γ : ℝ) := by
      exact_mod_cast hcard_split
    linear_combination -quadChar p α * hcard_real
  have hbound_I : |((nu p γ : ℝ) - 2 * ((T ∩ I).card : ℝ))| ≤ Real.sqrt p * Real.log p := by
    have hqα : |quadChar p α| = 1 := by
      have hsq := quadChar_sq_eq_one p hα
      nlinarith [abs_nonneg (quadChar p α), sq_abs (quadChar p α)]
    have habs_eq : |((nu p γ : ℝ) - 2 * ((T ∩ I).card : ℝ))| = |∑ y ∈ I, quadChar p y| := by
      rw [hchar_I, abs_mul, abs_neg, hqα, one_mul]
    have hIcc : ∑ y ∈ I, quadChar p y =
        ∑ k ∈ Finset.Icc ((p - nu p γ : ℕ) : ℤ) ((p - 1 : ℕ) : ℤ), quadCharInt p k := by
      refine Finset.sum_bij (fun (y : ZMod p) _ ↦ (y.val : ℤ)) ?_ ?_ ?_ ?_
      · intro y hy
        dsimp only [I] at hy
        rw [Finset.mem_filter] at hy
        have hy2 := hy.2
        have hlt := ZMod.val_lt y
        simp only [nu_def] at hy2 ⊢
        rw [Finset.mem_Icc]
        omega
      · intro y₁ _ y₂ _ h
        exact ZMod.val_injective p (Int.ofNat.inj h)
      · intro k hk
        rw [Finset.mem_Icc] at hk
        simp only [nu_def] at hk
        have hk0 : 0 ≤ k := by omega
        have hkp : k.toNat < p := by omega
        refine ⟨(k.toNat : ZMod p), ?_, ?_⟩
        · dsimp only [I]
          rw [Finset.mem_filter, nu_def, nu_def, ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
          exact ⟨Finset.mem_univ _, by omega⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
          omega
      · intro _ _
        simp only [quadCharInt_def, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [habs_eq, hIcc]
    exact polya_vinogradov_bound hp ((p - nu p γ : ℕ) : ℤ) ((p - 1 : ℕ) : ℤ)
  exact ⟨hformula, hbound_I⟩

private lemma two_sum_T_diff_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p) (α : ZMod p) :
    let T := if IsSquare α then nonZeroSquares p else nonSquares p
    |2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)| ≤
      (sizeConst p - 1) * (p : ℝ) * Real.sqrt p * Real.log p ∧
    (p % 4 = 1 → 2 * ∑ y ∈ T, nu p y = p * (p - 1) / 2) := by
  intro T
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hsum_all := sum_squares_add_nonsquares_nu (p := p)
  have hdiv2 : ((p * (p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) * (p - 1 : ℝ) / 2 := by
    have hdvd : 2 ∣ p * (p - 1) := dvd_mul_of_dvd_right (by omega) p
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hdiff_Q : |2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)| =
      2 * |((∑ y ∈ nonZeroSquares p, nu p y : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4| := by
    rw [hdiv2]
    dsimp [T]
    split_ifs
    · have : 2 * ((∑ y ∈ nonZeroSquares p, nu p y : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 2 =
          2 * (((∑ y ∈ nonZeroSquares p, nu p y : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4) := by
        ring
      rw [this, abs_mul, abs_of_pos two_pos]
    · have hsumR : ((∑ y ∈ nonZeroSquares p, nu p y : ℕ) : ℝ) +
          ((∑ y ∈ nonSquares p, nu p y : ℕ) : ℝ) = (p : ℝ) * (p - 1 : ℝ) / 2 := by
        rw [← Nat.cast_add, hsum_all, hdiv2]
      have : 2 * ((∑ y ∈ nonSquares p, nu p y : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 2 =
          (-2) * (((∑ y ∈ nonZeroSquares p, nu p y : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4) := by
        linarith
      rw [this, abs_mul]
      norm_num
  obtain ⟨_, hc1, hc7, hc3⟩ := lebesgue_sum_squares_bound hp
  obtain ⟨heq1, _, _, _⟩ := lebesgue_sum_squares hp
  refine ⟨?_, ?_⟩
  · rw [hdiff_Q]
    by_cases hp4 : p % 4 = 1
    · have h1 := hc1 hp4
      have hc : sizeConst p - 1 = 0 := by
        simp [sizeConst, hp4]
      rw [hc]
      have h0 : |((∑ y ∈ nonZeroSquares p, nu p y : ℕ) : ℝ) - (p : ℝ) * (p - 1 : ℝ) / 4| = 0 :=
        le_antisymm h1 (abs_nonneg _)
      rw [h0]
      norm_num
    · by_cases hp8 : p % 8 = 7
      · have h7 := hc7 hp8
        have hc : sizeConst p - 1 = 1 := by
          simp [sizeConst, hp4, hp8]
          norm_num
        rw [hc]
        linarith
      · have hmod8 : p % 8 < 8 := Nat.mod_lt p (by norm_num)
        have hmod8_2 : (p % 8) % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num)
        have hmod8_4 : (p % 8) % 4 = p % 4 := Nat.mod_mod_of_dvd p (by norm_num)
        have hp8_3 : p % 8 = 3 := by omega
        have h3 := hc3 hp8_3
        have hc : sizeConst p - 1 = 1 / 3 := by
          simp [sizeConst, hp4, hp8]
          norm_num
        rw [hc]
        linarith
  · intro hp4
    have hQ := heq1 hp4
    have hdvd4 : 4 ∣ p * (p - 1) := dvd_mul_of_dvd_right (by omega) p
    dsimp [T]
    split_ifs <;> omega

/-- **Theorem 3.3 (Cardinality bound for points below a parabola, `Thm:SizeS`)**: For a prime
`p > 2` and `α ≠ 0`, the number of points in `belowParabola α β γ` differs from `p(p - 1)/2` by
at most `sizeConst p * p * Real.sqrt p * Real.log p`. -/
theorem card_belowParabola_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (β γ : ZMod p) :
    |((belowParabola α β γ).card : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)| ≤
      sizeConst p * (p : ℝ) * Real.sqrt p * Real.log p := by
  have hN_nonempty : (nonSquares p).Nonempty := by
    rw [← Finset.card_pos, card_nonSquares p hp]
    omega
  obtain ⟨α₀, hα₀⟩ := hN_nonempty
  obtain ⟨α', γ', φ, hα'_mem, hφ⟩ := belowParabola_affine_reduced_form hp hα β γ hα₀
  have hcard_eq : (belowParabola α β γ).card = (belowParabola α' 0 γ').card := by
    rw [← hφ, Finset.card_image_of_injective _ φ.injective]
  have hα'_ne : α' ≠ 0 := by
    rcases Finset.mem_insert.mp hα'_mem with rfl | hmem
    · exact one_ne_zero
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      rintro rfl
      exact (mem_nonSquares p).mp hα₀ IsSquare.zero
  rw [hcard_eq]
  obtain ⟨hdecomp, hI_bound⟩ := card_belowParabola_zero_beta_decomp hp hα'_ne γ'
  obtain ⟨hT_bound, _⟩ := two_sum_T_diff_bound hp α'
  set T := if IsSquare α' then nonZeroSquares p else nonSquares p
  set I := Finset.univ.filter fun y : ZMod p ↦ p - nu p γ' ≤ nu p y
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc |((belowParabola α' 0 γ').card : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)|
      = |(2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)) +
          (p : ℝ) * ((nu p γ' : ℝ) - 2 * ((T ∩ I).card : ℝ))| := by rw [hdecomp]; ring_nf
    _ ≤ |2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)| +
          (p : ℝ) * |((nu p γ' : ℝ) - 2 * ((T ∩ I).card : ℝ))| := by
        have htri := abs_add_le
          (2 * ((∑ y ∈ T, nu p y : ℕ) : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ))
          ((p : ℝ) * ((nu p γ' : ℝ) - 2 * ((T ∩ I).card : ℝ)))
        rw [abs_mul, abs_of_nonneg hp_nonneg] at htri
        exact htri
    _ ≤ (sizeConst p - 1) * (p : ℝ) * Real.sqrt p * Real.log p +
          (p : ℝ) * (Real.sqrt p * Real.log p) := by gcongr
    _ = sizeConst p * (p : ℝ) * Real.sqrt p * Real.log p := by ring

/-- **Remark 3.4 (Sharper bound when `β = γ = 0`)**: For a prime `p > 2` and `α ≠ 0`, the number of
points below `Y = α * X^2` satisfies
`| |belowParabola α 0 0| - p(p - 1)/2 | ≤ (sizeConst p - 1) * p * √p * ln p`, and equals
`p * (p - 1) / 2` whenever `p ≡ 1 (mod 4)`. -/
theorem card_belowParabola_gamma_zero_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) :
    |((belowParabola α 0 0).card : ℝ) - ((p * (p - 1) / 2 : ℕ) : ℝ)| ≤
      (sizeConst p - 1) * (p : ℝ) * Real.sqrt p * Real.log p ∧
    (p % 4 = 1 → (belowParabola α 0 0).card = p * (p - 1) / 2) := by
  obtain ⟨hdecomp, _⟩ := card_belowParabola_zero_beta_decomp hp hα 0
  obtain ⟨hT_bound, hT_eq⟩ := two_sum_T_diff_bound hp α
  set T := if IsSquare α then nonZeroSquares p else nonSquares p
  set I := Finset.univ.filter fun y : ZMod p ↦ p - nu p (0 : ZMod p) ≤ nu p y
  have hI_empty : I = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have hy2 : p - nu p (0 : ZMod p) ≤ nu p y := (Finset.mem_filter.mp hy).2
    rw [nu_zero, tsub_zero] at hy2
    exact absurd hy2 (not_le_of_gt (nu_lt p y))
  have hcard_eq : (belowParabola α 0 0).card = 2 * ∑ y ∈ T, nu p y := by
    apply Nat.cast_injective (R := ℝ)
    rw [hdecomp, hI_empty, Finset.inter_empty, Finset.card_empty, nu_zero]
    push_cast; ring
  exact ⟨by rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat]; exact hT_bound,
    fun hp4 ↦ (hcard_eq.trans (hT_eq hp4))⟩

end SizeBounds

end Papers.arxiv_2411_19202
