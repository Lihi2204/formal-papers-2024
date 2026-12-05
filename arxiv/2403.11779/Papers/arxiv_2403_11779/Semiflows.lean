module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11779.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Basic Properties of Petri Net Semiflows

This module formalizes Section 3 ("Petri Nets and Semiflow basic properties") of Gerard Memmi,
*"Home Spaces and Invariants to Analyze Parameterized Petri Nets"* (`arXiv:2403.11779`,
`main.tex:329-441`).

## Main results

- `semiflow_differential_eq` (Eq. `\label{eq: differential}`, `main.tex:374`).
- `exists_unbounded_posSupport_iff_negSupport` and
  `exists_structurallyUnbounded_posSupport_iff_negSupport`
  (Property `\label{prop: boundedness in F}`, `main.tex:381-385`).
- `subSemiflow_dotProduct_le`, `subSemiflow_place_bound_nat`, `subSemiflow_place_bound_rat`,
  `subSemiflow_structurallyBounded_support` (Property `\label{prop: boundedness-alg}`,
  `main.tex:389-397`), and Sifakis's converse `structurallyBoundedNet_iff_exists_pos_subSemiflow`
  (`main.tex:399`, proved via `Matrix.not_exists_mulVec_le_iff` from `CslibFrontier`).
- `not_enabled_of_lt_enablingThreshold` (Property `\label{prop: enabling-threshold}`,
  `main.tex:420-425`).
- `support_add_eq_union`, `support_smul_int_eq`, `support_smul_nat_eq`, `support_finset_sum_nat`
  (Property `\label{prop: support-plus-union}`, `main.tex:429-436`).
-/

public section

namespace Papers.arxiv_2403_11779

universe u v

/-! ### Support Algebraic Properties (No Finiteness Needed) -/

section SupportProperties

variable {P : Type u} {T : Type v}

/-- Property `\label{prop: support-plus-union}` (`main.tex:429-432`), part 1:
for non-negative vectors (in particular semiflows in `ℱ⁺`), `‖f + g‖ = ‖f‖ ∪ ‖g‖`. -/
theorem support_add_eq_union (f g : P → ℕ) :
    Function.support (f + g) = Function.support f ∪ Function.support g := by
  ext p
  simp only [Function.mem_support, Pi.add_apply, Set.mem_union]
  omega

/-- Property `\label{prop: support-plus-union}` (`main.tex:434`), integer form:
for any nonzero integer `α`, `‖α • f‖ = ‖f‖`. -/
theorem support_smul_int_eq {α : ℤ} (hα : α ≠ 0) (f : P → ℤ) :
    Function.support (α • f) = Function.support f := by
  ext p
  simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact and_iff_right hα

/-- Property `\label{prop: support-plus-union}` (`main.tex:434`), natural-number form:
for any nonzero natural number `α`, `‖α • f‖ = ‖f‖`. -/
theorem support_smul_nat_eq {α : ℕ} (hα : α ≠ 0) (f : P → ℕ) :
    Function.support (α • f) = Function.support f := by
  ext p
  simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact and_iff_right hα

/-- Support of a finite sum of `ℕ`-valued vectors equals the union of their supports. -/
theorem support_finset_sum_nat {ι : Type*} (s : Finset ι) (f : ι → P → ℕ) :
    Function.support (∑ i ∈ s, f i) = ⋃ i ∈ (s : Set ι), Function.support (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, support_add_eq_union, ih]
    ext p
    simp

private theorem canReach_mul_single_trans (pn : PetriNet P T) (t : T) :
    ∀ k : ℕ, pn.toLTS.CanReach (fun p => k * pn.pre p t) (fun p => k * pn.post p t)
  | 0 => by
    have h0 : (fun p : P => 0 * pn.pre p t) = fun p => 0 * pn.post p t := by
      funext p; simp
    rw [h0]
    exact Cslib.LTS.CanReach.refl pn.toLTS _
  | k + 1 => by
    have hstep : pn.toLTS.Tr (fun p => pn.pre p t) t (fun p => pn.post p t) := by
      rw [pn.toLTS_tr_iff, pn.isEnabled_iff]
      exact ⟨fun _ => le_rfl, fun _ => Nat.add_comm _ _⟩
    have h1 : pn.toLTS.CanReach
        ((fun p => pn.pre p t) + (fun p => k * pn.pre p t))
        ((fun p => pn.post p t) + (fun p => k * pn.pre p t)) :=
      canReach_of_tr (PetriNet.toLTS_tr_add hstep)
    have h2 : pn.toLTS.CanReach
        ((fun p => k * pn.pre p t) + (fun p => pn.post p t))
        ((fun p => k * pn.post p t) + (fun p => pn.post p t)) :=
      PetriNet.toLTS_canReach_add (canReach_mul_single_trans pn t k)
    have heq1 : (fun p => (k + 1) * pn.pre p t) =
        (fun p => pn.pre p t) + (fun p => k * pn.pre p t) := by
      funext p; simp only [Pi.add_apply]; ring
    have heq2 : (fun p => pn.post p t) + (fun p => k * pn.pre p t) =
        (fun p => k * pn.pre p t) + (fun p => pn.post p t) := add_comm _ _
    have heq3 : (fun p => k * pn.post p t) + (fun p => pn.post p t) =
        (fun p => (k + 1) * pn.post p t) := by
      funext p; simp only [Pi.add_apply]; ring
    rw [heq1, ← heq3]
    exact canReach_trans h1 (heq2 ▸ h2)

private theorem canReach_sum_trans (pn : PetriNet P T) (w : T → ℕ) (s : Finset T) :
    pn.toLTS.CanReach (fun p => ∑ t ∈ s, w t * pn.pre p t)
      (fun p => ∑ t ∈ s, w t * pn.post p t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun p : P => ∑ t ∈ (∅ : Finset T), w t * pn.pre p t) =
        fun p => ∑ t ∈ (∅ : Finset T), w t * pn.post p t := by
      funext p; simp
    rw [h0]
    exact Cslib.LTS.CanReach.refl pn.toLTS _
  | @insert a s ha ih =>
    have h1 : pn.toLTS.CanReach
        ((fun p => w a * pn.pre p a) + (fun p => ∑ t ∈ s, w t * pn.pre p t))
        ((fun p => w a * pn.post p a) + (fun p => ∑ t ∈ s, w t * pn.pre p t)) :=
      PetriNet.toLTS_canReach_add (canReach_mul_single_trans pn a (w a))
    have h2 : pn.toLTS.CanReach
        ((fun p => ∑ t ∈ s, w t * pn.pre p t) + (fun p => w a * pn.post p a))
        ((fun p => ∑ t ∈ s, w t * pn.post p t) + (fun p => w a * pn.post p a)) :=
      PetriNet.toLTS_canReach_add ih
    have heq1 : (fun p => ∑ t ∈ insert a s, w t * pn.pre p t) =
        (fun p => w a * pn.pre p a) + (fun p => ∑ t ∈ s, w t * pn.pre p t) := by
      funext p; simp [Finset.sum_insert ha]
    have heq2 : (fun p => w a * pn.post p a) + (fun p => ∑ t ∈ s, w t * pn.pre p t) =
        (fun p => ∑ t ∈ s, w t * pn.pre p t) + (fun p => w a * pn.post p a) := add_comm _ _
    have heq3 : (fun p => ∑ t ∈ s, w t * pn.post p t) + (fun p => w a * pn.post p a) =
        (fun p => ∑ t ∈ insert a s, w t * pn.post p t) := by
      funext p; simp [Finset.sum_insert ha, add_comm]
    rw [heq1, ← heq3]
    exact canReach_trans h1 (heq2 ▸ h2)

private theorem canReach_iter_add {pn : PetriNet P T} {q₀ δ : P → ℕ}
    (hstep : pn.toLTS.CanReach q₀ (q₀ + δ)) :
    ∀ n : ℕ, pn.toLTS.CanReach q₀ (q₀ + n • δ)
  | 0 => by simpa using Cslib.LTS.CanReach.refl pn.toLTS q₀
  | n + 1 => by
    have ih := canReach_iter_add hstep n
    have hnext : pn.toLTS.CanReach (q₀ + n • δ) ((q₀ + δ) + n • δ) :=
      PetriNet.toLTS_canReach_add hstep
    have heq : (q₀ + δ) + n • δ = q₀ + (n + 1) • δ := by
      funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact canReach_trans ih (heq ▸ hnext)

end SupportProperties

/-! ### Semiflow Differential, Boundedness, and Enabling Threshold -/

section SemiflowProperties

variable {P : Type u} {T : Type v} [Fintype P]

/-- Equation `\label{eq: differential}` (`main.tex:374`): any integer semiflow `f ∈ ℱ` splits
`fᵀ q` as the difference of weighted token counts over `‖f‖₊` and `‖f‖₋`, remaining constant
along all reachable markings. -/
theorem semiflow_differential_eq {pn : PetriNet P T} {f : P → ℤ}
    (hf : pn.IsSemiflow f) {q₀ q : P → ℕ} (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    |∑ p ∈ Finset.univ.filter (fun p => 0 < f p), f p * (q p : ℤ)| -
        |∑ p ∈ Finset.univ.filter (fun p => f p < 0), f p * (q p : ℤ)| =
      dotProduct f (fun p => (q₀ p : ℤ)) := by
  classical
  have hpos_nonneg :
      0 ≤ ∑ p ∈ Finset.univ.filter (fun p => 0 < f p), f p * (q p : ℤ) :=
    Finset.sum_nonneg fun p hp => by
      have hfpos : 0 < f p := (Finset.mem_filter.mp hp).2
      positivity
  have hneg_nonpos :
      ∑ p ∈ Finset.univ.filter (fun p => f p < 0), f p * (q p : ℤ) ≤ 0 :=
    Finset.sum_nonpos fun p hp => by
      have hfneg : f p < 0 := (Finset.mem_filter.mp hp).2
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hfneg) (Int.natCast_nonneg _)
  rw [abs_of_nonneg hpos_nonneg, abs_of_nonpos hneg_nonpos, sub_neg_eq_add]
  have hsplit :
      ∑ p ∈ Finset.univ.filter (fun p => 0 < f p), f p * (q p : ℤ) +
          ∑ p ∈ Finset.univ.filter (fun p => f p < 0), f p * (q p : ℤ) =
        dotProduct f (fun p => (q p : ℤ)) := by
    rw [← Finset.sum_union]
    · simp only [dotProduct]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hp
      have hfp : f p = 0 := le_antisymm hp.1 hp.2
      simp [hfp]
    · rw [Finset.disjoint_filter]
      intro p _ hp hn
      omega
  rw [hsplit]
  exact hf.dotProduct_eq hq

private theorem exists_unbounded_negSupport_of_posSupport {pn : PetriNet P T} {f : P → ℤ}
    (hf : pn.IsSemiflow f) {q₀ : P → ℕ}
    (h : ∃ p ∈ posSupport f, ¬ pn.IsBoundedPlace q₀ p) :
    ∃ p ∈ negSupport f, ¬ pn.IsBoundedPlace q₀ p := by
  classical
  rcases h with ⟨p₀, hp₀, hunb⟩
  have hp₀_pos : 0 < f p₀ := mem_posSupport_iff.mp hp₀
  by_contra hneg
  push Not at hneg
  have hbound : ∀ p : P, ∃ B : ℕ, p ∈ negSupport f →
      ∀ q ∈ ReachabilitySet pn.toLTS {q₀}, q p ≤ B := by
    intro p
    by_cases hp : p ∈ negSupport f
    · rcases (pn.isBoundedPlace_iff q₀ p).mp (hneg p hp) with ⟨B, hB⟩
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h' => False.elim (hp h')⟩
  choose B hB using hbound
  let M : ℤ := dotProduct f (fun p => (q₀ p : ℤ)) +
    ∑ p ∈ Finset.univ.filter (fun p => f p < 0), (-f p) * (B p : ℤ)
  apply hunb
  rw [pn.isBoundedPlace_iff]
  refine ⟨M.toNat, fun q hq => ?_⟩
  have heq := semiflow_differential_eq hf hq
  have hpos_nonneg :
      0 ≤ ∑ p ∈ Finset.univ.filter (fun p => 0 < f p), f p * (q p : ℤ) :=
    Finset.sum_nonneg fun p hp => by
      have hfpos : 0 < f p := (Finset.mem_filter.mp hp).2
      positivity
  have hneg_nonpos :
      ∑ p ∈ Finset.univ.filter (fun p => f p < 0), f p * (q p : ℤ) ≤ 0 :=
    Finset.sum_nonpos fun p hp => by
      have hfneg : f p < 0 := (Finset.mem_filter.mp hp).2
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hfneg) (Int.natCast_nonneg _)
  rw [abs_of_nonneg hpos_nonneg, abs_of_nonpos hneg_nonpos] at heq
  have hp₀_mem : p₀ ∈ Finset.univ.filter (fun p => 0 < f p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_pos⟩
  have hterm_le : f p₀ * (q p₀ : ℤ) ≤
      ∑ p ∈ Finset.univ.filter (fun p => 0 < f p), f p * (q p : ℤ) :=
    Finset.single_le_sum
      (f := fun p => f p * (q p : ℤ))
      (fun p hp => by
        have hfpos : 0 < f p := (Finset.mem_filter.mp hp).2
        positivity)
      hp₀_mem
  have hneg_le : -(∑ p ∈ Finset.univ.filter (fun p => f p < 0), f p * (q p : ℤ)) ≤
      ∑ p ∈ Finset.univ.filter (fun p => f p < 0), (-f p) * (B p : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hfneg : f p < 0 := (Finset.mem_filter.mp hp).2
    have hqle : (q p : ℤ) ≤ (B p : ℤ) :=
      Int.ofNat_le.mpr (hB p (mem_negSupport_iff.mpr hfneg) q hq)
    have h1 : -(f p * (q p : ℤ)) = (-f p) * (q p : ℤ) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hqle (by omega)
  have hfp₀_ge : (1 : ℤ) ≤ f p₀ := by omega
  have hq0_le_mul : (q p₀ : ℤ) ≤ f p₀ * (q p₀ : ℤ) := by
    nlinarith [Int.natCast_nonneg (q p₀)]
  have hq0_le_M : (q p₀ : ℤ) ≤ M := by
    change (q p₀ : ℤ) ≤ dotProduct f (fun p => (q₀ p : ℤ)) +
      ∑ p ∈ Finset.univ.filter (fun p => f p < 0), (-f p) * (B p : ℤ)
    linarith
  omega

/-- Property `\label{prop: boundedness in F}` (`main.tex:381-385`): for any integer semiflow
`f ∈ ℱ` and initial marking `q₀`, some place in `‖f‖₊` is unbounded iff some place in `‖f‖₋`
is unbounded. -/
theorem exists_unbounded_posSupport_iff_negSupport {pn : PetriNet P T} {f : P → ℤ}
    (hf : pn.IsSemiflow f) (q₀ : P → ℕ) :
    (∃ p ∈ posSupport f, ¬ pn.IsBoundedPlace q₀ p) ↔
      (∃ p ∈ negSupport f, ¬ pn.IsBoundedPlace q₀ p) := by
  constructor
  · exact exists_unbounded_negSupport_of_posSupport hf
  · intro h
    have hnegf : pn.IsSemiflow (-f) := by
      rw [pn.isSemiflow_iff] at hf ⊢
      intro t
      simp only [neg_dotProduct, hf t]
    have h' : ∃ p ∈ posSupport (-f), ¬ pn.IsBoundedPlace q₀ p := by
      rcases h with ⟨p, hp, hunb⟩
      refine ⟨p, ?_, hunb⟩
      rw [mem_posSupport_iff, Pi.neg_apply, neg_pos]
      exact mem_negSupport_iff.mp hp
    rcases exists_unbounded_negSupport_of_posSupport hnegf h' with ⟨p, hp, hunb⟩
    refine ⟨p, ?_, hunb⟩
    rw [mem_negSupport_iff, Pi.neg_apply, neg_lt_zero] at hp
    exact mem_posSupport_iff.mpr hp

/-- Structural-boundedness version of Property `\label{prop: boundedness in F}`
(`main.tex:381-385`). -/
theorem exists_structurallyUnbounded_posSupport_iff_negSupport {pn : PetriNet P T} {f : P → ℤ}
    (hf : pn.IsSemiflow f) :
    (∃ p ∈ posSupport f, ¬ pn.IsStructurallyBoundedPlace p) ↔
      (∃ p ∈ negSupport f, ¬ pn.IsStructurallyBoundedPlace p) := by
  simp only [pn.isStructurallyBoundedPlace_iff, not_forall]
  constructor
  · rintro ⟨p, hp, q₀, hunb⟩
    rcases (exists_unbounded_posSupport_iff_negSupport hf q₀).mp ⟨p, hp, hunb⟩ with
      ⟨p', hp', hunb'⟩
    exact ⟨p', hp', q₀, hunb'⟩
  · rintro ⟨p, hp, q₀, hunb⟩
    rcases (exists_unbounded_posSupport_iff_negSupport hf q₀).mpr ⟨p, hp, hunb⟩ with
      ⟨p', hp', hunb'⟩
    exact ⟨p', hp', q₀, hunb'⟩

/-- Property `\label{prop: boundedness-alg}` (`main.tex:389-397`), monotonicity invariant:
if `f ≥ 0` satisfies `fᵀ Post(·, t) ≤ fᵀ Pre(·, t)` for all `t`, then `fᵀ q ≤ fᵀ q₀`
for all reachable `q ∈ RS(PN, {q₀})`. -/
theorem subSemiflow_dotProduct_le {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsSubSemiflow f) {q₀ q : P → ℕ} (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    dotProduct f q ≤ dotProduct f q₀ := by
  rw [pn.isSubSemiflow_iff] at hf
  rw [mem_reachabilitySet_singleton_iff] at hq
  rcases hq with ⟨μs, hm⟩
  have hinv : pn.toLTS.TrInv (fun m => dotProduct f m ≤ dotProduct f q₀) := by
    intro s₁ t s₂ htr hs₁
    have htr' := (pn.toLTS_tr_iff s₁ t s₂).mp htr
    have hstep : dotProduct f s₂ + dotProduct f (fun p => pn.pre p t) =
        dotProduct f s₁ + dotProduct f (fun p => pn.post p t) := by
      simp only [dotProduct, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [htr'.2 p]
    have hft := hf t
    omega
  exact Cslib.LTS.mtrInv_of_trInv hinv q₀ μs q hm le_rfl

/-- Property `\label{prop: boundedness-alg}` (`main.tex:396`), integer-division form:
for `p ∈ ‖f‖`, `q(p) ≤ (fᵀ q₀) / f(p)` in `ℕ`. -/
theorem subSemiflow_place_bound_nat {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsSubSemiflow f) {p : P} (hfp : f p ≠ 0) {q₀ q : P → ℕ}
    (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    q p ≤ dotProduct f q₀ / f p := by
  have hle : dotProduct f q ≤ dotProduct f q₀ := subSemiflow_dotProduct_le hf hq
  have hterm : f p * q p ≤ dotProduct f q :=
    Finset.single_le_sum (f := fun x => f x * q x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hmul : q p * f p ≤ dotProduct f q₀ := by
    rw [mul_comm]
    exact le_trans hterm hle
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hfp)).mpr hmul

/-- Property `\label{prop: boundedness-alg}` (`main.tex:396`), rational form:
for `p ∈ ‖f‖`, `q(p) ≤ (fᵀ q₀) / f(p)` in `ℚ`. -/
theorem subSemiflow_place_bound_rat {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsSubSemiflow f) {p : P} (hfp : f p ≠ 0) {q₀ q : P → ℕ}
    (hq : q ∈ ReachabilitySet pn.toLTS {q₀}) :
    (q p : ℚ) ≤ semiflowRatio f q₀ p := by
  have hle : dotProduct f q ≤ dotProduct f q₀ := subSemiflow_dotProduct_le hf hq
  have hterm : f p * q p ≤ dotProduct f q :=
    Finset.single_le_sum (f := fun x => f x * q x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hmul : (q p : ℚ) * (f p : ℚ) ≤ ((dotProduct f q₀ : ℕ) : ℚ) := by
    have : q p * f p ≤ dotProduct f q₀ := by
      rw [mul_comm]
      exact le_trans hterm hle
    exact_mod_cast this
  have hpos : (0 : ℚ) < (f p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfp)
  exact (le_div_iff₀ hpos).mpr hmul

/-- Property `\label{prop: boundedness-alg}` (`main.tex:392`): every place in the support of a
non-negative sub-semiflow `f` is structurally bounded. -/
theorem subSemiflow_structurallyBounded_support {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsSubSemiflow f) {p : P} (hp : p ∈ Function.support f) :
    pn.IsStructurallyBoundedPlace p := by
  rw [pn.isStructurallyBoundedPlace_iff]
  intro q₀
  rw [pn.isBoundedPlace_iff]
  exact ⟨dotProduct f q₀ / f p, fun q hq => subSemiflow_place_bound_nat hf hp hq⟩

/-- Forward direction of Sifakis's characterization (`main.tex:399`): a strictly positive
sub-semiflow implies structural boundedness of the Petri net. -/
theorem structurallyBoundedNet_of_pos_subSemiflow {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsSubSemiflow f) (hpos : ∀ p, 0 < f p) : pn.IsStructurallyBoundedNet := by
  rw [pn.isStructurallyBoundedNet_iff]
  intro p
  exact subSemiflow_structurallyBounded_support hf (Nat.ne_of_gt (hpos p))

/-- Sifakis's characterization of structural boundedness (`main.tex:399`, citing `\cite{Si78}`
and `\cite{BR82}`): a Petri net with finite places and transitions is structurally bounded iff
there exists a strictly positive non-negative sub-semiflow `f > 0` with
`fᵀ Post(·, t) ≤ fᵀ Pre(·, t)` for all `t`. Proved using Farkas's Lemma from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`. -/
theorem structurallyBoundedNet_iff_exists_pos_subSemiflow [Finite T] (pn : PetriNet P T) :
    pn.IsStructurallyBoundedNet ↔ ∃ f : P → ℕ, pn.IsSubSemiflow f ∧ ∀ p, 0 < f p := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  constructor
  · intro hsb
    by_contra hno
    let A : Matrix (P ⊕ T) P ℚ :=
      Matrix.of fun i p' =>
        Sum.elim (fun p => if p = p' then (-1 : ℚ) else 0)
          (fun t => (pn.post p' t : ℚ) - (pn.pre p' t : ℚ)) i
    let b : P ⊕ T → ℚ := Sum.elim (fun _ => (-1 : ℚ)) (fun _ => (0 : ℚ))
    have hno_rat : ¬ ∃ x : P → ℚ, Matrix.mulVec A x ≤ b := by
      rintro ⟨x, hx⟩
      have hx1 : ∀ p : P, (1 : ℚ) ≤ x p := by
        intro p
        have hp := hx (Sum.inl p)
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, ite_mul,
          neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hp
        linarith
      have hxt : ∀ t : T, ∑ p : P, ((pn.post p t : ℚ) - (pn.pre p t : ℚ)) * x p ≤ 0 := by
        intro t
        have ht := hx (Sum.inr t)
        simpa [A, b, Matrix.mulVec, dotProduct] using ht
      let D : ℕ := ∏ p : P, (x p).den
      have hD_pos : 0 < D :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => (x p).den_nz)
      have hD_rat : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
      have hmul_int : ∀ p : P, ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (D : ℚ) * x p := by
        intro p
        have hdvd : (x p).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
        rcases hdvd with ⟨k, hk⟩
        have hxp_pos : (0 : ℚ) < x p := lt_of_lt_of_le zero_lt_one (hx1 p)
        have hnum_pos : 0 < (x p).num := Rat.num_pos.mpr hxp_pos
        refine ⟨(x p).num.toNat * k, ?_, ?_⟩
        · have hk_pos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with rfl | hk'
            · simp at hk; omega
            · exact hk'
          exact Nat.mul_pos (Int.lt_toNat.mpr hnum_pos) hk_pos
        · have hnum_eq : ((x p).num.toNat : ℚ) = ((x p).num : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
          have hden_ne : ((x p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x p).den_nz
          calc
            (((x p).num.toNat * k : ℕ) : ℚ) = ((x p).num : ℚ) * (k : ℚ) := by
              rw [Nat.cast_mul, hnum_eq]
            _ = (((x p).den : ℚ) * (k : ℚ)) * (((x p).num : ℚ) / ((x p).den : ℚ)) := by
              field_simp [hden_ne]
            _ = (D : ℚ) * x p := by
              rw [Rat.num_div_den (x p), hk, Nat.cast_mul]
      choose f hf_pos hf_eq using hmul_int
      apply hno
      refine ⟨f, ?_, hf_pos⟩
      rw [pn.isSubSemiflow_iff]
      intro t
      have hle_rat : ∑ p : P, (f p : ℚ) * (pn.post p t : ℚ) ≤
          ∑ p : P, (f p : ℚ) * (pn.pre p t : ℚ) := by
        have hscaled : (D : ℚ) * ∑ p : P, ((pn.post p t : ℚ) - (pn.pre p t : ℚ)) * x p ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD_rat) (hxt t)
        have hrew : (D : ℚ) * ∑ p : P, ((pn.post p t : ℚ) - (pn.pre p t : ℚ)) * x p =
            ∑ p : P, (f p : ℚ) * (pn.post p t : ℚ) -
              ∑ p : P, (f p : ℚ) * (pn.pre p t : ℚ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hf_eq p]
          ring
        linarith
      simp only [dotProduct]
      exact_mod_cast hle_rat
    rcases (Matrix.not_exists_mulVec_le_iff A b).mp hno_rat with ⟨y, hy0, hyA, hyb⟩
    let u : P → ℚ := fun p => y (Sum.inl p)
    let v : T → ℚ := fun t => y (Sum.inr t)
    have hu0 : ∀ p, 0 ≤ u p := fun p => hy0 (Sum.inl p)
    have hv0 : ∀ t, 0 ≤ v t := fun t => hy0 (Sum.inr t)
    have hyb_sum : ∑ p : P, u p * (-1) < 0 := by
      simpa [dotProduct, Fintype.sum_sum_type, b, u] using hyb
    have hu_pos_sum : 0 < ∑ p : P, u p := by
      have : ∑ p : P, u p * (-1) = -(∑ p : P, u p) := by
        simp [Finset.sum_neg_distrib]
      linarith
    have hex_p₀ : ∃ p₀ : P, 0 < u p₀ := by
      by_contra hall
      push Not at hall
      have : ∑ p : P, u p ≤ 0 := Finset.sum_nonpos fun p _ => hall p
      linarith
    rcases hex_p₀ with ⟨p₀, hp₀⟩
    have hbal : ∀ p' : P,
        ∑ t : T, v t * ((pn.post p' t : ℚ) - (pn.pre p' t : ℚ)) = u p' := by
      intro p'
      have hp' := congrFun hyA p'
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hp'
      have hleft : ∑ p : P, y (Sum.inl p) * (if p = p' then (-1 : ℚ) else 0) = -u p' := by
        simp [mul_ite, u]
      rw [hleft] at hp'
      change ∑ t : T, y (Sum.inr t) * ((pn.post p' t : ℚ) - (pn.pre p' t : ℚ)) = u p'
      linarith
    let D : ℕ := ∏ t : T, (v t).den
    have hD_pos : 0 < D :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ => (v t).den_nz)
    have hD_rat : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
    have hmul_w : ∀ t : T, ∃ n : ℕ, (n : ℚ) = (D : ℚ) * v t := by
      intro t
      have hdvd : (v t).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
      rcases hdvd with ⟨k, hk⟩
      have hnum_nonneg : 0 ≤ (v t).num := Rat.num_nonneg.mpr (hv0 t)
      refine ⟨(v t).num.toNat * k, ?_⟩
      have hnum_eq : ((v t).num.toNat : ℚ) = ((v t).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
      have hden_ne : ((v t).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v t).den_nz
      calc
        (((v t).num.toNat * k : ℕ) : ℚ) = ((v t).num : ℚ) * (k : ℚ) := by
          rw [Nat.cast_mul, hnum_eq]
        _ = (((v t).den : ℚ) * (k : ℚ)) * (((v t).num : ℚ) / ((v t).den : ℚ)) := by
          field_simp [hden_ne]
        _ = (D : ℚ) * v t := by
          rw [Rat.num_div_den (v t), hk, Nat.cast_mul]
    choose w hw_eq using hmul_w
    have hnet_ge : ∀ p : P, ∑ t : T, w t * pn.pre p t ≤ ∑ t : T, w t * pn.post p t := by
      intro p
      have hq : ∑ t : T, (w t : ℚ) * (pn.pre p t : ℚ) ≤
          ∑ t : T, (w t : ℚ) * (pn.post p t : ℚ) := by
        have hdiff : ∑ t : T, (w t : ℚ) * (pn.post p t : ℚ) -
            ∑ t : T, (w t : ℚ) * (pn.pre p t : ℚ) = (D : ℚ) * u p := by
          rw [← hbal p, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hw_eq t]
          ring
        have hdu : 0 ≤ (D : ℚ) * u p := mul_nonneg (le_of_lt hD_rat) (hu0 p)
        linarith
      exact_mod_cast hq
    have hnet_gt : ∑ t : T, w t * pn.pre p₀ t < ∑ t : T, w t * pn.post p₀ t := by
      have hq : ∑ t : T, (w t : ℚ) * (pn.pre p₀ t : ℚ) <
          ∑ t : T, (w t : ℚ) * (pn.post p₀ t : ℚ) := by
        have hdiff : ∑ t : T, (w t : ℚ) * (pn.post p₀ t : ℚ) -
            ∑ t : T, (w t : ℚ) * (pn.pre p₀ t : ℚ) = (D : ℚ) * u p₀ := by
          rw [← hbal p₀, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hw_eq t]
          ring
        have hdu : 0 < (D : ℚ) * u p₀ := mul_pos hD_rat hp₀
        linarith
      exact_mod_cast hq
    let q₀ : P → ℕ := fun p => ∑ t : T, w t * pn.pre p t
    let δ : P → ℕ := fun p => (∑ t : T, w t * pn.post p t) - (∑ t : T, w t * pn.pre p t)
    have hq₁ : q₀ + δ = fun p => ∑ t : T, w t * pn.post p t := by
      funext p
      simp only [Pi.add_apply, q₀, δ]
      exact Nat.add_sub_of_le (hnet_ge p)
    have hstep : pn.toLTS.CanReach q₀ (q₀ + δ) := hq₁ ▸ canReach_sum_trans pn w Finset.univ
    have hδ_pos : 1 ≤ δ p₀ := by
      simp only [δ]
      omega
    have hbdd := (pn.isBoundedPlace_iff q₀ p₀).mp
      (((pn.isStructurallyBoundedPlace_iff p₀).mp ((pn.isStructurallyBoundedNet_iff).mp hsb p₀)) q₀)
    rcases hbdd with ⟨B, hB⟩
    have hreach := canReach_iter_add hstep (B + 1)
    have hle := hB (q₀ + (B + 1) • δ) (mem_reachabilitySet_singleton_iff.mpr hreach)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    have hbig : B + 1 ≤ (B + 1) * δ p₀ := Nat.le_mul_of_pos_right (B + 1) hδ_pos
    omega
  · rintro ⟨f, hf, hpos⟩
    exact structurallyBoundedNet_of_pos_subSemiflow hf hpos

/-- Property `\label{prop: enabling-threshold}` (`main.tex:420-425`): if a non-negative semiflow
`f ∈ ℱ⁺` satisfies `fᵀ q₀ < fᵀ Pre(·, t)`, then transition `t` can never be enabled from any
marking reachable from `q₀`. Note that `f ≠ 0` follows automatically from the strict inequality. -/
theorem not_enabled_of_lt_enablingThreshold {pn : PetriNet P T} {f : P → ℕ}
    (hf : pn.IsPosSemiflow f) {q₀ : P → ℕ} {t : T}
    (hlt : dotProduct f q₀ < dotProduct f (fun p => pn.pre p t)) :
    ∀ q ∈ ReachabilitySet pn.toLTS {q₀}, ¬ pn.IsEnabled q t := by
  intro q hq hen
  have hen' := (pn.isEnabled_iff q t).mp hen
  have hinv : dotProduct f q = dotProduct f q₀ := hf.dotProduct_eq hq
  have hle : dotProduct f (fun p => pn.pre p t) ≤ dotProduct f q := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left (f p) (hen' p)
  omega

end SemiflowProperties

end Papers.arxiv_2403_11779
