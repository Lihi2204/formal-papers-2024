module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "Fast
   ergodicity of rotations on the circle and stability of one-dimensional non-periodic Sturmian
   ground states", arXiv:2401.15736, https://arxiv.org/abs/2401.15736. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_15736.Sturmian

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Strict Boundary Condition and Pattern Frequencies in Sturmian Systems

This module formalizes cylinder occurrence counts, equilibrium pattern frequencies, the strict
boundary condition (bounded discrepancy of pattern occurrence counts across Sturmian sequences,
citing Theorem 3.3 of van Enter–Koivusalo–Miȩkisz), convergence of empirical pattern frequencies,
and Lipschitz continuity of pattern frequencies in the rotation slope `φ ∈ (0, 1)` under standard
Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2401_15736

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 :=
  match a with | 0 => Or.inl rfl | 1 => Or.inr rfl

private lemma fract_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Int.fract x = x :=
  Int.fract_eq_iff.mpr ⟨h0, h1, ⟨0, by simp⟩⟩

private lemma fract_add_fract_right (a b : ℝ) :
    Int.fract (a + Int.fract b) = Int.fract (a + b) := by
  have hb := Int.fract_add_floor b
  rw [show a + Int.fract b = (a + b) + ((-⌊b⌋ : ℤ) : ℝ) by push_cast; linarith,
    Int.fract_add_intCast]

private lemma fract_add_fract_left (a b : ℝ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  rw [add_comm, fract_add_fract_right, add_comm]

private lemma fract_shift_mul (x φ : ℝ) (n k : ℤ) :
    Int.fract (x + ((n + k : ℤ) : ℝ) * φ) =
      Int.fract (Int.fract (x + (n : ℝ) * φ) + Int.fract ((k : ℝ) * φ)) := by
  rw [fract_add_fract_left, fract_add_fract_right,
    show x + ((n + k : ℤ) : ℝ) * φ = (x + (n : ℝ) * φ) + (k : ℝ) * φ by push_cast; ring]

private lemma eq_of_fract_eq_fract_irrational {φ x : ℝ} (hφ_irr : Irrational φ)
    {n₁ n₂ : ℤ} (h : Int.fract (x + (n₁ : ℝ) * φ) = Int.fract (x + (n₂ : ℝ) * φ)) :
    n₁ = n₂ := by
  by_contra hne
  have hsub : ((n₁ : ℝ) - (n₂ : ℝ)) * φ =
      ((⌊x + (n₁ : ℝ) * φ⌋ - ⌊x + (n₂ : ℝ) * φ⌋ : ℤ) : ℝ) := by
    have := Int.fract_add_floor (x + (n₁ : ℝ) * φ)
    have := Int.fract_add_floor (x + (n₂ : ℝ) * φ); push_cast; linarith
  refine hφ_irr ⟨(⌊x + (n₁ : ℝ) * φ⌋ - ⌊x + (n₂ : ℝ) * φ⌋ : ℤ) / (n₁ - n₂ : ℤ), ?_⟩
  push_cast at hsub ⊢
  rw [div_eq_iff (by exact_mod_cast sub_ne_zero.mpr hne), mul_comm φ _, hsub.symm]

/-! ### 1. Cylinder Occurrences and Equilibrium Frequencies -/

/-- Coordinate-subset cylinder matching predicate: `X` matches `v` on `n + S`. -/
def MatchesCylinder (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2) (n : ℤ) : Prop :=
  ∀ j ∈ S, X (n + (j : ℤ)) = v j

/-- Definitional expansion of `MatchesCylinder`. -/
theorem matchesCylinder_def (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2) (n : ℤ) :
    MatchesCylinder S v X n = (∀ j ∈ S, X (n + (j : ℤ)) = v j) := by rfl

/-- Characterization of `MatchesCylinder`. -/
theorem matchesCylinder_iff {S : Finset ℕ} {v : ℕ → Fin 2} {X : ℤ → Fin 2} {n : ℤ} :
    MatchesCylinder S v X n ↔ ∀ j ∈ S, X (n + (j : ℤ)) = v j := by rfl

/-- Shifting the configuration `X` by `s : ℤ` shifts `MatchesCylinder` to `n + s`. -/
@[simp]
theorem matchesCylinder_shift (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2) (s n : ℤ) :
    MatchesCylinder S v (fun i ↦ X (i + s)) n ↔ MatchesCylinder S v X (n + s) := by
  simp only [matchesCylinder_iff]
  exact forall₂_congr fun j _ ↦ by rw [show n + (j : ℤ) + s = n + s + (j : ℤ) by ring]

/-- Decidability of `MatchesCylinder`. -/
instance instDecidableMatchesCylinder (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2)
    (n : ℤ) : Decidable (MatchesCylinder S v X n) :=
  decidable_of_iff (∀ j ∈ S, X (n + (j : ℤ)) = v j) matchesCylinder_iff.symm

/-- Number of occurrences of cylinder `(S, v)` in `X` starting at indices `a .. a + L - 1`. -/
def cylinderCount (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2) (a : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun i : ℕ ↦ MatchesCylinder S v X (a + (i : ℤ)))).card

/-- Definitional expansion of `cylinderCount`. -/
theorem cylinderCount_def (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2) (a : ℤ) (L : ℕ) :
    cylinderCount S v X a L =
      ((Finset.range L).filter (fun i : ℕ ↦ MatchesCylinder S v X (a + (i : ℤ)))).card := by rfl

/-- Shifting `X` by `s : ℤ` shifts the starting coordinate of `cylinderCount` by `s`. -/
@[simp]
theorem cylinderCount_shift (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2) (s a : ℤ) (L : ℕ) :
    cylinderCount S v (fun i ↦ X (i + s)) a L = cylinderCount S v X (a + s) L := by
  rw [cylinderCount_def, cylinderCount_def]
  congr 1; ext i
  simp [show a + (i : ℤ) + s = a + s + (i : ℤ) by ring]

/-- Real cast of `cylinderCount` as a `0`/`1` indicator sum over `Finset.range L`. -/
theorem cylinderCount_cast_eq_sum (S : Finset ℕ) (v : ℕ → Fin 2) (X : ℤ → Fin 2)
    (a : ℤ) (L : ℕ) :
    (cylinderCount S v X a L : ℝ) =
      ∑ i ∈ Finset.range L, if MatchesCylinder S v X (a + (i : ℤ)) then (1 : ℝ) else 0 := by
  rw [cylinderCount_def, Finset.card_filter, Nat.cast_sum]; simp

/-- Equilibrium frequency of cylinder `(S, v)` in Sturmian systems of slope `φ`. -/
noncomputable def cylinderFreq (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ∏ j ∈ S, if (if Int.fract (t + (j : ℝ) * φ) < φ then (0 : Fin 2) else 1) = v j
      then (1 : ℝ) else 0

/-- Definitional expansion of `cylinderFreq`. -/
theorem cylinderFreq_def (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) :
    cylinderFreq φ S v =
      ∫ t in (0 : ℝ)..1,
        ∏ j ∈ S, if (if Int.fract (t + (j : ℝ) * φ) < φ then (0 : Fin 2) else 1) = v j
          then (1 : ℝ) else 0 := by rfl

private noncomputable def cylinderIndicator (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) (t : ℝ) : ℝ :=
  ∏ j ∈ S, if (if Int.fract (t + (j : ℝ) * φ) < φ then (0 : Fin 2) else 1) = v j
    then (1 : ℝ) else 0

private lemma intervalIntegrable_of_abs_le {f : ℝ → ℝ} {C a b : ℝ} (hf : Measurable f)
    (hb : ∀ t : ℝ, |f t| ≤ C) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hb t)

private lemma intervalIntegrable_abs_sub_unit {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ |f t - g t|) volume a b :=
  intervalIntegrable_of_abs_le (C := (1 : ℝ)) (continuous_abs.measurable.comp (hf.sub hg))
    fun t ↦ by rw [abs_abs, abs_le]; constructor <;> linarith [(hf01 t).1, (hf01 t).2,
      (hg01 t).1, (hg01 t).2]

private lemma measurable_cylinderIndicator (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) :
    Measurable (cylinderIndicator φ S v) :=
  Finset.measurable_prod S fun j _ ↦ Measurable.ite
    ((Measurable.ite (measurableSet_lt (measurable_fract.comp (measurable_id.add_const _))
      measurable_const) measurable_const measurable_const) (measurableSet_singleton (v j)))
    measurable_const measurable_const

private lemma cylinderIndicator_eq_ite (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) (t : ℝ) :
    cylinderIndicator φ S v t =
      if ∀ j ∈ S, (if Int.fract (t + (j : ℝ) * φ) < φ then (0 : Fin 2) else 1) = v j
        then 1 else 0 := by classical simp [cylinderIndicator, Finset.prod_boole]

private lemma cylinderIndicator_Icc (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) (t : ℝ) :
    cylinderIndicator φ S v t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cylinderIndicator_eq_ite]; split_ifs <;> norm_num

private lemma intervalIntegrable_cylinderIndicator (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2)
    (a b : ℝ) : IntervalIntegrable (cylinderIndicator φ S v) volume a b :=
  intervalIntegrable_of_abs_le (measurable_cylinderIndicator φ S v) fun t ↦ by
    rw [abs_of_nonneg (cylinderIndicator_Icc φ S v t).1]; exact (cylinderIndicator_Icc φ S v t).2

/-- `cylinderFreq φ S v` is nonnegative. -/
theorem cylinderFreq_nonneg (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) :
    0 ≤ cylinderFreq φ S v := by
  rw [cylinderFreq_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ (cylinderIndicator_Icc φ S v t).1

/-- `cylinderFreq φ S v` is at most `1`. -/
theorem cylinderFreq_le_one (φ : ℝ) (S : Finset ℕ) (v : ℕ → Fin 2) :
    cylinderFreq φ S v ≤ 1 := by
  rw [cylinderFreq_def]; change ∫ t in (0 : ℝ)..1, cylinderIndicator φ S v t ≤ 1
  simpa using intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_cylinderIndicator φ S v 0 1)
    (intervalIntegrable_const (c := (1 : ℝ))) fun t _ ↦ (cylinderIndicator_Icc φ S v t).2

private noncomputable def tail (c t : ℝ) : ℝ := if c ≤ t then 1 else 0

private lemma tail_mul (a b t : ℝ) : tail a t * tail b t = tail (max a b) t := by
  simp only [tail, max_le_iff]; by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb]

private lemma intervalIntegrable_tail (c x y : ℝ) : IntervalIntegrable (tail c) volume x y :=
  intervalIntegrable_of_abs_le (C := (1 : ℝ))
    (Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const) fun _ ↦ by dsimp [tail]; split_ifs <;> norm_num

private lemma integral_tail {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ t in (0 : ℝ)..1, tail c t = 1 - c := by
  have h01 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tail c 0 c) (intervalIntegrable_tail c c 1)
  have hl : ∫ t in (0 : ℝ)..c, tail c t = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hc0 (g := fun _ ↦ 0) fun t ht ↦ by
      dsimp [tail]; exact ite_eq_right_iff.mpr fun h ↦ absurd ht.2 (not_lt.mpr h),
      intervalIntegral.integral_zero]
  have hr : ∫ t in c..1, tail c t = 1 - c := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hc1 (g := fun _ ↦ 1) fun t ht ↦ by
      dsimp [tail]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.1.le h,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

/-- Equilibrium frequency of a single symbol `1` at position `0` in a Sturmian system of slope
`φ ∈ [0, 1]` equals `1 - φ`. -/
theorem cylinderFreq_singleton_one {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    {v : ℕ → Fin 2} (hv : v 0 = 1) :
    cylinderFreq φ {0} v = 1 - φ := by
  rw [cylinderFreq_def]
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := tail φ) fun t ht ↦ by
    simp only [Finset.prod_singleton, Nat.cast_zero, zero_mul, add_zero, hv, tail,
      fract_eq_self ht.1.le ht.2]
    by_cases hlt : t < φ
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]]
  exact integral_tail hφ0 hφ1

/-! ### 2. Strict Boundary Condition and Empirical Frequency Convergence -/

private lemma sum_sub_shift_le {f : ℤ → ℝ} (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (a : ℤ) (L : ℕ) (k : ℤ) :
    |∑ i ∈ Finset.range L, (f (a + (i : ℤ)) - f (a + (i : ℤ) + k))| ≤ (k.natAbs : ℝ) := by
  have hnat : ∀ (m : ℕ) (a' : ℤ),
      |∑ i ∈ Finset.range L, (f (a' + (i : ℤ)) - f (a' + (i : ℤ) + (m : ℤ)))| ≤ (m : ℝ) := by
    intro m; induction m with
    | zero => intro a'; simp
    | succ m ih =>
      intro a'
      have htele : ∑ i ∈ Finset.range L,
          (f (a' + (m : ℤ) + (i : ℤ)) - f (a' + (m : ℤ) + ((i + 1 : ℕ) : ℤ))) =
          f (a' + (m : ℤ)) - f (a' + (m : ℤ) + (L : ℤ)) := by
        simpa using Finset.sum_range_sub' (fun i : ℕ ↦ f (a' + (m : ℤ) + (i : ℤ))) L
      have hsplit : ∑ i ∈ Finset.range L, (f (a' + (i : ℤ)) - f (a' + (i : ℤ) + (m + 1 : ℕ))) =
          (∑ i ∈ Finset.range L, (f (a' + (i : ℤ)) - f (a' + (i : ℤ) + (m : ℤ)))) +
          (f (a' + (m : ℤ)) - f (a' + (m : ℤ) + (L : ℤ))) := by
        rw [← htele, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show a' + (i : ℤ) + (m : ℤ) = a' + (m : ℤ) + (i : ℤ) by ring,
          show a' + (i : ℤ) + ((m + 1 : ℕ) : ℤ) = a' + (m : ℤ) + ((i + 1 : ℕ) : ℤ) by
            push_cast; ring]; ring
      have h1 := hf (a' + (m : ℤ)); have h2 := hf (a' + (m : ℤ) + (L : ℤ))
      rw [hsplit, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans (add_le_add (ih a')
        (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩))
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]
    exact hnat k.natAbs a
  · rw [show k = -(k.natAbs : ℤ) by omega,
      show ∑ i ∈ Finset.range L, (f (a + (i : ℤ)) - f (a + (i : ℤ) + -(k.natAbs : ℤ))) =
        -(∑ i ∈ Finset.range L, (f ((a - (k.natAbs : ℤ)) + (i : ℤ)) -
          f ((a - (k.natAbs : ℤ)) + (i : ℤ) + (k.natAbs : ℤ)))) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show a - (k.natAbs : ℤ) + (i : ℤ) + (k.natAbs : ℤ) = a + (i : ℤ) by ring,
          show a - (k.natAbs : ℤ) + (i : ℤ) = a + (i : ℤ) + -(k.natAbs : ℤ) by ring, neg_sub],
      abs_neg]
    simpa using hnat k.natAbs (a - (k.natAbs : ℤ))

private lemma half_open_tail_discrepancy (φ x : ℝ) (a : ℤ) (L : ℕ) (k : ℤ) :
    let γ : ℝ := Int.fract ((k : ℝ) * φ)
    |(∑ i ∈ Finset.range L, tail (1 - γ) (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))) -
        (L : ℝ) * γ| ≤ (k.natAbs : ℝ) := by
  intro γ; let f : ℤ → ℝ := fun z ↦ Int.fract (x + (z : ℝ) * φ)
  have hγ0 : 0 ≤ γ := Int.fract_nonneg _; have hγ1 : γ < 1 := Int.fract_lt_one _
  have hterm (i : ℕ) : tail (1 - γ) (f (a + (i : ℤ))) - γ =
      f (a + (i : ℤ)) - f (a + (i : ℤ) + k) := by
    rw [show f (a + (i : ℤ) + k) = Int.fract (f (a + (i : ℤ)) + γ) from fract_shift_mul x φ _ k]
    dsimp only [tail, f]; set r := Int.fract (x + ((a + (i : ℤ) : ℤ) : ℝ) * φ)
    have hnn : 0 ≤ r := Int.fract_nonneg _; have hlt1 : r < 1 := Int.fract_lt_one _
    by_cases hle : 1 - γ ≤ r
    · have heq : Int.fract (r + γ) = r + γ - 1 :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by ring⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, heq]; ring
    · have heq : Int.fract (r + γ) = r + γ :=
        fract_eq_self (by linarith) (by linarith [not_le.mp hle])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, heq]; ring
  rw [show (∑ i ∈ Finset.range L, tail (1 - γ) (f (a + (i : ℤ)))) - (L : ℝ) * γ =
      ∑ i ∈ Finset.range L, (f (a + (i : ℤ)) - f (a + (i : ℤ) + k)) by
    rw [← Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]]
  exact sum_sub_shift_le (f := f) (fun z ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) a L k

private def HasTailBound (φ c : ℝ) : Prop :=
  c ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C : ℝ, ∀ (x : ℝ) (a : ℤ) (L : ℕ),
    |(∑ i ∈ Finset.range L, tail c (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))) -
        (L : ℝ) * (1 - c)| ≤ C

private lemma hasTailBound_zero (φ : ℝ) : HasTailBound φ 0 :=
  ⟨⟨le_rfl, zero_le_one⟩, 0, fun _ _ _ ↦ by simp [tail, Int.fract_nonneg]⟩

private lemma hasTailBound_one (φ : ℝ) : HasTailBound φ 1 :=
  ⟨⟨zero_le_one, le_rfl⟩, 0, fun _ _ _ ↦ by
    rw [Finset.sum_eq_zero fun _ _ ↦ by
      dsimp [tail]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Int.fract_lt_one _))]
    norm_num⟩

private lemma hasTailBound_fract (φ : ℝ) (k : ℤ) : HasTailBound φ (Int.fract ((k : ℝ) * φ)) := by
  rcases eq_or_lt_of_le (Int.fract_nonneg ((k : ℝ) * φ)) with h0 | hpos
  · rw [← h0]; exact hasTailBound_zero φ
  · refine ⟨⟨hpos.le, (Int.fract_lt_one _).le⟩, (k.natAbs : ℝ), fun x a L ↦ ?_⟩
    have h1sub : 1 - Int.fract ((k : ℝ) * φ) = Int.fract ((-k : ℤ) * φ) := by
      rw [Int.cast_neg, neg_mul]; exact (Int.fract_neg hpos.ne').symm
    have hd := half_open_tail_discrepancy φ x a L (-k); dsimp only at hd
    rw [← h1sub, show 1 - (1 - Int.fract ((k : ℝ) * φ)) = Int.fract ((k : ℝ) * φ) by ring] at hd
    simpa using hd

private lemma HasTailBound.max {φ c d : ℝ} (hc : HasTailBound φ c) (hd : HasTailBound φ d) :
    HasTailBound φ (max c d) := by rcases max_choice c d with h | h <;> rwa [h]

private def IsTailComb (φ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ pcs : List (ℝ × ℝ), (∀ p ∈ pcs, HasTailBound φ p.2) ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, f t = (pcs.map fun p ↦ p.1 * tail p.2 t).sum

private lemma mul_list_sum (x : ℝ) (l : List ℝ) : x * l.sum = (l.map (x * ·)).sum := by
  induction l with | nil => simp | cons h tl ih => simp [mul_add, ih]

private lemma IsTailComb.sub {φ : ℝ} {f g : ℝ → ℝ} (hf : IsTailComb φ f) (hg : IsTailComb φ g) :
    IsTailComb φ (fun t ↦ f t - g t) := by
  rcases hf with ⟨p1, hp1, heq1⟩; rcases hg with ⟨p2, hp2, heq2⟩
  refine ⟨p1 ++ p2.map fun q ↦ (-q.1, q.2), fun r hr ↦ ?_, fun t ht ↦ ?_⟩
  · rw [List.mem_append, List.mem_map] at hr
    rcases hr with hr1 | ⟨q, hq, rfl⟩; exacts [hp1 r hr1, hp2 q hq]
  · dsimp only; rw [heq1 t ht, heq2 t ht, List.map_append, List.sum_append, List.map_map,
      sub_eq_add_neg]; congr 1
    have hneg := mul_list_sum (-1 : ℝ) (p2.map fun p ↦ p.1 * tail p.2 t)
    rw [neg_one_mul, List.map_map] at hneg; rw [hneg]
    exact congrArg List.sum (List.map_congr_left fun q _ ↦ by dsimp [Function.comp_def]; ring)

private lemma IsTailComb.mul {φ : ℝ} {f g : ℝ → ℝ} (hf : IsTailComb φ f) (hg : IsTailComb φ g) :
    IsTailComb φ (fun t ↦ f t * g t) := by
  rcases hf with ⟨p1, hp1, heq1⟩; rcases hg with ⟨p2, hp2, heq2⟩
  refine ⟨p1.flatMap fun p ↦ p2.map fun q ↦ (p.1 * q.1, max p.2 q.2), fun r hr ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [List.mem_flatMap] at hr; rcases hr with ⟨p, hp, hr'⟩; rw [List.mem_map] at hr'
    rcases hr' with ⟨q, hq, rfl⟩; exact (hp1 p hp).max (hp2 q hq)
  · dsimp only; rw [heq1 t ht, heq2 t ht]; clear heq1 heq2 hp1 hp2
    induction p1 with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
        List.sum_append]
      rw [ih, mul_list_sum, List.map_map, List.map_map]; congr 1
      exact congrArg List.sum (List.map_congr_left fun q _ ↦ by
        dsimp only [Function.comp_def]; rw [← tail_mul]; ring)

private lemma singleFactor_isTailComb {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (v₀ : Fin 2) :
    IsTailComb φ (fun t ↦
      if (if Int.fract (t + (j : ℝ) * φ) < φ then (0 : Fin 2) else 1) = v₀ then 1 else 0) := by
  have h1 : IsTailComb φ (fun _ ↦ 1) :=
    ⟨[(1, 0)], by simp [hasTailBound_zero], fun t ht ↦ by simp [tail, ht.1]⟩
  have h0 : IsTailComb φ (fun t ↦ if Int.fract (t + (j : ℝ) * φ) < φ then 1 else 0) := by
    let γ : ℝ := Int.fract ((j : ℝ) * φ); let δ : ℝ := Int.fract (((1 - (j : ℤ) : ℤ) : ℝ) * φ)
    have hγ0 : 0 ≤ γ := Int.fract_nonneg _; have hγ1 : γ < 1 := Int.fract_lt_one _
    have hTB_1γ : HasTailBound φ (1 - γ) := by
      rcases eq_or_lt_of_le hγ0 with h0 | hpos
      · rw [← h0, sub_zero]; exact hasTailBound_one φ
      · rw [show 1 - γ = Int.fract (((-(j : ℤ) : ℤ) : ℝ) * φ) by
          dsimp [γ]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Int.fract_neg hpos.ne']]
        exact hasTailBound_fract φ (-(j : ℤ))
    have hfr_t (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
        (t < 1 - γ → Int.fract (t + (j : ℝ) * φ) = t + γ) ∧
        (1 - γ ≤ t → Int.fract (t + (j : ℝ) * φ) = t + γ - 1) := by
      rw [← fract_add_fract_right t ((j : ℝ) * φ)]
      exact ⟨fun hlt ↦ fract_eq_self (by linarith [ht.1]) (by linarith),
        fun hge ↦ Int.fract_eq_iff.mpr ⟨by linarith, by linarith [ht.2], ⟨1, by ring⟩⟩⟩
    have hfl_j := Int.fract_add_floor ((j : ℝ) * φ)
    by_cases hγφ : γ ≤ φ
    · have hδ : δ = φ - γ := Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hφ.2],
        ⟨-⌊(j : ℝ) * φ⌋, by dsimp [γ] at hfl_j ⊢; push_cast; linarith⟩⟩
      refine ⟨[(1, 0), (-1, δ), (1, 1 - γ)], by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl | rfl)
        exacts [hasTailBound_zero φ, hasTailBound_fract φ _, hTB_1γ], fun t ht ↦ ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tail]
      by_cases ht1 : t < 1 - γ
      · rw [(hfr_t t ht).1 ht1]; split_ifs <;> linarith [ht.1, ht.2]
      · rw [(hfr_t t ht).2 (not_lt.mp ht1)]; split_ifs <;> linarith [ht.1, ht.2, hφ.2]
    · have hφ_lt := not_le.mp hγφ
      have hδ : δ = 1 - γ + φ := Int.fract_eq_iff.mpr ⟨by linarith [hφ.1], by linarith,
        ⟨-⌊(j : ℝ) * φ⌋ - 1, by dsimp [γ] at hfl_j ⊢; push_cast; linarith⟩⟩
      refine ⟨[(1, 1 - γ), (-1, δ)], by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl)
        exacts [hTB_1γ, hasTailBound_fract φ _], fun t ht ↦ ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tail]
      by_cases ht1 : t < 1 - γ
      · rw [(hfr_t t ht).1 ht1]; split_ifs <;> linarith [ht.1, ht.2, hφ.1]
      · rw [(hfr_t t ht).2 (not_lt.mp ht1)]; split_ifs <;> linarith [ht.1, ht.2, hφ.1]
  rcases fin_two_cases v₀ with rfl | rfl
  · convert h0 using 1; ext t; by_cases h : Int.fract (t + (j : ℝ) * φ) < φ <;> simp [h]
  · convert h1.sub h0 using 1; ext t; by_cases h : Int.fract (t + (j : ℝ) * φ) < φ <;> simp [h]

private lemma IsTailComb.discrepancy {φ : ℝ} {f : ℝ → ℝ} (hf : IsTailComb φ f) :
    ∃ C : ℝ, ∀ (x : ℝ) (a : ℤ) (L : ℕ),
      |(∑ i ∈ Finset.range L, f (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))) -
          (L : ℝ) * (∫ t in (0 : ℝ)..1, f t)| ≤ C := by
  rcases hf with ⟨pcs, hpcs, heq⟩
  suffices h : ∃ C : ℝ,
      IntervalIntegrable (fun t ↦ (pcs.map fun p ↦ p.1 * tail p.2 t).sum) volume 0 1 ∧
      ∀ (x : ℝ) (a : ℤ) (L : ℕ),
        |(∑ i ∈ Finset.range L, (pcs.map fun p ↦ p.1 * tail p.2
            (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))).sum) -
          (L : ℝ) * (∫ t in (0 : ℝ)..1, (pcs.map fun p ↦ p.1 * tail p.2 t).sum)| ≤ C by
    rcases h with ⟨C, _, hC⟩; refine ⟨C, fun x a L ↦ ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun t ht ↦ heq t ⟨ht.1.le, ht.2⟩),
      Finset.sum_congr rfl fun i _ ↦ heq _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
    exact hC x a L
  clear heq; induction pcs with
  | nil => exact ⟨0, intervalIntegrable_const, fun _ _ _ ↦ by simp⟩
  | cons p tl ih =>
    obtain ⟨hp_Icc, C1, hC1⟩ := hpcs p List.mem_cons_self
    obtain ⟨Ctl, htl_int, htl_disc⟩ := ih (fun q hq ↦ hpcs q (List.mem_cons_of_mem p hq))
    have hp_int := (intervalIntegrable_tail p.2 0 1).const_mul p.1
    have hp_val : ∫ t in (0 : ℝ)..1, p.1 * tail p.2 t = p.1 * (1 - p.2) := by
      rw [intervalIntegral.integral_const_mul, integral_tail hp_Icc.1 hp_Icc.2]
    refine ⟨|p.1| * C1 + Ctl, hp_int.add htl_int, fun x a L ↦ ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, intervalIntegral.integral_add hp_int htl_int, mul_add]
    have hhead : |(∑ i ∈ Finset.range L, p.1 * tail p.2
          (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))) -
        (L : ℝ) * (∫ t in (0 : ℝ)..1, p.1 * tail p.2 t)| ≤ |p.1| * C1 := by
      rw [hp_val, ← Finset.mul_sum, show p.1 * (∑ i ∈ Finset.range L, tail p.2
          (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))) - (L : ℝ) * (p.1 * (1 - p.2)) =
          p.1 * ((∑ i ∈ Finset.range L, tail p.2 (Int.fract (x + (a + (i : ℤ) : ℤ) * φ))) -
            (L : ℝ) * (1 - p.2)) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC1 x a L) (abs_nonneg _)
    rw [show ∀ u1 u2 v1 v2 : ℝ, (u1 + u2) - (v1 + v2) = (u1 - v1) + (u2 - v2) by intros; ring]
    exact (abs_add_le _ _).trans (add_le_add hhead (htl_disc x a L))

private lemma sturmianLowerWord_eq_upperWord_except_two {φ : ℝ} (hφ_irr : Irrational φ) (x : ℝ) :
    ∃ bad : Finset ℤ, bad.card ≤ 2 ∧
      ∀ n : ℤ, n ∉ bad → sturmianUpperWord φ x n = sturmianLowerWord φ x n := by
  classical
  let mk (c : ℝ) : Finset ℤ :=
    if h : ∃ n : ℤ, Int.fract (x + (n : ℝ) * φ) = c then {h.choose} else ∅
  have hcard (c : ℝ) : (mk c).card ≤ 1 := by dsimp [mk]; split_ifs <;> simp
  refine ⟨mk 0 ∪ mk φ, (Finset.card_union_le _ _).trans (by
    have := hcard 0; have := hcard φ; omega), fun n hn ↦ ?_⟩
  have hne (c : ℝ) (hsub : mk c ⊆ mk 0 ∪ mk φ) : Int.fract (x + (n : ℝ) * φ) ≠ c := fun hfr ↦ by
    have hex : ∃ m : ℤ, Int.fract (x + (m : ℝ) * φ) = c := ⟨n, hfr⟩
    have heq := eq_of_fract_eq_fract_irrational hφ_irr (hfr.trans hex.choose_spec.symm)
    exact hn (hsub (by dsimp [mk]; simp [hex, heq]))
  have hpos := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (hne 0 Finset.subset_union_left))
  have hneφ := hne φ Finset.subset_union_right
  rw [sturmianUpperWord_apply, sturmianLowerWord_apply]
  by_cases hlt : Int.fract (x + (n : ℝ) * φ) < φ
  · simp [hpos, hlt, hlt.le]
  · simp [hlt, not_le.mpr (lt_of_le_of_ne (not_lt.mp hlt) hneφ.symm)]

/-- Strict boundary condition: for every irrational `φ ∈ (0, 1)` and cylinder `(S, v)`, the
occurrence-count discrepancy `|cylinderCount S v X a L - L * cylinderFreq φ S v|` is bounded
uniformly in `a : ℤ`, `L : ℕ`, and `X` satisfying `IsGeneratedBy φ X`. -/
theorem sturmian_cylinder_discrepancy {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_irr : Irrational φ) (S : Finset ℕ) (v : ℕ → Fin 2) :
    ∃ C : ℝ, ∀ (X : ℤ → Fin 2), IsGeneratedBy φ X → ∀ (a : ℤ) (L : ℕ),
      |(cylinderCount S v X a L : ℝ) - (L : ℝ) * cylinderFreq φ S v| ≤ C := by
  have hind_sc : IsTailComb φ (cylinderIndicator φ S v) := by
    classical
    induction S using Finset.induction with
    | empty =>
      exact ⟨[(1, 0)], by simp [hasTailBound_zero],
        fun t ht ↦ by simp [cylinderIndicator, tail, ht.1]⟩
    | insert j S' hj ih =>
      convert (singleFactor_isTailComb hφ j (v j)).mul ih using 1
      ext t; dsimp [cylinderIndicator]; rw [Finset.prod_insert hj]
  obtain ⟨C₀, hC₀⟩ := hind_sc.discrepancy
  refine ⟨C₀ + 2 * (S.card : ℝ), fun X hX a L ↦ ?_⟩
  have hlower (x : ℝ) :
      |(cylinderCount S v (sturmianLowerWord φ x) a L : ℝ) -
        (L : ℝ) * cylinderFreq φ S v| ≤ C₀ := by
    have hcnt : (cylinderCount S v (sturmianLowerWord φ x) a L : ℝ) =
        ∑ i ∈ Finset.range L, cylinderIndicator φ S v (Int.fract (x + (a + (i : ℤ) : ℤ) * φ)) := by
      rw [cylinderCount_cast_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cylinderIndicator_eq_ite]
      have hmatches : MatchesCylinder S v (sturmianLowerWord φ x) (a + (i : ℤ)) ↔
          ∀ j ∈ S, (if Int.fract (Int.fract (x + (a + (i : ℤ) : ℤ) * φ) + (j : ℝ) * φ) < φ
            then (0 : Fin 2) else 1) = v j := by
        rw [matchesCylinder_iff]; refine forall₂_congr fun j _ ↦ ?_
        rw [sturmianLowerWord_apply, add_assoc, fract_add_fract_left, show x +
          ((a + (i : ℤ) : ℤ) : ℝ) * φ + (j : ℝ) * φ = x + ((a + (i : ℤ) + (j : ℤ) : ℤ) : ℝ) * φ
            by push_cast; ring]; simp [Int.cast_add, add_assoc]
      simp [hmatches]
    rw [hcnt, cylinderFreq_def]; exact hC₀ x a L
  rcases isGeneratedBy_iff.mp hX with ⟨x, rfl | rfl⟩
  · exact (hlower x).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨bad, hbad_card, hbad_eq⟩ := sturmianLowerWord_eq_upperWord_except_two hφ_irr x
    let diffSet : Finset ℕ := bad.biUnion fun b ↦ S.image fun j : ℕ ↦ (b - a - (j : ℤ)).toNat
    have hdiff_card : diffSet.card ≤ 2 * S.card :=
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)).trans
        (by simpa using Nat.mul_le_mul_right S.card hbad_card)
    have hagree (i : ℕ) (hi : i ∉ diffSet) :
        MatchesCylinder S v (sturmianUpperWord φ x) (a + (i : ℤ)) ↔
          MatchesCylinder S v (sturmianLowerWord φ x) (a + (i : ℤ)) := by
      rw [matchesCylinder_iff, matchesCylinder_iff]; refine forall₂_congr fun j hj ↦ ?_
      rw [hbad_eq _ fun hmem ↦ hi (Finset.mem_biUnion.mpr ⟨a + (i : ℤ) + (j : ℤ), hmem,
        Finset.mem_image.mpr ⟨j, hj, by omega⟩⟩)]
    have hcnt_diff : |(cylinderCount S v (sturmianUpperWord φ x) a L : ℝ) -
        (cylinderCount S v (sturmianLowerWord φ x) a L : ℝ)| ≤ 2 * (S.card : ℝ) := by
      rw [cylinderCount_cast_eq_sum, cylinderCount_cast_eq_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range L,
            |(if MatchesCylinder S v (sturmianUpperWord φ x) (a + (i : ℤ)) then (1 : ℝ) else 0) -
              (if MatchesCylinder S v (sturmianLowerWord φ x) (a + (i : ℤ)) then 1 else 0)|
          ≤ ∑ i ∈ Finset.range L, if i ∈ diffSet then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hmem : i ∈ diffSet
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]; split_ifs <;> norm_num
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
                simp only [hagree i hmem, sub_self, abs_zero, le_refl]
        _ = (((Finset.range L).filter (fun i ↦ i ∈ diffSet)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]; simp
        _ ≤ (diffSet.card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ ≤ 2 * (S.card : ℝ) := by exact_mod_cast hdiff_card
    have htri := abs_add_le
      ((cylinderCount S v (sturmianUpperWord φ x) a L : ℝ) -
        (cylinderCount S v (sturmianLowerWord φ x) a L : ℝ))
      ((cylinderCount S v (sturmianLowerWord φ x) a L : ℝ) - (L : ℝ) * cylinderFreq φ S v)
    rw [sub_add_sub_cancel] at htri; linarith [hcnt_diff, hlower x]

/-- All Sturmian sequences generated by irrational `φ ∈ (0, 1)` have the same empirical pattern
frequency `cylinderFreq φ S v` along any family of segments `(a L, L)` as `L → ∞`. -/
theorem tendsto_cylinderCount_div_cylinderFreq {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_irr : Irrational φ) {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X)
    (S : Finset ℕ) (v : ℕ → Fin 2) (a : ℕ → ℤ) :
    Tendsto (fun L : ℕ ↦ (cylinderCount S v X (a L) L : ℝ) / (L : ℝ))
      atTop (𝓝 (cylinderFreq φ S v)) := by
  obtain ⟨C, hC⟩ := sturmian_cylinder_discrepancy hφ hφ_irr S v
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC X hX 0 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_right N 1).trans hL
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hCL : C / (L : ℝ) < ε := by
    have hN_le : (N : ℝ) ≤ L := by exact_mod_cast ((le_max_left N 1).trans hL)
    have hC_lt : C < ε * (L : ℝ) := by
      have := (div_lt_iff₀ hε).mp (hN.trans_le hN_le)
      linarith
    exact (div_lt_iff₀ hL_pos).mpr hC_lt
  rw [Real.dist_eq, show (cylinderCount S v X (a L) L : ℝ) / (L : ℝ) - cylinderFreq φ S v =
    ((cylinderCount S v X (a L) L : ℝ) - (L : ℝ) * cylinderFreq φ S v) / (L : ℝ) by
      field_simp [hL_pos.ne'], abs_div, abs_of_pos hL_pos]
  exact (div_le_div_of_nonneg_right (hC X hX (a L) L) hL_pos.le).trans_lt hCL

/-- Uniform difference bound between cylinder occurrence counts across `φ`-Sturmian sequences. -/
theorem sturmian_cylinder_diff_bound {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_irr : Irrational φ) (S : Finset ℕ) (v : ℕ → Fin 2) :
    ∃ D : ℝ, ∀ (X₁ X₂ : ℤ → Fin 2), IsGeneratedBy φ X₁ → IsGeneratedBy φ X₂ →
      ∀ (a₁ a₂ : ℤ) (L : ℕ),
        |(cylinderCount S v X₁ a₁ L : ℝ) - (cylinderCount S v X₂ a₂ L : ℝ)| ≤ D := by
  obtain ⟨C, hC⟩ := sturmian_cylinder_discrepancy hφ hφ_irr S v
  refine ⟨2 * C, fun X₁ X₂ hX₁ hX₂ a₁ a₂ L ↦ ?_⟩
  have h1 := hC X₁ hX₁ a₁ L; have h2 := hC X₂ hX₂ a₂ L
  rw [abs_sub_comm (cylinderCount S v X₂ a₂ L : ℝ)] at h2
  have htri := abs_add_le ((cylinderCount S v X₁ a₁ L : ℝ) - (L : ℝ) * cylinderFreq φ S v)
    ((L : ℝ) * cylinderFreq φ S v - (cylinderCount S v X₂ a₂ L : ℝ))
  rw [sub_add_sub_cancel] at htri; linarith

/-! ### 3. Lipschitz Continuity of Pattern Frequencies -/

private lemma intervalIntegral_fract_add (g : ℝ → ℝ) (c : ℝ)
    (hg : IntervalIntegrable (fun t ↦ g (Int.fract t)) volume 0 1) :
    ∫ t in (0 : ℝ)..1, g (Int.fract (t + c)) = ∫ t in (0 : ℝ)..1, g (Int.fract t) := by
  let γ : ℝ := Int.fract c
  have hγ0 : 0 ≤ γ := Int.fract_nonneg c; have hγ1 : γ < 1 := Int.fract_lt_one c
  simp_rw [fun t : ℝ ↦ show g (Int.fract (t + c)) = g (Int.fract (t + γ)) by
    rw [fract_add_fract_right]]
  have hs1 : Set.uIcc γ 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hγ1.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hγ0 le_rfl
  have hs2 : Set.uIcc 0 γ ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hγ0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hγ1.le
  have h1 : IntervalIntegrable (fun t ↦ g (Int.fract (t + γ))) volume 0 (1 - γ) := by
    simpa using (hg.mono_set hs1).comp_add_right γ
  have hcongr : Set.EqOn (fun t ↦ g (Int.fract (t + γ)))
      (fun t ↦ g (Int.fract (t - (1 - γ)))) (Set.Ioo (1 - γ) 1) := fun t _ ↦ by
    dsimp only; rw [show t + γ = (t - (1 - γ)) + ((1 : ℤ) : ℝ) by norm_num; ring,
      Int.fract_add_intCast]
  have h2 : IntervalIntegrable (fun t ↦ g (Int.fract (t + γ))) volume (1 - γ) 1 :=
    (by simpa using (hg.mono_set hs2).comp_sub_right (1 - γ) :
      IntervalIntegrable (fun t ↦ g (Int.fract (t - (1 - γ)))) volume (1 - γ) 1).congr_uIoo
      (by rw [Set.uIoo_of_le (by linarith)]; exact fun t ht ↦ (hcongr ht).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) hcongr]
  have hi1 : ∫ t in (0 : ℝ)..(1 - γ), g (Int.fract (t + γ)) = ∫ u in γ..1, g (Int.fract u) := by
    rw [intervalIntegral.integral_comp_add_right (fun u ↦ g (Int.fract u)) γ]; simp
  have hi2 : ∫ t in (1 - γ)..1, g (Int.fract (t - (1 - γ))) = ∫ u in (0 : ℝ)..γ, g (Int.fract u) :=
    by rw [intervalIntegral.integral_comp_sub_right (fun u ↦ g (Int.fract u)) (1 - γ)]; simp
  rw [hi1, hi2, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hs2) (hg.mono_set hs1)

/-- Lipschitz continuity of `cylinderFreq` with respect to the slope `φ ∈ (0, 1)`. -/
theorem sturmian_cylinderFreq_lipschitz {φ ψ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1) (S : Finset ℕ) (v : ℕ → Fin 2) :
    |cylinderFreq φ S v - cylinderFreq ψ S v| ≤
      (2 * (S.card : ℝ) * (((S.sup id : ℕ) : ℝ) + 1)) * |φ - ψ| := by
  wlog hle : φ ≤ ψ generalizing φ ψ
  · rw [abs_sub_comm (cylinderFreq φ S v), abs_sub_comm φ ψ]; exact this hψ hφ (le_of_not_ge hle)
  have hdiff_eq : cylinderFreq φ S v - cylinderFreq ψ S v =
      ∫ t in (0 : ℝ)..1, (cylinderIndicator φ S v t - cylinderIndicator ψ S v t) := by
    rw [cylinderFreq_def, cylinderFreq_def]
    exact (intervalIntegral.integral_sub (intervalIntegrable_cylinderIndicator φ S v 0 1)
      (intervalIntegrable_cylinderIndicator ψ S v 0 1)).symm
  rw [hdiff_eq]
  let ind : ℝ → ℝ → ℝ := fun α u ↦ if Int.fract u < α then 1 else 0
  have hind_m (α : ℝ) : Measurable (ind α) :=
    Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const
      measurable_const
  have hind_01 (α u : ℝ) : ind α u ∈ Set.Icc (0 : ℝ) 1 := by dsimp [ind]; split_ifs <;> norm_num
  let hterm (j : ℕ) (t : ℝ) : ℝ := |ind φ (t + (j : ℝ) * φ) - ind ψ (t + (j : ℝ) * ψ)|
  have hterm_int (j : ℕ) : IntervalIntegrable (hterm j) volume 0 1 :=
    intervalIntegrable_abs_sub_unit ((hind_m φ).comp (measurable_id.add_const _))
      ((hind_m ψ).comp (measurable_id.add_const _)) (fun _ ↦ hind_01 _ _) (fun _ ↦ hind_01 _ _) 0 1
  have hpt_bound (t : ℝ) :
      |cylinderIndicator φ S v t - cylinderIndicator ψ S v t| ≤ ∑ j ∈ S, hterm j t := by
    by_cases hEq : cylinderIndicator φ S v t = cylinderIndicator ψ S v t
    · rw [hEq, sub_self, abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · have hex : ∃ j ∈ S, hterm j t = 1 := by
        by_contra hnot; push Not at hnot; apply hEq; refine Finset.prod_congr rfl fun j hj ↦ ?_
        have h_bool : (Int.fract (t + (j : ℝ) * φ) < φ) ↔ (Int.fract (t + (j : ℝ) * ψ) < ψ) := by
          have hne1 := hnot j hj; dsimp [hterm, ind] at hne1
          by_cases h1 : Int.fract (t + (j : ℝ) * φ) < φ <;>
            by_cases h2 : Int.fract (t + (j : ℝ) * ψ) < ψ <;> simp [h1, h2] at hne1 ⊢
        simp only [h_bool]
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := hex
      exact (abs_le.mpr ⟨by linarith [(cylinderIndicator_Icc φ S v t).1,
          (cylinderIndicator_Icc ψ S v t).2],
        by linarith [(cylinderIndicator_Icc φ S v t).2, (cylinderIndicator_Icc ψ S v t).1]⟩).trans
        (hj₀_eq.symm.trans_le
          (Finset.single_le_sum (f := fun j ↦ hterm j t) (fun _ _ ↦ abs_nonneg _) hj₀))
  have hj_bound (j : ℕ) (hj : j ∈ S) :
      ∫ t in (0 : ℝ)..1, hterm j t ≤ 2 * (((S.sup id : ℕ) : ℝ) + 1) * |φ - ψ| := by
    let δ : ℝ := (j : ℝ) * (ψ - φ)
    have hδ_nn : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hle)
    let f1 (t : ℝ) : ℝ := |ind φ (t + (j : ℝ) * φ) - ind φ (t + (j : ℝ) * ψ)|
    let f2 (t : ℝ) : ℝ := |ind φ (t + (j : ℝ) * ψ) - ind ψ (t + (j : ℝ) * ψ)|
    have hf1_int : IntervalIntegrable f1 volume 0 1 := intervalIntegrable_abs_sub_unit
      ((hind_m φ).comp (measurable_id.add_const _)) ((hind_m φ).comp (measurable_id.add_const _))
      (fun _ ↦ hind_01 _ _) (fun _ ↦ hind_01 _ _) 0 1
    have hf2_int : IntervalIntegrable f2 volume 0 1 := intervalIntegrable_abs_sub_unit
      ((hind_m φ).comp (measurable_id.add_const _)) ((hind_m ψ).comp (measurable_id.add_const _))
      (fun _ ↦ hind_01 _ _) (fun _ ↦ hind_01 _ _) 0 1
    have htri_int : ∫ t in (0 : ℝ)..1, hterm j t ≤
        (∫ t in (0 : ℝ)..1, f1 t) + ∫ t in (0 : ℝ)..1, f2 t := by
      rw [← intervalIntegral.integral_add hf1_int hf2_int]
      exact intervalIntegral.integral_mono_on zero_le_one (hterm_int j) (hf1_int.add hf2_int)
        fun t _ ↦ abs_sub_le _ _ _
    have h2_eq : ∫ t in (0 : ℝ)..1, f2 t = ψ - φ := by
      let g2 (w : ℝ) : ℝ := |(if w < φ then (1 : ℝ) else 0) - (if w < ψ then 1 else 0)|
      have hsh : ∫ t in (0 : ℝ)..1, f2 t = ∫ u in (0 : ℝ)..1, g2 (Int.fract u) :=
        intervalIntegral_fract_add g2 ((j : ℝ) * ψ) (intervalIntegrable_abs_sub_unit (hind_m φ)
          (hind_m ψ) (fun _ ↦ hind_01 _ _) (fun _ ↦ hind_01 _ _) 0 1)
      rw [hsh, intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun u ↦ tail φ u -
        tail ψ u) (fun u hu ↦ by
          dsimp [g2, tail]; rw [fract_eq_self hu.1.le hu.2]
          split_ifs <;> first | (norm_num; done) | linarith),
        intervalIntegral.integral_sub (intervalIntegrable_tail φ 0 1)
          (intervalIntegrable_tail ψ 0 1),
        integral_tail hφ.1.le hφ.2.le, integral_tail hψ.1.le hψ.2.le]; ring
    have h1_le : ∫ t in (0 : ℝ)..1, f1 t ≤ 2 * δ := by
      let g1 (w : ℝ) : ℝ := |(if w < φ then (1 : ℝ) else 0) - ind φ (w + δ)|
      have hl : f1 = fun t ↦ g1 (Int.fract (t + (j : ℝ) * φ)) := by
        funext t; dsimp [f1, g1, ind]
        rw [fract_add_fract_left, show t + (j : ℝ) * φ + δ = t + (j : ℝ) * ψ by dsimp [δ]; ring]
      have hr : (fun u ↦ |ind φ u - ind φ (u + δ)|) = fun u ↦ g1 (Int.fract u) := by
        funext u; dsimp [g1, ind]; rw [fract_add_fract_left]
      have hint_u : IntervalIntegrable (fun u ↦ |ind φ u - ind φ (u + δ)|) volume 0 1 :=
        intervalIntegrable_abs_sub_unit (hind_m φ) ((hind_m φ).comp (measurable_id.add_const δ))
          (fun _ ↦ hind_01 _ _) (fun _ ↦ hind_01 _ _) 0 1
      rw [hl, intervalIntegral_fract_add g1 ((j : ℝ) * φ) (hr ▸ hint_u), ← hr]
      by_cases hδ1 : 1 ≤ δ
      · have hle1 := intervalIntegral.integral_mono_on zero_le_one hint_u
          (intervalIntegrable_const (c := (1 : ℝ)))
          (fun u _ ↦ by dsimp [ind]; split_ifs <;> norm_num)
        simp at hle1; linarith
      · have hδ_lt1 := not_le.mp hδ1; let m : ℝ := max 0 (φ - δ)
        have hba := (intervalIntegrable_tail m 0 1).sub (intervalIntegrable_tail φ 0 1)
        have hb2 := intervalIntegrable_tail (1 - δ) 0 1
        have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint_u (hba.add hb2)
          fun u hu ↦ by
            have hle1 : |ind φ u - ind φ (u + δ)| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
            have hba_nn : 0 ≤ tail m u - tail φ u := by
              dsimp [tail]; split_ifs <;> first | (norm_num; done) |
                linarith [max_le hφ.1.le (by linarith : φ - δ ≤ φ)]
            have hb2_nn : 0 ≤ tail (1 - δ) u := by dsimp [tail]; split_ifs <;> norm_num
            by_cases hwrap : 1 - δ ≤ u
            · have : tail (1 - δ) u = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hwrap h; linarith
            · by_cases hmid : m ≤ u ∧ u < φ
              · have : tail m u - tail φ u = 1 := by
                  dsimp [tail]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmid.1 h,
                    ite_eq_right_iff.mpr fun h ↦ absurd hmid.2 (not_lt.mpr h)]; ring
                linarith
              · have heq : ind φ u = ind φ (u + δ) := by
                  dsimp [ind]; rw [fract_eq_self hu.1.le hu.2,
                    fract_eq_self (by linarith [hu.1]) (by linarith [not_le.mp hwrap])]
                  rw [not_and_or, not_le, not_lt] at hmid
                  rcases hmid with hlt | hge
                  · rcases lt_max_iff.mp hlt with h0 | h1; · linarith [hu.1]
                    simp [show u < φ by linarith, show u + δ < φ by linarith]
                  · simp [not_lt.mpr hge, not_lt.mpr (by linarith : φ ≤ u + δ)]
                rw [heq, sub_self, abs_zero]; linarith
        rw [intervalIntegral.integral_add hba hb2, intervalIntegral.integral_sub
            (intervalIntegrable_tail m 0 1) (intervalIntegrable_tail φ 0 1),
          integral_tail (le_max_left _ _) (max_le zero_le_one (by linarith [hφ.2])),
          integral_tail hφ.1.le hφ.2.le, integral_tail (by linarith) (by linarith)] at hmono
        linarith [le_max_right (0 : ℝ) (φ - δ)]
    have hsup : (j : ℝ) ≤ ((S.sup id : ℕ) : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hj
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    calc ∫ t in (0 : ℝ)..1, hterm j t ≤ 2 * δ + (ψ - φ) := by linarith
      _ = (2 * (j : ℝ) + 1) * (ψ - φ) := by dsimp [δ]; ring
      _ ≤ (2 * (((S.sup id : ℕ) : ℝ) + 1)) * (ψ - φ) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
  have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ S, hterm j t) volume 0 1 := by
    rw [show (fun t ↦ ∑ j ∈ S, hterm j t) = ∑ j ∈ S, hterm j by ext t; simp]
    exact IntervalIntegrable.sum S fun j _ ↦ hterm_int j
  calc |∫ t in (0 : ℝ)..1, (cylinderIndicator φ S v t - cylinderIndicator ψ S v t)|
      ≤ ∫ t in (0 : ℝ)..1, |cylinderIndicator φ S v t - cylinderIndicator ψ S v t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ∑ j ∈ S, hterm j t := intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_cylinderIndicator φ S v 0 1).sub
          (intervalIntegrable_cylinderIndicator ψ S v 0 1)).abs hsum_int fun t _ ↦ hpt_bound t
    _ = ∑ j ∈ S, ∫ t in (0 : ℝ)..1, hterm j t :=
        intervalIntegral.integral_finsetSum fun j _ ↦ hterm_int j
    _ ≤ ∑ _j ∈ S, (2 * (((S.sup id : ℕ) : ℝ) + 1)) * |φ - ψ| := Finset.sum_le_sum hj_bound
    _ = (2 * (S.card : ℝ) * (((S.sup id : ℕ) : ℝ) + 1)) * |φ - ψ| := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end Papers.arxiv_2401_15736
