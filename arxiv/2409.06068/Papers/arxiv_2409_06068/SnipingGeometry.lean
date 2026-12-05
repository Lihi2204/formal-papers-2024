module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Poisson Point Process Model — Sniping Geometry and Packing Bound

This module formalizes the sniping geometry, counterclockwise angle labeling, and planar packing
bound on `EuclideanSpace ℝ (Fin 2)` for Section 2 of the nerd snipers paper:

- `CloserToOrigin`, `IsPairwiseSnipingTuple`, `arg02pi`, `IsCounterclockwiseOrder`, `YSet`, and
  `sniperDiskVol`, with permutation invariance, measurability, and the exact `n`-to-`n!`
  cyclic-labeling correspondence (`card_perm_isCounterclockwiseOrder`).
- Planar packing bound `card_sniping_le_five` (`n ≤ 5` and `YSet_eq_empty_of_six_le`), alongside
  the regular-pentagon witness `exists_mem_YSet_five`.

## Main declarations

- `Papers.«arxiv-2409.06068».CloserToOrigin`,
  `Papers.«arxiv-2409.06068».IsPairwiseSnipingTuple`,
  `Papers.«arxiv-2409.06068».arg02pi`,
  `Papers.«arxiv-2409.06068».IsCounterclockwiseOrder`,
  `Papers.«arxiv-2409.06068».YSet`,
  `Papers.«arxiv-2409.06068».sniperDiskVol`,
  `Papers.«arxiv-2409.06068».card_perm_isCounterclockwiseOrder`,
  `Papers.«arxiv-2409.06068».card_sniping_le_five`,
  `Papers.«arxiv-2409.06068».YSet_eq_empty_of_six_le`,
  `Papers.«arxiv-2409.06068».exists_mem_YSet_five`.

## Source correspondence

- `main.tex`, Section 2.

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real ProbabilityTheory Topology

namespace Papers.arxiv_2409_06068

/-! ### 1. Sniping Geometry, Polar Angles, and Counterclockwise Ordering -/

section SnipingGeometry

/-- A point `x` strictly prefers `0` over `y` when `‖x‖ < dist x y`. -/
def CloserToOrigin (x y : EuclideanSpace ℝ (Fin 2)) : Prop := ‖x‖ < dist x y

theorem closerToOrigin_def (x y : EuclideanSpace ℝ (Fin 2)) :
    CloserToOrigin x y = (‖x‖ < dist x y) := rfl

@[simp, grind =] theorem closerToOrigin_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    CloserToOrigin x y ↔ ‖x‖ < dist x y := Iff.rfl

theorem closerToOrigin_iff_notMem_closedBall (x y : EuclideanSpace ℝ (Fin 2)) :
    CloserToOrigin x y ↔ y ∉ Metric.closedBall x ‖x‖ := by
  simp [CloserToOrigin, Metric.mem_closedBall, dist_comm]

theorem not_closerToOrigin_self (x : EuclideanSpace ℝ (Fin 2)) : ¬ CloserToOrigin x x := by
  simp [CloserToOrigin]

theorem not_closerToOrigin_zero_right (x : EuclideanSpace ℝ (Fin 2)) : ¬ CloserToOrigin x 0 := by
  simp [CloserToOrigin, dist_zero_right]

theorem closerToOrigin_and_comm_iff_max (x y : EuclideanSpace ℝ (Fin 2)) :
    CloserToOrigin x y ∧ CloserToOrigin y x ↔ max ‖x‖ ‖y‖ < dist x y := by
  simp [CloserToOrigin, dist_comm, max_lt_iff]

/-- An `n`-tuple is pairwise sniping toward `0` when every point is nonzero and each `r i` is
strictly closer to `0` than to every other `r j`. -/
def IsPairwiseSnipingTuple {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i, r i ≠ 0) ∧ ∀ i j, i ≠ j → ‖r i‖ < dist (r i) (r j)

theorem isPairwiseSnipingTuple_def {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsPairwiseSnipingTuple r =
      ((∀ i, r i ≠ 0) ∧ ∀ i j, i ≠ j → ‖r i‖ < dist (r i) (r j)) := rfl

@[simp, grind =] theorem isPairwiseSnipingTuple_iff {n : ℕ}
    (r : Fin n → EuclideanSpace ℝ (Fin 2)) : IsPairwiseSnipingTuple r ↔
      (∀ i, r i ≠ 0) ∧ ∀ i j, i ≠ j → ‖r i‖ < dist (r i) (r j) := Iff.rfl

theorem IsPairwiseSnipingTuple.ne_zero {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hr : IsPairwiseSnipingTuple r) (i : Fin n) : r i ≠ 0 := hr.1 i

theorem IsPairwiseSnipingTuple.closerToOrigin {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hr : IsPairwiseSnipingTuple r) {i j : Fin n} (hij : i ≠ j) :
    CloserToOrigin (r i) (r j) := hr.2 i j hij

theorem IsPairwiseSnipingTuple.max_norm_lt_dist {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hr : IsPairwiseSnipingTuple r) {i j : Fin n} (hij : i ≠ j) :
    max ‖r i‖ ‖r j‖ < dist (r i) (r j) :=
  (closerToOrigin_and_comm_iff_max _ _).mp
    ⟨hr.2 i j hij, by simpa [CloserToOrigin, dist_comm] using hr.2 j i hij.symm⟩

theorem IsPairwiseSnipingTuple.injective {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hr : IsPairwiseSnipingTuple r) : Function.Injective r := fun i j hij ↦ by
  by_contra hne; have hlt := hr.2 i j hne; rw [hij, dist_self] at hlt
  exact hlt.not_ge (norm_nonneg _)

theorem isPairwiseSnipingTuple_comp_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsPairwiseSnipingTuple (r ∘ σ) ↔ IsPairwiseSnipingTuple r := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun h ↦ ⟨fun i ↦ h.1 (σ i), fun i j hij ↦ ?_⟩⟩
  · simpa using h.1 (σ.symm i)
  · simpa using h.2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
  · exact h.2 (σ i) (σ j) (σ.injective.ne hij)

theorem isOpen_isPairwiseSnipingTuple (n : ℕ) :
    IsOpen {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsPairwiseSnipingTuple r} := by
  have heq : {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsPairwiseSnipingTuple r} =
      (⋂ i : Fin n, {r | r i ≠ 0}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, if i = j then univ else {r | ‖r i‖ < dist (r i) (r j)}) := by
    ext r; simp only [mem_ofPred_eq, isPairwiseSnipingTuple_iff, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i j hij ↦ ?_⟩
    · by_cases hij : i = j
      · simp only [hij, ↓reduceIte, mem_univ]
      · simp only [hij, ↓reduceIte, mem_ofPred_eq]; exact h i j hij
    · have hmem := h i j; simp only [hij, ↓reduceIte, mem_ofPred_eq] at hmem; exact hmem
  rw [heq]; refine (isOpen_iInter_of_finite fun i ↦ isClosed_singleton.isOpen_compl.preimage
    (continuous_apply i)).inter (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact isOpen_lt ((continuous_apply i).norm) ((continuous_apply i).dist (continuous_apply j))

theorem measurableSet_isPairwiseSnipingTuple (n : ℕ) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsPairwiseSnipingTuple r} :=
  (isOpen_isPairwiseSnipingTuple n).measurableSet

private def toComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨p 0, p 1⟩

private lemma norm_toComplex (p : EuclideanSpace ℝ (Fin 2)) : ‖toComplex p‖ = ‖p‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq]
  simp [toComplex, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, ← sq]

private lemma dist_toComplex (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplex p - toComplex q‖ = dist p q := by
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.dist_eq]
  simp [toComplex, Fin.sum_univ_two, Real.dist_eq, sq_abs, ← sq]

/-- Polar argument in `[0, 2π)` of a planar vector `p`. -/
def arg02pi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := Complex.arg ⟨p 0, p 1⟩; if 0 ≤ a then a else a + 2 * Real.pi

theorem arg02pi_def (p : EuclideanSpace ℝ (Fin 2)) : arg02pi p =
    let a := Complex.arg ⟨p 0, p 1⟩; if 0 ≤ a then a else a + 2 * Real.pi := rfl

theorem arg02pi_mem_Ico (p : EuclideanSpace ℝ (Fin 2)) : arg02pi p ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp [arg02pi]; split_ifs with h
  · exact ⟨h, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · exact ⟨by linarith [Complex.neg_pi_lt_arg ⟨p 0, p 1⟩, Real.pi_pos], by linarith [not_le.mp h]⟩

@[simp] theorem cos_arg02pi (p : EuclideanSpace ℝ (Fin 2)) :
    Real.cos (arg02pi p) = Real.cos (Complex.arg ⟨p 0, p 1⟩) := by
  dsimp [arg02pi]; split_ifs <;> [rfl; exact Real.cos_add_two_pi _]

@[simp] theorem sin_arg02pi (p : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (arg02pi p) = Real.sin (Complex.arg ⟨p 0, p 1⟩) := by
  dsimp [arg02pi]; split_ifs <;> [rfl; exact Real.sin_add_two_pi _]

theorem eq_norm_mul_cos_sin_arg02pi (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 = ‖p‖ * Real.cos (arg02pi p) ∧ p 1 = ‖p‖ * Real.sin (arg02pi p) := by
  rw [cos_arg02pi, sin_arg02pi, ← norm_toComplex p]
  exact ⟨(Complex.norm_mul_cos_arg (toComplex p)).symm,
    (Complex.norm_mul_sin_arg (toComplex p)).symm⟩

theorem arg02pi_of_polar {p : EuclideanSpace ℝ (Fin 2)} {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (hp0 : p 0 = r * Real.cos θ)
    (hp1 : p 1 = r * Real.sin θ) : arg02pi p = θ := by
  have hC : toComplex p = (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [toComplex, hp0, hp1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  dsimp [arg02pi]
  change (let a := Complex.arg (toComplex p); if 0 ≤ a then a else a + 2 * Real.pi) = θ
  rw [hC]; by_cases hle : θ ≤ Real.pi
  · rw [Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos, hθ.1], hle⟩]; simp [hθ.1]
  · have hmem : θ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [not_le.mp hle], by linarith [hθ.2, Real.pi_pos]⟩
    have htrig : (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) =
        (r : ℂ) * (Complex.cos ((θ - 2 * Real.pi : ℝ) : ℂ) +
          Complex.sin ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      congr 1; rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    rw [htrig, Complex.arg_mul_cos_add_sin_mul_I hr hmem]; simp [not_le.mpr (sub_neg.mpr hθ.2)]

@[fun_prop] theorem measurable_arg02pi : Measurable arg02pi := by
  have hm0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hm1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hC : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ (⟨p 0, p 1⟩ : ℂ) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ (⟨p 0, p 1⟩ : ℂ)) =
        fun p ↦ (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by ext p; apply Complex.ext <;> simp
    rw [heq]; exact (Complex.continuous_ofReal.measurable.comp hm0).add
      ((Complex.continuous_ofReal.measurable.comp hm1).mul_const Complex.I)
  have ha := Complex.measurable_arg.comp hC
  exact Measurable.ite (measurableSet_le measurable_const ha) ha (ha.add_const _)

private lemma sq_dist_eq_law_of_cosines (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 -
      2 * ‖x‖ * ‖y‖ * Real.cos (Complex.arg (toComplex x) - Complex.arg (toComplex y)) := by
  rw [← dist_toComplex, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    ← Complex.norm_mul_cos_arg (toComplex x), ← Complex.norm_mul_cos_arg (toComplex y),
    ← Complex.norm_mul_sin_arg (toComplex x), ← Complex.norm_mul_sin_arg (toComplex y),
    Real.cos_sub, norm_toComplex, norm_toComplex]
  nlinarith [Real.cos_sq_add_sin_sq (Complex.arg (toComplex x)),
    Real.cos_sq_add_sin_sq (Complex.arg (toComplex y))]

theorem cos_arg_sub_lt_half_of_closerToOrigin {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : CloserToOrigin x y) (hy : CloserToOrigin y x) :
    Real.cos (Complex.arg ⟨x 0, x 1⟩ - Complex.arg ⟨y 0, y 1⟩) < 1 / 2 := by
  by_contra hge
  have hge' : (1 : ℝ) / 2 ≤ Real.cos (Complex.arg (toComplex x) - Complex.arg (toComplex y)) :=
    not_lt.mp hge
  have hsq := sq_dist_eq_law_of_cosines x y
  have hdx : ‖x‖ < dist x y := hx; have hdy : ‖y‖ < dist x y := by rw [dist_comm]; exact hy
  have hdx2 : ‖x‖ ^ 2 < dist x y ^ 2 := by nlinarith [norm_nonneg x, dist_nonneg (x := x) (y := y)]
  have hdy2 : ‖y‖ ^ 2 < dist x y ^ 2 := by nlinarith [norm_nonneg y, dist_nonneg (x := x) (y := y)]
  have hcos2 : ‖x‖ * ‖y‖ ≤
      2 * ‖x‖ * ‖y‖ * Real.cos (Complex.arg (toComplex x) - Complex.arg (toComplex y)) := by
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  rcases le_total ‖x‖ ‖y‖ with h | h <;> nlinarith [norm_nonneg x, norm_nonneg y]

theorem arg02pi_ne_of_closerToOrigin {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : CloserToOrigin x y) (hy : CloserToOrigin y x) : arg02pi x ≠ arg02pi y := by
  intro heq
  have hcos : Real.cos (Complex.arg ⟨x 0, x 1⟩ - Complex.arg ⟨y 0, y 1⟩) = 1 := by
    have hcos_eq : Real.cos (arg02pi x - arg02pi y) =
        Real.cos (Complex.arg ⟨x 0, x 1⟩ - Complex.arg ⟨y 0, y 1⟩) := by
      rw [Real.cos_sub, Real.cos_sub, cos_arg02pi, cos_arg02pi, sin_arg02pi, sin_arg02pi]
    rw [← hcos_eq, heq, sub_self, Real.cos_zero]
  linarith [cos_arg_sub_lt_half_of_closerToOrigin hx hy]

theorem IsPairwiseSnipingTuple.injective_arg02pi {n : ℕ}
    {r : Fin n → EuclideanSpace ℝ (Fin 2)} (hr : IsPairwiseSnipingTuple r) :
    Function.Injective (fun i ↦ arg02pi (r i)) := fun i j hij ↦ by
  by_contra hne
  exact arg02pi_ne_of_closerToOrigin (hr.closerToOrigin hne) (hr.closerToOrigin (Ne.symm hne)) hij

/-- Predicate asserting that `r` is ordered strictly counterclockwise around `0` starting from
`r 0`. -/
def IsCounterclockwiseOrder {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ h : 0 < n, StrictMono fun i : Fin n ↦
    let a0 := arg02pi (r ⟨0, h⟩); let ai := arg02pi (r i)
    if ai < a0 then ai + 2 * Real.pi else ai

theorem isCounterclockwiseOrder_def {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsCounterclockwiseOrder r = (∀ h : 0 < n, StrictMono fun i : Fin n ↦
      let a0 := arg02pi (r ⟨0, h⟩); let ai := arg02pi (r i)
      if ai < a0 then ai + 2 * Real.pi else ai) := rfl

theorem isCounterclockwiseOrder_iff {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsCounterclockwiseOrder r ↔ ∀ h : 0 < n, StrictMono fun i : Fin n ↦
      let a0 := arg02pi (r ⟨0, h⟩); let ai := arg02pi (r i)
      if ai < a0 then ai + 2 * Real.pi else ai := Iff.rfl

@[simp] theorem isCounterclockwiseOrder_zero (r : Fin 0 → EuclideanSpace ℝ (Fin 2)) :
    IsCounterclockwiseOrder r := fun h ↦ False.elim (Nat.not_lt_zero 0 h)

@[simp] theorem isCounterclockwiseOrder_one (r : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    IsCounterclockwiseOrder r := fun _ i j hij ↦ False.elim (hij.ne (Subsingleton.elim i j))

theorem measurableSet_isCounterclockwiseOrder (n : ℕ) :
    MeasurableSet {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsCounterclockwiseOrder r} := by
  by_cases hn : 0 < n
  · let lift (i : Fin n) (r : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
      let a0 := arg02pi (r ⟨0, hn⟩); let ai := arg02pi (r i)
      if ai < a0 then ai + 2 * Real.pi else ai
    have hm_lift (i : Fin n) : Measurable (lift i) :=
      Measurable.ite (measurableSet_lt (measurable_arg02pi.comp (measurable_pi_apply i))
          (measurable_arg02pi.comp (measurable_pi_apply (⟨0, hn⟩ : Fin n))))
        ((measurable_arg02pi.comp (measurable_pi_apply i)).add_const _)
        (measurable_arg02pi.comp (measurable_pi_apply i))
    have heq : {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsCounterclockwiseOrder r} =
        ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {r | lift i r < lift j r} else univ := by
      ext r; simp only [mem_ofPred_eq, isCounterclockwiseOrder_def, mem_iInter]
      refine ⟨fun h i j ↦ ?_, fun h _ i j hij ↦ ?_⟩
      · by_cases hij : i < j
        · simp only [hij, ↓reduceIte, mem_ofPred_eq]; exact h hn hij
        · simp only [hij, ↓reduceIte, mem_univ]
      · have hmem := h i j; simp only [hij, ↓reduceIte, mem_ofPred_eq] at hmem; exact hmem
    rw [heq]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; exact measurableSet_lt (hm_lift i) (hm_lift j)
    · simp [hij]
  · have heq : {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsCounterclockwiseOrder r} = univ := by
      ext r; simp [isCounterclockwiseOrder_def, hn]
    rw [heq]; exact MeasurableSet.univ

/-- Any pairwise sniping tuple of length `1 ≤ n` has `n` permutations in counterclockwise order. -/
theorem card_perm_isCounterclockwiseOrder {n : ℕ} (hn : 1 ≤ n)
    {r : Fin n → EuclideanSpace ℝ (Fin 2)} (hr : IsPairwiseSnipingTuple r) :
    Nat.card {σ : Equiv.Perm (Fin n) // IsCounterclockwiseOrder (r ∘ σ)} = n := by
  classical
  let kAngle (k i : Fin n) : ℝ :=
    let ak := arg02pi (r k); let ai := arg02pi (r i); if ai < ak then ai + 2 * Real.pi else ai
  have hkAngle_inj (k : Fin n) : Function.Injective (kAngle k) := by
    intro i j hij; dsimp [kAngle] at hij; split_ifs at hij with hi hj
    · exact hr.injective_arg02pi (by linarith)
    · linarith [(arg02pi_mem_Ico (r i)).1, (arg02pi_mem_Ico (r j)).2]
    · linarith [(arg02pi_mem_Ico (r i)).2, (arg02pi_mem_Ico (r j)).1]
    · exact hr.injective_arg02pi hij
  have hkAngle_min (k i : Fin n) : kAngle k k ≤ kAngle k i := by
    dsimp [kAngle]; simp only [lt_self_iff_false, ↓reduceIte]; split_ifs with hlt
    · linarith [(arg02pi_mem_Ico (r k)).2, (arg02pi_mem_Ico (r i)).1]
    · exact not_lt.mp hlt
  let sortK (k : Fin n) : Equiv.Perm (Fin n) := Tuple.sort (kAngle k)
  have hsortK_zero (k : Fin n) : sortK k ⟨0, hn⟩ = k := by
    apply hkAngle_inj k; refine le_antisymm ?_ (hkAngle_min k _)
    simpa [sortK] using Tuple.monotone_sort (kAngle k)
      (show (⟨0, hn⟩ : Fin n) ≤ (sortK k).symm k from Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hsortK_mem (k : Fin n) : IsCounterclockwiseOrder (r ∘ sortK k) := fun _ ↦ by
    have heq : (fun i : Fin n ↦
        let a0 := arg02pi ((r ∘ sortK k) ⟨0, hn⟩); let ai := arg02pi ((r ∘ sortK k) i)
        if ai < a0 then ai + 2 * Real.pi else ai) = kAngle k ∘ sortK k := by
      ext i; simp [kAngle, Function.comp_apply, hsortK_zero k]
    rw [heq]; exact (Tuple.monotone_sort (kAngle k)).strictMono_of_injective
      ((hkAngle_inj k).comp (sortK k).injective)
  have hmem_iff (σ : Equiv.Perm (Fin n)) :
      IsCounterclockwiseOrder (r ∘ σ) ↔ σ = sortK (σ ⟨0, hn⟩) := by
    refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ hsortK_mem (σ ⟨0, hn⟩)⟩
    have hmono : Monotone (kAngle (σ ⟨0, hn⟩) ∘ σ) := by
      have heq : kAngle (σ ⟨0, hn⟩) ∘ σ = fun i : Fin n ↦
          let a0 := arg02pi ((r ∘ σ) ⟨0, hn⟩); let ai := arg02pi ((r ∘ σ) i)
          if ai < a0 then ai + 2 * Real.pi else ai := by ext i; simp [kAngle]
      rw [heq]; exact (hσ hn).monotone
    exact Equiv.ext fun i ↦ hkAngle_inj _
      (congrFun (Tuple.unique_monotone hmono (Tuple.monotone_sort _)) i)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij : Finset.card (Finset.univ : Finset (Fin n)) = Finset.card (Finset.univ.filter
      fun σ : Equiv.Perm (Fin n) ↦ IsCounterclockwiseOrder (r ∘ σ)) := by
    refine Finset.card_bij (fun k _ ↦ sortK k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsortK_mem k⟩) ?_ ?_
    · intro k₁ _ k₂ _ heq
      simpa [hsortK_zero] using congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨0, hn⟩) heq
    · intro σ hσ
      exact ⟨σ ⟨0, hn⟩, Finset.mem_univ _, ((hmem_iff σ).mp (Finset.mem_filter.mp hσ).2).symm⟩
  simpa using hbij.symm

/-- The domain `\mathcal{Y}_n` of counterclockwise-labeled pairwise sniping `n`-tuples. -/
def YSet (n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {r | IsPairwiseSnipingTuple r ∧ IsCounterclockwiseOrder r}

theorem YSet_def (n : ℕ) : YSet n =
    {r : Fin n → EuclideanSpace ℝ (Fin 2) |
      IsPairwiseSnipingTuple r ∧ IsCounterclockwiseOrder r} := rfl

@[simp, grind =] theorem mem_YSet_iff {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    r ∈ YSet n ↔ IsPairwiseSnipingTuple r ∧ IsCounterclockwiseOrder r := Iff.rfl

theorem measurableSet_YSet (n : ℕ) : MeasurableSet (YSet n) :=
  (measurableSet_isPairwiseSnipingTuple n).inter (measurableSet_isCounterclockwiseOrder n)

/-- The Lebesgue area `V_n(r)` of `⋃ i, Metric.closedBall (r i) ‖r i‖`. -/
def sniperDiskVol {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ i, Metric.closedBall (r i) ‖r i‖)

theorem sniperDiskVol_def {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) : sniperDiskVol r =
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (⋃ i, Metric.closedBall (r i) ‖r i‖) := rfl

theorem sniperDiskVol_nonneg {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sniperDiskVol r := measureReal_nonneg

theorem sniperDiskVol_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (r : Fin n → EuclideanSpace ℝ (Fin 2)) : sniperDiskVol (r ∘ σ) = sniperDiskVol r := by
  simp only [sniperDiskVol_def]
  refine congrArg (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ?_
  ext x; simp only [mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

theorem sniperDiskVol_fin_one (x : EuclideanSpace ℝ (Fin 2)) :
    sniperDiskVol (fun _ : Fin 1 ↦ x) = Real.pi * ‖x‖ ^ 2 := by
  simp only [sniperDiskVol_def, iUnion_const, measureReal_def,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (norm_nonneg x), ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

end SnipingGeometry

/-! ### 2. Planar Packing Bound (`n ≤ 5`) and Pentagon Witness -/

section PackingBound

private lemma not_isPairwiseSnipingTuple_six (r : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsPairwiseSnipingTuple r := by
  intro hr; let θ : Fin 6 → ℝ := fun i ↦ Complex.arg (toComplex (r i))
  have hcos_lt : ∀ i j : Fin 6, i ≠ j → Real.cos (θ i - θ j) < 1 / 2 := fun i j hij ↦
    cos_arg_sub_lt_half_of_closerToOrigin (hr.closerToOrigin hij) (hr.closerToOrigin hij.symm)
  let τ : Equiv.Perm (Fin 6) := Tuple.sort θ; let α : Fin 6 → ℝ := θ ∘ τ
  have hcos_ge : ∀ d : ℝ, 0 ≤ d → d ≤ Real.pi / 3 → 1 / 2 ≤ Real.cos d := fun d h0 h1 ↦ by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h1.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  have hstep : ∀ k : Fin 5, Real.pi / 3 < α k.succ - α k.castSucc := fun k ↦ by
    by_contra hle; exact (hcos_lt (τ k.succ) (τ k.castSucc)
      (τ.injective.ne (Fin.castSucc_lt_succ (i := k)).ne')).not_ge
      (hcos_ge _ (sub_nonneg.mpr (Tuple.monotone_sort θ (Fin.castSucc_lt_succ (i := k)).le))
        (not_lt.mp hle))
  have hwrap : Real.pi / 3 < α 0 + 2 * Real.pi - α 5 := by
    by_contra hle
    have h0 : -Real.pi < α 0 := Complex.neg_pi_lt_arg (toComplex (r (τ 0)))
    have h5 : α 5 ≤ Real.pi := Complex.arg_le_pi (toComplex (r (τ 5)))
    have hper : Real.cos (α 0 - α 5) = Real.cos (α 0 + 2 * Real.pi - α 5) := by
      rw [show α 0 + 2 * Real.pi - α 5 = (α 0 - α 5) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    exact (hcos_lt (τ 0) (τ 5) (τ.injective.ne (by decide))).not_ge
      (hper ▸ hcos_ge _ (by linarith) (not_lt.mp hle))
  have hsum : (∑ k : Fin 5, (α k.succ - α k.castSucc)) + (α 0 + 2 * Real.pi - α 5) =
      2 * Real.pi := by
    rw [Fin.sum_univ_five]
    change (α 1 - α 0) + (α 2 - α 1) + (α 3 - α 2) + (α 4 - α 3) + (α 5 - α 4) +
      (α 0 + 2 * Real.pi - α 5) = 2 * Real.pi; ring
  have h5 : 5 * (Real.pi / 3) < ∑ k : Fin 5, (α k.succ - α k.castSucc) :=
    (show 5 * (Real.pi / 3) = ∑ _k : Fin 5, (Real.pi / 3) by simp).trans_lt
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hstep k)
  linarith

/-- **Planar sniping packing bound.** At most five points can simultaneously snipe the origin. -/
theorem card_sniping_le_five {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hr : IsPairwiseSnipingTuple r) : n ≤ 5 := by
  by_contra hgt; have h6 : 6 ≤ n := not_le.mp hgt
  refine not_isPairwiseSnipingTuple_six (fun k ↦ r ⟨k.1, k.2.trans_le h6⟩)
    ⟨fun k ↦ hr.1 _, fun i j hij ↦ hr.2 _ _ fun hval ↦
      hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hval))⟩

theorem YSet_eq_empty_of_six_le {n : ℕ} (hn : 6 ≤ n) : YSet n = ∅ := by
  ext r; simp only [mem_YSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hr; exact absurd (card_sniping_le_five hr) (not_le.mpr hn)

/-- Non-vacuity witness for `n = 5`: regular pentagon vertices on the unit circle lie in
`YSet 5`. -/
theorem exists_mem_YSet_five : ∃ r : Fin 5 → EuclideanSpace ℝ (Fin 2), r ∈ YSet 5 := by
  let θ : Fin 5 → ℝ := fun k ↦ (k : ℝ) * (2 * Real.pi / 5)
  let r : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (θ k), Real.sin (θ k)]
  have hnorm (k : Fin 5) : ‖r k‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [r, Fin.sum_univ_two, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hθ_mem (k : Fin 5) : θ k ∈ Set.Ico 0 (2 * Real.pi) := by
    have hk5 : (k : ℝ) < 5 := by exact_mod_cast k.2
    exact ⟨by dsimp [θ]; positivity, by dsimp [θ]; nlinarith [Real.pi_pos]⟩
  have harg (k : Fin 5) : arg02pi (r k) = θ k :=
    arg02pi_of_polar zero_lt_one (hθ_mem k) (by simp [r]) (by simp [r])
  have hcos_le (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
      Real.cos ((m : ℝ) * (2 * Real.pi / 5)) < 1 / 2 := by
    have hcos_dec : ∀ d : ℝ, 2 * Real.pi / 5 ≤ d → d ≤ Real.pi → Real.cos d < 1 / 2 :=
      fun d hd1 hd2 ↦ by
        have h1 := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hd2⟩ hd1
        have h2 := Real.strictAntiOn_cos
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by linarith [Real.pi_pos] : Real.pi / 3 < 2 * Real.pi / 5)
        rw [Real.cos_pi_div_three] at h2; linarith
    rcases le_or_gt m 2 with hm2 | hm3
    · have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hm2' : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
      exact hcos_dec _ (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · have h5m1 : (1 : ℝ) ≤ ((5 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 5 - m)
      have h5m2 : ((5 - m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : 5 - m ≤ 2)
      have h5m : ((5 - m : ℕ) : ℝ) = 5 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ 5)]; norm_num
      have hper : Real.cos ((m : ℝ) * (2 * Real.pi / 5)) =
          Real.cos (((5 - m : ℕ) : ℝ) * (2 * Real.pi / 5)) := by
        rw [h5m, show (m : ℝ) * (2 * Real.pi / 5) =
          2 * Real.pi - (5 - (m : ℝ)) * (2 * Real.pi / 5) by ring, Real.cos_two_pi_sub]
      rw [hper]; exact hcos_dec _ (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hcos_pair {i j : Fin 5} (hij : i ≠ j) : Real.cos (θ i - θ j) < 1 / 2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [← Real.cos_neg, show -(θ i - θ j) = ((j.1 - i.1 : ℕ) : ℝ) * (2 * Real.pi / 5) by
        dsimp [θ]; rw [Nat.cast_sub hlt.le]; ring]; exact hcos_le (j.1 - i.1) (by omega) (by omega)
    · rw [show θ i - θ j = ((i.1 - j.1 : ℕ) : ℝ) * (2 * Real.pi / 5) by
        dsimp [θ]; rw [Nat.cast_sub hgt.le]; ring]; exact hcos_le (i.1 - j.1) (by omega) (by omega)
  refine ⟨r, ⟨fun k h0 ↦ by have := hnorm k; simp [h0] at this, fun i j hij ↦ ?_⟩,
      fun hn i j hij ↦ ?_⟩
  · have hdist_sq : dist (r i) (r j) ^ 2 = 2 - 2 * Real.cos (θ i - θ j) := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
      simp only [r, Fin.sum_univ_two, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.dist_eq, sq_abs]
      rw [Real.cos_sub]; nlinarith [Real.cos_sq_add_sin_sq (θ i), Real.cos_sq_add_sin_sq (θ j)]
    have hgt : 1 < dist (r i) (r j) ^ 2 := by linarith [hcos_pair hij]
    rw [hnorm i]; nlinarith [dist_nonneg (x := r i) (y := r j)]
  · have h0 : arg02pi (r ⟨0, hn⟩) = 0 := by change arg02pi (r 0) = 0; rw [harg 0]; simp [θ]
    dsimp only; rw [h0, harg i, harg j]; split_ifs with hi hj hj
    · exact absurd (hθ_mem i).1 hi.not_ge
    · exact absurd (hθ_mem i).1 hi.not_ge
    · exact absurd (hθ_mem j).1 hj.not_ge
    · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

end PackingBound

end Papers.arxiv_2409_06068
