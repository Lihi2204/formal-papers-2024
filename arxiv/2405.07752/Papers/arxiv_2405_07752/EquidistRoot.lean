module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2405_07752.Defs

/-!
# Equi-Distributed Fixed Point Root Analysis and Asymptotics

This module formalizes the scalar root existence, uniqueness on `[0, +∞)`, and `β → +∞`
asymptotics from Section 4.5 (`S-EQUIDIST`, Lemma 4.5(i)) of Bastien Fernandez and Matteo
Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits in populations
of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.equidistAuxG` and `Papers.arxiv_2405_07752.equidistRootFun`:
  auxiliary function `g(x)` and scalar fixed-point function `f(A)` from Lemma 4.5(i).
* `Papers.arxiv_2405_07752.existsUnique_equidistRoot` and
  `Papers.arxiv_2405_07752.equidistActivatorFP`: existence, uniqueness on `[0, +∞)`, bounds in
  `(0, R / (β - ν))`, and `β → +∞` asymptotics of the equi-distributed activator fixed point.

## Source correspondence

* Section 4.5 (`S-EQUIDIST`, Lemma `TWOCLUST` (i)): `equidistAuxG`, `equidistRootFun`,
  `equidistAuxG_pos`, `equidistRootFun_AMax_neg`, `hasDerivAt_deriv_equidistRootFun`,
  `existsUnique_equidistRoot`, `equidistActivatorFP`, `tendsto_mul_equidistActivatorFP_atTop`.

## Formalization Notes

* In the display formula for `f''(A)` in Lemma 4.5(i) (`arXiv:2405.07752v1`), exact
  differentiation gives constant term `ν - 2 * β` inside the parenthesis rather than
  `2 * (ν - β)`; the affine factor has the same positive slope, leaving uniqueness unchanged.
-/

public section

namespace Papers.arxiv_2405_07752

open Filter Set
open scoped Topology

/-! ### Part 1: Scalar Root Existence, Uniqueness, and `β → +∞` Asymptotics -/

/-- Auxiliary scalar function `g(x) = ((N + 1) x / 2 + N) (1 - e^{-x / N}) - x` in Lemma 4.5(i). -/
noncomputable def equidistAuxG (N : ℕ) (x : ℝ) : ℝ :=
  (((N : ℝ) + 1) * x / 2 + (N : ℝ)) * (1 - Real.exp (-x / (N : ℝ))) - x

theorem equidistAuxG_def (N : ℕ) (x : ℝ) :
    equidistAuxG N x =
      (((N : ℝ) + 1) * x / 2 + (N : ℝ)) * (1 - Real.exp (-x / (N : ℝ))) - x := by rfl

@[simp]
theorem equidistAuxG_zero (N : ℕ) : equidistAuxG N 0 = 0 := by simp [equidistAuxG]

theorem hasDerivAt_equidistAuxG {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    HasDerivAt (equidistAuxG N)
      ((((N : ℝ) - 1) / 2) * (1 - Real.exp (-x / (N : ℝ))) +
        (((N : ℝ) + 1) * x / (2 * (N : ℝ))) * Real.exp (-x / (N : ℝ))) x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : HasDerivAt (fun u ↦ ((N : ℝ) + 1) * u / 2 + (N : ℝ)) (((N : ℝ) + 1) / 2) x :=
    ((((hasDerivAt_id' x).const_mul ((N : ℝ) + 1)).div_const 2).add_const (N : ℝ)).congr_deriv
      (by ring)
  have hin : HasDerivAt (fun u ↦ -u / (N : ℝ)) (-1 / (N : ℝ)) x :=
    ((hasDerivAt_id' x).neg.div_const (N : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u ↦ 1 - Real.exp (-u / (N : ℝ)))
      ((1 / (N : ℝ)) * Real.exp (-x / (N : ℝ))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hin.exp).congr_deriv (by ring)
  refine ((hd1.mul hd2).sub (hasDerivAt_id' x)).congr_deriv ?_
  field_simp [hN0]; ring

theorem equidistAuxG_pos {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    0 < equidistAuxG N x := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  have hcont : ContinuousOn (equidistAuxG N) (Ici 0) := by
    rw [funext (equidistAuxG_def N)]
    exact (((continuous_const.mul continuous_id).div_const 2 |>.add continuous_const).mul
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_id.neg.div_const (N : ℝ)))) |>.sub continuous_id).continuousOn
  have hmono : StrictMonoOn (equidistAuxG N) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu' : 0 < u := hu
    rw [(hasDerivAt_equidistAuxG hN u).deriv]
    have hexp_lt : Real.exp (-u / (N : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hu') hNpos)
    have ht1 : 0 ≤ (((N : ℝ) - 1) / 2) * (1 - Real.exp (-u / (N : ℝ))) :=
      mul_nonneg (div_nonneg hN1 (by norm_num)) (by linarith)
    have ht2 : 0 < (((N : ℝ) + 1) * u / (2 * (N : ℝ))) * Real.exp (-u / (N : ℝ)) :=
      mul_pos (div_pos (mul_pos (by positivity) hu') (by positivity)) (Real.exp_pos _)
    linarith
  simpa [equidistAuxG_zero] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

/-- Scalar fixed-point root function `f(A)` from Section 4.5 (proof of Lemma 4.5(i)). -/
noncomputable def equidistRootFun (N : ℕ) (R β ν A : ℝ) : ℝ :=
  ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A + 1 / β) *
      (1 - Real.exp (-β * (R + ν * A) / (N : ℝ))) -
    (R + ν * A) / (N : ℝ)

theorem equidistRootFun_def (N : ℕ) (R β ν A : ℝ) :
    equidistRootFun N R β ν A =
      ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A + 1 / β) *
          (1 - Real.exp (-β * (R + ν * A) / (N : ℝ))) -
        (R + ν * A) / (N : ℝ) := by rfl

theorem phiFlow_equidist_sub_self {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0) (R ν A : ℝ) :
    phiFlow β (fun s ↦ (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - s)
        ((R + ν * A) / (N : ℝ)) A - A =
      equidistRootFun N R β ν A / β := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [phiFlow_affine hβ, equidistRootFun]
  have hexp : -β * ((R + ν * A) / (N : ℝ)) = -β * (R + ν * A) / (N : ℝ) := by ring
  rw [hexp]; field_simp [hβ, hN0]; ring

theorem phiFlow_equidist_eq_self_iff {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0) (R ν A : ℝ) :
    phiFlow β (fun s ↦ (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - s)
        ((R + ν * A) / (N : ℝ)) A = A ↔
      equidistRootFun N R β ν A = 0 := by
  rw [← sub_eq_zero, phiFlow_equidist_sub_self hN hβ, div_eq_zero_iff]
  exact or_iff_left hβ

theorem equidistRootFun_zero_eq {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0) (R ν : ℝ) :
    equidistRootFun N R β ν 0 = equidistAuxG N (β * R) / (β * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [equidistRootFun, equidistAuxG]; simp only [mul_zero, add_zero, sub_zero]
  have hexp : -(β * R) / (N : ℝ) = -β * R / (N : ℝ) := by ring
  rw [hexp]; field_simp [hβ, hN0]

theorem equidistRootFun_zero_pos {N : ℕ} (hN : 1 ≤ N) {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (ν : ℝ) : 0 < equidistRootFun N R β ν 0 := by
  rw [equidistRootFun_zero_eq hN hβ.ne']
  exact div_pos (equidistAuxG_pos hN (mul_pos hβ hR)) (mul_pos hβ (Nat.cast_pos.mpr (by omega)))

theorem equidistRootFun_neg_of_ge_AMax {N : ℕ} (hN : 1 ≤ N) {R β ν A : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hA : R / (β - ν) ≤ A) :
    equidistRootFun N R β ν A < 0 := by
  have hβ : 0 < β := lt_trans hν hνβ
  have hβν : 0 < β - ν := sub_pos.mpr hνβ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hApos : 0 < A := lt_of_lt_of_le (div_pos hR hβν) hA
  have hRle : R ≤ A * (β - ν) := (div_le_iff₀ hβν).mp hA
  have hsum_le : R + ν * A ≤ β * A := by linarith
  have hsum_pos : 0 < R + ν * A := by positivity
  let w : ℝ := β * (R + ν * A) / (N : ℝ)
  have hw_pos : 0 < w := div_pos (mul_pos hβ hsum_pos) hNpos
  have hexp_lt : Real.exp (-w) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlin_le : (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ (by positivity)]; nlinarith
  have hprod_le :
      ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A) * (1 - Real.exp (-w)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlin_le (by linarith)
  have hw_exp : 1 - Real.exp (-w) < w := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hw_pos.ne')]
  have hrem_neg : (1 / β) * (1 - Real.exp (-w)) - (R + ν * A) / (N : ℝ) < 0 := by
    have hw_div : (R + ν * A) / (N : ℝ) = w / β := by dsimp [w]; field_simp [hβ.ne']
    rw [hw_div, one_div_mul_eq_div, ← sub_div]
    exact div_neg_of_neg_of_pos (by linarith) hβ
  have heq : equidistRootFun N R β ν A =
      ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A) * (1 - Real.exp (-w)) +
        ((1 / β) * (1 - Real.exp (-w)) - (R + ν * A) / (N : ℝ)) := by
    rw [equidistRootFun]
    have hw' : -β * (R + ν * A) / (N : ℝ) = -w := by dsimp [w]; ring
    rw [hw']; ring
  linarith

theorem equidistRootFun_AMax_neg {N : ℕ} (hN : 1 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    equidistRootFun N R β ν (R / (β - ν)) < 0 :=
  equidistRootFun_neg_of_ge_AMax hN hR hν hνβ le_rfl

/-- First derivative of `A ↦ equidistRootFun N R β ν A`. -/
noncomputable def equidistRootDeriv1 (N : ℕ) (R β ν A : ℝ) : ℝ :=
  ((((N : ℝ) - 1) * ν) / (2 * (N : ℝ)) - β) +
    ((β - (((N : ℝ) - 1) * ν) / (2 * (N : ℝ))) +
      (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A)) *
      Real.exp (-β * (R + ν * A) / (N : ℝ))

theorem equidistRootDeriv1_def (N : ℕ) (R β ν A : ℝ) :
    equidistRootDeriv1 N R β ν A =
      ((((N : ℝ) - 1) * ν) / (2 * (N : ℝ)) - β) +
        ((β - (((N : ℝ) - 1) * ν) / (2 * (N : ℝ))) +
          (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A)) *
          Real.exp (-β * (R + ν * A) / (N : ℝ)) := by rfl

/-- Second derivative of `A ↦ equidistRootFun N R β ν A`. -/
noncomputable def equidistRootDeriv2 (N : ℕ) (R β ν A : ℝ) : ℝ :=
  (β * ν / (N : ℝ)) *
    ((ν - 2 * β) -
      (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A)) *
    Real.exp (-β * (R + ν * A) / (N : ℝ))

theorem equidistRootDeriv2_def (N : ℕ) (R β ν A : ℝ) :
    equidistRootDeriv2 N R β ν A =
      (β * ν / (N : ℝ)) *
        ((ν - 2 * β) -
          (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A)) *
        Real.exp (-β * (R + ν * A) / (N : ℝ)) := by rfl

theorem hasDerivAt_equidistRootFun {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0) (R ν A : ℝ) :
    HasDerivAt (equidistRootFun N R β ν) (equidistRootDeriv1 N R β ν A) A := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : HasDerivAt (fun u ↦ R + ν * u) ν A :=
    ((hasDerivAt_const A R).add ((hasDerivAt_id' A).const_mul ν)).congr_deriv (by ring)
  have hd_lin : HasDerivAt
      (fun u ↦ (((N : ℝ) + 1) * (R + ν * u)) / (2 * (N : ℝ)) - β * u + 1 / β)
      ((((N : ℝ) + 1) * ν) / (2 * (N : ℝ)) - β) A :=
    (((h0.const_mul ((N : ℝ) + 1)).div_const (2 * (N : ℝ))).sub
      ((hasDerivAt_id' A).const_mul β) |>.add_const (1 / β)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ -β * (R + ν * u) / (N : ℝ)) (-β * ν / (N : ℝ)) A :=
    ((h0.const_mul (-β)).div_const (N : ℝ)).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun u ↦ 1 - Real.exp (-β * (R + ν * u) / (N : ℝ)))
      ((β * ν / (N : ℝ)) * Real.exp (-β * (R + ν * A) / (N : ℝ))) A :=
    ((hasDerivAt_const A (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  have hd_tail : HasDerivAt (fun u ↦ (R + ν * u) / (N : ℝ)) (ν / (N : ℝ)) A :=
    (h0.div_const (N : ℝ)).congr_deriv (by ring)
  rw [funext (equidistRootFun_def N R β ν), equidistRootDeriv1_def]
  refine ((hd_lin.mul hd_exp).sub hd_tail).congr_deriv ?_
  field_simp [hβ, hN0]; ring

theorem hasDerivAt_deriv_equidistRootFun {N : ℕ} (hN : 1 ≤ N) (R β ν A : ℝ) :
    HasDerivAt (equidistRootDeriv1 N R β ν) (equidistRootDeriv2 N R β ν A) A := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c₀ : ℝ := (((N : ℝ) - 1) * ν) / (2 * (N : ℝ)) - β
  have h0 : HasDerivAt (fun u ↦ R + ν * u) ν A :=
    ((hasDerivAt_const A R).add ((hasDerivAt_id' A).const_mul ν)).congr_deriv (by ring)
  have hd_aff : HasDerivAt
      (fun u ↦ -c₀ + (β * ν / (N : ℝ)) *
        ((((N : ℝ) + 1) * (R + ν * u)) / (2 * (N : ℝ)) - β * u))
      ((β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * ν) / (2 * (N : ℝ)) - β)) A := by
    have h1 := ((h0.const_mul ((N : ℝ) + 1)).div_const (2 * (N : ℝ))).sub
      ((hasDerivAt_id' A).const_mul β)
    exact ((hasDerivAt_const A (-c₀)).add (h1.const_mul (β * ν / (N : ℝ)))).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u ↦ -β * (R + ν * u) / (N : ℝ)) (-β * ν / (N : ℝ)) A :=
    ((h0.const_mul (-β)).div_const (N : ℝ)).congr_deriv (by ring)
  have hfun : equidistRootDeriv1 N R β ν = fun u ↦ c₀ +
      (-c₀ + (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * u)) / (2 * (N : ℝ)) - β * u)) *
        Real.exp (-β * (R + ν * u) / (N : ℝ)) := by
    ext u; rw [equidistRootDeriv1_def]; dsimp [c₀]; ring
  rw [hfun, equidistRootDeriv2_def]
  refine ((hasDerivAt_const A c₀).add (hd_aff.mul h1.exp)).congr_deriv ?_
  dsimp [c₀]; field_simp [hN0]; ring

private theorem continuous_equidistRootFun (N : ℕ) (R β ν : ℝ) :
    Continuous (equidistRootFun N R β ν) := by
  rw [funext (equidistRootFun_def N R β ν)]
  have hlin : Continuous (fun A ↦ R + ν * A) :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact ((((continuous_const.mul hlin).div_const _).sub
      (continuous_const.mul continuous_id) |>.add continuous_const).mul
    (continuous_const.sub (Real.continuous_exp.comp
      ((continuous_const.mul hlin).div_const _)))).sub (hlin.div_const _)

private theorem continuous_equidistRootDeriv1 (N : ℕ) (R β ν : ℝ) :
    Continuous (equidistRootDeriv1 N R β ν) := by
  rw [funext (equidistRootDeriv1_def N R β ν)]
  have hlin : Continuous (fun A ↦ R + ν * A) :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact continuous_const.add ((continuous_const.add (continuous_const.mul
    (((continuous_const.mul hlin).div_const _).sub (continuous_const.mul continuous_id)))).mul
      (Real.continuous_exp.comp ((continuous_const.mul hlin).div_const _)))

/-- Existence and uniqueness of the nonnegative equi-distributed activator fixed point root for all
`2 ≤ N`, `R > 0`, and `0 < ν < β` (Lemma 4.5(i)). -/
theorem existsUnique_equidistRoot {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    ∃! A : ℝ, 0 ≤ A ∧ equidistRootFun N R β ν A = 0 := by
  have hN1 : 1 ≤ N := by omega
  have hβ : 0 < β := lt_trans hν hνβ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let AMax : ℝ := R / (β - ν)
  have hAMax_pos : 0 < AMax := div_pos hR (sub_pos.mpr hνβ)
  have hf0 : 0 < equidistRootFun N R β ν 0 := equidistRootFun_zero_pos hN1 hR hβ ν
  have hfM : equidistRootFun N R β ν AMax < 0 := equidistRootFun_AMax_neg hN1 hR hν hνβ
  obtain ⟨A₀, hA₀_mem, hA₀_root⟩ :=
    intermediate_value_Icc' hAMax_pos.le (continuous_equidistRootFun N R β ν).continuousOn
      ⟨hfM.le, hf0.le⟩
  refine ⟨A₀, ⟨hA₀_mem.1, hA₀_root⟩, fun A₁ ⟨hA₁_nonneg, hA₁_root⟩ ↦ ?_⟩
  suffices huniq : ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ < z₂ →
      equidistRootFun N R β ν z₁ = 0 → equidistRootFun N R β ν z₂ = 0 → False by
    rcases lt_trichotomy A₁ A₀ with hlt | rfl | hgt
    · exact False.elim (huniq A₁ A₀ hA₁_nonneg hlt hA₁_root hA₀_root)
    · rfl
    · exact False.elim (huniq A₀ A₁ hA₀_mem.1 hgt hA₀_root hA₁_root)
  intro z₁ z₂ hz₁_nonneg hz₁₂ hz₁_root hz₂_root
  have hz₁_pos : 0 < z₁ := by
    rcases eq_or_lt_of_le hz₁_nonneg with rfl | hpos
    · linarith
    · exact hpos
  have hz₂_lt : z₂ < AMax := by
    by_contra hge; push Not at hge
    linarith [equidistRootFun_neg_of_ge_AMax hN1 hR hν hνβ hge]
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (f := equidistRootFun N R β ν)
    (f' := equidistRootDeriv1 N R β ν) hz₁_pos (continuous_equidistRootFun N R β ν).continuousOn
    (fun x _ ↦ hasDerivAt_equidistRootFun hN1 hβ.ne' R ν x)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (f := equidistRootFun N R β ν)
    (f' := equidistRootDeriv1 N R β ν) hz₁₂ (continuous_equidistRootFun N R β ν).continuousOn
    (fun x _ ↦ hasDerivAt_equidistRootFun hN1 hβ.ne' R ν x)
  obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_hasDerivAt_eq_slope (f := equidistRootFun N R β ν)
    (f' := equidistRootDeriv1 N R β ν) hz₂_lt (continuous_equidistRootFun N R β ν).continuousOn
    (fun x _ ↦ hasDerivAt_equidistRootFun hN1 hβ.ne' R ν x)
  have hc₁_neg : equidistRootDeriv1 N R β ν c₁ < 0 := by
    rw [hc₁_eq, hz₁_root, zero_sub, sub_zero]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hf0) hz₁_pos
  have hc₂_zero : equidistRootDeriv1 N R β ν c₂ = 0 := by
    rw [hc₂_eq, hz₁_root, hz₂_root, sub_self, zero_div]
  have hc₃_neg : equidistRootDeriv1 N R β ν c₃ < 0 := by
    rw [hc₃_eq, hz₂_root, sub_zero]
    exact div_neg_of_neg_of_pos hfM (sub_pos.mpr hz₂_lt)
  have hc₁₂ : c₁ < c₂ := lt_trans hc₁_mem.2 hc₂_mem.1
  have hc₂₃ : c₂ < c₃ := lt_trans hc₂_mem.2 hc₃_mem.1
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := exists_hasDerivAt_eq_slope (f := equidistRootDeriv1 N R β ν)
    (f' := equidistRootDeriv2 N R β ν) hc₁₂ (continuous_equidistRootDeriv1 N R β ν).continuousOn
    (fun x _ ↦ hasDerivAt_deriv_equidistRootFun hN1 R β ν x)
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := exists_hasDerivAt_eq_slope (f := equidistRootDeriv1 N R β ν)
    (f' := equidistRootDeriv2 N R β ν) hc₂₃ (continuous_equidistRootDeriv1 N R β ν).continuousOn
    (fun x _ ↦ hasDerivAt_deriv_equidistRootFun hN1 R β ν x)
  have hs₁_pos : 0 < equidistRootDeriv2 N R β ν s₁ := by
    rw [hs₁_eq, hc₂_zero, zero_sub]
    exact div_pos (neg_pos.mpr hc₁_neg) (sub_pos.mpr hc₁₂)
  have hs₂_neg : equidistRootDeriv2 N R β ν s₂ < 0 := by
    rw [hs₂_eq, hc₂_zero, sub_zero]
    exact div_neg_of_neg_of_pos hc₃_neg (sub_pos.mpr hc₂₃)
  have hs₁₂ : s₁ < s₂ := lt_trans hs₁_mem.2 hs₂_mem.1
  let P : ℝ → ℝ := fun u ↦ (ν - 2 * β) -
    (β * ν / (N : ℝ)) * ((((N : ℝ) + 1) * (R + ν * u)) / (2 * (N : ℝ)) - β * u)
  have hκ : 0 < β * ν / (N : ℝ) := div_pos (mul_pos hβ hν) hNpos
  have hPs₁ : 0 < P s₁ := pos_of_mul_pos_right
    (pos_of_mul_pos_left (by rwa [equidistRootDeriv2_def] at hs₁_pos) (Real.exp_pos _).le) hκ.le
  have hPs₂ : P s₂ < 0 := neg_of_mul_neg_right
    (neg_of_mul_neg_left (by rwa [equidistRootDeriv2_def] at hs₂_neg) (Real.exp_pos _).le) hκ.le
  have hslope : (((N : ℝ) + 1) * ν) / (2 * (N : ℝ)) < β := by
    have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    exact lt_trans ((div_lt_iff₀ (by positivity)).mpr (by nlinarith)) hνβ
  have hPdiff : P s₂ - P s₁ =
      (β * ν / (N : ℝ)) * (β - (((N : ℝ) + 1) * ν) / (2 * (N : ℝ))) * (s₂ - s₁) := by
    dsimp [P]; ring
  have hPinc : 0 < P s₂ - P s₁ := by
    rw [hPdiff]; exact mul_pos (mul_pos hκ (sub_pos.mpr hslope)) (sub_pos.mpr hs₁₂)
  linarith

/-- Unique nonnegative activator fixed-point coordinate `A^{FP}` for the `N`-cluster
equi-distributed periodic orbit at `τ = 0`. -/
noncomputable def equidistActivatorFP (N : ℕ) (R β ν : ℝ) : ℝ :=
  Classical.epsilon (fun A : ℝ ↦ 0 ≤ A ∧ equidistRootFun N R β ν A = 0)

theorem equidistActivatorFP_spec {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    0 ≤ equidistActivatorFP N R β ν ∧
      equidistRootFun N R β ν (equidistActivatorFP N R β ν) = 0 :=
  Classical.epsilon_spec (existsUnique_equidistRoot hN hR hν hνβ).exists

theorem equidistActivatorFP_nonneg {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    0 ≤ equidistActivatorFP N R β ν := (equidistActivatorFP_spec hN hR hν hνβ).1

theorem equidistRootFun_equidistActivatorFP {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    equidistRootFun N R β ν (equidistActivatorFP N R β ν) = 0 :=
  (equidistActivatorFP_spec hN hR hν hνβ).2

theorem equidistActivatorFP_eq_iff {N : ℕ} (hN : 2 ≤ N) {R β ν A : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    A = equidistActivatorFP N R β ν ↔ 0 ≤ A ∧ equidistRootFun N R β ν A = 0 :=
  ⟨fun h ↦ h ▸ equidistActivatorFP_spec hN hR hν hνβ, fun hA ↦
    (existsUnique_equidistRoot hN hR hν hνβ).unique hA (equidistActivatorFP_spec hN hR hν hνβ)⟩

theorem equidistActivatorFP_pos {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    0 < equidistActivatorFP N R β ν := by
  rcases eq_or_lt_of_le (equidistActivatorFP_nonneg hN hR hν hνβ) with h0 | hpos
  · exfalso
    have hroot := equidistRootFun_equidistActivatorFP hN hR hν hνβ
    rw [← h0] at hroot
    linarith [equidistRootFun_zero_pos (by omega : 1 ≤ N) hR (lt_trans hν hνβ) ν]
  · exact hpos

theorem equidistActivatorFP_lt_AMax {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) :
    equidistActivatorFP N R β ν < R / (β - ν) := by
  by_contra hge; push Not at hge
  linarith [equidistRootFun_neg_of_ge_AMax (by omega : 1 ≤ N) hR hν hνβ hge,
    equidistRootFun_equidistActivatorFP hN hR hν hνβ]

theorem equidistActivatorFP_large_beta {N : ℕ} (hN : 2 ≤ N) {R β ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hβ2ν : 2 * ν ≤ β) :
    let A := equidistActivatorFP N R β ν
    0 < A ∧ A ≤ 2 * R / β ∧ β * A ≤ 2 * R ∧ R + ν * A ≤ 2 * R ∧
      Real.exp (-β * ((R + ν * A) / (N : ℝ))) ≤ 27 * ((N : ℝ) / R) ^ 3 / β ^ 3 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hνβ : ν < β := by linarith
  have hβ_pos : 0 < β := by linarith
  set A := equidistActivatorFP N R β ν
  have hA_pos : 0 < A := equidistActivatorFP_pos hN hR hν hνβ
  have hA_le : A ≤ 2 * R / β := (equidistActivatorFP_lt_AMax hN hR hν hνβ).le.trans
    ((div_le_div_iff₀ (by linarith) hβ_pos).mpr (by nlinarith))
  have hβA_le : β * A ≤ 2 * R := (le_div_iff₀' hβ_pos).mp hA_le
  have hνA_pos : 0 < ν * A := mul_pos hν hA_pos
  have hRνA_le : R + ν * A ≤ 2 * R := by
    have : ν * A ≤ R := (mul_le_mul (by linarith) hA_le hA_pos.le (by positivity)).trans_eq
      (by field_simp [hβ_pos.ne'] : (β / 2) * (2 * R / β) = R)
    linarith
  have hexp : Real.exp (-β * ((R + ν * A) / (N : ℝ))) ≤ 27 * ((N : ℝ) / R) ^ 3 / β ^ 3 := by
    set u := β * R / (N : ℝ)
    have hu_pos : 0 < u := div_pos (mul_pos hβ_pos hR) hNpos
    have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
    have hcube : (u / 3) ^ 3 ≤ Real.exp u := by
      calc
        (u / 3) ^ 3 ≤ Real.exp (u / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp (u / 3) * Real.exp (u / 3) * Real.exp (u / 3) := by ring
        _ = Real.exp (u / 3 + u / 3 + u / 3) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp u := by ring_nf
    have hinv : Real.exp (-u) ≤ 27 / u ^ 3 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u), div_mul_eq_mul_div,
        one_le_div (by positivity)]
      nlinarith
    have hle_u : u ≤ β * ((R + ν * A) / (N : ℝ)) := by
      dsimp [u]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le) hNpos.le
    refine (Real.exp_le_exp.mpr (by linarith)).trans (hinv.trans_eq ?_)
    dsimp [u]; field_simp [hR.ne', hNpos.ne', hβ_pos.ne']
  exact ⟨hA_pos, hA_le, hβA_le, hRνA_le, hexp⟩

theorem tendsto_equidistActivatorFP_atTop {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) :
    Tendsto (fun β ↦ equidistActivatorFP N R β ν) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun β ↦ 2 * R / β) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop ν] with β hνβ
    exact equidistActivatorFP_nonneg hN hR hν hνβ
  · filter_upwards [eventually_ge_atTop (2 * ν)] with β hβ2ν
    exact (equidistActivatorFP_large_beta hN hR hν hβ2ν).2.1

/-- As `β → +∞`, `β * equidistActivatorFP N R β ν → ((N - 1) / (2 * N)) * R`. -/
theorem tendsto_mul_equidistActivatorFP_atTop {N : ℕ} (hN : 2 ≤ N) {R ν : ℝ}
    (hR : 0 < R) (hν : 0 < ν) :
    Tendsto (fun β ↦ β * equidistActivatorFP N R β ν) atTop
      (𝓝 ((((N : ℝ) - 1) / (2 * (N : ℝ))) * R)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  let L : ℝ := (((N : ℝ) - 1) / (2 * (N : ℝ))) * R
  let C : ℝ := 2 * ν * R + 1 + 54 * R * ((N : ℝ) / R) ^ 3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun β ↦ C / β) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (max (2 * ν) 1)] with β hβ_ge
  have hβ2ν : 2 * ν ≤ β := le_trans (le_max_left _ _) hβ_ge
  have hβ1 : 1 ≤ β := le_trans (le_max_right _ _) hβ_ge
  have hνβ : ν < β := by linarith
  have hβ_pos : 0 < β := by linarith
  obtain ⟨hA_pos, hA_le, hβA_le, hRνA_le, hE_3⟩ := equidistActivatorFP_large_beta hN hR hν hβ2ν
  set A := equidistActivatorFP N R β ν
  set E := Real.exp (-β * (R + ν * A) / (N : ℝ))
  have hE_eq : E = Real.exp (-β * ((R + ν * A) / (N : ℝ))) := by dsimp [E]; ring_nf
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_lt : E < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [mul_pos hν hA_pos]) hNpos)
  have hE_beta : E ≤ 27 * ((N : ℝ) / R) ^ 3 / β := (hE_eq ▸ hE_3).trans
    (div_le_div_of_nonneg_left (by positivity) hβ_pos (by nlinarith [sq_nonneg β]))
  have hroot : ((((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) - β * A + 1 / β) * (1 - E) -
      (R + ν * A) / (N : ℝ) = 0 := equidistRootFun_equidistActivatorFP hN hR hν hνβ
  have hid : β * A - L =
      (((N : ℝ) - 1) / (2 * (N : ℝ))) * (ν * A) + (1 - E) / β +
        (β * A - (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ))) * E := by
    dsimp [L]; field_simp [hNpos.ne', hβ_pos.ne'] at hroot ⊢; linarith
  have hfrac1 : ((N : ℝ) - 1) / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hfrac2 : ((N : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hmid_le : (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) ≤ 2 * R := by
    have : (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) =
        (((N : ℝ) + 1) / (2 * (N : ℝ))) * (R + ν * A) := by ring
    rw [this]; exact (mul_le_of_le_one_left (by positivity) hfrac2).trans hRνA_le
  have ht1 : |(((N : ℝ) - 1) / (2 * (N : ℝ))) * (ν * A)| ≤ 2 * ν * R / β := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity))]
    exact (mul_le_of_le_one_left (by positivity) hfrac1).trans
      ((mul_le_mul_of_nonneg_left hA_le hν.le).trans_eq (by ring))
  have ht2 : |(1 - E) / β| ≤ 1 / β := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hβ_pos.le)]
    exact div_le_div_of_nonneg_right (by linarith) hβ_pos.le
  have ht3 : |(β * A - (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ))) * E| ≤
      (54 * R * ((N : ℝ) / R) ^ 3) / β := by
    rw [abs_mul, abs_of_pos hE_pos]
    have hmid_nn : 0 ≤ (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ)) := by positivity
    have hβA_nn : 0 ≤ β * A := by positivity
    have hdiff_abs : |β * A - (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ))| ≤ 2 * R :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |β * A - (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ))| * E
        ≤ (2 * R) * (27 * ((N : ℝ) / R) ^ 3 / β) :=
          mul_le_mul hdiff_abs hE_beta hE_pos.le (by positivity)
      _ = (54 * R * ((N : ℝ) / R) ^ 3) / β := by ring
  rw [Real.norm_eq_abs, hid]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have h1 : |(((N : ℝ) - 1) / (2 * (N : ℝ))) * (ν * A)| + |(1 - E) / β| +
      |(β * A - (((N : ℝ) + 1) * (R + ν * A)) / (2 * (N : ℝ))) * E| ≤
      2 * ν * R / β + 1 / β + (54 * R * ((N : ℝ) / R) ^ 3) / β := by linarith
  refine h1.trans_eq ?_
  dsimp [C]
  ring

end Papers.arxiv_2405_07752
