module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang, Shuqiang Zhu, "On the
   Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses",
   arXiv:2407.04702 (v1), https://arxiv.org/abs/2407.04702v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04702.Dihedral

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Strict Convexity on $\mathcal{K}_0$, Unique Minimizer $\theta_{\mathbf{m}}$, and Dihedral Criteria

Uniqueness and global strict minimality of the critical point $\theta_{\mathbf{m}} \in
\mathcal{K}_0$ of the $\alpha$-power-law potential on the unit circle, dihedral equivariance of
$\theta_{\mathbf{m}}$, and the negative-quadratic-form obstruction to centered co-circular central
configurations for `arXiv:2407.04702v1`.

## Main declarations

- `Papers.arxiv_2407_04702.existsUnique_crit_isCircleAngleOrder`,
  `Papers.arxiv_2407_04702.minAngleConfig`,
  `Papers.arxiv_2407_04702.minAngleConfig_isCircleAngleOrder`,
  `Papers.arxiv_2407_04702.minAngleConfig_deriv_eq_zero`,
  `Papers.arxiv_2407_04702.minAngleConfig_eq_of_deriv_eq_zero`,
  `Papers.arxiv_2407_04702.minAngleConfig_isMin`,
  `Papers.arxiv_2407_04702.minAngleConfig_strict_lt`,
  `Papers.arxiv_2407_04702.minAngleConfig_eq_of_isMin`,
  `Papers.arxiv_2407_04702.eq_minAngleConfig_of_isCenteredCocircularCC`:
  existence, uniqueness, and strict global minimality of $\theta_{\mathbf{m}}$ on $\mathcal{K}_0$
  (`lem:Cors`).
- `Papers.arxiv_2407_04702.dihedralAngle_minAngleConfig`,
  `Papers.arxiv_2407_04702.powerLawPotential_minAngleConfig_eq_dihedral`,
  `Papers.arxiv_2407_04702.powerLawPotential_dihedral_minAngleConfig_le`,
  `Papers.arxiv_2407_04702.powerLawPotential_minAngleConfig_le_dihedralMass`,
  `Papers.arxiv_2407_04702.dihedralAngle_minAngleConfig_eq_self`,
  `Papers.arxiv_2407_04702.isCenteredCocircularCC_dihedral_of_isCenteredCocircularCC`,
  `Papers.arxiv_2407_04702.dihedralAngle_eq_minAngleConfig_of_isCenteredCocircularCC`,
  `Papers.arxiv_2407_04702.powerLawPotential_le_dihedralMass_of_isCenteredCocircularCC`,
  `Papers.arxiv_2407_04702.dihedralAngle_eq_self_of_isCenteredCocircularCC`:
  dihedral equivariance and minimality properties (`lem:key0`).
- `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_of_potentialQuadForm_neg`,
  `Papers.arxiv_2407_04702.not_isCenteredCocircularCC_minAngleConfig_of_potentialQuadForm_neg`:
  quadratic-form obstruction (`lemma:key1`).

## Source correspondence

From `n+3_20241009.tex` (`arXiv:2407.04702v1`):
- Section `\label{sec:basic}` (L153–157): `\label{lem:Cors}`.
- Section `\label{sec:basic}` (L205–214): `\label{lem:key0}`.
- Section `\label{sec:basic}` (L221–225): `\label{lemma:key1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04702

open Dynamics PaperLib.Dynamics.NBodyGeometry
open scoped Real

/-! ### 1D chord potential kernel and strict convexity -/

section ChordKernel

private noncomputable def chordKernel (α t : ℝ) : ℝ :=
  (2 * Real.sin (t / 2)) ^ (-α)

private noncomputable def chordKernelDeriv (α t : ℝ) : ℝ :=
  -α * Real.cos (t / 2) * (2 * Real.sin (t / 2)) ^ (-α - 1)

private noncomputable def chordKernelDeriv2 (α t : ℝ) : ℝ :=
  α * (1 + α * Real.cos (t / 2) ^ 2) * (2 * Real.sin (t / 2)) ^ (-α - 2)

private lemma two_sin_half_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    0 < 2 * Real.sin (t / 2) :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))

private lemma hasDerivAt_two_sin_half (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * Real.sin (u / 2)) (Real.cos (t / 2)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have h2 := (h1.sin).const_mul 2
  convert h2 using 1
  ring

private lemma hasDerivAt_chordKernel (α : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    HasDerivAt (chordKernel α) (chordKernelDeriv α t) t := by
  have hpos := two_sin_half_pos ht
  have hd := (hasDerivAt_two_sin_half t).rpow_const (p := -α) (Or.inl hpos.ne')
  refine hd.congr_deriv ?_
  dsimp only [chordKernelDeriv]
  ring

private lemma hasDerivAt_chordKernelDeriv (α : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    HasDerivAt (chordKernelDeriv α) (chordKernelDeriv2 α t) t := by
  have hpos := two_sin_half_pos ht
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2)) (-(Real.sin (t / 2) / 2)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    convert h1.cos using 1
    ring
  have hrpow := (hasDerivAt_two_sin_half t).rpow_const (p := -α - 1) (Or.inl hpos.ne')
  have hprod := (hcos.const_mul (-α)).mul hrpow
  refine hprod.congr_deriv ?_
  have hpow : (2 * Real.sin (t / 2)) ^ (-α - 1) =
      (2 * Real.sin (t / 2)) * (2 * Real.sin (t / 2)) ^ (-α - 2) := by
    rw [show -α - 1 = 1 + (-α - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hsq := Real.sin_sq_add_cos_sq (t / 2)
  dsimp only [chordKernelDeriv2]
  rw [show -α - 1 - 1 = -α - 2 by ring, hpow]
  linear_combination α * (2 * Real.sin (t / 2)) ^ (-α - 2) * hsq

private lemma deriv2_chordKernel_pos {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    0 < (deriv^[2] (chordKernel α)) t := by
  have heq : deriv (chordKernel α) =ᶠ[nhds t] chordKernelDeriv α := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (hasDerivAt_chordKernel α hu).deriv
  have hd2 : HasDerivAt (deriv (chordKernel α)) (chordKernelDeriv2 α t) t :=
    (hasDerivAt_chordKernelDeriv α ht).congr_of_eventuallyEq heq
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
  have hpos := two_sin_half_pos ht
  have hfac : 0 < 1 + α * Real.cos (t / 2) ^ 2 := by positivity
  dsimp only [chordKernelDeriv2]
  exact mul_pos (mul_pos hα hfac) (Real.rpow_pos_of_pos hpos _)

private lemma continuousOn_chordKernel (α : ℝ) :
    ContinuousOn (chordKernel α) (Set.Ioo (0 : ℝ) (2 * π)) :=
  fun _ ht ↦ (hasDerivAt_chordKernel α ht).continuousAt.continuousWithinAt

private lemma strictConvexOn_chordKernel {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) (2 * π)) (chordKernel α) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) (continuousOn_chordKernel α)
    (fun _ ht ↦ deriv2_chordKernel_pos hα ht)

private lemma chordKernel_ge_rpow_left {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    t ^ (-α) ≤ chordKernel α t := by
  have hle : 2 * Real.sin (t / 2) ≤ t := by
    have := Real.sin_le (by linarith [ht.1] : 0 ≤ t / 2)
    linarith
  exact Real.rpow_le_rpow_of_nonpos (two_sin_half_pos ht) hle (by linarith)

private lemma chordKernel_ge_rpow_right {α : ℝ} (hα : 0 < α) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    (2 * π - t) ^ (-α) ≤ chordKernel α t := by
  have hle : 2 * Real.sin (t / 2) ≤ 2 * π - t := by
    have h1 : Real.sin (t / 2) = Real.sin (π - t / 2) := (Real.sin_pi_sub (t / 2)).symm
    have h2 := Real.sin_le (by linarith [ht.2] : 0 ≤ π - t / 2)
    linarith
  exact Real.rpow_le_rpow_of_nonpos (two_sin_half_pos ht) hle (by linarith)

private lemma chordKernelDeriv_eq_neg_alpha_sin {n : ℕ} {α : ℝ} {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) {a b : Fin n} (hab : a < b) :
    chordKernelDeriv α (θ b - θ a) =
      -α * Real.sin (θ b - θ a) / ‖circlePos θ b - circlePos θ a‖ ^ (α + 2) := by
  have ht : θ b - θ a ∈ Set.Ioo (0 : ℝ) (2 * π) :=
    ⟨hθ.sub_pos_of_lt hab, hθ.sub_lt_two_pi_of_lt hab⟩
  have hpos := two_sin_half_pos ht
  have hdist : ‖circlePos θ b - circlePos θ a‖ = 2 * Real.sin ((θ b - θ a) / 2) := by
    rw [norm_sub_rev, circlePos_dist_eq_two_sin hθ hab]
  have hsin : Real.sin (θ b - θ a) =
      2 * Real.sin ((θ b - θ a) / 2) * Real.cos ((θ b - θ a) / 2) := by
    have h := Real.sin_two_mul ((θ b - θ a) / 2)
    rw [show 2 * ((θ b - θ a) / 2) = θ b - θ a by ring] at h
    exact h
  dsimp only [chordKernelDeriv]
  rw [hdist, hsin]
  have hpow : (2 * Real.sin ((θ b - θ a) / 2)) ^ (-α - 1) =
      (2 * Real.sin ((θ b - θ a) / 2)) * (2 * Real.sin ((θ b - θ a) / 2)) ^ (-(α + 2)) := by
    rw [show -α - 1 = 1 + -(α + 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hpow, Real.rpow_neg hpos.le]
  have hne : (2 * Real.sin ((θ b - θ a) / 2)) ^ (α + 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hne]

end ChordKernel

/-! ### Directional derivative identity and vanishing sum of partial derivatives -/

section PartialDerivIdentity

private lemma sum_mul_deriv_powerLawPotential {n : ℕ} {α : ℝ} (m : Fin n → ℝ) {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) (w : Fin n → ℝ) :
    ∑ k : Fin n, w k *
        deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t))) (θ k) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        m p.1 * m p.2 * chordKernelDeriv α (θ p.2 - θ p.1) * (w p.2 - w p.1) := by
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let G : Fin n → Fin n → ℝ := fun k j ↦
    α * m k * m j * Real.sin (θ j - θ k) / ‖circlePos θ j - circlePos θ k‖ ^ (α + 2)
  have hG_anti : ∀ a b : Fin n, G b a = -G a b := fun a b ↦ by
    dsimp only [G]
    rw [show θ a - θ b = -(θ b - θ a) by ring, Real.sin_neg, norm_sub_rev]
    ring
  have hG_diag : ∀ k : Fin n, G k k = 0 := fun k ↦ by
    dsimp only [G]
    simp
  have hLHS : (∑ k : Fin n, w k *
        deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t))) (θ k)) =
      ∑ k : Fin n, ∑ j : Fin n, w k * G k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deriv_powerLawPotential_circlePos_update m hθ k, ← Finset.add_sum_erase _ _
      (Finset.mem_univ k), hG_diag k, mul_zero, zero_add, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [G]
    ring
  rw [hLHS]
  have hsplit : (∑ k : Fin n, ∑ j : Fin n, w k * G k j) =
      ∑ p ∈ pairs, (w p.1 * G p.1 p.2 + w p.2 * G p.2 p.1) := by
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    have hswap : (∑ p : Fin n × Fin n, if p.1 < p.2 then w p.2 * G p.2 p.1 else 0) =
        ∑ p : Fin n × Fin n, if p.2 < p.1 then w p.1 * G p.1 p.2 else 0 :=
      Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    have htrich : (∑ p : Fin n × Fin n,
        ((if p.1 < p.2 then w p.1 * G p.1 p.2 else 0) +
          if p.2 < p.1 then w p.1 * G p.1 p.2 else 0)) =
        ∑ p : Fin n × Fin n, w p.1 * G p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · simp [heq, hG_diag]
      · simp [hgt, lt_asymm hgt]
    rw [htrich, Fintype.sum_prod_type]
  rw [hsplit]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [hG_anti p.1 p.2, chordKernelDeriv_eq_neg_alpha_sin hθ hlt]
  dsimp only [G]
  ring

/-- Rotational invariance identity: for every ordered configuration $\theta \in \mathcal{K}_0$,
the partial derivatives of $U_\alpha(m, \theta)$ sum to zero. -/
theorem sum_deriv_powerLawPotential_eq_zero {n : ℕ} {α : ℝ} (m : Fin n → ℝ) {θ : Fin n → ℝ}
    (hθ : IsCircleAngleOrder θ) :
    ∑ k : Fin n,
      deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t))) (θ k) = 0 := by
  have h := sum_mul_deriv_powerLawPotential (α := α) m hθ (fun _ ↦ (1 : ℝ))
  simp only [one_mul, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact h

end PartialDerivIdentity

/-! ### Simplex reduction and proof of Lemma `lem:Cors` -/

section SimplexConvexity

private noncomputable def liftAngle {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc x (2 * π)

private def restrictAngle {d : ℕ} (θ : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ θ i.castSucc

private lemma liftAngle_castSucc {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    liftAngle x i.castSucc = x i :=
  @Fin.snoc_castSucc d (fun _ ↦ ℝ) (2 * π) x i

private lemma liftAngle_last {d : ℕ} (x : Fin d → ℝ) :
    liftAngle x (Fin.last d) = 2 * π :=
  @Fin.snoc_last d (fun _ ↦ ℝ) (2 * π) x

private lemma liftAngle_restrictAngle {d : ℕ} {θ : Fin (d + 1) → ℝ}
    (hlast : θ (Fin.last d) = 2 * π) :
    liftAngle (restrictAngle θ) = θ := by
  funext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [liftAngle_last, hlast]
  · rw [liftAngle_castSucc]; rfl

private lemma liftAngle_update {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    liftAngle (Function.update x i t) = Function.update (liftAngle x) i.castSucc t := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [liftAngle_last, Function.update_of_ne (Fin.castSucc_lt_last i).ne', liftAngle_last]
  · rw [liftAngle_castSucc]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_inj.mp h)
      simp [hji, hne, liftAngle_castSucc]

private lemma liftAngle_affine {d : ℕ} (x y : Fin d → ℝ) {a b : ℝ} (hab : a + b = 1)
    (k : Fin (d + 1)) :
    liftAngle (a • x + b • y) k = a * liftAngle x k + b * liftAngle y k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [liftAngle_last, liftAngle_last, liftAngle_last]
    linear_combination (2 * π) * hab.symm
  · rw [liftAngle_castSucc, liftAngle_castSucc, liftAngle_castSucc]
    rfl

private def openSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∀ i, x i < 2 * π) ∧ StrictMono x}

private lemma isCircleAngleOrder_liftAngle_iff {d : ℕ} (hd : 0 < d) {x : Fin d → ℝ} :
    IsCircleAngleOrder (liftAngle x) ↔ x ∈ openSimplex d := by
  rw [isCircleAngleOrder_iff]
  constructor
  · rintro ⟨_, h0, hsm, _⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have h0' : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) ≤ i.castSucc := Fin.zero_le _
      have hpos : 0 < liftAngle x i.castSucc :=
        lt_of_lt_of_le h0 (hsm.monotone h0')
      rwa [liftAngle_castSucc] at hpos
    · have hlt := hsm (Fin.castSucc_lt_last i)
      rwa [liftAngle_castSucc, liftAngle_last] at hlt
    · have hlt := hsm (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rwa [liftAngle_castSucc, liftAngle_castSucc] at hlt
  · rintro ⟨hpos, hlt2, hsm⟩
    refine ⟨Nat.succ_pos d, ?_, ?_, ?_⟩
    · have h0eq : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = (⟨0, hd⟩ : Fin d).castSucc := rfl
      rw [h0eq, liftAngle_castSucc]
      exact hpos ⟨0, hd⟩
    · intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · refine Fin.lastCases (fun hab ↦ absurd hab (lt_irrefl _)) (fun i _ ↦ ?_) a
        rw [liftAngle_castSucc, liftAngle_last]; exact hlt2 i
      · refine Fin.lastCases (fun hab ↦ absurd hab (not_lt.mpr (Fin.le_last _)))
          (fun i hab ↦ ?_) a
        rw [liftAngle_castSucc, liftAngle_castSucc]
        exact hsm (Fin.castSucc_lt_castSucc_iff.mp hab)
    · have hlast : (⟨d + 1 - 1, Nat.sub_lt (Nat.succ_pos d) one_pos⟩ : Fin (d + 1)) =
          Fin.last d := Fin.ext rfl
      rw [hlast, liftAngle_last]

private lemma restrictAngle_mem_openSimplex {d : ℕ} (hd : 0 < d) {θ : Fin (d + 1) → ℝ}
    (hθ : IsCircleAngleOrder θ) :
    restrictAngle θ ∈ openSimplex d := by
  have hlast : θ (Fin.last d) = 2 * π := by
    have heq : Fin.last d = ⟨d + 1 - 1, Nat.sub_lt hθ.n_pos one_pos⟩ := Fin.ext rfl
    rw [heq]; exact hθ.last_eq
  rw [← isCircleAngleOrder_liftAngle_iff hd, liftAngle_restrictAngle hlast]
  exact hθ

private lemma convex_openSimplex (d : ℕ) : Convex ℝ (openSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · change 0 < a * x i + b * y i
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hab
      rw [ha0, hab, zero_mul, zero_add, one_mul]
      exact hy.1 i
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hx.1 i, hy.1 i]
  · change a * x i + b * y i < 2 * π
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hab
      rw [ha0, hab, zero_mul, zero_add, one_mul]
      exact hy.2.1 i
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hpos_diff : 0 < a * (2 * π - x i) + b * (2 * π - y i) :=
        add_pos_of_pos_of_nonneg (mul_pos hapos (by linarith [hx.2.1 i]))
          (mul_nonneg hb (by linarith [hy.2.1 i]))
      have hsum2pi : a * (2 * π) + b * (2 * π) = 2 * π := by
        linear_combination (2 * π) * hab
      linarith
  · change a * x i + b * y i < a * x j + b * y j
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hab
      rw [ha0, hab, zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul]
      exact hy.2.2 hij
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hx.2.2 hij, hy.2.2 hij]

private lemma isOpen_openSimplex (d : ℕ) : IsOpen (openSimplex d) := by
  have h1 : IsOpen {x : Fin d → ℝ | ∀ i : Fin d, 0 < x i} := by
    have : {x : Fin d → ℝ | ∀ i : Fin d, 0 < x i} =
        ⋂ i ∈ (Finset.univ : Finset (Fin d)), {x : Fin d → ℝ | 0 < x i} := by
      ext x; simp
    rw [this]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {x : Fin d → ℝ | ∀ i : Fin d, x i < 2 * π} := by
    have : {x : Fin d → ℝ | ∀ i : Fin d, x i < 2 * π} =
        ⋂ i ∈ (Finset.univ : Finset (Fin d)), {x : Fin d → ℝ | x i < 2 * π} := by
      ext x; simp
    rw [this]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_lt (continuous_apply i) continuous_const
  have h3 : IsOpen {x : Fin d → ℝ | StrictMono x} := by
    have : {x : Fin d → ℝ | StrictMono x} =
        ⋂ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
          {x : Fin d → ℝ | x p.1 < x p.2} := by
      ext x; simp [StrictMono]
    rw [this]
    exact isOpen_biInter_finset fun p _ ↦
      isOpen_lt (continuous_apply p.1) (continuous_apply p.2)
  exact h1.inter (h2.inter h3)

private noncomputable def simplexPotential {d : ℕ} (α : ℝ) (m : Fin (d + 1) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  powerLawPotential α m (circlePos (liftAngle x))

private lemma simplexPotential_eq_sum {d : ℕ} (hd : 0 < d) (α : ℝ) (m : Fin (d + 1) → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ openSimplex d) :
    simplexPotential α m x =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
        m p.1 * m p.2 * chordKernel α (liftAngle x p.2 - liftAngle x p.1) := by
  have hθ : IsCircleAngleOrder (liftAngle x) := (isCircleAngleOrder_liftAngle_iff hd).mpr hx
  dsimp only [simplexPotential]
  rw [powerLawPotential_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [circlePos_dist_eq_two_sin hθ hlt, div_eq_mul_inv,
    ← Real.rpow_neg (two_sin_half_pos ⟨hθ.sub_pos_of_lt hlt, hθ.sub_lt_two_pi_of_lt hlt⟩).le]
  rfl

private lemma continuous_liftAngle_apply {d : ℕ} (k : Fin (d + 1)) :
    Continuous (fun x : Fin d → ℝ ↦ liftAngle x k) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [liftAngle_last]; exact continuous_const
  · simp only [liftAngle_castSucc]; exact continuous_apply i

private lemma continuousOn_simplexPotential {d : ℕ} (hd : 0 < d) (α : ℝ) (m : Fin (d + 1) → ℝ) :
    ContinuousOn (simplexPotential α m) (openSimplex d) := by
  have hsum_cont : ∀ s : Finset (Fin (d + 1) × Fin (d + 1)),
      (∀ p ∈ s, p.1 < p.2) →
      ContinuousOn (fun x ↦ ∑ p ∈ s, m p.1 * m p.2 *
        chordKernel α (liftAngle x p.2 - liftAngle x p.1)) (openSimplex d) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [continuousOn_const]
    | cons p s hps ih =>
      have hp : p.1 < p.2 := hs p (Finset.mem_cons_self _ _)
      have hterm : ContinuousOn (fun x ↦ m p.1 * m p.2 *
          chordKernel α (liftAngle x p.2 - liftAngle x p.1)) (openSimplex d) := by
        refine ContinuousOn.mul continuousOn_const ?_
        refine (continuousOn_chordKernel α).comp
          ((continuous_liftAngle_apply p.2).sub (continuous_liftAngle_apply p.1)).continuousOn ?_
        intro x hx
        have hθ := (isCircleAngleOrder_liftAngle_iff hd).mpr hx
        exact ⟨hθ.sub_pos_of_lt hp, hθ.sub_lt_two_pi_of_lt hp⟩
      exact (hterm.add (ih fun q hq ↦ hs q (Finset.mem_cons_of_mem hq))).congr
        (fun x _ ↦ by simp [Finset.sum_insert hps])
  refine ContinuousOn.congr (f := fun x ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
        m p.1 * m p.2 * chordKernel α (liftAngle x p.2 - liftAngle x p.1)) ?_ ?_
  · exact hsum_cont _ fun p hp ↦ (Finset.mem_filter.mp hp).2
  · intro x hx
    exact simplexPotential_eq_sum hd α m hx

private lemma strictConvexOn_simplexPotential {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    {m : Fin (d + 1) → ℝ} (hm : ∀ k, 0 < m k) :
    StrictConvexOn ℝ (openSimplex d) (simplexPotential α m) := by
  refine ⟨convex_openSimplex d, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hcomb : a • x + b • y ∈ openSimplex d :=
    convex_openSimplex d hx hy ha.le hb.le hab
  have hθx := (isCircleAngleOrder_liftAngle_iff hd).mpr hx
  have hθy := (isCircleAngleOrder_liftAngle_iff hd).mpr hy
  simp only [smul_eq_mul]
  rw [simplexPotential_eq_sum hd α m hcomb, simplexPotential_eq_sum hd α m hx,
    simplexPotential_eq_sum hd α m hy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsc := strictConvexOn_chordKernel hα
  have hc := hsc.convexOn
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  refine Finset.sum_lt_sum (fun p hp ↦ ?_) ?_
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hux : liftAngle x p.2 - liftAngle x p.1 ∈ Set.Ioo (0 : ℝ) (2 * π) :=
      ⟨hθx.sub_pos_of_lt hlt, hθx.sub_lt_two_pi_of_lt hlt⟩
    have huy : liftAngle y p.2 - liftAngle y p.1 ∈ Set.Ioo (0 : ℝ) (2 * π) :=
      ⟨hθy.sub_pos_of_lt hlt, hθy.sub_lt_two_pi_of_lt hlt⟩
    have haff : liftAngle (a • x + b • y) p.2 - liftAngle (a • x + b • y) p.1 =
        a * (liftAngle x p.2 - liftAngle x p.1) + b * (liftAngle y p.2 - liftAngle y p.1) := by
      rw [liftAngle_affine x y hab p.2, liftAngle_affine x y hab p.1]; ring
    rw [haff]
    have hineq := hc.2 hux huy ha.le hb.le hab
    simp only [smul_eq_mul] at hineq
    have hmpos : 0 < m p.1 * m p.2 := mul_pos (hm p.1) (hm p.2)
    nlinarith
  · refine ⟨(i₀.castSucc, Fin.last d), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.castSucc_lt_last _
    · have hlt : i₀.castSucc < Fin.last d := Fin.castSucc_lt_last i₀
      have hux : liftAngle x (Fin.last d) - liftAngle x i₀.castSucc ∈ Set.Ioo (0 : ℝ) (2 * π) :=
        ⟨hθx.sub_pos_of_lt hlt, hθx.sub_lt_two_pi_of_lt hlt⟩
      have huy : liftAngle y (Fin.last d) - liftAngle y i₀.castSucc ∈ Set.Ioo (0 : ℝ) (2 * π) :=
        ⟨hθy.sub_pos_of_lt hlt, hθy.sub_lt_two_pi_of_lt hlt⟩
      have hne : liftAngle x (Fin.last d) - liftAngle x i₀.castSucc ≠
          liftAngle y (Fin.last d) - liftAngle y i₀.castSucc := by
        rw [liftAngle_last, liftAngle_last, liftAngle_castSucc, liftAngle_castSucc]
        intro h; exact hi₀ (by linarith)
      have haff : liftAngle (a • x + b • y) (Fin.last d) -
            liftAngle (a • x + b • y) i₀.castSucc =
          a * (liftAngle x (Fin.last d) - liftAngle x i₀.castSucc) +
            b * (liftAngle y (Fin.last d) - liftAngle y i₀.castSucc) := by
        rw [liftAngle_affine x y hab (Fin.last d), liftAngle_affine x y hab i₀.castSucc]; ring
      rw [haff]
      have hineq := hsc.2 hux huy hne ha hb hab
      simp only [smul_eq_mul] at hineq
      have hmpos : 0 < m i₀.castSucc * m (Fin.last d) := mul_pos (hm _) (hm _)
      nlinarith

private lemma exists_global_min_openSimplex {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    {m : Fin (d + 1) → ℝ} (hm : ∀ k, 0 < m k) :
    ∃ xstar ∈ openSimplex d, ∀ x ∈ openSimplex d,
      simplexPotential α m xstar ≤ simplexPotential α m x := by
  let x0 : Fin d → ℝ := restrictAngle (regularAngle (d + 1))
  have hx0 : x0 ∈ openSimplex d :=
    restrictAngle_mem_openSimplex hd (regularAngle_isCircleAngleOrder (Nat.succ_pos d))
  let M : ℝ := simplexPotential α m x0
  let mMin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hm k
  have hmMin_le : ∀ k : Fin (d + 1), mMin ≤ m k := fun k ↦ Finset.inf'_le m (Finset.mem_univ k)
  have hterm_nonneg : ∀ x ∈ openSimplex d,
      ∀ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
        0 ≤ m p.1 * m p.2 * chordKernel α (liftAngle x p.2 - liftAngle x p.1) := by
    intro x hx p hp
    have hθ := (isCircleAngleOrder_liftAngle_iff hd).mpr hx
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hpos := two_sin_half_pos ⟨hθ.sub_pos_of_lt hlt, hθ.sub_lt_two_pi_of_lt hlt⟩
    exact mul_nonneg (mul_pos (hm p.1) (hm p.2)).le (Real.rpow_pos_of_pos hpos _).le
  have hM_pos : 0 < M := by
    dsimp only [M]
    rw [simplexPotential_eq_sum hd α m hx0]
    have hmem : ((⟨0, hd⟩ : Fin d).castSucc, Fin.last d) ∈
        Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.castSucc_lt_last _
    have hle := Finset.single_le_sum (hterm_nonneg x0 hx0) hmem
    have hθ0 := (isCircleAngleOrder_liftAngle_iff hd).mpr hx0
    have hpos := two_sin_half_pos
      ⟨hθ0.sub_pos_of_lt (Fin.castSucc_lt_last ⟨0, hd⟩),
        hθ0.sub_lt_two_pi_of_lt (Fin.castSucc_lt_last ⟨0, hd⟩)⟩
    have hterm_pos : 0 < m (⟨0, hd⟩ : Fin d).castSucc * m (Fin.last d) *
        chordKernel α (liftAngle x0 (Fin.last d) - liftAngle x0 (⟨0, hd⟩ : Fin d).castSucc) :=
      mul_pos (mul_pos (hm _) (hm _)) (Real.rpow_pos_of_pos hpos _)
    linarith
  let c : ℝ := M / mMin ^ 2
  have hc_pos : 0 < c := div_pos hM_pos (sq_pos_of_pos hmMin_pos)
  let δ : ℝ := c ^ (-1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hc_pos _
  have hbound : ∀ {t : ℝ}, 0 < t → t ^ (-α) ≤ c → δ ≤ t := by
    intro t ht hle
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht (-α)) hle
      (by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le : -1 / α ≤ 0)
    rw [← Real.rpow_mul ht.le, show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
      Real.rpow_one] at h1
    exact h1
  let K : Set (Fin d → ℝ) :=
    {x | (∀ i, δ ≤ x i) ∧ (∀ i, x i ≤ 2 * π - δ) ∧ (∀ i j, i < j → δ ≤ x j - x i)}
  have hsublevel : ∀ x ∈ openSimplex d, simplexPotential α m x ≤ M → x ∈ K := by
    intro x hx hleM
    have hθ := (isCircleAngleOrder_liftAngle_iff hd).mpr hx
    have hpair_le : ∀ {a b : Fin (d + 1)}, a < b →
        chordKernel α (liftAngle x b - liftAngle x a) ≤ c := by
      intro a b hab
      have hmem : (a, b) ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2) := by
        simp [hab]
      have hsingle := Finset.single_le_sum (hterm_nonneg x hx) hmem
      rw [← simplexPotential_eq_sum hd α m hx] at hsingle
      have hmle : mMin ^ 2 ≤ m a * m b := by
        rw [sq]; exact mul_le_mul (hmMin_le a) (hmMin_le b) hmMin_pos.le (hm a).le
      have hkpos : 0 < chordKernel α (liftAngle x b - liftAngle x a) :=
        Real.rpow_pos_of_pos
          (two_sin_half_pos ⟨hθ.sub_pos_of_lt hab, hθ.sub_lt_two_pi_of_lt hab⟩) _
      have hmul : mMin ^ 2 * chordKernel α (liftAngle x b - liftAngle x a) ≤ M :=
        le_trans (mul_le_mul_of_nonneg_right hmle hkpos.le) (hsingle.trans hleM)
      exact (le_div_iff₀ (sq_pos_of_pos hmMin_pos)).mpr (by linarith)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have h1 := hpair_le (Fin.castSucc_lt_last i)
      rw [liftAngle_last, liftAngle_castSucc] at h1
      have h2 := chordKernel_ge_rpow_right hα (t := 2 * π - x i)
        ⟨by linarith [hx.2.1 i], by linarith [hx.1 i]⟩
      rw [show 2 * π - (2 * π - x i) = x i by ring] at h2
      exact hbound (hx.1 i) (h2.trans h1)
    · have h1 := hpair_le (Fin.castSucc_lt_last i)
      rw [liftAngle_last, liftAngle_castSucc] at h1
      have h2 := chordKernel_ge_rpow_left hα (t := 2 * π - x i)
        ⟨by linarith [hx.2.1 i], by linarith [hx.1 i]⟩
      have h3 := hbound (by linarith [hx.2.1 i]) (h2.trans h1)
      linarith
    · have h1 := hpair_le (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rw [liftAngle_castSucc, liftAngle_castSucc] at h1
      have h2 := chordKernel_ge_rpow_left hα (t := x j - x i)
        ⟨sub_pos.mpr (hx.2.2 hij), by linarith [hx.1 i, hx.2.1 j]⟩
      exact hbound (sub_pos.mpr (hx.2.2 hij)) (h2.trans h1)
  have hK_sub : K ⊆ openSimplex d := fun x hx ↦
    ⟨fun i ↦ lt_of_lt_of_le hδ_pos (hx.1 i),
     fun i ↦ by linarith [hx.2.1 i],
     fun i j hij ↦ by linarith [hx.2.2 i j hij]⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {x : Fin d → ℝ | ∀ i : Fin d, δ ≤ x i} := by
      have : {x : Fin d → ℝ | ∀ i : Fin d, δ ≤ x i} =
          ⋂ i ∈ (Finset.univ : Finset (Fin d)), {x : Fin d → ℝ | δ ≤ x i} := by ext x; simp
      rw [this]
      exact isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin d → ℝ | ∀ i : Fin d, x i ≤ 2 * π - δ} := by
      have : {x : Fin d → ℝ | ∀ i : Fin d, x i ≤ 2 * π - δ} =
          ⋂ i ∈ (Finset.univ : Finset (Fin d)), {x : Fin d → ℝ | x i ≤ 2 * π - δ} := by
        ext x; simp
      rw [this]
      exact isClosed_biInter fun i _ ↦ isClosed_le (continuous_apply i) continuous_const
    have h3 : IsClosed {x : Fin d → ℝ | ∀ i j : Fin d, i < j → δ ≤ x j - x i} := by
      have : {x : Fin d → ℝ | ∀ i j : Fin d, i < j → δ ≤ x j - x i} =
          ⋂ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
            {x : Fin d → ℝ | δ ≤ x p.2 - x p.1} := by ext x; simp
      rw [this]
      exact isClosed_biInter fun p _ ↦
        isClosed_le continuous_const ((continuous_apply p.2).sub (continuous_apply p.1))
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := δ) (b := 2 * π - δ)) hK_closed ?_
    intro x hx i _
    exact ⟨hx.1 i, hx.2.1 i⟩
  have hx0_K : x0 ∈ K := hsublevel x0 hx0 le_rfl
  obtain ⟨xstar, hxstar_K, hxstar_min⟩ :=
    hK_compact.exists_isMinOn ⟨x0, hx0_K⟩
      ((continuousOn_simplexPotential hd α m).mono hK_sub)
  refine ⟨xstar, hK_sub hxstar_K, fun x hx ↦ ?_⟩
  by_cases hle : simplexPotential α m x ≤ M
  · exact hxstar_min (hsublevel x hx hle)
  · exact (hxstar_min hx0_K).trans (le_of_not_ge hle)

private lemma simplexPotential_strict_lt_of_isMin {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    {m : Fin (d + 1) → ℝ} (hm : ∀ k, 0 < m k) {xstar : Fin d → ℝ}
    (hxstar : xstar ∈ openSimplex d)
    (hmin : ∀ x ∈ openSimplex d, simplexPotential α m xstar ≤ simplexPotential α m x)
    {x : Fin d → ℝ} (hx : x ∈ openSimplex d) (hne : x ≠ xstar) :
    simplexPotential α m xstar < simplexPotential α m x := by
  have hsc := strictConvexOn_simplexPotential hd hα hm
  have hmid_mem : (1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • x ∈ openSimplex d :=
    convex_openSimplex d hxstar hx (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 hxstar hx hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle := hmin _ hmid_mem
  linarith

private lemma deriv_eq_zero_of_isMin_openSimplex {d : ℕ} (hd : 0 < d) {α : ℝ}
    {m : Fin (d + 1) → ℝ} {xstar : Fin d → ℝ} (hxstar : xstar ∈ openSimplex d)
    (hmin : ∀ x ∈ openSimplex d, simplexPotential α m xstar ≤ simplexPotential α m x)
    (k : Fin (d + 1)) :
    deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update (liftAngle xstar) k t)))
      (liftAngle xstar k) = 0 := by
  have hinit : ∀ i : Fin d,
      deriv (fun t ↦ powerLawPotential α m
          (circlePos (Function.update (liftAngle xstar) i.castSucc t)))
        (liftAngle xstar i.castSucc) = 0 := by
    intro i
    have hcont : Continuous (fun t : ℝ ↦ Function.update xstar i t) :=
      continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using continuous_id'
        · simpa [hji] using continuous_const
    have hmem : Function.update xstar i (xstar i) ∈ openSimplex d := by
      simpa using hxstar
    have hev : ∀ᶠ t in nhds (xstar i), Function.update xstar i t ∈ openSimplex d :=
      hcont.continuousAt.preimage_mem_nhds ((isOpen_openSimplex d).mem_nhds hmem)
    have hloc : IsLocalMin
        (fun t ↦ powerLawPotential α m
          (circlePos (Function.update (liftAngle xstar) i.castSucc t)))
        (liftAngle xstar i.castSucc) := by
      rw [liftAngle_castSucc]
      filter_upwards [hev] with t ht
      change powerLawPotential α m
          (circlePos (Function.update (liftAngle xstar) i.castSucc (xstar i))) ≤
        powerLawPotential α m (circlePos (Function.update (liftAngle xstar) i.castSucc t))
      rw [← liftAngle_update, ← liftAngle_update, Function.update_eq_self]
      exact hmin _ ht
    exact hloc.deriv_eq_zero
  refine Fin.lastCases ?_ hinit k
  have hsum := sum_deriv_powerLawPotential_eq_zero (α := α) m
    ((isCircleAngleOrder_liftAngle_iff hd).mpr hxstar)
  rw [Fin.sum_univ_castSucc] at hsum
  have hzero : (∑ i : Fin d,
      deriv (fun t ↦ powerLawPotential α m
          (circlePos (Function.update (liftAngle xstar) i.castSucc t)))
        (liftAngle xstar i.castSucc)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hinit i
  linarith

private lemma eq_of_deriv_eq_zero_openSimplex {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    {m : Fin (d + 1) → ℝ} (hm : ∀ k, 0 < m k) {xstar x : Fin d → ℝ}
    (hxstar : xstar ∈ openSimplex d)
    (hmin : ∀ y ∈ openSimplex d, simplexPotential α m xstar ≤ simplexPotential α m y)
    (hx : x ∈ openSimplex d)
    (hder : ∀ k : Fin (d + 1),
      deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update (liftAngle x) k t)))
        (liftAngle x k) = 0) :
    x = xstar := by
  by_contra hne
  let g : ℝ → ℝ := fun s ↦ simplexPotential α m ((1 - s) • x + s • xstar)
  have hcont_line : Continuous (fun s : ℝ ↦ (1 - s) • x + s • xstar) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmem0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • xstar ∈ openSimplex d := by simpa using hx
  have hev : ∀ᶠ s in nhds (0 : ℝ), (1 - s) • x + s • xstar ∈ openSimplex d :=
    hcont_line.continuousAt.preimage_mem_nhds ((isOpen_openSimplex d).mem_nhds hmem0)
  have hθx := (isCircleAngleOrder_liftAngle_iff hd).mpr hx
  let w : Fin (d + 1) → ℝ := fun k ↦ liftAngle xstar k - liftAngle x k
  have hg_ev : g =ᶠ[nhds (0 : ℝ)] fun s ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
        m p.1 * m p.2 *
          chordKernel α ((liftAngle x p.2 - liftAngle x p.1) + s * (w p.2 - w p.1)) := by
    filter_upwards [hev] with s hs
    dsimp only [g]
    rw [simplexPotential_eq_sum hd α m hs]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have haff : liftAngle ((1 - s) • x + s • xstar) p.2 -
          liftAngle ((1 - s) • x + s • xstar) p.1 =
        (liftAngle x p.2 - liftAngle x p.1) + s * (w p.2 - w p.1) := by
      rw [liftAngle_affine x xstar (by ring) p.2, liftAngle_affine x xstar (by ring) p.1]
      dsimp only [w]
      ring
    rw [haff]
  have hd_sum : HasDerivAt (fun s : ℝ ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
        m p.1 * m p.2 *
          chordKernel α ((liftAngle x p.2 - liftAngle x p.1) + s * (w p.2 - w p.1)))
      (∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
        m p.1 * m p.2 * chordKernelDeriv α (liftAngle x p.2 - liftAngle x p.1) *
          (w p.2 - w p.1)) 0 := by
    refine HasDerivAt.fun_sum fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have ht : liftAngle x p.2 - liftAngle x p.1 ∈ Set.Ioo (0 : ℝ) (2 * π) :=
      ⟨hθx.sub_pos_of_lt hlt, hθx.sub_lt_two_pi_of_lt hlt⟩
    have hlin : HasDerivAt
        (fun s : ℝ ↦ (liftAngle x p.2 - liftAngle x p.1) + s * (w p.2 - w p.1))
        (w p.2 - w p.1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (w p.2 - w p.1)).const_add
        (liftAngle x p.2 - liftAngle x p.1)
      simpa using h1
    have ht0 : (liftAngle x p.2 - liftAngle x p.1) + 0 * (w p.2 - w p.1) ∈
        Set.Ioo (0 : ℝ) (2 * π) := by simpa using ht
    have hcomp := (hasDerivAt_chordKernel α ht0).comp (0 : ℝ) hlin
    have hmul := hcomp.const_mul (m p.1 * m p.2)
    refine hmul.congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
  have hderiv_zero : (∑ p ∈ Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) ↦ p.1 < p.2),
      m p.1 * m p.2 * chordKernelDeriv α (liftAngle x p.2 - liftAngle x p.1) *
        (w p.2 - w p.1)) = 0 := by
    rw [← sum_mul_deriv_powerLawPotential m hθx w]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hder k, mul_zero]
  rw [hderiv_zero] at hd_sum
  have hg_deriv : HasDerivAt g 0 0 := hd_sum.congr_of_eventuallyEq hg_ev
  have htend_compl : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ * (g s - g 0))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero).mp hg_deriv
    simpa [smul_eq_mul, zero_add] using h
  have htend_Ioo : Filter.Tendsto (fun s : ℝ ↦ s⁻¹ * (g s - g 0))
      (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1)) (nhds 0) :=
    htend_compl.mono_left (nhdsWithin_mono 0 fun s hs ↦ ne_of_gt hs.1)
  have hsc := (strictConvexOn_simplexPotential hd hα hm).convexOn
  have hslope_le : ∀ᶠ s in nhdsWithin 0 (Set.Ioo (0 : ℝ) 1),
      s⁻¹ * (g s - g 0) ≤ g 1 - g 0 := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hs_pos : 0 < s := hs.1
    have h1s_nonneg : 0 ≤ 1 - s := by linarith [hs.2]
    have hconv := hsc.2 hx hxstar h1s_nonneg hs_pos.le (by ring)
    simp only [smul_eq_mul] at hconv
    have hg0 : g 0 = simplexPotential α m x := by simp [g]
    have hg1 : g 1 = simplexPotential α m xstar := by simp [g]
    have hdiff : g s - g 0 ≤ s * (g 1 - g 0) := by
      change simplexPotential α m ((1 - s) • x + s • xstar) - g 0 ≤ s * (g 1 - g 0)
      rw [hg0, hg1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul] at hmul
  have h0_le : 0 ≤ g 1 - g 0 := by
    have : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    exact le_of_tendsto htend_Ioo hslope_le
  have hg_lt : g 1 < g 0 := by
    have hg0 : g 0 = simplexPotential α m x := by simp [g]
    have hg1 : g 1 = simplexPotential α m xstar := by simp [g]
    rw [hg0, hg1]
    exact simplexPotential_strict_lt_of_isMin hd hα hm hxstar hmin hx hne
  linarith

private lemma eq_of_isCircleAngleOrder_one {θ₁ θ₂ : Fin 1 → ℝ}
    (h₁ : IsCircleAngleOrder θ₁) (h₂ : IsCircleAngleOrder θ₂) : θ₁ = θ₂ := by
  funext i
  have hi : i = ⟨1 - 1, Nat.sub_lt h₁.n_pos one_pos⟩ := Subsingleton.elim _ _
  rw [hi, h₁.last_eq, h₂.last_eq]

/-- **Cors–Hall–Roberts uniqueness lemma (`lem:Cors`)**: for every $n \ge 1$, $\alpha > 0$, and
positive mass vector $m$, there exists a unique ordered configuration $\theta \in \mathcal{K}_0$
at which all partial derivatives $\partial_{\theta_k} U_\alpha(m, \theta)$ vanish. -/
theorem existsUnique_crit_isCircleAngleOrder {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) :
    ∃! θ : Fin n → ℝ, IsCircleAngleOrder θ ∧
      ∀ k, deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t)))
        (θ k) = 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨regularAngle 1, ⟨regularAngle_isCircleAngleOrder one_pos, fun k ↦ ?_⟩, ?_⟩
    · rw [deriv_powerLawPotential_circlePos_update m (regularAngle_isCircleAngleOrder one_pos) k]
      have hempty : (Finset.univ : Finset (Fin 1)).erase k = ∅ := by
        ext j; simp [Subsingleton.elim j k]
      rw [hempty, Finset.sum_empty, mul_zero]
    · rintro θ ⟨hθ, _⟩
      exact eq_of_isCircleAngleOrder_one hθ (regularAngle_isCircleAngleOrder one_pos)
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    have hd : 0 < d := by omega
    obtain ⟨xstar, hxstar, hmin⟩ := exists_global_min_openSimplex hd hα hm
    refine ⟨liftAngle xstar, ⟨(isCircleAngleOrder_liftAngle_iff hd).mpr hxstar,
      deriv_eq_zero_of_isMin_openSimplex hd hxstar hmin⟩, ?_⟩
    rintro θ ⟨hθ, hder⟩
    have hlast : θ (Fin.last d) = 2 * π := by
      have heq : Fin.last d = ⟨d + 1 - 1, Nat.sub_lt hθ.n_pos one_pos⟩ := Fin.ext rfl
      rw [heq]; exact hθ.last_eq
    have hx : restrictAngle θ ∈ openSimplex d := restrictAngle_mem_openSimplex hd hθ
    have hθ_eq : liftAngle (restrictAngle θ) = θ := liftAngle_restrictAngle hlast
    have hxeq := eq_of_deriv_eq_zero_openSimplex hd hα hm hxstar hmin hx
      (by rwa [hθ_eq])
    rw [← hθ_eq, hxeq]

/-- The unique critical point and global minimizer $\theta_{\mathbf{m}} \in \mathcal{K}_0$ of
$U_\alpha(m, \cdot)$ on $\mathcal{K}_0$ (defaulting to `regularAngle n` outside the positive
parameter regime). -/
noncomputable def minAngleConfig {n : ℕ} (_hn : 0 < n) (α : ℝ) (m : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ θ : Fin n → ℝ, IsCircleAngleOrder θ ∧
      ∀ k, deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t))) (θ k) = 0
    then h.choose else regularAngle n

/-- `minAngleConfig hn α m` always lies in $\mathcal{K}_0$. -/
theorem minAngleConfig_isCircleAngleOrder {n : ℕ} (hn : 0 < n) (α : ℝ) (m : Fin n → ℝ) :
    IsCircleAngleOrder (minAngleConfig hn α m) := by
  classical
  dsimp only [minAngleConfig]
  split_ifs with h
  · exact h.choose_spec.1
  · exact regularAngle_isCircleAngleOrder hn

/-- For $\alpha > 0$ and positive masses $m$, every partial derivative
$\partial_{\theta_k} U_\alpha(m, \theta_{\mathbf{m}})$ vanishes. -/
theorem minAngleConfig_deriv_eq_zero {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (k : Fin n) :
    deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update (minAngleConfig hn α m) k t)))
      (minAngleConfig hn α m k) = 0 := by
  classical
  have hex : ∃ θ : Fin n → ℝ, IsCircleAngleOrder θ ∧
      ∀ j, deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ j t))) (θ j) = 0 :=
    (existsUnique_crit_isCircleAngleOrder hn hα hm).exists
  dsimp only [minAngleConfig]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2 k

/-- Uniqueness of critical points in $\mathcal{K}_0$: any $\theta \in \mathcal{K}_0$ with
vanishing partial derivatives equals `minAngleConfig hn α m`. -/
theorem minAngleConfig_eq_of_deriv_eq_zero {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (hder : ∀ k, deriv (fun t ↦ powerLawPotential α m (circlePos (Function.update θ k t)))
      (θ k) = 0) :
    minAngleConfig hn α m = θ :=
  (existsUnique_crit_isCircleAngleOrder hn hα hm).unique
    ⟨minAngleConfig_isCircleAngleOrder hn α m, minAngleConfig_deriv_eq_zero hn hα hm⟩
    ⟨hθ, hder⟩

/-- Strict global minimality of `minAngleConfig hn α m` over $\mathcal{K}_0$. -/
theorem minAngleConfig_strict_lt {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (hne : θ ≠ minAngleConfig hn α m) :
    powerLawPotential α m (circlePos (minAngleConfig hn α m)) <
      powerLawPotential α m (circlePos θ) := by
  by_cases hn1 : n = 1
  · subst hn1
    exact absurd (eq_of_isCircleAngleOrder_one hθ (minAngleConfig_isCircleAngleOrder one_pos α m))
      hne
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    have hd : 0 < d := by omega
    obtain ⟨xstar, hxstar, hmin⟩ := exists_global_min_openSimplex hd hα hm
    have heq_star : minAngleConfig (Nat.succ_pos d) α m = liftAngle xstar :=
      minAngleConfig_eq_of_deriv_eq_zero (Nat.succ_pos d) hα hm
        ((isCircleAngleOrder_liftAngle_iff hd).mpr hxstar)
        (deriv_eq_zero_of_isMin_openSimplex hd hxstar hmin)
    have hlast : θ (Fin.last d) = 2 * π := by
      have heq : Fin.last d = ⟨d + 1 - 1, Nat.sub_lt hθ.n_pos one_pos⟩ := Fin.ext rfl
      rw [heq]; exact hθ.last_eq
    have hx : restrictAngle θ ∈ openSimplex d := restrictAngle_mem_openSimplex hd hθ
    have hθ_eq : liftAngle (restrictAngle θ) = θ := liftAngle_restrictAngle hlast
    have hxne : restrictAngle θ ≠ xstar := by
      intro h; apply hne; rw [← hθ_eq, h, heq_star]
    rw [heq_star, ← hθ_eq]
    exact simplexPotential_strict_lt_of_isMin hd hα hm hxstar hmin hx hxne

/-- Global minimality of `minAngleConfig hn α m` over $\mathcal{K}_0$. -/
theorem minAngleConfig_isMin {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ) :
    powerLawPotential α m (circlePos (minAngleConfig hn α m)) ≤
      powerLawPotential α m (circlePos θ) := by
  by_cases h : θ = minAngleConfig hn α m
  · rw [h]
  · exact (minAngleConfig_strict_lt hn hα hm hθ h).le

/-- Uniqueness of global minimizers in $\mathcal{K}_0$: any minimizer of $U_\alpha(m, \cdot)$
over $\mathcal{K}_0$ equals `minAngleConfig hn α m`. -/
theorem minAngleConfig_eq_of_isMin {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : IsCircleAngleOrder θ)
    (hmin : ∀ θ', IsCircleAngleOrder θ' →
      powerLawPotential α m (circlePos θ) ≤ powerLawPotential α m (circlePos θ')) :
    minAngleConfig hn α m = θ := by
  by_contra hne
  have hlt := minAngleConfig_strict_lt hn hα hm hθ (Ne.symm hne)
  have hle := hmin (minAngleConfig hn α m) (minAngleConfig_isCircleAngleOrder hn α m)
  linarith

/-- Every centered co-circular central configuration $(m, \theta) \in \mathcal{CC}_0$ has angle
vector $\theta = \theta_{\mathbf{m}}$. -/
theorem eq_minAngleConfig_of_isCenteredCocircularCC {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ}
    (hcc : IsCenteredCocircularCC α m θ) :
    θ = minAngleConfig hn α m := by
  have hθ : IsCircleAngleOrder θ := (isCenteredCocircularCC_iff.mp hcc).1
  by_cases hn1 : n = 1
  · subst hn1
    exact eq_of_isCircleAngleOrder_one hθ (minAngleConfig_isCircleAngleOrder one_pos α m)
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨_, hder, _⟩ := (isCenteredCocircularCC_iff_deriv_and_radialSum hn2 hα hm).mp hcc
    exact (minAngleConfig_eq_of_deriv_eq_zero hn hα hm hθ hder).symm

end SimplexConvexity

/-! ### Dihedral equivariance (`lem:key0`) and quadratic-form obstruction (`lemma:key1`) -/

section DihedralMinimizer

private lemma dihedralMass_pos {n : ℕ} [NeZero n] {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (g : DihedralGroup n) (k : Fin n) : 0 < dihedralMass g m k := by
  rw [dihedralMass_def, Function.comp_apply]
  exact hm _

/-- Dihedral equivariance of the unique minimizer: $\hat{g}\,\theta_{\mathbf{m}} =
\theta_{g\mathbf{m}}$ for every $g \in D_n$. -/
theorem dihedralAngle_minAngleConfig {n : ℕ} [NeZero n] (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n) :
    dihedralAngle hn g (minAngleConfig hn α m) = minAngleConfig hn α (dihedralMass g m) := by
  have hθ0 := minAngleConfig_isCircleAngleOrder hn α m
  have hgθ0 := dihedralAngle_isCircleAngleOrder hθ0 g
  refine (minAngleConfig_eq_of_isMin hn hα (dihedralMass_pos hm g) hgθ0 fun θ' hθ' ↦ ?_).symm
  have hinv := dihedralAngle_isCircleAngleOrder hθ' g⁻¹
  calc powerLawPotential α (dihedralMass g m)
        (circlePos (dihedralAngle hn g (minAngleConfig hn α m)))
      = powerLawPotential α m (circlePos (minAngleConfig hn α m)) :=
        powerLawPotential_dihedral α m hθ0 g
    _ ≤ powerLawPotential α m (circlePos (dihedralAngle hn g⁻¹ θ')) :=
        minAngleConfig_isMin hn hα hm hinv
    _ = powerLawPotential α (dihedralMass g m)
          (circlePos (dihedralAngle hn g (dihedralAngle hn g⁻¹ θ'))) :=
        (powerLawPotential_dihedral α m hinv g).symm
    _ = powerLawPotential α (dihedralMass g m) (circlePos θ') := by
        rw [dihedralAngle_inv_right hθ' g]

/-- Part (1) of `lem:key0`: $D_n$-invariance of $\mathcal{CC}_0$. -/
theorem isCenteredCocircularCC_dihedral_of_isCenteredCocircularCC {n : ℕ} [NeZero n] (hn : 0 < n)
    {α : ℝ} {m : Fin n → ℝ} {θ : Fin n → ℝ} (hcc : IsCenteredCocircularCC α m θ)
    (g : DihedralGroup n) :
    IsCenteredCocircularCC α (dihedralMass g m) (dihedralAngle hn g θ) :=
  (isCenteredCocircularCC_dihedral_iff (isCenteredCocircularCC_iff.mp hcc).1 g).mpr hcc

/-- Part (2a) of `lem:key0`: $U_\alpha(m, \theta_{\mathbf{m}}) =
U_\alpha(g \cdot m, \hat{g}\,\theta_{\mathbf{m}})$. -/
theorem powerLawPotential_minAngleConfig_eq_dihedral {n : ℕ} [NeZero n] (hn : 0 < n) (α : ℝ)
    (m : Fin n → ℝ) (g : DihedralGroup n) :
    powerLawPotential α m (circlePos (minAngleConfig hn α m)) =
      powerLawPotential α (dihedralMass g m)
        (circlePos (dihedralAngle hn g (minAngleConfig hn α m))) :=
  (powerLawPotential_dihedral α m (minAngleConfig_isCircleAngleOrder hn α m) g).symm

/-- Part (2b) of `lem:key0`: $U_\alpha(g \cdot m, \hat{g}\,\theta_{\mathbf{m}}) \le
U_\alpha(g \cdot m, \theta_{\mathbf{m}})$. -/
theorem powerLawPotential_dihedral_minAngleConfig_le {n : ℕ} [NeZero n] (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n) :
    powerLawPotential α (dihedralMass g m)
        (circlePos (dihedralAngle hn g (minAngleConfig hn α m))) ≤
      powerLawPotential α (dihedralMass g m) (circlePos (minAngleConfig hn α m)) := by
  rw [dihedralAngle_minAngleConfig hn hα hm g]
  exact minAngleConfig_isMin hn hα (dihedralMass_pos hm g)
    (minAngleConfig_isCircleAngleOrder hn α m)

/-- Combined minimality inequality of `lem:key0` part (2):
$U_\alpha(m, \theta_{\mathbf{m}}) \le U_\alpha(g \cdot m, \theta_{\mathbf{m}})$. -/
theorem powerLawPotential_minAngleConfig_le_dihedralMass {n : ℕ} [NeZero n] (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n) :
    powerLawPotential α m (circlePos (minAngleConfig hn α m)) ≤
      powerLawPotential α (dihedralMass g m) (circlePos (minAngleConfig hn α m)) :=
  (powerLawPotential_minAngleConfig_eq_dihedral hn α m g).le.trans
    (powerLawPotential_dihedral_minAngleConfig_le hn hα hm g)

/-- Part (3) of `lem:key0`: any dihedral symmetry fixing the mass vector also fixes the unique
minimizer $\theta_{\mathbf{m}}$. -/
theorem dihedralAngle_minAngleConfig_eq_self {n : ℕ} [NeZero n] (hn : 0 < n) {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {g : DihedralGroup n}
    (hg : dihedralMass g m = m) :
    dihedralAngle hn g (minAngleConfig hn α m) = minAngleConfig hn α m := by
  rw [dihedralAngle_minAngleConfig hn hα hm g, hg]

/-- Equivariance form of `lem:key0` part (2) stated for any $(m, \theta) \in \mathcal{CC}_0$. -/
theorem dihedralAngle_eq_minAngleConfig_of_isCenteredCocircularCC {n : ℕ} [NeZero n] (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ}
    (hcc : IsCenteredCocircularCC α m θ) (g : DihedralGroup n) :
    dihedralAngle hn g θ = minAngleConfig hn α (dihedralMass g m) := by
  rw [eq_minAngleConfig_of_isCenteredCocircularCC hn hα hm hcc]
  exact dihedralAngle_minAngleConfig hn hα hm g

/-- Potential inequality of `lem:key0` part (2) stated for any $(m, \theta) \in \mathcal{CC}_0$. -/
theorem powerLawPotential_le_dihedralMass_of_isCenteredCocircularCC {n : ℕ} [NeZero n] (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ}
    (hcc : IsCenteredCocircularCC α m θ) (g : DihedralGroup n) :
    powerLawPotential α m (circlePos θ) =
        powerLawPotential α (dihedralMass g m) (circlePos (dihedralAngle hn g θ)) ∧
      powerLawPotential α (dihedralMass g m) (circlePos (dihedralAngle hn g θ)) ≤
        powerLawPotential α (dihedralMass g m) (circlePos θ) := by
  rw [eq_minAngleConfig_of_isCenteredCocircularCC hn hα hm hcc]
  exact ⟨powerLawPotential_minAngleConfig_eq_dihedral hn α m g,
    powerLawPotential_dihedral_minAngleConfig_le hn hα hm g⟩

/-- Symmetry preservation of `lem:key0` part (3) stated for any $(m, \theta) \in \mathcal{CC}_0$. -/
theorem dihedralAngle_eq_self_of_isCenteredCocircularCC {n : ℕ} [NeZero n] (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ}
    (hcc : IsCenteredCocircularCC α m θ) {g : DihedralGroup n} (hg : dihedralMass g m = m) :
    dihedralAngle hn g θ = θ := by
  rw [eq_minAngleConfig_of_isCenteredCocircularCC hn hα hm hcc]
  exact dihedralAngle_minAngleConfig_eq_self hn hα hm hg

/-- **Quadratic-form obstruction (`lemma:key1`)**: if $(g \cdot m - m)^T H_\theta (g \cdot m - m)
< 0$ for some $g \in D_n$, then $(m, \theta) \notin \mathcal{CC}_0$. -/
theorem not_isCenteredCocircularCC_of_potentialQuadForm_neg {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (g : DihedralGroup n)
    (hneg : potentialQuadForm α θ (dihedralMass g m - m) < 0) :
    ¬ IsCenteredCocircularCC α m θ := by
  intro hcc
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    have hgm : dihedralMass g m = m := by
      funext i
      rw [dihedralMass_def, Function.comp_apply]
      congr 1
      exact Subsingleton.elim _ _
    have hq0 : potentialQuadForm α θ (dihedralMass g m - m) = 0 := by
      rw [hgm, sub_self, potentialQuadForm_def]
      simp
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hquad := potentialQuadForm_dihedral_sub_eq hn2 hα hm hcc g
    have hθ_eq := eq_minAngleConfig_of_isCenteredCocircularCC hn hα hm hcc
    have hle := powerLawPotential_minAngleConfig_le_dihedralMass hn hα hm g
    rw [← hθ_eq] at hle
    linarith

/-- Specialization of `not_isCenteredCocircularCC_of_potentialQuadForm_neg` at
$\theta = \theta_{\mathbf{m}}$, matching the literal statement of `lemma:key1`. -/
theorem not_isCenteredCocircularCC_minAngleConfig_of_potentialQuadForm_neg {n : ℕ} [NeZero n]
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n)
    (hneg : potentialQuadForm α (minAngleConfig hn α m) (dihedralMass g m - m) < 0) :
    ¬ IsCenteredCocircularCC α m (minAngleConfig hn α m) :=
  not_isCenteredCocircularCC_of_potentialQuadForm_neg hα hm g hneg

end DihedralMinimizer

end Papers.arxiv_2407_04702
