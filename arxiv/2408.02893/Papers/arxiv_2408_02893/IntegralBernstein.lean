/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02893.Defs
public import Papers.arxiv_2408_02893.IntegralBernsteinIdentities
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Section 3 Integral Bernstein Estimates and Cutoff (`arXiv:2408.02893v1`)

This module proves the counterexample and sharp repair for Lemma `est:u^2p` (`\eqref{I+L-G}`),
proves the quantitative Young inequalities, and constructs the parabolic Bernstein cutoff
`\eqref{phi-t}` used in Section 3 (`IntegralLiouville.lean`).

## Main declarations

* `Papers.arxiv_2408_02893.est_u2p_counterexample`: refutation of literal `\eqref{I+L-G}`
  without absolute values around `f_θ` and `F_θ`.
* `Papers.arxiv_2408_02893.est_u2p_repaired`: sharp repaired `est:u^2p` with `|f_θ|` and
  `|F_θ|` and constant `C = C(N, k) > 0`.
* `Papers.arxiv_2408_02893.young_two`,
  `Papers.arxiv_2408_02893.exists_young_rpow_eps`: weighted Young inequalities.
* `Papers.arxiv_2408_02893.exists_parabolic_bernstein_cutoff`: parabolic Bernstein cutoff
  `\eqref{phi-t}` on `Q_R`.

## Source correspondence

* `main.tex` (`arXiv:2408.02893v1`):
  * Lemma `est:u^2p` `\eqref{I+L-G}` (`main.tex:827-901`): `est_u2p_counterexample`,
    `est_u2p_repaired`.
  * Cutoff `\eqref{phi-t}` (`main.tex:921-929`): `exists_parabolic_bernstein_cutoff`.

## Formalization Notes

* In Lemma `est:u^2p` (`\eqref{I+L-G}`, `main.tex:841`), the perturbation terms `f_θ = u^p - v^p`
  and `F_θ` appear without absolute values; since `f_θ < 0` and `F_θ < 0` for `u ≡ 0`, the
  literal inequality fails for every `C > 0` at sufficiently large `θ > 0`
  (`est_u2p_counterexample`). Replacing `f_θ` and `F_θ` by `|f_θ|` and `|F_θ|` restores the
  inequality with `C = C(N, k) > 0` (`est_u2p_repaired`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2408_02893

section PrivateVanish

private lemma φ_ev_zero_t {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    φ x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun s hs ↦ φ_eq_zero_of_notMem x s hs

private lemma φ_ev_zero_x {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun y hy ↦ φ_eq_zero_of_notMem y t hy

private lemma deriv_φ_eq_zero_of_notMem {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : deriv (φ x) t = 0 := by
  simpa using (φ_ev_zero_t x t h).deriv_eq

private lemma gradient_φ_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    gradient (fun y ↦ φ y t) x = 0 := by
  simp [gradient, (φ_ev_zero_x x t h).fderiv_eq]

end PrivateVanish

section EstU2p

/-- Counterexample refuting the literal un-absoluted `f_θ` and `F_θ` terms in `\eqref{I+L-G}`
(`main.tex:841`): for `N = 1`, `p = 2`, `q = 4/3`, `M = 1`, `k = -1/2`, `u ≡ 0`, and a smooth
nonnegative bump `φ` with `∬ φ > 0`, for every `C > 0` there exists `θ > 0` violating the
literal inequality. -/
theorem est_u2p_counterexample :
    let N : ℕ := 1
    let p : ℝ := 2
    let q : ℝ := 4 / 3
    let M : ℝ := 1
    let k : ℝ := -1 / 2
    let Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
    let T : ℝ := 1
    let u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun _ _ ↦ 0
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry φ) ∧
      HasCompactSupport (Function.uncurry φ) ∧
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ Set.Ioo (-T) T ∧
      (∀ x t, 0 ≤ φ x t) ∧
      IsClassicalSemilinearGradientSolOn p q M Ω (Set.Ioo (-T) T) u ∧
      ∀ C > 0, ∃ θ > 0,
        let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ u x t + θ
        let f_θ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ u x t ^ p - v x t ^ p
        let I : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
        let L : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * v x t ^ (2 * p)
        let G : ℝ := M * ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ (2 + q)
        let F_θ : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          φ x t * (f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
            M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)
        let α : ℝ := -((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k
        let δ : ℝ := -(k / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ)
        let β : ℝ := ((N : ℝ) + 2) / (N : ℝ) * k
        C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t *
              (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
                M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
                v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
                v x t ^ p * |deriv (v x) t| +
                M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q)) +
          C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * deriv (v x) t ^ 2) +
          C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, |deriv (φ x) t| * v x t ^ (p + 1)) +
          C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
            |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ v y t) x‖ ^ 2) +
          C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, ‖gradient (fun y ↦ φ y t) x‖ *
            (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
              |deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q| *
                ‖gradient (fun y ↦ v y t) x‖ +
              v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)) +
          C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
            (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
              φ x t * v x t ^ p +
              ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) * f_θ x t) +
          C * F_θ < α * I + δ * L - β * G := by
  intro N p q M k Ω T u
  let bx : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ bx x * bt t
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) :=
    (bx.contDiff.comp contDiff_fst).mul (bt.contDiff.comp contDiff_snd)
  let K : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ×ˢ Metric.closedBall (0 : ℝ) (1 / 2)
  have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hφ_supp_K : tsupport (Function.uncurry φ) ⊆ K := by
    refine closure_minimal (fun ⟨x, t⟩ hz ↦ ?_) hK_cpt.isClosed
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq, φ, mul_eq_zero,
      not_or] at hz
    exact ⟨bx.tsupport_eq ▸ subset_tsupport _ hz.1, bt.tsupport_eq ▸ subset_tsupport _ hz.2⟩
  have hφ_cpt : HasCompactSupport (Function.uncurry φ) :=
    hK_cpt.of_isClosed_subset (isClosed_tsupport (Function.uncurry φ)) hφ_supp_K
  have hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ Set.Ioo (-T) T :=
    hφ_supp_K.trans fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
      ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num)),
        abs_lt.mp ((show |t| ≤ 1 / 2 from by
          simpa [Real.norm_eq_abs, dist_zero_right, bt] using
            Metric.mem_closedBall.mp ht).trans_lt (by norm_num))⟩
  let Φx : ℝ := ∫ x in Ω, bx x
  let Φt0 : ℝ := ∫ t in Set.Ioo (-T) T, bt t
  have hΦx_pos : 0 < Φx := by
    rw [show Φx = ∫ x, bx x from setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (by
        rw [bx.tsupport_eq] at hm
        exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hm).trans_lt (by norm_num)))]
    exact bx.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero bx.hasCompactSupport
      (fun _ ↦ bx.nonneg) (by
        rw [bx.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; exact one_ne_zero)
  have hΦt0_pos : 0 < Φt0 := by
    rw [show Φt0 = ∫ t, bt t from setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (by
        rw [bt.tsupport_eq] at hm
        exact abs_lt.mp ((show |t| ≤ 1 / 2 from by
          simpa [Real.norm_eq_abs, dist_zero_right, bt] using
            Metric.mem_closedBall.mp hm).trans_lt (by norm_num)))]
    exact bt.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero bt.hasCompactSupport
      (fun _ ↦ bt.nonneg) (by
        rw [bt.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; exact one_ne_zero)
  let Φ : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t
  have hΦ_eq : Φ = Φx * Φt0 := by
    dsimp only [Φ, φ, Φx, Φt0]; simp_rw [integral_mul_const, integral_const_mul]
  have hΦ_pos : 0 < Φ := hΦ_eq ▸ mul_pos hΦx_pos hΦt0_pos
  let Φt : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω, |deriv (φ x) t|
  have hΦt_nn : 0 ≤ Φt := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨φ, hφ_cd, hφ_cpt, hφ_supp, fun x t ↦ mul_nonneg bx.nonneg bt.nonneg,
    isClassicalSemilinearGradientSolOn_zero (by norm_num) (by norm_num)
      Metric.isOpen_ball isOpen_Ioo,
    fun C hC ↦ ⟨Φt / Φ + 1, by positivity, ?_⟩⟩
  set θ : ℝ := Φt / Φ + 1
  have hθ : 0 < θ := by positivity
  have hgr0 : ∀ t x, gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ u y t + θ) x = 0 := fun _ _ ↦ by
    simp [u, gradient]
  have hdt0 : ∀ x t, deriv (fun s : ℝ ↦ u x s + θ) t = 0 := fun _ _ ↦ by simp [u]
  have hzi (F : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (hF : ∀ x t, F x t = 0) :
      (∫ t in Set.Ioo (-T) T, ∫ x in Ω, F x t) = 0 := by simp [hF]
  have hfθ : ∀ x t, u x t ^ p - (u x t + θ) ^ p = -(θ ^ 2) := fun _ _ ↦ by
    simp [u, p, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  have hI0 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
      φ x t * (u x t + θ) ^ (-2 : ℝ) * ‖gradient (fun y ↦ u y t + θ) x‖ ^ 4) = 0 :=
    hzi _ fun x t ↦ by rw [hgr0 t x, norm_zero, zero_pow (by norm_num), mul_zero]
  have hG0 : M * ∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * (u x t + θ) ^ (-1 : ℝ) *
      ‖gradient (fun y ↦ u y t + θ) x‖ ^ (2 + q) = 0 := by
    rw [hzi _ fun x t ↦ by rw [hgr0 t x, norm_zero,
      Real.zero_rpow (by norm_num [q] : (2 : ℝ) + 4 / 3 ≠ 0), mul_zero], mul_zero]
  have hT1 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t *
      (M ^ 2 * ‖gradient (fun y ↦ u y t + θ) x‖ ^ (2 * q) +
        M * |deriv (fun s ↦ u x s + θ) t| * ‖gradient (fun y ↦ u y t + θ) x‖ ^ q +
        (u x t + θ) ^ (-1 : ℝ) * |deriv (fun s ↦ u x s + θ) t| *
          ‖gradient (fun y ↦ u y t + θ) x‖ ^ 2 +
        (u x t + θ) ^ p * |deriv (fun s ↦ u x s + θ) t| +
        M * (u x t + θ) ^ p * ‖gradient (fun y ↦ u y t + θ) x‖ ^ q)) = 0 :=
    hzi _ fun x t ↦ by
      rw [hgr0 t x, hdt0 x t, norm_zero, abs_zero,
        Real.zero_rpow (by norm_num [q] : (2 : ℝ) * (4 / 3) ≠ 0),
        Real.zero_rpow (by norm_num [q] : (4 / 3 : ℝ) ≠ 0)]; ring
  have hT2 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * deriv (fun s ↦ u x s + θ) t ^ 2) = 0 :=
    hzi _ fun x t ↦ by rw [hdt0 x t, sq, mul_zero, mul_zero]
  have hT4 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
      |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ u y t + θ) x‖ ^ 2) = 0 :=
    hzi _ fun x t ↦ by rw [hgr0 t x, norm_zero, sq, mul_zero, mul_zero]
  have hT5 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω, ‖gradient (fun y ↦ φ y t) x‖ *
      ((u x t + θ) ^ (-1 : ℝ) * ‖gradient (fun y ↦ u y t + θ) x‖ ^ 3 +
        |deriv (fun s ↦ u x s + θ) t - (u x t + θ) ^ p -
          M * ‖gradient (fun y ↦ u y t + θ) x‖ ^ q| * ‖gradient (fun y ↦ u y t + θ) x‖ +
        (u x t + θ) ^ p * ‖gradient (fun y ↦ u y t + θ) x‖)) = 0 :=
    hzi _ fun x t ↦ by rw [hgr0 t x, norm_zero, zero_pow (by norm_num : 3 ≠ 0)]; ring
  have hL : (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p)) = θ ^ 4 * Φ := by
    simp_rw [show ∀ x t, φ x t * (u x t + θ) ^ (2 * p) = φ x t * θ ^ 4 from fun x t ↦ by
      simp [u, p, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num], integral_mul_const]; ring
  have hFθ : (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * ((u x t ^ p - (u x t + θ) ^ p) ^ 2 -
      2 * (deriv (fun s ↦ u x s + θ) t - (u x t + θ) ^ p -
        M * ‖gradient (fun y ↦ u y t + θ) x‖ ^ q) * (u x t ^ p - (u x t + θ) ^ p))) =
      -(θ ^ 4) * Φ := by
    simp_rw [show ∀ x t, φ x t * ((u x t ^ p - (u x t + θ) ^ p) ^ 2 -
        2 * (deriv (fun s ↦ u x s + θ) t - (u x t + θ) ^ p -
          M * ‖gradient (fun y ↦ u y t + θ) x‖ ^ q) * (u x t ^ p - (u x t + θ) ^ p)) =
        φ x t * -(θ ^ 4) from fun x t ↦ by
      rw [hgr0 t x, hdt0 x t, hfθ x t, norm_zero,
        Real.zero_rpow (by norm_num [q] : (4 / 3 : ℝ) ≠ 0), mul_zero, sub_zero, zero_sub]
      simp [u, p]; ring, integral_mul_const]; ring
  have hT3 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω, |deriv (φ x) t| * (u x t + θ) ^ (p + 1)) =
      θ ^ 3 * Φt := by
    simp_rw [show ∀ x t, |deriv (φ x) t| * (u x t + θ) ^ (p + 1) = |deriv (φ x) t| * θ ^ 3 from
      fun x t ↦ by simp [u, p, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num],
      integral_mul_const]; ring
  have hT6 : (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
      (φ x t * (u x t + θ) ^ (-1 : ℝ) * ‖gradient (fun y ↦ u y t + θ) x‖ ^ 2 +
        φ x t * (u x t + θ) ^ p +
        ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ u y t + θ) x‖) *
        (u x t ^ p - (u x t + θ) ^ p)) = -(θ ^ 4) * Φ := by
    simp_rw [show ∀ x t, (φ x t * (u x t + θ) ^ (-1 : ℝ) * ‖gradient (fun y ↦ u y t + θ) x‖ ^ 2 +
          φ x t * (u x t + θ) ^ p +
          ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ u y t + θ) x‖) *
          (u x t ^ p - (u x t + θ) ^ p) = φ x t * -(θ ^ 4) from fun x t ↦ by
      rw [hgr0 t x, hfθ x t, norm_zero]; simp [u, p]; ring, integral_mul_const]; ring
  dsimp only
  rw [hI0, hG0, hL, hFθ, hT1, hT2, hT3, hT4, hT5, hT6]
  have hα : -((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k = 1 / 2 := by norm_num [N, k]
  have hδ : -(k / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ) = 3 / 4 := by
    norm_num [N, p, k]
  rw [hα, hδ]
  have hneg : Φt - 2 * θ * Φ < 0 := by
    have hθ_eq : θ * Φ = Φt + Φ := by dsimp only [θ]; field_simp [hΦ_pos.ne']
    linarith
  have hR_neg : C * (0 + 0 + θ ^ 3 * Φt + 0 + 0 + -(θ ^ 4) * Φ) + C * (-(θ ^ 4) * Φ) < 0 := by
    have heq : C * (0 + 0 + θ ^ 3 * Φt + 0 + 0 + -(θ ^ 4) * Φ) + C * (-(θ ^ 4) * Φ) =
        C * θ ^ 3 * (Φt - 2 * θ * Φ) := by ring
    rw [heq]; exact mul_neg_of_pos_of_neg (by positivity) hneg
  have hL_pos : 0 < 1 / 2 * 0 + 3 / 4 * (θ ^ 4 * Φ) - ((N : ℝ) + 2) / (N : ℝ) * k * 0 := by
    simp only [mul_zero, zero_add, sub_zero]; positivity
  linarith

/-- Sharp repaired form of Lemma `est:u^2p` (`\eqref{I+L-G}`, `main.tex:827-901`): for any `k : ℝ`,
`p > 1`, `q > 0`, `M ≥ 0`, `T > 0`, nonnegative solution `u` of `\eqref{eq1}` on `Ω × (-T, T)`,
nonnegative `C²` compactly supported `φ`, and `θ > 0`, the inequality holds with `|f_θ|` and
`|F_θ|` and constant `C = C(N, k) > 0` independent of `p, q, M, T, Ω, u, φ, θ`. -/
theorem est_u2p_repaired {N : ℕ} (hN : 0 < N) (k : ℝ) :
    ∃ C > 0, ∀ {p q M T : ℝ}, 1 < p → 0 < q → 0 ≤ M → 0 < T →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))} (_hΩ : IsOpen Ω)
        {u φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
        (_hu : IsClassicalSemilinearGradientSolOn p q M Ω (Set.Ioo (-T) T) u)
        (_hφ_cd : ContDiff ℝ 2 (Function.uncurry φ))
        (_hφ_cpt : HasCompactSupport (Function.uncurry φ))
        (_hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ Set.Ioo (-T) T)
        (_hφ_nonneg : ∀ x t, 0 ≤ φ x t)
        {θ : ℝ} (_hθ : 0 < θ),
        let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ u x t + θ
        let f_θ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ u x t ^ p - v x t ^ p
        let I : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
        let L : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * v x t ^ (2 * p)
        let G : ℝ := M * ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ (2 + q)
        let F_θ : ℝ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          φ x t * (f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
            M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)
        let α : ℝ := -((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k
        let δ : ℝ := -(k / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ)
        let β : ℝ := ((N : ℝ) + 2) / (N : ℝ) * k
        α * I + δ * L - β * G ≤
          C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t *
                (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
                  M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
                  v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
                  v x t ^ p * |deriv (v x) t| +
                  M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q)) +
            C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * deriv (v x) t ^ 2) +
            C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, |deriv (φ x) t| * v x t ^ (p + 1)) +
            C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
              |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ v y t) x‖ ^ 2) +
            C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, ‖gradient (fun y ↦ φ y t) x‖ *
              (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
                |deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q| *
                  ‖gradient (fun y ↦ v y t) x‖ +
                v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)) +
            C * (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
              (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
                φ x t * v x t ^ p +
                ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) * |f_θ x t|) +
            C * |F_θ| := by
  let C : ℝ := ((N : ℝ) + 2) / (N : ℝ) * |k| + 3
  refine ⟨C, by positivity, fun {p q M T} hp hq hM hT Ω hΩ u φ hu hφ_cd hφ_cpt hφ_supp hφ0 θ
      hθ ↦ ?_⟩
  rcases isClassicalSemilinearGradientSolOn_iff.mp hu with ⟨hu_c21, hu_nn, hu_pde⟩
  let I₀ : Set ℝ := Set.Ioo (-T) T
  have hv_c21 := isClassicalC21On_add_const hu_c21 θ
  rcases isClassicalC21On_def.mp hv_c21 with
    ⟨_, _, hv_x_cd, hv_t_cd, hv_cont, hv_grad, hv_f2, hv_dt⟩
  have hvc_u := isClassicalC21On_def.mp hu_c21
  let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ u x t + θ
  let f_θ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ u x t ^ p - v x t ^ p
  have hv_pos : ∀ x ∈ Ω, ∀ t ∈ I₀, 0 < v x t := fun x hx t ht ↦
    add_pos_of_nonneg_of_pos (hu_nn x hx t ht) hθ
  have hv_lap : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ v y z.2) z.1) (Ω ×ˢ I₀) :=
    ((TauCeti.traceL (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)).continuous.continuousOn.comp
      hv_f2 fun _ _ ↦ Set.mem_univ _).congr fun z _ ↦ by
        dsimp only [Function.comp_apply, v]
        rw [← TauCeti.laplacian_eq_traceL]
  have hv_rpow (r : ℝ) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
      (Ω ×ˢ I₀) := hv_cont.rpow_const fun z hz ↦ Or.inl (hv_pos z.1 hz.1 z.2 hz.2).ne'
  have hg_rpow {r : ℝ} (hr : 0 < r) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ‖gradient (fun y ↦ v y z.2) z.1‖ ^ r) (Ω ×ˢ I₀) :=
    hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hr.le
  have hfθ_cont : ContinuousOn (Function.uncurry f_θ) (Ω ×ˢ I₀) :=
    (hvc_u.2.2.2.2.1.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le).fun_sub (hv_rpow p)
  have hφ_c0 : ContinuousOn (Function.uncurry φ) (Ω ×ˢ I₀) := hφ_cd.continuous.continuousOn
  have hφdt_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (φ z.1) z.2)
      (Ω ×ˢ I₀) := (continuous_deriv_φ (hφ_cd.of_le (by norm_num))).continuousOn
  have hφg_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) :=
    (continuous_gradient_φ (hφ_cd.of_le (by norm_num))).continuousOn
  have hφΔ_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) := (continuous_laplacian_φ hφ_cd).continuousOn
  have hD_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      deriv (v z.1) z.2 - v z.1 z.2 ^ p -
        M * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q) (Ω ×ˢ I₀) :=
    (hv_dt.fun_sub (hv_rpow p)).fun_sub (continuousOn_const.fun_mul (hg_rpow hq))
  have hpde : ∀ x ∈ Ω, ∀ t ∈ I₀, Δ (fun y ↦ v y t) x =
      (deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q) - f_θ x t := by
    intro x hx t ht
    have heq := hu_pde x hx t ht
    rw [← deriv_add_const θ, ← gradient_add_const (fun y ↦ u y t) θ x,
      ← laplacian_add_const (fun y ↦ u y t) θ x] at heq
    dsimp only [v, f_θ]; linarith
  have hS_pt : ∀ t ∈ I₀,
      ((-((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k) *
          ∫ x in Ω, φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
        (((N : ℝ) + 2) / (N : ℝ) * k) *
          (∫ x in Ω, φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
            Δ (fun y ↦ v y t) x) +
        (-((N : ℝ) - 1) / (N : ℝ)) *
          ∫ x in Ω, φ x t * (Δ (fun y ↦ v y t) x) ^ 2 ≤
        (1 / 2 : ℝ) * (∫ x in Ω, ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ φ y t) x) +
          (∫ x in Ω, Δ (fun y ↦ v y t) x *
            ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) -
          k * ∫ x in Ω, v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
            ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ := fun t ht ↦
    lem_souplet_zero hN hΩ (φ_slice_contDiff hφ_cd t) (φ_slice_hasCompactSupport hφ_cpt t)
      (φ_slice_tsupport_subset hφ_supp t) (fun x ↦ hφ0 x t) (hv_x_cd t ht)
      (fun x hx ↦ hv_pos x hx t ht) k
  have mkP (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I₀))
      (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :=
    setIntegral_time_space_eq_prod hΩ isOpen_Ioo hφ_cpt hφ_supp hF hF0
  have mkI (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I₀))
      (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
      Integrable (Function.uncurry F) volume :=
    integrable_of_φ hΩ isOpen_Ioo hφ_cpt hφ_supp hF hF0
  have mkPI (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I₀))
      (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :=
    prod_integrable_of_φ hΩ isOpen_Ioo hφ_cpt hφ_supp hF hF0
  have hS_int :
      (-((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k) * (∫ t in I₀, ∫ x in Ω,
          φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
        (((N : ℝ) + 2) / (N : ℝ) * k) * (∫ t in I₀, ∫ x in Ω,
          φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
            Δ (fun y ↦ v y t) x) +
        (-((N : ℝ) - 1) / (N : ℝ)) * (∫ t in I₀, ∫ x in Ω,
          φ x t * (Δ (fun y ↦ v y t) x) ^ 2) ≤
        (1 / 2 : ℝ) * (∫ t in I₀, ∫ x in Ω, ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
            Δ (fun y ↦ φ y t) x) +
          (∫ t in I₀, ∫ x in Ω, Δ (fun y ↦ v y t) x *
            ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) -
          k * (∫ t in I₀, ∫ x in Ω, v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
            ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) := by
    have p1 := mkPI (fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4)
      ((hφ_c0.fun_mul (hv_rpow (-2))).fun_mul (hv_grad.norm.fun_pow 4))
      fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]
    have p2 := mkPI (fun x t ↦
        φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ v y t) x)
      (((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul hv_lap)
      fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]
    have p3 := mkPI (fun x t ↦ φ x t * (Δ (fun y ↦ v y t) x) ^ 2)
      (hφ_c0.fun_mul (hv_lap.fun_pow 2)) fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]
    have p4 := mkPI (fun x t ↦ ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ φ y t) x)
      ((hv_grad.norm.fun_pow 2).fun_mul hφΔ_c0)
      fun x t h ↦ by simp [laplacian_φ_eq_zero_of_notMem x t h]
    have p5 := mkPI (fun x t ↦
        Δ (fun y ↦ v y t) x * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ)
      (hv_lap.fun_mul (hv_grad.inner hφg_c0)) fun x t h ↦ by
        rw [gradient_φ_eq_zero_of_notMem x t h, inner_zero_right, mul_zero]
    have p6 := mkPI (fun x t ↦ v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
        ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ)
      (((hv_rpow (-1)).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul (hv_grad.inner hφg_c0))
      fun x t h ↦ by rw [gradient_φ_eq_zero_of_notMem x t h, inner_zero_right, mul_zero]
    have hL1 := (p1.integrableOn (s := I₀)).const_mul (-((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k)
    have hL2 := (p2.integrableOn (s := I₀)).const_mul (((N : ℝ) + 2) / (N : ℝ) * k)
    have hL3 := (p3.integrableOn (s := I₀)).const_mul (-((N : ℝ) - 1) / (N : ℝ))
    have hR1 := (p4.integrableOn (s := I₀)).const_mul (1 / 2 : ℝ)
    have hR2 := p5.integrableOn (s := I₀)
    have hR3 := (p6.integrableOn (s := I₀)).const_mul k
    have hL12 : Integrable (fun t ↦
        (-((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k) *
          (∫ x in Ω, φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
        (((N : ℝ) + 2) / (N : ℝ) * k) *
          (∫ x in Ω, φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
            Δ (fun y ↦ v y t) x)) (volume.restrict I₀) := hL1.add hL2
    have hR12 : Integrable (fun t ↦
        (1 / 2 : ℝ) * (∫ x in Ω, ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ φ y t) x) +
        (∫ x in Ω, Δ (fun y ↦ v y t) x *
          ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ))
      (volume.restrict I₀) := hR1.add hR2
    have hle := setIntegral_mono_on (hL12.add hL3) (hR12.sub hR3) measurableSet_Ioo hS_pt
    simp only [Pi.add_apply, Pi.sub_apply] at hle
    rw [integral_add hL12 hL3, integral_add hL1 hL2, integral_sub hR12 hR3,
      integral_add hR1 hR2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hle
    exact hle
  have htime_ibp : ∫ t in I₀, ∫ x in Ω, φ x t * (-2 * deriv (v x) t * v x t ^ p) =
      (2 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, deriv (φ x) t * v x t ^ (p + 1) := by
    have hp1 : p + 1 ≠ 0 := by linarith
    have hw_diff : ∀ x ∈ Ω, ContDiffOn ℝ 1 (fun t ↦ v x t ^ (p + 1)) I₀ := fun x hx t ht ↦
      ((Real.contDiffAt_rpow_const_of_ne (hv_pos x hx t ht).ne').comp t
        ((hv_t_cd x hx).contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt
    have hw_dt_eq : ∀ x ∈ Ω, ∀ t ∈ I₀,
        deriv (fun s ↦ v x s ^ (p + 1)) t = (p + 1) * v x t ^ p * deriv (v x) t := by
      intro x hx t ht
      have hd := (Real.hasDerivAt_rpow_const (p := p + 1)
        (Or.inl (hv_pos x hx t ht).ne')).comp t
        (((hv_t_cd x hx).differentiableOn one_ne_zero t ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      change HasDerivAt (fun s ↦ v x s ^ (p + 1)) ((p + 1) * v x t ^ (p + 1 - 1) * deriv (v x) t)
        t at hd
      simpa [add_sub_cancel_right, mul_assoc] using hd.deriv
    have hw_dt_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        deriv (fun s ↦ v z.1 s ^ (p + 1)) z.2) (Ω ×ˢ I₀) :=
      ((continuousOn_const (c := p + 1).fun_mul (hv_rpow p)).fun_mul hv_dt).congr fun z hz ↦
        hw_dt_eq z.1 hz.1 z.2 hz.2
    have hibp := setIntegral_time_ibp hΩ isOpen_Ioo (hφ_cd.of_le (by norm_num)) hφ_cpt hφ_supp
      hw_diff (hv_rpow (p + 1)) hw_dt_c0
    have hl : (∫ t in I₀, ∫ x in Ω, φ x t * (-2 * deriv (v x) t * v x t ^ p)) =
        -(2 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, φ x t * deriv (fun s ↦ v x s ^ (p + 1)) t := by
      rw [mkP (fun x t ↦ φ x t * (-2 * deriv (v x) t * v x t ^ p))
          (hφ_c0.fun_mul (((continuousOn_const (c := (-2 : ℝ))).fun_mul hv_dt).fun_mul
            (hv_rpow p)))
          fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h],
        mkP (fun x t ↦ φ x t * deriv (fun s ↦ v x s ^ (p + 1)) t) (hφ_c0.fun_mul hw_dt_c0)
          fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h], ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ⟨x, t⟩ ↦ ?_)
      by_cases h : (x, t) ∈ Ω ×ˢ I₀
      · simp only [Function.uncurry_apply_pair, hw_dt_eq x h.1 t h.2]; field_simp [hp1]
      · simp [φ_eq_zero_of_notMem x t fun hk ↦ h (hφ_supp hk)]
    rw [hl, hibp]; ring
  have hspace_ibp : -(∫ t in I₀, ∫ x in Ω,
        φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2) =
      (1 / p) * (∫ t in I₀, ∫ x in Ω, v x t ^ p *
          ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) +
        (1 / p) * ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ p * Δ (fun y ↦ v y t) x := by
    have hpt : ∫ t in I₀, (-(∫ x in Ω,
          φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2)) =
        ∫ t in I₀, ((1 / p) * (∫ x in Ω, v x t ^ p *
            ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) +
          (1 / p) * ∫ x in Ω, φ x t * v x t ^ p * Δ (fun y ↦ v y t) x) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        simpa using setIntegral_space_ibp_rpow_mul_grad hΩ isOpen_Ioo hφ_cd hφ_cpt hφ_supp
          hv_c21 hv_pos (by linarith : p ≠ 0) ht
    have pa := mkPI (fun x t ↦
        v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ)
      ((hv_rpow p).fun_mul (hv_grad.inner hφg_c0))
      fun x t h ↦ by rw [gradient_φ_eq_zero_of_notMem x t h, inner_zero_right, mul_zero]
    have pb := mkPI (fun x t ↦ φ x t * v x t ^ p * Δ (fun y ↦ v y t) x)
      ((hφ_c0.fun_mul (hv_rpow p)).fun_mul hv_lap) fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]
    rw [integral_neg] at hpt
    rw [hpt, integral_add ((pa.integrableOn (s := I₀)).const_mul _)
      ((pb.integrableOn (s := I₀)).const_mul _), integral_const_mul, integral_const_mul]
  let α : ℝ := -((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k
  let δ : ℝ := -(k / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ)
  let β : ℝ := ((N : ℝ) + 2) / (N : ℝ) * k
  let γ : ℝ := -((N : ℝ) - 1) / (N : ℝ)
  let fL : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ φ x t * v x t ^ (2 * p)
  let fG : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ (2 + q)
  let fFθ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    φ x t * (f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
      M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)
  let fK : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ φ x t * (Δ (fun y ↦ v y t) x) ^ 2
  let fJ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ v y t) x
  let I : ℝ := ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
  let L : ℝ := ∫ t in I₀, ∫ x in Ω, fL x t
  let G : ℝ := M * ∫ t in I₀, ∫ x in Ω, fG x t
  let F_θ : ℝ := ∫ t in I₀, ∫ x in Ω, fFθ x t
  let K : ℝ := ∫ t in I₀, ∫ x in Ω, fK x t
  let J : ℝ := ∫ t in I₀, ∫ x in Ω, fJ x t
  let T1 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ φ x t *
    (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
      M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
      v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
      v x t ^ p * |deriv (v x) t| + M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q)
  let T2 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ φ x t * deriv (v x) t ^ 2
  let T3 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ |deriv (φ x) t| * v x t ^ (p + 1)
  let T4 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ v y t) x‖ ^ 2
  let T5 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ ‖gradient (fun y ↦ φ y t) x‖ *
    (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
      |deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q| *
        ‖gradient (fun y ↦ v y t) x‖ +
      v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)
  let T6 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 + φ x t * v x t ^ p +
      ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) * |f_θ x t|
  let Kr : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    φ x t * (deriv (v x) t ^ 2 + M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) -
      2 * M * deriv (v x) t * ‖gradient (fun y ↦ v y t) x‖ ^ q +
      2 * M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q) +
    (2 / (p + 1)) * (deriv (φ x) t * v x t ^ (p + 1))
  let Jr : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * deriv (v x) t +
    (1 / p) * (v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) +
    (1 / p) * (φ x t * v x t ^ p * deriv (v x) t) -
    (M / p) * (φ x t * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q) -
    (1 / p) * (φ x t * v x t ^ p * f_θ x t) -
    φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * f_θ x t
  let S0 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
    (1 / 2 : ℝ) * (‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ φ y t) x) +
    ((deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q) *
      ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) -
    f_θ x t * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ -
    k * (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
      ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ)
  have h2q : 0 < 2 * q := mul_pos two_pos hq
  have h2pq : 0 < 2 + q := add_pos two_pos hq
  have cT1 : ContinuousOn (Function.uncurry T1) (Ω ×ˢ I₀) := (hφ_c0.fun_mul
    ((((((continuousOn_const (c := M ^ 2).fun_mul (hg_rpow h2q)).fun_add
      ((continuousOn_const (c := M).fun_mul hv_dt.abs).fun_mul (hg_rpow hq))).fun_add
      (((hv_rpow (-1)).fun_mul hv_dt.abs).fun_mul (hv_grad.norm.fun_pow 2))).fun_add
      ((hv_rpow p).fun_mul hv_dt.abs)).fun_add
      ((continuousOn_const (c := M).fun_mul (hv_rpow p)).fun_mul (hg_rpow hq))))).congr
    fun _ _ ↦ rfl
  have cT2 : ContinuousOn (Function.uncurry T2) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_dt.fun_pow 2)
  have cT3 : ContinuousOn (Function.uncurry T3) (Ω ×ˢ I₀) := hφdt_c0.abs.fun_mul (hv_rpow (p + 1))
  have cT4 : ContinuousOn (Function.uncurry T4) (Ω ×ˢ I₀) :=
    hφΔ_c0.abs.fun_mul (hv_grad.norm.fun_pow 2)
  have cT5 : ContinuousOn (Function.uncurry T5) (Ω ×ˢ I₀) := hφg_c0.norm.fun_mul
    ((((hv_rpow (-1)).fun_mul (hv_grad.norm.fun_pow 3)).fun_add
      (hD_c0.abs.fun_mul hv_grad.norm)).fun_add ((hv_rpow p).fun_mul hv_grad.norm))
  have cT6 : ContinuousOn (Function.uncurry T6) (Ω ×ˢ I₀) :=
    ((((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_add
      (hφ_c0.fun_mul (hv_rpow p))).fun_add
      (hφg_c0.norm.fun_mul hv_grad.norm)).fun_mul hfθ_cont.abs
  have cKr : ContinuousOn (Function.uncurry Kr) (Ω ×ˢ I₀) :=
    (hφ_c0.fun_mul ((((hv_dt.fun_pow 2).fun_add
      (continuousOn_const.fun_mul (hg_rpow h2q))).fun_sub
      ((continuousOn_const.fun_mul hv_dt).fun_mul (hg_rpow hq))).fun_add
      ((continuousOn_const.fun_mul (hv_rpow p)).fun_mul (hg_rpow hq)))).fun_add
      (continuousOn_const.fun_mul (hφdt_c0.fun_mul (hv_rpow (p + 1))))
  have cJr : ContinuousOn (Function.uncurry Jr) (Ω ×ˢ I₀) :=
    (((((((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul
      hv_dt).fun_add
      (continuousOn_const.fun_mul ((hv_rpow p).fun_mul (hv_grad.inner hφg_c0)))).fun_add
      (continuousOn_const.fun_mul ((hφ_c0.fun_mul (hv_rpow p)).fun_mul hv_dt))).fun_sub
      (continuousOn_const.fun_mul ((hφ_c0.fun_mul (hv_rpow p)).fun_mul (hg_rpow hq)))).fun_sub
      (continuousOn_const.fun_mul ((hφ_c0.fun_mul (hv_rpow p)).fun_mul hfθ_cont))).fun_sub
      (((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul hfθ_cont)
  have cS0 : ContinuousOn (Function.uncurry S0) (Ω ×ˢ I₀) :=
    (((continuousOn_const.fun_mul ((hv_grad.norm.fun_pow 2).fun_mul hφΔ_c0)).fun_add
      (hD_c0.fun_mul (hv_grad.inner hφg_c0))).fun_sub
      (hfθ_cont.fun_mul (hv_grad.inner hφg_c0))).fun_sub
      (continuousOn_const.fun_mul (((hv_rpow (-1)).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul
        (hv_grad.inner hφg_c0)))
  have cL : ContinuousOn (Function.uncurry fL) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_rpow (2 * p))
  have cG : ContinuousOn (Function.uncurry fG) (Ω ×ˢ I₀) :=
    (hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hg_rpow h2pq)
  have cFθ : ContinuousOn (Function.uncurry fFθ) (Ω ×ˢ I₀) :=
    hφ_c0.fun_mul
      ((hfθ_cont.fun_pow 2).fun_sub ((continuousOn_const.fun_mul hD_c0).fun_mul hfθ_cont))
  have cK : ContinuousOn (Function.uncurry fK) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_lap.fun_pow 2)
  have cJ : ContinuousOn (Function.uncurry fJ) (Ω ×ˢ I₀) :=
    ((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul hv_lap
  have zT1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T1 x t = 0 := by
    simp [T1, φ_eq_zero_of_notMem x t h]
  have zT2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T2 x t = 0 := by
    simp [T2, φ_eq_zero_of_notMem x t h]
  have zT3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T3 x t = 0 := by
    simp [T3, deriv_φ_eq_zero_of_notMem x t h]
  have zT4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T4 x t = 0 := by
    simp [T4, laplacian_φ_eq_zero_of_notMem x t h]
  have zT5 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T5 x t = 0 := by
    dsimp [T5]; rw [gradient_φ_eq_zero_of_notMem x t h, norm_zero, zero_mul]
  have zT6 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T6 x t = 0 := by
    dsimp [T6]; rw [φ_eq_zero_of_notMem x t h, gradient_φ_eq_zero_of_notMem x t h, norm_zero]; ring
  have zKr (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : Kr x t = 0 := by
    dsimp [Kr]; rw [φ_eq_zero_of_notMem x t h, deriv_φ_eq_zero_of_notMem x t h]; ring
  have zJr (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : Jr x t = 0 := by
    dsimp [Jr]; rw [φ_eq_zero_of_notMem x t h, gradient_φ_eq_zero_of_notMem x t h, inner_zero_right]
    ring
  have zS0 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : S0 x t = 0 := by
    dsimp [S0]
    rw [laplacian_φ_eq_zero_of_notMem x t h, gradient_φ_eq_zero_of_notMem x t h, inner_zero_right]
    ring
  have zL (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fL x t = 0 := by
    simp [fL, φ_eq_zero_of_notMem x t h]
  have zG (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fG x t = 0 := by
    simp [fG, φ_eq_zero_of_notMem x t h]
  have zFθ (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fFθ x t = 0 := by
    simp [fFθ, φ_eq_zero_of_notMem x t h]
  have zK (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fK x t = 0 := by
    simp [fK, φ_eq_zero_of_notMem x t h]
  have zJ (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fJ x t = 0 := by
    simp [fJ, φ_eq_zero_of_notMem x t h]
  have iS0 := mkI S0 cS0 zS0
  have iJr := mkI Jr cJr zJr
  have iKr := mkI Kr cKr zKr
  have iL := mkI fL cL zL
  have hK_eq : K = L + F_θ + ∫ z, Function.uncurry Kr z := by
    rw [show K = ∫ z, Function.uncurry fK z from mkP fK cK zK,
      show L = ∫ z, Function.uncurry fL z from mkP fL cL zL,
      show F_θ = ∫ z, Function.uncurry fFθ z from mkP fFθ cFθ zFθ]
    let A : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ φ x t * (-2 * deriv (v x) t * v x t ^ p)
    let B : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
      (2 / (p + 1)) * (deriv (φ x) t * v x t ^ (p + 1))
    have cA : ContinuousOn (Function.uncurry A) (Ω ×ˢ I₀) :=
      hφ_c0.fun_mul (((continuousOn_const (c := (-2 : ℝ))).fun_mul hv_dt).fun_mul (hv_rpow p))
    have cB : ContinuousOn (Function.uncurry B) (Ω ×ˢ I₀) :=
      (continuousOn_const (c := 2 / (p + 1))).fun_mul (hφdt_c0.fun_mul (hv_rpow (p + 1)))
    have zA (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : A x t = 0 := by
      simp [A, φ_eq_zero_of_notMem x t h]
    have zB (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : B x t = 0 := by
      simp [B, deriv_φ_eq_zero_of_notMem x t h]
    have iFθ := mkI fFθ cFθ zFθ
    have iA := mkI A cA zA
    have iB := mkI B cB zB
    have hpt1 : ∫ z, Function.uncurry fK z =
        ∫ z, (Function.uncurry fL z + Function.uncurry fFθ z + Function.uncurry Kr z) +
          (Function.uncurry A z - Function.uncurry B z) := by
      refine integral_congr_ae (.of_forall fun ⟨x, t⟩ ↦ ?_)
      by_cases h : (x, t) ∈ Ω ×ˢ I₀
      · have hv2p : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
          rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul (hv_pos x h.1 t h.2).le,
            Nat.cast_ofNat, mul_comm p 2]
        have hg2q : (‖gradient (fun y ↦ v y t) x‖ ^ q) ^ 2 =
            ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) := by
          rw [← Real.rpow_natCast (‖gradient (fun y ↦ v y t) x‖ ^ q) 2,
            ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_comm q 2]
        dsimp [fK, fL, fFθ, Kr, A, B]; rw [hpde x h.1 t h.2, ← hv2p, ← hg2q]; ring
      · have hk : (x, t) ∉ tsupport (Function.uncurry φ) := fun hk ↦ h (hφ_supp hk)
        simp [zK x t hk, zL x t hk, zFθ x t hk, zKr x t hk, zA x t hk, zB x t hk]
    have hzero : ∫ z : EuclideanSpace ℝ (Fin N) × ℝ,
        (Function.uncurry A z - Function.uncurry B z) = 0 := by
      rw [integral_sub (f := Function.uncurry A) (g := Function.uncurry B) iA iB,
        ← mkP A cA zA, ← mkP B cB zB]
      have hB_eq : (∫ t in I₀, ∫ x in Ω, B x t) =
          (2 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, deriv (φ x) t * v x t ^ (p + 1) := by
        simp only [B, integral_const_mul]
      dsimp only [A]; rw [hB_eq, htime_ibp, sub_self]
    have iLF : Integrable (fun z ↦ Function.uncurry fL z + Function.uncurry fFθ z) volume :=
      iL.add iFθ
    have iLFK : Integrable
        (fun z ↦ Function.uncurry fL z + Function.uncurry fFθ z + Function.uncurry Kr z) volume :=
      iLF.add iKr
    have iAB : Integrable (fun z ↦ Function.uncurry A z - Function.uncurry B z) volume := iA.sub iB
    rw [hpt1,
      integral_add (f := fun z ↦ Function.uncurry fL z + Function.uncurry fFθ z +
        Function.uncurry Kr z) (g := fun z ↦ Function.uncurry A z - Function.uncurry B z) iLFK iAB,
      integral_add (f := fun z ↦ Function.uncurry fL z + Function.uncurry fFθ z)
        (g := Function.uncurry Kr) iLF iKr,
      integral_add (f := Function.uncurry fL) (g := Function.uncurry fFθ) iL iFθ,
      hzero, add_zero]
  have hJ_eq : J = -(1 / p) * L - G + ∫ z, Function.uncurry Jr z := by
    rw [show J = ∫ z, Function.uncurry fJ z from mkP fJ cJ zJ,
      show L = ∫ z, Function.uncurry fL z from mkP fL cL zL,
      show G = M * ∫ z, Function.uncurry fG z from congrArg (M * ·) (mkP fG cG zG)]
    let A : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
      φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2
    let B : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
      (1 / p) * (v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ)
    let C' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
      (1 / p) * (φ x t * v x t ^ p * Δ (fun y ↦ v y t) x)
    have cA : ContinuousOn (Function.uncurry A) (Ω ×ˢ I₀) :=
      (hφ_c0.fun_mul (hv_rpow (p - 1))).fun_mul (hv_grad.norm.fun_pow 2)
    have cB : ContinuousOn (Function.uncurry B) (Ω ×ˢ I₀) :=
      (continuousOn_const (c := 1 / p)).fun_mul ((hv_rpow p).fun_mul (hv_grad.inner hφg_c0))
    have cC : ContinuousOn (Function.uncurry C') (Ω ×ˢ I₀) :=
      (continuousOn_const (c := 1 / p)).fun_mul ((hφ_c0.fun_mul (hv_rpow p)).fun_mul hv_lap)
    have zA (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : A x t = 0 := by
      simp [A, φ_eq_zero_of_notMem x t h]
    have zB (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : B x t = 0 := by
      dsimp [B]; rw [gradient_φ_eq_zero_of_notMem x t h, inner_zero_right, mul_zero, mul_zero]
    have zC (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : C' x t = 0 := by
      simp [C', φ_eq_zero_of_notMem x t h]
    have iG := mkI fG cG zG
    have iA := mkI A cA zA
    have iB := mkI B cB zB
    have iC := mkI C' cC zC
    have hpt1 : ∫ z, Function.uncurry fJ z =
        ∫ z, (-(1 / p) * Function.uncurry fL z - M * Function.uncurry fG z +
            Function.uncurry Jr z) +
          (-Function.uncurry A z - (Function.uncurry B z + Function.uncurry C' z)) := by
      refine integral_congr_ae (.of_forall fun ⟨x, t⟩ ↦ ?_)
      by_cases h : (x, t) ∈ Ω ×ˢ I₀
      · have hvp1 : v x t ^ (-1 : ℝ) * v x t ^ p = v x t ^ (p - 1) := by
          rw [← Real.rpow_add (hv_pos x h.1 t h.2), add_comm, sub_eq_add_neg]
        have hvp2 : v x t ^ p * v x t ^ p = v x t ^ (2 * p) := by
          rw [← Real.rpow_add (hv_pos x h.1 t h.2), two_mul]
        have hg2q : ‖gradient (fun y ↦ v y t) x‖ ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ q =
            ‖gradient (fun y ↦ v y t) x‖ ^ (2 + q) := by
          rw [← Real.rpow_natCast ‖gradient (fun y ↦ v y t) x‖ 2, Nat.cast_ofNat,
            ← Real.rpow_add' (norm_nonneg _) h2pq.ne']
        dsimp [fJ, fL, fG, Jr, A, B, C']; rw [hpde x h.1 t h.2, ← hvp1, ← hvp2, ← hg2q]; ring
      · have hk : (x, t) ∉ tsupport (Function.uncurry φ) := fun hk ↦ h (hφ_supp hk)
        simp [zJ x t hk, zL x t hk, zG x t hk, zJr x t hk, zA x t hk, zB x t hk, zC x t hk]
    have hzero : ∫ z : EuclideanSpace ℝ (Fin N) × ℝ,
        (-Function.uncurry A z - (Function.uncurry B z + Function.uncurry C' z)) = 0 := by
      rw [integral_sub (f := fun z ↦ -Function.uncurry A z)
          (g := fun z ↦ Function.uncurry B z + Function.uncurry C' z) iA.neg (iB.add iC),
        integral_neg (f := Function.uncurry A),
        integral_add (f := Function.uncurry B) (g := Function.uncurry C') iB iC,
        ← mkP A cA zA, ← mkP B cB zB, ← mkP C' cC zC]
      have hB_eq : (∫ t in I₀, ∫ x in Ω, B x t) = (1 / p) * ∫ t in I₀, ∫ x in Ω,
          v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ := by
        simp only [B, integral_const_mul]
      have hC_eq : (∫ t in I₀, ∫ x in Ω, C' x t) =
          (1 / p) * ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ p * Δ (fun y ↦ v y t) x := by
        simp only [C', integral_const_mul]
      dsimp only [A]; rw [hB_eq, hC_eq, hspace_ibp, sub_self]
    have iLG' : Integrable
        (fun z ↦ -(1 / p) * Function.uncurry fL z - M * Function.uncurry fG z) volume :=
      (iL.const_mul (-(1 / p))).sub (iG.const_mul M)
    have iLGJ : Integrable
        (fun z ↦ -(1 / p) * Function.uncurry fL z - M * Function.uncurry fG z +
          Function.uncurry Jr z) volume := iLG'.add iJr
    have iABC : Integrable
        (fun z ↦ -Function.uncurry A z - (Function.uncurry B z + Function.uncurry C' z)) volume :=
      iA.neg.sub (iB.add iC)
    rw [hpt1,
      integral_add (f := fun z ↦ -(1 / p) * Function.uncurry fL z - M * Function.uncurry fG z +
        Function.uncurry Jr z)
        (g := fun z ↦ -Function.uncurry A z - (Function.uncurry B z + Function.uncurry C' z))
        iLGJ iABC,
      integral_add (f := fun z ↦ -(1 / p) * Function.uncurry fL z - M * Function.uncurry fG z)
        (g := Function.uncurry Jr) iLG' iJr,
      integral_sub (f := fun z ↦ -(1 / p) * Function.uncurry fL z)
        (g := fun z ↦ M * Function.uncurry fG z) (iL.const_mul _) (iG.const_mul _),
      integral_const_mul, integral_const_mul, hzero, add_zero]
  have hS_prod : α * I + β * J + γ * K ≤ ∫ z, Function.uncurry S0 z := by
    have hR_eq : (1 / 2 : ℝ) * (∫ t in I₀, ∫ x in Ω,
          ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ φ y t) x) +
        (∫ t in I₀, ∫ x in Ω, Δ (fun y ↦ v y t) x *
          ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) -
        k * (∫ t in I₀, ∫ x in Ω, v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
          ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) =
        ∫ z, Function.uncurry S0 z := by
      let F1 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
        ‖gradient (fun y ↦ v y t) x‖ ^ 2 * Δ (fun y ↦ φ y t) x
      let F2 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
        Δ (fun y ↦ v y t) x * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ
      let F3 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦
        v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 *
          ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ
      have c1 : ContinuousOn (Function.uncurry F1) (Ω ×ˢ I₀) :=
        (hv_grad.norm.fun_pow 2).fun_mul hφΔ_c0
      have c2 : ContinuousOn (Function.uncurry F2) (Ω ×ˢ I₀) :=
        hv_lap.fun_mul (hv_grad.inner hφg_c0)
      have c3 : ContinuousOn (Function.uncurry F3) (Ω ×ˢ I₀) :=
        ((hv_rpow (-1)).fun_mul (hv_grad.norm.fun_pow 2)).fun_mul (hv_grad.inner hφg_c0)
      have z1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : F1 x t = 0 := by
        simp [F1, laplacian_φ_eq_zero_of_notMem x t h]
      have z2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : F2 x t = 0 := by
        dsimp [F2]; rw [gradient_φ_eq_zero_of_notMem x t h, inner_zero_right, mul_zero]
      have z3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : F3 x t = 0 := by
        dsimp [F3]; rw [gradient_φ_eq_zero_of_notMem x t h, inner_zero_right, mul_zero]
      rw [mkP F1 c1 z1, mkP F2 c2 z2, mkP F3 c3 z3]
      have i1 := mkI F1 c1 z1; have i2 := mkI F2 c2 z2; have i3 := mkI F3 c3 z3
      have i12 : Integrable (fun z ↦ (1 / 2 : ℝ) * Function.uncurry F1 z + Function.uncurry F2 z)
          volume := (i1.const_mul (1 / 2 : ℝ)).add i2
      have hadd := integral_add (f := fun z ↦ (1 / 2 : ℝ) * Function.uncurry F1 z)
        (g := Function.uncurry F2) (i1.const_mul (1 / 2 : ℝ)) i2
      have hsub := integral_sub
        (f := fun z ↦ (1 / 2 : ℝ) * Function.uncurry F1 z + Function.uncurry F2 z)
        (g := fun z ↦ k * Function.uncurry F3 z) i12 (i3.const_mul k)
      rw [← integral_const_mul (f := Function.uncurry F1) (1 / 2 : ℝ),
        ← integral_const_mul (f := Function.uncurry F3) k, ← hadd, ← hsub]
      refine integral_congr_ae (.of_forall fun ⟨x, t⟩ ↦ ?_)
      by_cases h : (x, t) ∈ Ω ×ˢ I₀
      · dsimp [S0, F1, F2, F3]; rw [hpde x h.1 t h.2]; ring
      · have hk : (x, t) ∉ tsupport (Function.uncurry φ) := fun hk ↦ h (hφ_supp hk)
        simp only [Function.uncurry_apply_pair, z1 x t hk, z2 x t hk, z3 x t hk, zS0 x t hk]
        ring
    exact hR_eq ▸ hS_int
  have hS_moved : α * I + δ * L - β * G ≤
      (∫ z, Function.uncurry S0 z - β * Function.uncurry Jr z - γ * Function.uncurry Kr z) +
        (-γ) * F_θ := by
    have hSub : (∫ z, Function.uncurry S0 z - β * Function.uncurry Jr z -
          γ * Function.uncurry Kr z) =
        (∫ z, Function.uncurry S0 z) - β * (∫ z, Function.uncurry Jr z) -
          γ * (∫ z, Function.uncurry Kr z) := by
      have h1 : (∫ z, Function.uncurry S0 z - β * Function.uncurry Jr z -
            γ * Function.uncurry Kr z) =
          (∫ z, Function.uncurry S0 z - β * Function.uncurry Jr z) -
            ∫ z, γ * Function.uncurry Kr z :=
        integral_sub (f := fun z ↦ Function.uncurry S0 z - β * Function.uncurry Jr z)
          (g := fun z ↦ γ * Function.uncurry Kr z) (iS0.sub (iJr.const_mul β)) (iKr.const_mul γ)
      have h2 : (∫ z, Function.uncurry S0 z - β * Function.uncurry Jr z) =
          (∫ z, Function.uncurry S0 z) - ∫ z, β * Function.uncurry Jr z :=
        integral_sub (f := Function.uncurry S0) (g := fun z ↦ β * Function.uncurry Jr z)
          iS0 (iJr.const_mul β)
      rw [h1, h2, integral_const_mul, integral_const_mul]
    rw [hSub]
    have hδ_eq : δ = -β / p + γ := by dsimp [δ, β, γ]; ring
    rw [hδ_eq]
    have h1 : α * I + β * J + γ * K =
        α * I + (-β / p + γ) * L - β * G + β * (∫ z, Function.uncurry Jr z) +
          γ * (∫ z, Function.uncurry Kr z) + γ * F_θ := by rw [hJ_eq, hK_eq]; ring
    linarith only [hS_prod, h1]
  have hγ_nn : 0 ≤ -γ := by
    dsimp [γ]; rw [neg_div, neg_neg]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact div_nonneg (by linarith) (Nat.cast_nonneg N)
  have hγ_le1 : -γ ≤ 1 := by
    dsimp [γ]; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [neg_div, neg_neg, div_le_one hNp]; linarith
  have hβ_abs : |β| + 3 = C := by
    dsimp [β, C]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ) + 2) / (N : ℝ))]
  have hβ_leC : |β| ≤ C := by linarith only [hβ_abs]
  have hk_leC : |k| ≤ C := by
    dsimp [C]; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h1 : 1 ≤ ((N : ℝ) + 2) / (N : ℝ) := by rw [le_div_iff₀ hNp]; linarith
    nlinarith [abs_nonneg k]
  have hC_ge3 : 3 ≤ C := by
    dsimp [C]; linarith only [show 0 ≤ ((N : ℝ) + 2) / (N : ℝ) * |k| by positivity]
  have hpt_bd : ∀ z, Function.uncurry S0 z - β * Function.uncurry Jr z - γ * Function.uncurry Kr z ≤
      C * (Function.uncurry T1 z + Function.uncurry T2 z + Function.uncurry T3 z +
        Function.uncurry T4 z + Function.uncurry T5 z + Function.uncurry T6 z) := by
    rintro ⟨x, t⟩
    by_cases h : (x, t) ∈ Ω ×ˢ I₀
    · let g := ‖gradient (fun y ↦ v y t) x‖
      let gφ := ‖gradient (fun y ↦ φ y t) x‖
      let inn := ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ
      let vt := deriv (v x) t
      let D0 := vt - v x t ^ p - M * g ^ q
      have hφx := hφ0 x t
      have hvp := (hv_pos x h.1 t h.2).le
      have hvr1 := Real.rpow_nonneg hvp (-1 : ℝ)
      have hvrp := Real.rpow_nonneg hvp p
      have hgq : 0 ≤ g ^ q := Real.rpow_nonneg (norm_nonneg _) q
      have hin : |inn| ≤ g * gφ := abs_real_inner_le_norm _ _
      have bd {a b y : ℝ} (ha : |a| ≤ C) (hb : |y| ≤ b) : a * y ≤ C * b :=
        (le_abs_self _).trans ((abs_mul a y).symm ▸ mul_le_mul ha hb (abs_nonneg _) (by positivity))
      have bd0 {a b : ℝ} (ha : |a| ≤ C) (hb : 0 ≤ b) : a * b ≤ C * b :=
        bd ha (le_of_eq (abs_of_nonneg hb))
      have bdi {c y : ℝ} (hc : |c| ≤ C) : c * (y * inn) ≤ C * (gφ * (|y| * g)) :=
        bd hc (by
          rw [abs_mul]
          calc |y| * |inn| ≤ |y| * (g * gφ) := mul_le_mul_of_nonneg_left hin (abs_nonneg y)
            _ = gφ * (|y| * g) := by ring)
      have hbp : |β / p| ≤ |β| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < p)]; exact div_le_self (abs_nonneg β) hp.le
      have hγ_abs : |γ| ≤ 1 := by rwa [← abs_neg γ, abs_of_nonneg hγ_nn]
      have h2γ_abs : |2 * γ| ≤ 2 := by rw [abs_mul, abs_of_pos two_pos]; linarith only [hγ_abs]
      have h1 : (1 / 2 : ℝ) * (g ^ 2 * Δ (fun y ↦ φ y t) x) ≤
          C * (|Δ (fun y ↦ φ y t) x| * g ^ 2) :=
        bd (by rw [abs_of_pos (by positivity)]; linarith only [hC_ge3])
          (by rw [abs_mul, abs_of_nonneg (sq_nonneg g), mul_comm])
      have h2 := bdi (y := D0) (by rw [abs_one]; linarith only [hC_ge3])
      have h3 := bdi (y := f_θ x t) (by rw [abs_neg, abs_one]; linarith only [hC_ge3])
      have h4 : (-k) * (v x t ^ (-1 : ℝ) * g ^ 2 * inn) ≤
          C * (gφ * (v x t ^ (-1 : ℝ) * g ^ 3)) := by
        have h4a := bdi (y := v x t ^ (-1 : ℝ) * g ^ 2) (by rw [abs_neg]; exact hk_leC)
        rw [abs_of_nonneg (mul_nonneg hvr1 (sq_nonneg g))] at h4a
        calc (-k) * (v x t ^ (-1 : ℝ) * g ^ 2 * inn)
            ≤ C * (gφ * (v x t ^ (-1 : ℝ) * g ^ 2 * g)) := h4a
          _ = C * (gφ * (v x t ^ (-1 : ℝ) * g ^ 3)) := by ring
      have h5 : (-β) * (φ x t * v x t ^ (-1 : ℝ) * g ^ 2 * vt) ≤
          C * (φ x t * (v x t ^ (-1 : ℝ) * |vt| * g ^ 2)) :=
        bd (by rwa [abs_neg]) (by
          simp_rw [abs_mul, abs_of_nonneg hφx, abs_of_nonneg hvr1, abs_of_nonneg (sq_nonneg g)]
          ring_nf; rfl)
      have h6 : (-β / p) * (v x t ^ p * inn) ≤ C * (gφ * (v x t ^ p * g)) := by
        have h6a := bdi (c := -β / p) (y := v x t ^ p)
          (by rw [neg_div, abs_neg]; exact hbp.trans hβ_leC)
        rwa [abs_of_nonneg hvrp] at h6a
      have h7 : (-β / p) * (φ x t * v x t ^ p * vt) ≤ C * (φ x t * (v x t ^ p * |vt|)) :=
        bd (a := -β / p) (by rw [neg_div, abs_neg]; exact hbp.trans hβ_leC) (by
          simp_rw [abs_mul, abs_of_nonneg hφx, abs_of_nonneg hvrp]; ring_nf; rfl)
      have h8 : (β / p - 2 * γ) * (φ x t * (M * v x t ^ p * g ^ q)) ≤
          C * (φ x t * (M * v x t ^ p * g ^ q)) :=
        bd0 ((abs_sub _ _).trans (by
          have h2g : |2 * γ| = 2 * (-γ) := by
            rw [abs_mul, abs_of_pos two_pos, ← abs_neg γ, abs_of_nonneg hγ_nn]
          linarith only [hbp, h2g, hγ_le1, hβ_abs])) (by positivity)
      have h9 : (β / p) * (φ x t * v x t ^ p * f_θ x t) ≤ C * (φ x t * v x t ^ p * |f_θ x t|) :=
        bd (hbp.trans hβ_leC) (by simp_rw [abs_mul, abs_of_nonneg hφx, abs_of_nonneg hvrp]; rfl)
      have h10 : β * (φ x t * v x t ^ (-1 : ℝ) * g ^ 2 * f_θ x t) ≤
          C * (φ x t * v x t ^ (-1 : ℝ) * g ^ 2 * |f_θ x t|) :=
        bd hβ_leC (by
          simp_rw [abs_mul, abs_of_nonneg hφx, abs_of_nonneg hvr1, abs_of_nonneg (sq_nonneg g)]
          rfl)
      have h11 : (-γ) * (φ x t * vt ^ 2) ≤ C * (φ x t * vt ^ 2) :=
        bd0 (by rw [abs_neg]; linarith only [hγ_abs, hC_ge3]) (by positivity)
      have h12 : (-γ) * (φ x t * (M ^ 2 * g ^ (2 * q))) ≤
          C * (φ x t * (M ^ 2 * g ^ (2 * q))) :=
        bd0 (by rw [abs_neg]; linarith only [hγ_abs, hC_ge3]) (by positivity)
      have h13 : (2 * γ) * (φ x t * (M * vt * g ^ q)) ≤ C * (φ x t * (M * |vt| * g ^ q)) :=
        bd (by linarith only [h2γ_abs, hC_ge3])
          (by simp_rw [abs_mul, abs_of_nonneg hφx, abs_of_nonneg hM, abs_of_nonneg hgq]; rfl)
      have h14 : (-γ * (2 / (p + 1))) * (deriv (φ x) t * v x t ^ (p + 1)) ≤
          C * (|deriv (φ x) t| * v x t ^ (p + 1)) :=
        bd (by
          rw [abs_mul, abs_of_nonneg hγ_nn, abs_of_nonneg (by positivity : 0 ≤ 2 / (p + 1))]
          have : 2 / (p + 1) ≤ 1 := div_le_one_of_le₀ (by linarith only [hp]) (by positivity)
          nlinarith only [hγ_nn, hγ_le1, this, hC_ge3])
          (by rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hvp (p + 1))])
      have hsum_l : Function.uncurry S0 (x, t) - β * Function.uncurry Jr (x, t) -
            γ * Function.uncurry Kr (x, t) =
          (1 / 2 : ℝ) * (g ^ 2 * Δ (fun y ↦ φ y t) x) + (1 : ℝ) * (D0 * inn) +
          (-1 : ℝ) * (f_θ x t * inn) + (-k) * (v x t ^ (-1 : ℝ) * g ^ 2 * inn) +
          (-β) * (φ x t * v x t ^ (-1 : ℝ) * g ^ 2 * vt) + (-β / p) * (v x t ^ p * inn) +
          (-β / p) * (φ x t * v x t ^ p * vt) +
          (β / p - 2 * γ) * (φ x t * (M * v x t ^ p * g ^ q)) +
          (β / p) * (φ x t * v x t ^ p * f_θ x t) +
          β * (φ x t * v x t ^ (-1 : ℝ) * g ^ 2 * f_θ x t) +
          (-γ) * (φ x t * vt ^ 2) + (-γ) * (φ x t * (M ^ 2 * g ^ (2 * q))) +
          (2 * γ) * (φ x t * (M * vt * g ^ q)) +
          (-γ * (2 / (p + 1))) * (deriv (φ x) t * v x t ^ (p + 1)) := by
        dsimp [S0, Jr, Kr, g, inn, vt, D0]; ring
      have hsum_r : C * (Function.uncurry T1 (x, t) + Function.uncurry T2 (x, t) +
            Function.uncurry T3 (x, t) + Function.uncurry T4 (x, t) +
            Function.uncurry T5 (x, t) + Function.uncurry T6 (x, t)) =
          C * (|Δ (fun y ↦ φ y t) x| * g ^ 2) + C * (gφ * (|D0| * g)) +
          C * (gφ * (|f_θ x t| * g)) + C * (gφ * (v x t ^ (-1 : ℝ) * g ^ 3)) +
          C * (φ x t * (v x t ^ (-1 : ℝ) * |vt| * g ^ 2)) + C * (gφ * (v x t ^ p * g)) +
          C * (φ x t * (v x t ^ p * |vt|)) + C * (φ x t * (M * v x t ^ p * g ^ q)) +
          C * (φ x t * v x t ^ p * |f_θ x t|) +
          C * (φ x t * v x t ^ (-1 : ℝ) * g ^ 2 * |f_θ x t|) + C * (φ x t * vt ^ 2) +
          C * (φ x t * (M ^ 2 * g ^ (2 * q))) + C * (φ x t * (M * |vt| * g ^ q)) +
          C * (|deriv (φ x) t| * v x t ^ (p + 1)) := by
        dsimp [T1, T2, T3, T4, T5, T6, g, gφ, vt, D0]; ring
      rw [hsum_l, hsum_r]
      linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    · have hk : (x, t) ∉ tsupport (Function.uncurry φ) := fun hk ↦ h (hφ_supp hk)
      simp [zS0 x t hk, zJr x t hk, zKr x t hk,
        zT1 x t hk, zT2 x t hk, zT3 x t hk, zT4 x t hk, zT5 x t hk, zT6 x t hk]
  have iT1 := mkI T1 cT1 zT1; have iT2 := mkI T2 cT2 zT2; have iT3 := mkI T3 cT3 zT3
  have iT4 := mkI T4 cT4 zT4; have iT5 := mkI T5 cT5 zT5; have iT6 := mkI T6 cT6 zT6
  have iT12 : Integrable (fun z ↦ Function.uncurry T1 z + Function.uncurry T2 z) volume :=
    iT1.add iT2
  have iT13 : Integrable (fun z ↦ (Function.uncurry T1 z + Function.uncurry T2 z) +
      Function.uncurry T3 z) volume := iT12.add iT3
  have iT14 : Integrable (fun z ↦ ((Function.uncurry T1 z + Function.uncurry T2 z) +
      Function.uncurry T3 z) + Function.uncurry T4 z) volume := iT13.add iT4
  have iT15 : Integrable (fun z ↦ (((Function.uncurry T1 z + Function.uncurry T2 z) +
      Function.uncurry T3 z) + Function.uncurry T4 z) + Function.uncurry T5 z) volume :=
    iT14.add iT5
  have iT16 : Integrable (fun z ↦ ((((Function.uncurry T1 z + Function.uncurry T2 z) +
      Function.uncurry T3 z) + Function.uncurry T4 z) + Function.uncurry T5 z) +
      Function.uncurry T6 z) volume := iT15.add iT6
  have iLHS : Integrable
      (fun z ↦ Function.uncurry S0 z - β * Function.uncurry Jr z - γ * Function.uncurry Kr z)
      volume := (iS0.sub (iJr.const_mul β)).sub (iKr.const_mul γ)
  have hint_mono := integral_mono iLHS (iT16.const_mul C) hpt_bd
  rw [integral_const_mul (f := fun z ↦ Function.uncurry T1 z + Function.uncurry T2 z +
      Function.uncurry T3 z + Function.uncurry T4 z + Function.uncurry T5 z +
      Function.uncurry T6 z) C,
    integral_add (f := fun z ↦ Function.uncurry T1 z + Function.uncurry T2 z +
      Function.uncurry T3 z + Function.uncurry T4 z + Function.uncurry T5 z)
      (g := Function.uncurry T6) iT15 iT6,
    integral_add (f := fun z ↦ Function.uncurry T1 z + Function.uncurry T2 z +
      Function.uncurry T3 z + Function.uncurry T4 z) (g := Function.uncurry T5) iT14 iT5,
    integral_add (f := fun z ↦ Function.uncurry T1 z + Function.uncurry T2 z +
      Function.uncurry T3 z) (g := Function.uncurry T4) iT13 iT4,
    integral_add (f := fun z ↦ Function.uncurry T1 z + Function.uncurry T2 z)
      (g := Function.uncurry T3) iT12 iT3,
    integral_add (f := Function.uncurry T1) (g := Function.uncurry T2) iT1 iT2,
    ← mkP T1 cT1 zT1, ← mkP T2 cT2 zT2, ← mkP T3 cT3 zT3,
    ← mkP T4 cT4 zT4, ← mkP T5 cT5 zT5, ← mkP T6 cT6 zT6] at hint_mono
  have hFθ_bd : (-γ) * F_θ ≤ C * |F_θ| :=
    (mul_le_mul_of_nonneg_left (le_abs_self F_θ) hγ_nn).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hγ_le1, hC_ge3]) (abs_nonneg F_θ))
  linarith only [hS_moved, hint_mono, hFθ_bd]

end EstU2p

section YoungAndCutoff

/-- Quadratic Young inequality with weight `ε > 0`. -/
theorem young_two {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 := by
  have hsq : 0 ≤ (2 * ε * a - b) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * ε := by linarith
  rw [← sub_nonneg]
  have hid : ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 - a * b = (2 * ε * a - b) ^ 2 / (4 * ε) := by
    field_simp [hε.ne']; ring
  rw [hid]
  exact div_nonneg hsq h4.le

private lemma holderConjugate_div {r : ℝ} (hr : 1 < r) : r.HolderConjugate (r / (r - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hr, ?_⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp [hr0, hr1]; ring

private def youngConst (r ε : ℝ) : ℝ :=
  ((ε * r) ^ (-(r⁻¹))) ^ (r / (r - 1)) / (r / (r - 1))

private lemma youngConst_pos {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) : 0 < youngConst r ε := by
  dsimp [youngConst]
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  exact div_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (mul_pos hε hr0) _) _) (div_pos hr0 hr1)

private lemma young_rpow_eps {a b r ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 < r) (hε : 0 < ε) :
    a * b ≤ ε * a ^ r + youngConst r ε * b ^ (r / (r - 1)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let q : ℝ := r / (r - 1)
  have hq : 0 < q := div_pos hr0 hr1
  let c : ℝ := (ε * r) ^ (r⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos hε hr0) _
  have hmul : a * b = (c * a) * (c⁻¹ * b) := by field_simp [hc.ne']
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hc.le ha)
    (mul_nonneg (inv_nonneg.mpr hc.le) hb) (holderConjugate_div hr)
  rw [← hmul] at hy
  have h1 : (c * a) ^ r / r = ε * a ^ r := by
    rw [Real.mul_rpow hc.le ha, ← Real.rpow_mul (mul_pos hε hr0).le, inv_mul_cancel₀ hr0.ne',
      Real.rpow_one]
    field_simp [hr0.ne']
  have h2 : (c⁻¹ * b) ^ q / q = youngConst r ε * b ^ q := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hb, ← Real.rpow_neg (mul_pos hε hr0).le]
    dsimp [youngConst, q]; ring
  dsimp only [q] at h2; rw [h1, h2] at hy; exact hy

/-- Existence of the Young constant `C(r, ε) > 0` such that
`a * b ≤ ε * a^r + C * b^(r/(r-1))` for all `a, b ≥ 0`. -/
theorem exists_young_rpow_eps {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∃ C > 0, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a * b ≤ ε * a ^ r + C * b ^ (r / (r - 1)) :=
  ⟨youngConst r ε, youngConst_pos hr hε, fun ha hb ↦ young_rpow_eps ha hb hr hε⟩

private lemma norm_bound_closure_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ : ℝ} (hr₀ : 0 < r₀) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h_in : ∀ x, ‖x‖ < r₀ → f x ≤ g x) (hf_out : ∀ x, r₀ < ‖x‖ → f x = 0)
    (hg_nn : ∀ x, 0 ≤ g x) (x : E) : f x ≤ g x := by
  rcases lt_trichotomy ‖x‖ r₀ with hlt | heq | hgt
  · exact h_in x hlt
  · have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using ht0.smul (tendsto_const_nhds (x := x))
    refine le_of_tendsto_of_tendsto ((hf.tendsto x).comp hlim) ((hg.tendsto x).comp hlim)
      (.of_forall fun n ↦ h_in _ ?_)
    have h1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      linarith
    rw [norm_smul, Real.norm_of_nonneg h1, heq]
    nlinarith
  · rw [hf_out x hgt]; exact hg_nn x

/-- Parabolic Bernstein cutoff `\eqref{phi-t}` (`main.tex:921-929`) on `Q_R = B_R × (-R², R²)`
for any `R > 0` and `αbar ∈ (0, 1)`. -/
theorem exists_parabolic_bernstein_cutoff {N : ℕ} (_hN : 0 < N) {αbar : ℝ}
    (hα0 : 0 < αbar) (hα1 : αbar < 1) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      ContDiff ℝ 2 (Function.uncurry φ) ∧
      HasCompactSupport (Function.uncurry φ) ∧
      tsupport (Function.uncurry φ) ⊆ Metric.ball 0 R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2) ∧
      (∀ x t, 0 ≤ φ x t ∧ φ x t ≤ 1) ∧
      (∀ x, ‖x‖ ≤ R / 2 → ∀ t, |t| ≤ R ^ 2 / 2 → φ x t = 1) ∧
      (∀ x t, φ x t = 0 →
        gradient (fun y ↦ φ y t) x = 0 ∧ Δ (fun y ↦ φ y t) x = 0 ∧ deriv (φ x) t = 0) ∧
      (∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C * R⁻¹ * φ x t ^ αbar) ∧
      (∀ x t, |Δ (fun y ↦ φ y t) x| ≤ C * R ^ (-2 : ℝ) * φ x t ^ αbar) ∧
      (∀ x t, |deriv (φ x) t| ≤ C * R ^ (-2 : ℝ) * φ x t ^ αbar) := by
  obtain ⟨Cx, hCx, η, hη_cd, hη_rng, hη_one, hη_zero, _, hη_g, hη_f2⟩ :=
    exists_bernstein_cutoff (0 : EuclideanSpace ℝ (Fin N)) one_pos hα0 hα1
  obtain ⟨Ct, hCt, ηt, hηt_cd, hηt_rng, hηt_one, hηt_zero, _, hηt_g, _⟩ :=
    exists_bernstein_cutoff (0 : EuclideanSpace ℝ (Fin 1)) one_pos hα0 hα1
  let u1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have hu1_norm : ‖u1‖ = 1 := by
    have hsq : ‖u1‖ ^ 2 = 1 := by simp [EuclideanSpace.norm_sq_eq, u1]
    nlinarith [norm_nonneg u1]
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • u1
  have he1_norm (t : ℝ) : ‖e1 t‖ = |t| := by
    rw [norm_smul, Real.norm_eq_abs, hu1_norm, mul_one]
  let χ : ℝ → ℝ := fun t ↦ ηt (e1 t)
  have hχ_cd : ContDiff ℝ 2 χ := hηt_cd.comp (contDiff_id.smul contDiff_const)
  let Ctr : ℝ :=
    max ‖(TauCeti.traceL : (EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ)‖ 1
  let C : ℝ := max (Ctr * Cx) Ct
  have hC : 0 < C := lt_of_lt_of_le hCt (le_max_right _ _)
  have hη_grad_all : ∀ x, ‖gradient η x‖ ≤ Cx * η x ^ αbar :=
    norm_bound_closure_ball (r₀ := 3 / 4) (by norm_num)
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((hη_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero)).norm
      (continuous_const.mul (hη_cd.continuous.rpow_const fun _ ↦ Or.inr hα0.le))
      (fun x hx ↦ by simpa using hη_g x (by simpa using hx))
      (fun x hx ↦ by
        have hev : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
            fun y hy ↦ hη_zero y (by simpa using hy.le)
        simp [gradient, hev.fderiv_eq])
      fun x ↦ mul_nonneg hCx.le (Real.rpow_nonneg (hη_rng x).1 _)
  have hη_Δ_all : ∀ x, |Δ η x| ≤ Ctr * Cx * η x ^ αbar :=
    norm_bound_closure_ball (r₀ := 3 / 4) (by norm_num)
      hη_cd.continuous_laplacian.abs
      (continuous_const.mul (hη_cd.continuous.rpow_const fun _ ↦ Or.inr hα0.le))
      (fun y hy ↦ by
        have hf2 := hη_f2 y (by simpa using hy)
        have hinv : 0 ≤ (η y)⁻¹ * ‖gradient η y‖ ^ 2 :=
          mul_nonneg (inv_nonneg.mpr (hη_rng y).1) (sq_nonneg _)
        simp only [Real.one_rpow, mul_one] at hf2
        have hf2_le : ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ Cx * η y ^ αbar := by linarith
        have htr : |Δ η y| ≤ Ctr * ‖fderiv ℝ (fderiv ℝ η) y‖ := by
          rw [TauCeti.laplacian_eq_traceL, ← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        calc |Δ η y| ≤ Ctr * (Cx * η y ^ αbar) :=
              htr.trans (mul_le_mul_of_nonneg_left hf2_le (le_trans zero_le_one (le_max_right _ _)))
          _ = _ := by ring)
      (fun x hx ↦ by
        have hev : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
            fun y hy ↦ hη_zero y (by simpa using hy.le)
        have hf1 : fderiv ℝ η =ᶠ[𝓝 x] 0 := hev.eventually_nhds.mono fun y hy ↦ by
          simpa using Filter.EventuallyEq.fderiv_eq hy
        rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]; simp)
      fun x ↦ mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hCx.le)
        (Real.rpow_nonneg (hη_rng x).1 _)
  have hχ_dt_all : ∀ t, |deriv χ t| ≤ Ct * χ t ^ αbar :=
    norm_bound_closure_ball (r₀ := 3 / 4) (by norm_num)
      (hχ_cd.continuous_deriv (by norm_num)).abs
      (continuous_const.mul (hχ_cd.continuous.rpow_const fun _ ↦ Or.inr hα0.le))
      (fun t ht ↦ by
        have hd : HasDerivAt χ (fderiv ℝ ηt (e1 t) u1) t :=
          ((hηt_cd.differentiable (by norm_num) (e1 t)).hasFDerivAt).comp_hasDerivAt t
            (((hasDerivAt_id t).smul_const u1).congr_deriv (one_smul ℝ u1))
        have hle1 : |deriv χ t| ≤ ‖gradient ηt (e1 t)‖ := by
          rw [hd.deriv, ← Real.norm_eq_abs, gradient, LinearIsometryEquiv.norm_map]
          simpa [hu1_norm] using ContinuousLinearMap.le_opNorm (fderiv ℝ ηt (e1 t)) u1
        have hle2 := hηt_g (e1 t) (by simpa [he1_norm, Real.norm_eq_abs] using ht)
        simp only [inv_one, mul_one] at hle2
        exact hle1.trans hle2)
      (fun t ht ↦ by
        have hev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds ht)
            fun s hs ↦ hηt_zero (e1 s) (by simpa [he1_norm] using hs.le)
        rw [hev.deriv_eq, deriv_const, abs_zero])
      fun t ↦ mul_nonneg hCt.le (Real.rpow_nonneg (hηt_rng (e1 t)).1 _)
  have hle_rpow : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a ≤ a ^ αbar := fun a ha0 ha1 ↦ by
    rcases eq_or_lt_of_le ha0 with rfl | hap
    · simp [Real.zero_rpow hα0.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hap ha1 hα1.le
  have bd_prod {a b v s c₁ c₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
      (hva : 0 ≤ v) (hvs : v ≤ c₁ * b ^ αbar) (hc : c₁ ≤ c₂) (hs : 0 ≤ s) :
      a * (s * v) ≤ c₂ * s * (a * b) ^ αbar :=
    calc a * (s * v) ≤ a ^ αbar * (s * (c₁ * b ^ αbar)) :=
          mul_le_mul (hle_rpow a ha0 ha1) (mul_le_mul_of_nonneg_left hvs hs)
            (mul_nonneg hs hva) (Real.rpow_nonneg ha0 _)
      _ = c₁ * s * (a * b) ^ αbar := by rw [Real.mul_rpow ha0 hb0]; ring
      _ ≤ c₂ * s * (a * b) ^ αbar := by gcongr
  refine ⟨C, hC, fun {R} hR ↦ ?_⟩
  let s2 : ℝ := R ^ (-2 : ℝ)
  have hs2 : s2 = (R ^ 2)⁻¹ := by dsimp [s2]; rw [Real.rpow_neg hR.le, Real.rpow_two]
  have hs2_nn : 0 ≤ s2 := Real.rpow_nonneg hR.le _
  let φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ η (R⁻¹ • x) * χ (s2 * t)
  have hφ_cd : ContDiff ℝ 2 (Function.uncurry φ) :=
    (hη_cd.comp ((contDiff_const (c := R⁻¹)).smul contDiff_fst)).mul
      (hχ_cd.comp ((contDiff_const (c := s2)).mul contDiff_snd))
  let K : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
    Metric.closedBall 0 (3 * R / 4) ×ˢ Set.Icc (-(3 * R ^ 2 / 4)) (3 * R ^ 2 / 4)
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 (3 * R / 4)).prod isCompact_Icc
  have hφ_supp_K : tsupport (Function.uncurry φ) ⊆ K := by
    refine closure_minimal (fun z hz ↦ ?_) hK_cpt.isClosed
    by_contra hzK
    simp only [Function.mem_support, ne_eq] at hz
    rcases not_and_or.mp hzK with hx | ht
    · have h1 : 3 * R / 4 ≤ ‖z.1‖ :=
        le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      have hge : 3 / 4 ≤ ‖R⁻¹ • z.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        calc (3 : ℝ) / 4 = R⁻¹ * (3 * R / 4) := by field_simp [hR.ne']
          _ ≤ R⁻¹ * ‖z.1‖ := by gcongr
      exact hz (by dsimp only [Function.uncurry, φ]; rw [hη_zero _ (by simpa using hge), zero_mul])
    · have h1 : 3 * R ^ 2 / 4 ≤ |z.2| := by
        rcases not_and_or.mp ht with h1 | h2
        · have : z.2 < -(3 * R ^ 2 / 4) := lt_of_not_ge h1
          rw [abs_of_neg (by linarith [pow_pos hR 2])]; linarith
        · have : 3 * R ^ 2 / 4 < z.2 := lt_of_not_ge h2
          rw [abs_of_pos (by linarith [pow_pos hR 2])]; linarith
      have hge : 3 / 4 ≤ |s2 * z.2| := by
        rw [abs_mul, abs_of_nonneg hs2_nn, hs2]
        calc (3 : ℝ) / 4 = (R ^ 2)⁻¹ * (3 * R ^ 2 / 4) := by field_simp [(pow_pos hR 2).ne']
          _ ≤ (R ^ 2)⁻¹ * |z.2| := by gcongr
      exact hz (by
        dsimp only [Function.uncurry, φ, χ]
        rw [hηt_zero _ (by simpa [he1_norm, sub_zero] using hge), mul_zero])
  have hφ_cpt : HasCompactSupport (Function.uncurry φ) :=
    hK_cpt.of_isClosed_subset (isClosed_tsupport _) hφ_supp_K
  have hφ_supp : tsupport (Function.uncurry φ) ⊆ Metric.ball 0 R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2) :=
    hφ_supp_K.trans fun z hz ↦ by
      have hz1 := Metric.mem_closedBall.mp hz.1; rw [dist_zero_right] at hz1
      exact ⟨by simp only [Metric.mem_ball, dist_zero_right]; linarith,
        ⟨by linarith [hz.2.1, pow_pos hR 2], by linarith [hz.2.2, pow_pos hR 2]⟩⟩
  have hf_x (t y) : fderiv ℝ (fun w ↦ φ w t) y = (χ (s2 * t) * R⁻¹) • fderiv ℝ η (R⁻¹ • y) := by
    have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ R⁻¹ • w)
        (R⁻¹ • ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).const_smul R⁻¹
    have hcomp := ((hη_cd.differentiable (by norm_num) (R⁻¹ • y)).hasFDerivAt.comp y hd1).mul_const
      (χ (s2 * t))
    have h1 := hcomp.fderiv
    change fderiv ℝ (fun w ↦ φ w t) y = _ at h1
    rw [h1]
    ext v; simp; ring
  have hφ_grad : ∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C * R⁻¹ * φ x t ^ αbar := fun x t ↦ by
    have hg : gradient (fun y ↦ φ y t) x = (χ (s2 * t) * R⁻¹) • gradient η (R⁻¹ • x) := by
      rw [gradient, hf_x, map_smul, ← gradient]
    dsimp only [φ]
    rw [hg, norm_smul, Real.norm_of_nonneg (mul_nonneg (hηt_rng _).1 (inv_nonneg.mpr hR.le)),
      mul_assoc, mul_comm (η (R⁻¹ • x)) (χ (s2 * t))]
    exact bd_prod (hηt_rng _).1 (hηt_rng _).2 (hη_rng _).1 (norm_nonneg _) (hη_grad_all _)
      ((le_mul_of_one_le_left hCx.le (le_max_right _ _)).trans (le_max_left _ _))
      (inv_nonneg.mpr hR.le)
  have hφ_Δ : ∀ x t, |Δ (fun y ↦ φ y t) x| ≤ C * R ^ (-2 : ℝ) * φ x t ^ αbar := fun x t ↦ by
    have hΔ : Δ (fun y ↦ φ y t) x = χ (s2 * t) * (s2 * Δ η (R⁻¹ • x)) := by
      have hfn : fderiv ℝ (fun w ↦ φ w t) =
          fun y ↦ (χ (s2 * t) * R⁻¹) • fderiv ℝ η (R⁻¹ • y) := funext (hf_x t)
      have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ R⁻¹ • w)
          (R⁻¹ • ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).const_smul R⁻¹
      have hfd := ((((hη_cd.fderiv_right (by norm_num)).differentiable one_ne_zero
          (R⁻¹ • x)).hasFDerivAt.comp x hd1).const_smul (χ (s2 * t) * R⁻¹)).fderiv
      change fderiv ℝ (fun y ↦ (χ (s2 * t) * R⁻¹) • fderiv ℝ η (R⁻¹ • y)) x = _ at hfd
      have hcmp : (fderiv ℝ (fderiv ℝ η) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ _) =
          R⁻¹ • fderiv ℝ (fderiv ℝ η) (R⁻¹ • x) := by ext v w; simp
      rw [TauCeti.laplacian_eq_traceL, hfn, hfd, hcmp, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, ← TauCeti.laplacian_eq_traceL, hs2]
      field_simp [hR.ne']
    dsimp only [φ]
    rw [hΔ, abs_mul, abs_mul, abs_of_nonneg (hηt_rng _).1, abs_of_nonneg hs2_nn,
      mul_comm (η (R⁻¹ • x)) (χ (s2 * t))]
    exact bd_prod (hηt_rng _).1 (hηt_rng _).2 (hη_rng _).1 (abs_nonneg _) (hη_Δ_all _)
      (le_max_left _ _) hs2_nn
  have hφ_dt : ∀ x t, |deriv (φ x) t| ≤ C * R ^ (-2 : ℝ) * φ x t ^ αbar := fun x t ↦ by
    have hdt : deriv (φ x) t = η (R⁻¹ • x) * (s2 * deriv χ (s2 * t)) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s2 * s) s2 t := by
        simpa using (hasDerivAt_id t).const_mul s2
      have hcomp := (((hχ_cd.differentiable (by norm_num) (s2 * t)).hasDerivAt.comp t
        hd1).const_mul (η (R⁻¹ • x))).deriv
      change deriv (φ x) t = _ at hcomp
      rw [hcomp]; ring
    dsimp only [φ]
    rw [hdt, abs_mul, abs_mul, abs_of_nonneg (hη_rng _).1, abs_of_nonneg hs2_nn]
    exact bd_prod (hη_rng _).1 (hη_rng _).2 (hηt_rng _).1 (abs_nonneg _) (hχ_dt_all _)
      (le_max_right _ _) hs2_nn
  refine ⟨φ, hφ_cd, hφ_cpt, hφ_supp,
    fun x t ↦ ⟨mul_nonneg (hη_rng _).1 (hηt_rng _).1,
      (mul_le_of_le_one_left (hηt_rng _).1 (hη_rng _).2).trans (hηt_rng _).2⟩,
    fun x hx t ht ↦ ?_, fun x t h0 ↦ ?_, hφ_grad, hφ_Δ, hφ_dt⟩
  · have hx1 : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      calc R⁻¹ * ‖x‖ ≤ R⁻¹ * (R / 2) := by gcongr
        _ = 1 / 2 := by field_simp [hR.ne']
    have ht1 : |s2 * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hs2_nn, hs2]
      calc (R ^ 2)⁻¹ * |t| ≤ (R ^ 2)⁻¹ * (R ^ 2 / 2) := by gcongr
        _ = 1 / 2 := by field_simp [(pow_pos hR 2).ne']
    simp [φ, χ, hη_one _ (by simpa using hx1), hηt_one _ (by rw [sub_zero, he1_norm]; exact ht1)]
  · have h1 := hφ_grad x t; have h2 := hφ_Δ x t; have h3 := hφ_dt x t
    rw [h0, Real.zero_rpow hα0.ne', mul_zero] at h1 h2 h3
    exact ⟨norm_le_zero_iff.mp h1, abs_nonpos_iff.mp h2, abs_nonpos_iff.mp h3⟩

end YoungAndCutoff

end Papers.arxiv_2408_02893
