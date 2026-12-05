module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Papers.arxiv_2408_10213.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Global Well-Posedness and Convex-Hull Bounds for the Continuous Motsch–Tadmor Model

This module establishes global existence and uniqueness (`∃!`) of forward solutions (`t ≥ 0`)
to the continuous Motsch–Tadmor ODE (`eq: conti_MT` / `B-0-0-0`) under `IsMTKernel a c₁ c₂ Lₐ`
and `0 ≤ κ`, together with the uniform velocity convex-hull bound, coordinate Lipschitz estimates
for `mtVelRHS`, and continuity/integration helpers for continuous solutions.

## Main declarations

- `norm_commWeight_sub_pair_le`, `norm_mtVelRHS_sub_le`: Lipschitz estimates on normalized weights
  and velocity right-hand sides on bounded velocity sets.
- `continuousMT_norm_vel_le`: uniform convex-hull velocity norm bound `‖V t i‖ ≤ M₀`.
- `existsUnique_continuousMTSol`: global existence and uniqueness of forward solutions to the
  continuous Motsch–Tadmor ODE under `IsMTKernel a c₁ c₂ Lₐ` and `0 ≤ κ`.
- `continuousMT_pos_continuousOn`, `continuousMT_vel_continuousOn`,
  `continuousMT_diam_pos_continuousOn`, `continuousMT_diam_vel_continuousOn`,
  `intervalIntegral_vel_eq_sub`: continuity and FTC helpers on `[0, ∞)`.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`), Section 2.1–2.2 & Section 3.3:
  - `\label{eq: conti_MT}`, `\label{B-0-0-0}`: `existsUnique_continuousMTSol`,
    `continuousMT_norm_vel_le`.
  - `\label{eq: a_lip}` / Section 3.3 well-posedness bounds: `norm_commWeight_sub_pair_le`,
    `norm_mtVelRHS_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2408_10213

section AlgebraicAndContinuity

/-- Coordinatewise `ℓ²` projection bound `‖Z i‖ ≤ ‖Z‖` for a particle ensemble. -/
theorem norm_apply_le_norm {N d : ℕ} (Z : ParticleEnsemble N d) (i : Fin N) :
    ‖Z i‖ ≤ ‖Z‖ := by
  have hsq : ‖Z i‖ ^ 2 ≤ ∑ k : Fin N, ‖Z k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin N ↦ ‖Z k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← PiLp.norm_sq_eq_of_L2] at hsq
  exact le_of_sq_le_sq hsq (norm_nonneg Z)

private lemma norm_mtPhaseSpace_toLp_le {N d : ℕ} (A B : ParticleEnsemble N d) :
    ‖(WithLp.toLp 2 (A, B) : MTPhaseSpace N d)‖ ≤ ‖A‖ + ‖B‖ := by
  have hsq : ‖(WithLp.toLp 2 (A, B) : MTPhaseSpace N d)‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2
    nlinarith [norm_nonneg A, norm_nonneg B]
  exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg A) (norm_nonneg B))

/-- Left-hand maximum principle: if `g` achieves its maximum on `[s, T]` at `t` with `s < t ≤ T`
and is differentiable at `t`, then `0 ≤ g'`. -/
theorem deriv_nonneg_of_isMaxOn_Icc_of_lt {g : ℝ → ℝ} {g' s T t : ℝ}
    (hg : HasDerivAt g g' t) (hmax : IsMaxOn g (Set.Icc s T) t)
    (hst : s < t) (htT : t ≤ T) : 0 ≤ g' := by
  have hmem : Set.Ioo s t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hst
  have hev : ∀ᶠ u in 𝓝[<] t, 0 ≤ slope g t u := by
    refine Filter.eventually_of_mem hmem fun u hu ↦ ?_
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (hmax ⟨hu.1.le, hu.2.le.trans htT⟩)) (sub_neg.mpr hu.2).le
  have htend : Tendsto (slope g t) (𝓝[<] t) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsWithin_mono t fun _ h ↦ h.ne)
  exact ge_of_tendsto htend hev

/-- Pairwise Lipschitz bound on normalized communication weights with respect to full
position ensembles: `|φ_{ij}(X) - φ_{ij}(X')| ≤ 2 * phiLip * ‖X - X'‖`. -/
theorem norm_commWeight_sub_pair_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (X X' : ParticleEnsemble N d) (i j : Fin N) :
    |commWeight a X i j - commWeight a X' i j| ≤
      2 * (Lₐ / ((N : ℝ) * c₁)) * (1 + c₂ / c₁) * ‖X - X'‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₁ : 0 < c₁ := ha.c₁_pos
  have hc₂ : 0 < c₂ := ha.c₂_pos
  have hLₐ : 0 < Lₐ := ha.Lₐ_pos
  have hpair : ∀ k : Fin N, |a ‖X i - X k‖ - a ‖X' i - X' k‖| ≤ 2 * Lₐ * ‖X - X'‖ := by
    intro k
    have hdiff : |‖X i - X k‖ - ‖X' i - X' k‖| ≤ 2 * ‖X - X'‖ := by
      calc
        |‖X i - X k‖ - ‖X' i - X' k‖|
            ≤ ‖(X i - X k) - (X' i - X' k)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(X - X') i - (X - X') k‖ := by
              congr 1; simp only [PiLp.sub_apply]; abel
        _ ≤ ‖(X - X') i‖ + ‖(X - X') k‖ := norm_sub_le _ _
        _ ≤ ‖X - X'‖ + ‖X - X'‖ :=
              add_le_add (norm_apply_le_norm (X - X') i) (norm_apply_le_norm (X - X') k)
        _ = 2 * ‖X - X'‖ := by ring
    calc
      |a ‖X i - X k‖ - a ‖X' i - X' k‖|
          ≤ Lₐ * |‖X i - X k‖ - ‖X' i - X' k‖| :=
            ha.lipschitz _ (norm_nonneg _) _ (norm_nonneg _)
      _ ≤ Lₐ * (2 * ‖X - X'‖) := mul_le_mul_of_nonneg_left hdiff hLₐ.le
      _ = 2 * Lₐ * ‖X - X'‖ := by ring
  let S : ℝ := ∑ k : Fin N, a ‖X i - X k‖
  let S' : ℝ := ∑ k : Fin N, a ‖X' i - X' k‖
  have hS_lo : (N : ℝ) * c₁ ≤ S := by
    calc
      (N : ℝ) * c₁ = ∑ _k : Fin N, c₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ S := Finset.sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).1
  have hS'_lo : (N : ℝ) * c₁ ≤ S' := by
    calc
      (N : ℝ) * c₁ = ∑ _k : Fin N, c₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ S' := Finset.sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).1
  have hS_pos : 0 < S := (mul_pos hN hc₁).trans_le hS_lo
  have hS'_pos : 0 < S' := (mul_pos hN hc₁).trans_le hS'_lo
  have hS_diff : |S' - S| ≤ 2 * (N : ℝ) * Lₐ * ‖X - X'‖ := by
    calc
      |S' - S| = |∑ k : Fin N, (a ‖X' i - X' k‖ - a ‖X i - X k‖)| := by
        dsimp [S, S']; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ k : Fin N, |a ‖X' i - X' k‖ - a ‖X i - X k‖| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, 2 * Lₐ * ‖X - X'‖ := Finset.sum_le_sum fun k _ ↦ by
            simpa only [abs_sub_comm] using hpair k
      _ = 2 * (N : ℝ) * Lₐ * ‖X - X'‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hid :
      commWeight a X i j - commWeight a X' i j =
        ((a ‖X i - X j‖ - a ‖X' i - X' j‖) * S' +
          a ‖X' i - X' j‖ * (S' - S)) / (S * S') := by
    rw [commWeight_def, commWeight_def]
    change a ‖X i - X j‖ / S - a ‖X' i - X' j‖ / S' = _
    field_simp [hS_pos.ne', hS'_pos.ne']
    ring
  have ha'_nonneg : 0 ≤ a ‖X' i - X' j‖ := hc₁.le.trans (ha.bounds _ (norm_nonneg _)).1
  have ha'_le : a ‖X' i - X' j‖ ≤ c₂ := (ha.bounds _ (norm_nonneg _)).2
  rw [hid, abs_div, abs_of_pos (mul_pos hS_pos hS'_pos)]
  calc
    |(a ‖X i - X j‖ - a ‖X' i - X' j‖) * S' + a ‖X' i - X' j‖ * (S' - S)| / (S * S')
        ≤ (|(a ‖X i - X j‖ - a ‖X' i - X' j‖) * S'| +
            |a ‖X' i - X' j‖ * (S' - S)|) / (S * S') :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (mul_pos hS_pos hS'_pos).le
    _ = |a ‖X i - X j‖ - a ‖X' i - X' j‖| / S +
          a ‖X' i - X' j‖ * |S' - S| / (S * S') := by
          rw [abs_mul, abs_mul, abs_of_pos hS'_pos, abs_of_nonneg ha'_nonneg, add_div]
          congr 1
          field_simp [hS_pos.ne', hS'_pos.ne']
    _ ≤ (2 * Lₐ * ‖X - X'‖) / ((N : ℝ) * c₁) +
          c₂ * (2 * (N : ℝ) * Lₐ * ‖X - X'‖) / (((N : ℝ) * c₁) * ((N : ℝ) * c₁)) := by
          refine add_le_add
            (div_le_div₀ (by positivity) (hpair j) (mul_pos hN hc₁) hS_lo)
            (div_le_div₀ (by positivity)
              (mul_le_mul ha'_le hS_diff (abs_nonneg _) hc₂.le)
              (mul_pos (mul_pos hN hc₁) (mul_pos hN hc₁))
              (mul_le_mul hS_lo hS'_lo (mul_pos hN hc₁).le hS_pos.le))
    _ = 2 * (Lₐ / ((N : ℝ) * c₁)) * (1 + c₂ / c₁) * ‖X - X'‖ := by
          field_simp [hN.ne', hc₁.ne']

/-- Local Lipschitz bound on `mtVelRHS a κ` when `‖V₂‖ ≤ R`:
`‖mtVelRHS a κ X₁ V₁ - mtVelRHS a κ X₂ V₂‖` is bounded by
`√N * (2 * |κ| * ‖V₁ - V₂‖ + 4 * |κ| * N * ‖φ‖_Lip * R * ‖X₁ - X₂‖)`. -/
theorem norm_mtVelRHS_sub_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ R : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) {X₁ X₂ V₁ V₂ : ParticleEnsemble N d}
    (hR : 0 ≤ R) (hV₂ : ‖V₂‖ ≤ R) :
    ‖mtVelRHS a κ X₁ V₁ - mtVelRHS a κ X₂ V₂‖ ≤
      √(N : ℝ) * (2 * |κ| * ‖V₁ - V₂‖ + 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * R * ‖X₁ - X₂‖) := by
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
  have hphi_nn : 0 ≤ phiLip c₁ c₂ Lₐ N := (phiLip_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).le
  set C₁ : ℝ := 2 * |κ|
  set C₂ : ℝ := 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * R
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hcoord : ∀ i : Fin N,
      ‖mtVelRHS a κ X₁ V₁ i - mtVelRHS a κ X₂ V₂ i‖ ≤
        C₁ * ‖V₁ - V₂‖ + C₂ * ‖X₁ - X₂‖ := by
    intro i
    have hsplit : mtVelRHS a κ X₁ V₁ i - mtVelRHS a κ X₂ V₂ i =
        κ • ∑ j : Fin N, commWeight a X₁ i j • ((V₁ j - V₂ j) - (V₁ i - V₂ i)) +
        κ • ∑ j : Fin N, (commWeight a X₁ i j - commWeight a X₂ i j) • (V₂ j - V₂ i) := by
      simp only [mtVelRHS_apply]
      rw [← smul_sub, ← Finset.sum_sub_distrib, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_sub, sub_smul]
      abel
    have ht1 : ‖κ • ∑ j : Fin N, commWeight a X₁ i j • ((V₁ j - V₂ j) - (V₁ i - V₂ i))‖ ≤
        C₁ * ‖V₁ - V₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hw_diff : ∀ j : Fin N, ‖(V₁ j - V₂ j) - (V₁ i - V₂ i)‖ ≤ 2 * ‖V₁ - V₂‖ := fun j ↦ by
        calc
          ‖(V₁ j - V₂ j) - (V₁ i - V₂ i)‖
              ≤ ‖(V₁ - V₂) j‖ + ‖(V₁ - V₂) i‖ := by
                simpa only [PiLp.sub_apply] using norm_sub_le ((V₁ - V₂) j) ((V₁ - V₂) i)
          _ ≤ ‖V₁ - V₂‖ + ‖V₁ - V₂‖ :=
                add_le_add (norm_apply_le_norm (V₁ - V₂) j) (norm_apply_le_norm (V₁ - V₂) i)
          _ = 2 * ‖V₁ - V₂‖ := by ring
      calc
        |κ| * ‖∑ j : Fin N, commWeight a X₁ i j • ((V₁ j - V₂ j) - (V₁ i - V₂ i))‖
            ≤ |κ| * ∑ j : Fin N,
                ‖commWeight a X₁ i j • ((V₁ j - V₂ j) - (V₁ i - V₂ i))‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
        _ = |κ| * ∑ j : Fin N,
              commWeight a X₁ i j * ‖(V₁ j - V₂ j) - (V₁ i - V₂ i)‖ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg
                (commWeight_nonneg (fun r hr ↦ (ha_pos r hr).le) X₁ i j)]
        _ ≤ |κ| * ∑ j : Fin N, commWeight a X₁ i j * (2 * ‖V₁ - V₂‖) := by
              gcongr with j
              · exact commWeight_nonneg (fun r hr ↦ (ha_pos r hr).le) X₁ i j
              · exact hw_diff j
        _ = |κ| * ((∑ j : Fin N, commWeight a X₁ i j) * (2 * ‖V₁ - V₂‖)) := by
              rw [← Finset.sum_mul]
        _ = C₁ * ‖V₁ - V₂‖ := by
              rw [sum_commWeight_eq_one ha_pos X₁ i, one_mul]
              simp only [C₁]; ring
    have ht2 :
        ‖κ • ∑ j : Fin N, (commWeight a X₁ i j - commWeight a X₂ i j) • (V₂ j - V₂ i)‖ ≤
          C₂ * ‖X₁ - X₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hV₂_pair : ∀ j : Fin N, ‖V₂ j - V₂ i‖ ≤ 2 * R := fun j ↦ by
        calc
          ‖V₂ j - V₂ i‖ ≤ ‖V₂ j‖ + ‖V₂ i‖ := norm_sub_le _ _
          _ ≤ ‖V₂‖ + ‖V₂‖ := add_le_add (norm_apply_le_norm V₂ j) (norm_apply_le_norm V₂ i)
          _ ≤ R + R := add_le_add hV₂ hV₂
          _ = 2 * R := by ring
      have hterm : ∀ j : Fin N,
          |commWeight a X₁ i j - commWeight a X₂ i j| * ‖V₂ j - V₂ i‖ ≤
            (2 * (Lₐ / ((N : ℝ) * c₁)) * (1 + c₂ / c₁) * ‖X₁ - X₂‖) * (2 * R) :=
        fun j ↦ mul_le_mul (norm_commWeight_sub_pair_le ha X₁ X₂ i j) (hV₂_pair j)
          (norm_nonneg _) (by have := ha.c₁_pos; have := ha.c₂_pos; have := ha.Lₐ_pos; positivity)
      calc
        |κ| * ‖∑ j : Fin N, (commWeight a X₁ i j - commWeight a X₂ i j) • (V₂ j - V₂ i)‖
            ≤ |κ| * ∑ j : Fin N,
                ‖(commWeight a X₁ i j - commWeight a X₂ i j) • (V₂ j - V₂ i)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
        _ = |κ| * ∑ j : Fin N,
              |commWeight a X₁ i j - commWeight a X₂ i j| * ‖V₂ j - V₂ i‖ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |κ| * ∑ _j : Fin N,
              (2 * (Lₐ / ((N : ℝ) * c₁)) * (1 + c₂ / c₁) * ‖X₁ - X₂‖) * (2 * R) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (abs_nonneg _)
        _ = C₂ * ‖X₁ - X₂‖ := by
              simp only [C₂, phiLip_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              ring
    exact (hsplit ▸ norm_add_le _ _).trans (add_le_add ht1 ht2)
  set B : ℝ := C₁ * ‖V₁ - V₂‖ + C₂ * ‖X₁ - X₂‖
  have hB_nn : 0 ≤ B := add_nonneg (mul_nonneg hC₁_nn (norm_nonneg _))
    (mul_nonneg hC₂_nn (norm_nonneg _))
  have hsq : ‖mtVelRHS a κ X₁ V₁ - mtVelRHS a κ X₂ V₂‖ ^ 2 ≤ (√(N : ℝ) * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc
      ∑ i : Fin N, ‖(mtVelRHS a κ X₁ V₁ - mtVelRHS a κ X₂ V₂) i‖ ^ 2
          ≤ ∑ _i : Fin N, B ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (N : ℝ) * B ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hB_nn)

/-- Continuity of the position trajectory on `[0, ∞)` for a continuous MT solution. -/
theorem continuousMT_pos_continuousOn {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    ContinuousOn X (Set.Ici 0) :=
  fun t ht ↦ (hsol t ht).1.continuousWithinAt

/-- Continuity of the velocity trajectory on `[0, ∞)` for a continuous MT solution. -/
theorem continuousMT_vel_continuousOn {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    ContinuousOn V (Set.Ici 0) :=
  fun t ht ↦ (hsol t ht).2.continuousWithinAt

/-- Continuity of each particle position coordinate on `[0, ∞)`. -/
theorem continuousMT_pos_coord_continuousOn {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) (i : Fin N) :
    ContinuousOn (fun t ↦ X t i) (Set.Ici 0) :=
  fun t ht ↦ ((isContinuousMTSol_iff_forall.mp hsol t ht i).1).continuousWithinAt

/-- Continuity of each particle velocity coordinate on `[0, ∞)`. -/
theorem continuousMT_vel_coord_continuousOn {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) (i : Fin N) :
    ContinuousOn (fun t ↦ V t i) (Set.Ici 0) :=
  fun t ht ↦ ((isContinuousMTSol_iff_forall.mp hsol t ht i).2).continuousWithinAt

/-- Continuity of the spatial diameter `t ↦ 𝒟(X(t))` on `[0, ∞)`. -/
theorem continuousMT_diam_pos_continuousOn {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    ContinuousOn (fun t ↦ diamEnsemble (X t)) (Set.Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hX⟩ := Metric.continuousWithinAt_iff.mp
    (continuousMT_pos_continuousOn hsol t ht) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hXs := hX hs hdist
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hXs
  exact (diamEnsemble_sub_le_two_mul_norm (X s) (X t)).trans_lt (by linarith)

/-- Continuity of the velocity diameter `t ↦ 𝒟(V(t))` on `[0, ∞)`. -/
theorem continuousMT_diam_vel_continuousOn {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V) :
    ContinuousOn (fun t ↦ diamEnsemble (V t)) (Set.Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hV⟩ := Metric.continuousWithinAt_iff.mp
    (continuousMT_vel_continuousOn hsol t ht) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hVs := hV hs hdist
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hVs
  exact (diamEnsemble_sub_le_two_mul_norm (V s) (V t)).trans_lt (by linarith)

/-- Integral velocity identity `∫ τ in s..t, V τ i = X t i - X s i` for `0 ≤ s ≤ t`. -/
theorem intervalIntegral_vel_eq_sub {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin N) :
    ∫ τ in s..t, V τ i = X t i - X s i := by
  have hsub : Set.Icc s t ⊆ Set.Ici 0 := fun _ h ↦ hs.trans h.1
  have hcont_V : ContinuousOn (fun τ ↦ V τ i) (Set.uIcc s t) := by
    rw [Set.uIcc_of_le hst]
    exact (continuousMT_vel_coord_continuousOn hsol i).mono hsub
  have hcont_X : ContinuousOn (fun τ ↦ X τ i) (Set.Icc s t) :=
    (continuousMT_pos_coord_continuousOn hsol i).mono hsub
  have hderiv : ∀ τ ∈ Set.Ioo s t, HasDerivAt (fun r ↦ X r i) (V τ i) τ := fun τ hτ ↦
    (isContinuousMTSol_iff_forall.mp hsol τ (hs.trans hτ.1.le) i).1.hasDerivAt
      (Ici_mem_nhds (hs.trans_lt hτ.1))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont_X hderiv
    hcont_V.intervalIntegrable

end AlgebraicAndContinuity

section WellPosedness

private noncomputable def cutoffMTField {N d : ℕ} (a : ℝ → ℝ) (κ R : ℝ)
    (z : MTPhaseSpace N d) : MTPhaseSpace N d :=
  WithLp.toLp 2 (TauCeti.radialRetraction R z.snd,
    mtVelRHS a κ z.fst (TauCeti.radialRetraction R z.snd))

private lemma exists_lipschitzWith_cutoffMTField {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ R : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffMTField (N := N) (d := d) a κ R) := by
  have hphi_nn : 0 ≤ phiLip c₁ c₂ Lₐ N := (phiLip_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).le
  set K_real : ℝ :=
    2 + √(N : ℝ) * (4 * |κ| + 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * R)
  have hK_nonneg : 0 ≤ K_real := by dsimp [K_real]; positivity
  refine ⟨⟨K_real, hK_nonneg⟩, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  set w₁ := TauCeti.radialRetraction R z₁.snd
  set w₂ := TauCeti.radialRetraction R z₂.snd
  have hw_lip : ‖w₁ - w₂‖ ≤ 2 * ‖z₁.snd - z₂.snd‖ := by
    have h := (TauCeti.lipschitzWith_radialRetraction hR).dist_le_mul z₁.snd z₂.snd
    simpa only [w₁, w₂, dist_eq_norm, NNReal.coe_ofNat] using h
  have hw₂_norm : ‖w₂‖ ≤ R := by
    dsimp [w₂]
    rw [TauCeti.norm_radialRetraction hR]
    exact min_le_right _ _
  have hfst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := by
    have hsq : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsnd : ‖z₁.snd - z₂.snd‖ ≤ ‖z₁ - z₂‖ := by
    have hsq : ‖z₁.snd - z₂.snd‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hrhs := norm_mtVelRHS_sub_le (κ := κ) ha hR hw₂_norm
    (X₁ := z₁.fst) (X₂ := z₂.fst) (V₁ := w₁)
  have hdiff_eq : cutoffMTField a κ R z₁ - cutoffMTField a κ R z₂ =
      WithLp.toLp 2 (w₁ - w₂, mtVelRHS a κ z₁.fst w₁ - mtVelRHS a κ z₂.fst w₂) := rfl
  rw [hdiff_eq]
  have h1 : 2 * |κ| * ‖w₁ - w₂‖ ≤ 4 * |κ| * ‖z₁ - z₂‖ := by
    calc
      2 * |κ| * ‖w₁ - w₂‖ ≤ 2 * |κ| * (2 * ‖z₁.snd - z₂.snd‖) :=
        mul_le_mul_of_nonneg_left hw_lip (by positivity)
      _ ≤ 2 * |κ| * (2 * ‖z₁ - z₂‖) := by gcongr
      _ = 4 * |κ| * ‖z₁ - z₂‖ := by ring
  have h2 : 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * R * ‖z₁.fst - z₂.fst‖ ≤
      4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * R * ‖z₁ - z₂‖ :=
    mul_le_mul_of_nonneg_left hfst (by positivity)
  calc
    ‖(WithLp.toLp 2 (w₁ - w₂, mtVelRHS a κ z₁.fst w₁ - mtVelRHS a κ z₂.fst w₂) :
        MTPhaseSpace N d)‖
        ≤ ‖w₁ - w₂‖ + ‖mtVelRHS a κ z₁.fst w₁ - mtVelRHS a κ z₂.fst w₂‖ :=
          norm_mtPhaseSpace_toLp_le _ _
    _ ≤ 2 * ‖z₁ - z₂‖ + √(N : ℝ) *
          (4 * |κ| * ‖z₁ - z₂‖ + 4 * |κ| * (N : ℝ) * phiLip c₁ c₂ Lₐ N * R * ‖z₁ - z₂‖) := by
          refine add_le_add (hw_lip.trans (mul_le_mul_of_nonneg_left hsnd (by norm_num))) ?_
          exact hrhs.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg _))
    _ = K_real * ‖z₁ - z₂‖ := by simp only [K_real]; ring

private lemma hull_inner_mtVelRHS_le {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hκ : 0 ≤ κ) (X V : ParticleEnsemble N d) {i : Fin N}
    (hmax : ∀ j : Fin N, ‖V j‖ ≤ ‖V i‖) :
    ⟪V i, mtVelRHS a κ X V i⟫ ≤ 0 := by
  rw [mtVelRHS_apply, inner_smul_right, inner_sum]
  refine mul_nonpos_of_nonneg_of_nonpos hκ ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos
    (commWeight_nonneg (fun r hr ↦ (ha r hr).le) X i j) ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪V i, V j⟫ ≤ ‖V i‖ * ‖V j‖ := real_inner_le_norm _ _
  nlinarith [hmax j, norm_nonneg (V i)]

private lemma scaled_vel_hull_bound {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hκ : 0 ≤ κ)
    {X V : ℝ → ParticleEnsemble N d} {scale : ℝ → ℝ}
    (hscale : ∀ t ≥ 0, 0 ≤ scale t)
    (hderiv : ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ V s i) (scale t • mtVelRHS a κ (X t) (V t) i) (Set.Ici 0) t) :
    ∀ t ≥ 0, ∀ i : Fin N,
      ‖V t i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖) := by
  set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖)
  intro T hT i
  have hsq_bound : ∀ δ > 0, ‖V T i‖ ^ 2 ≤ M₀ ^ 2 * Real.exp (δ * T) := by
    intro δ hδ
    let F : ℝ × Fin N → ℝ := fun p ↦ ‖V p.1 p.2‖ ^ 2 * Real.exp (-δ * p.1)
    have hVcont : ∀ j : Fin N, ContinuousOn (fun t ↦ V t j) (Set.Icc 0 T) := fun j t ht ↦
      ((hderiv t ht.1 j).continuousWithinAt).mono Icc_subset_Ici_self
    have hFcont : ContinuousOn F (Set.Icc 0 T ×ˢ (Set.univ : Set (Fin N))) := by
      intro p hp
      have hp0 : p.1 ∈ Set.Icc 0 T := hp.1
      have hfst : ContinuousWithinAt (fun q : ℝ × Fin N ↦ ‖V q.1 p.2‖ ^ 2)
          (Set.Icc 0 T ×ˢ Set.univ) p := by
        have h1 : ContinuousWithinAt (fun t ↦ ‖V t p.2‖ ^ 2) (Set.Icc 0 T) p.1 :=
          ((hVcont p.2 p.1 hp0).norm).pow 2
        exact h1.comp continuousWithinAt_fst fun q hq ↦ hq.1
      have hev : ∀ᶠ q : ℝ × Fin N in 𝓝[Set.Icc 0 T ×ˢ Set.univ] p,
          ‖V q.1 q.2‖ ^ 2 * Real.exp (-δ * q.1) =
            ‖V q.1 p.2‖ ^ 2 * Real.exp (-δ * q.1) := by
        have hopen : Set.univ ×ˢ ({p.2} : Set (Fin N)) ∈ 𝓝[Set.Icc 0 T ×ˢ Set.univ] p :=
          nhdsWithin_le_nhds
            (IsOpen.mem_nhds (isOpen_univ.prod (isOpen_discrete _)) ⟨Set.mem_univ _, rfl⟩)
        filter_upwards [hopen] with q hq
        have hq2 : q.2 = p.2 := hq.2
        simp [hq2]
      have hexp_cont : ContinuousWithinAt (fun q : ℝ × Fin N ↦ Real.exp (-δ * q.1))
          (Set.Icc 0 T ×ˢ Set.univ) p :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousWithinAt
      exact (hfst.mul hexp_cont).congr_of_eventuallyEq hev rfl
    have hcomp : IsCompact (Set.Icc 0 T ×ˢ (Set.univ : Set (Fin N))) :=
      isCompact_Icc.prod isCompact_univ
    have hne : (Set.Icc 0 T ×ˢ (Set.univ : Set (Fin N))).Nonempty :=
      ⟨(0, 0), ⟨le_rfl, hT⟩, mem_univ _⟩
    obtain ⟨⟨t₀, i₀⟩, ht₀_mem, hmax⟩ := hcomp.exists_isMaxOn hne hFcont
    have hF_le : F (T, i) ≤ F (t₀, i₀) := hmax ⟨⟨hT, le_rfl⟩, mem_univ i⟩
    have hmax_val : F (t₀, i₀) ≤ M₀ ^ 2 := by
      rcases ht₀_mem.1.1.eq_or_lt with ht₀_zero | ht₀_pos
      · have h0 : ‖V 0 i₀‖ ≤ M₀ := Finset.le_sup' (fun j ↦ ‖V 0 j‖) (mem_univ i₀)
        have h0sq : ‖V 0 i₀‖ ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        have ht0 : t₀ = 0 := ht₀_zero.symm
        subst ht0
        simpa [F] using h0sq
      · have hslice_max : IsMaxOn (fun t ↦ F (t, i₀)) (Set.Icc 0 T) t₀ := fun t ht ↦
          hmax ⟨ht, mem_univ i₀⟩
        have hnorm_deriv : HasDerivAt (fun s ↦ ‖V s i₀‖ ^ 2)
            (2 * ⟪V t₀ i₀, scale t₀ • mtVelRHS a κ (X t₀) (V t₀) i₀⟫) t₀ :=
          ((hderiv t₀ ht₀_pos.le i₀).hasDerivAt (Ici_mem_nhds ht₀_pos)).norm_sq
        have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-δ * s))
            ((-δ) * Real.exp (-δ * t₀)) t₀ :=
          (((hasDerivAt_id' t₀).const_mul (-δ)).exp).congr_deriv (by ring)
        have hprod_deriv : HasDerivAt (fun s ↦ F (s, i₀))
            ((2 * ⟪V t₀ i₀, scale t₀ • mtVelRHS a κ (X t₀) (V t₀) i₀⟫ - δ * ‖V t₀ i₀‖ ^ 2) *
              Real.exp (-δ * t₀)) t₀ :=
          (hnorm_deriv.mul hexp_deriv).congr_deriv (by ring)
        have hderiv_nonneg := deriv_nonneg_of_isMaxOn_Icc_of_lt hprod_deriv hslice_max
          ht₀_pos ht₀_mem.1.2
        have hmax_i₀ : ∀ j : Fin N, ‖V t₀ j‖ ≤ ‖V t₀ i₀‖ := fun j ↦ by
          have hj : F (t₀, j) ≤ F (t₀, i₀) := hmax ⟨ht₀_mem.1, mem_univ j⟩
          dsimp [F] at hj
          have hsqj : ‖V t₀ j‖ ^ 2 ≤ ‖V t₀ i₀‖ ^ 2 :=
            (mul_le_mul_iff_left₀ (Real.exp_pos (-δ * t₀))).mp hj
          exact le_of_sq_le_sq hsqj (norm_nonneg _)
        have hinner_nonpos :
            ⟪V t₀ i₀, scale t₀ • mtVelRHS a κ (X t₀) (V t₀) i₀⟫ ≤ 0 := by
          rw [inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (hscale t₀ ht₀_pos.le)
            (hull_inner_mtVelRHS_le ha hκ (X t₀) (V t₀) hmax_i₀)
        have hle_zero :
            (2 * ⟪V t₀ i₀, scale t₀ • mtVelRHS a κ (X t₀) (V t₀) i₀⟫ - δ * ‖V t₀ i₀‖ ^ 2) *
              Real.exp (-δ * t₀) ≤ -δ * ‖V t₀ i₀‖ ^ 2 * Real.exp (-δ * t₀) := by
          have hsub : 2 * ⟪V t₀ i₀, scale t₀ • mtVelRHS a κ (X t₀) (V t₀) i₀⟫ - δ * ‖V t₀ i₀‖ ^ 2 ≤
              -δ * ‖V t₀ i₀‖ ^ 2 := by linarith
          exact mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
        have hnorm_zero : ‖V t₀ i₀‖ ^ 2 = 0 := by
          have hnonpos : δ * ‖V t₀ i₀‖ ^ 2 * Real.exp (-δ * t₀) ≤ 0 := by
            linarith [hderiv_nonneg, hle_zero]
          have hnonneg : 0 ≤ δ * ‖V t₀ i₀‖ ^ 2 * Real.exp (-δ * t₀) := by positivity
          have heq0 : δ * ‖V t₀ i₀‖ ^ 2 * Real.exp (-δ * t₀) = 0 := le_antisymm hnonpos hnonneg
          rcases mul_eq_zero.mp heq0 with h1 | h2
          · rcases mul_eq_zero.mp h1 with hδ0 | hnorm0
            · exact absurd hδ0 hδ.ne'
            · exact hnorm0
          · exact absurd h2 (Real.exp_pos _).ne'
        have hF0 : F (t₀, i₀) = 0 := by simp [F, hnorm_zero]
        rw [hF0]
        exact sq_nonneg M₀
    have hmul := mul_le_mul_of_nonneg_right (hF_le.trans hmax_val) (Real.exp_pos (δ * T)).le
    have hid : F (T, i) * Real.exp (δ * T) = ‖V T i‖ ^ 2 := by
      simp only [F, mul_assoc, ← Real.exp_add]
      norm_num
    rwa [hid] at hmul
  have htend : Tendsto (fun δ : ℝ ↦ M₀ ^ 2 * Real.exp (δ * T)) (𝓝[>] 0) (𝓝 (M₀ ^ 2)) := by
    have h0 : Continuous fun δ : ℝ ↦ M₀ ^ 2 * Real.exp (δ * T) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    have h1 : Tendsto (fun δ : ℝ ↦ M₀ ^ 2 * Real.exp (δ * T)) (𝓝 (0 : ℝ))
        (𝓝 (M₀ ^ 2 * Real.exp ((0 : ℝ) * T))) := h0.continuousAt.tendsto
    simpa only [zero_mul, Real.exp_zero, mul_one] using h1.mono_left nhdsWithin_le_nhds
  have hsq : ‖V T i‖ ^ 2 ≤ M₀ ^ 2 :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hsq_bound δ hδ)
  have hM₀_nonneg : 0 ≤ M₀ :=
    (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖V 0 j‖) (mem_univ (0 : Fin N)))
  exact le_of_sq_le_sq hsq hM₀_nonneg

/-- Uniform convex-hull velocity norm bound for global continuous Motsch–Tadmor solutions:
`‖V t i‖ ≤ max_j ‖V 0 j‖` for all `t ≥ 0` and `i : Fin N`. -/
theorem continuousMT_norm_vel_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} (hsol : IsContinuousMTSol a κ X V)
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hκ : 0 ≤ κ) :
    ∀ t ≥ 0, ∀ i : Fin N,
      ‖V t i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖) := by
  refine scaled_vel_hull_bound (X := X) (V := V) ha hκ
    (scale := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) ?_
  intro t ht i
  have hcoord := (isContinuousMTSol_iff_forall.mp hsol t ht i).2
  simpa only [mtVelRHS_apply, one_smul] using hcoord

/-- Global existence and uniqueness (`∃!`) of forward solutions (`t ≥ 0`) to the continuous
Motsch–Tadmor ODE (`eq: conti_MT`) under `IsMTKernel a c₁ c₂ Lₐ` and `0 ≤ κ`. -/
theorem existsUnique_continuousMTSol {N d : ℕ} {a : ℝ → ℝ} {c₁ c₂ Lₐ κ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 ≤ κ) (X₀ V₀ : ParticleEnsemble N d) :
    ∃ X V : ℝ → ParticleEnsemble N d,
      X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousMTSol a κ X V ∧
        ∀ X' V' : ℝ → ParticleEnsemble N d,
          X' 0 = X₀ → V' 0 = V₀ → IsContinuousMTSol a κ X' V' →
            ∀ t ≥ 0, X' t = X t ∧ V' t = V t := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, Subsingleton.elim _ _, Subsingleton.elim _ _, ?_, ?_⟩
    · intro t _
      exact ⟨by convert hasDerivWithinAt_const t (Set.Ici 0) (0 : ParticleEnsemble 0 d),
        by convert hasDerivWithinAt_const t (Set.Ici 0) (0 : ParticleEnsemble 0 d) using 1;
           exact Subsingleton.elim _ _⟩
    · intro X' V' _ _ _ t _
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : NeZero N := ⟨hN0⟩
    have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
    set M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V₀ j‖)
    have hM₀_nonneg : 0 ≤ M₀ :=
      (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖V₀ j‖) (mem_univ (0 : Fin N)))
    set R : ℝ := √(N : ℝ) * M₀ + 1
    have hR_pos : 0 < R := by positivity
    obtain ⟨K, hLip⟩ := exists_lipschitzWith_cutoffMTField (N := N) (d := d) ha hR_pos.le
    let z₀ : MTPhaseSpace N d := WithLp.toLp 2 (X₀, V₀)
    let flow := TauCeti.flowOfLipschitz (cutoffMTField (N := N) (d := d) a κ R) hLip
    let X : ℝ → ParticleEnsemble N d := fun t ↦ (flow t z₀).fst
    let V : ℝ → ParticleEnsemble N d := fun t ↦ (flow t z₀).snd
    let L₁ : MTPhaseSpace N d →L[ℝ] ParticleEnsemble N d :=
      WithLp.fstL 2 ℝ (ParticleEnsemble N d) (ParticleEnsemble N d)
    let L₂ : MTPhaseSpace N d →L[ℝ] ParticleEnsemble N d :=
      WithLp.sndL 2 ℝ (ParticleEnsemble N d) (ParticleEnsemble N d)
    let P : Fin N → ParticleEnsemble N d →L[ℝ] EuclideanSpace ℝ (Fin d) := fun i ↦
      PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
    let scale : ℝ → ℝ := fun t ↦ if ‖V t‖ = 0 then 1 else min (R / ‖V t‖) 1
    have hscale_nonneg : ∀ t ≥ 0, 0 ≤ scale t := fun t _ ↦ by
      dsimp [scale]
      split_ifs
      · exact zero_le_one
      · positivity
    have hV_scaled : ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivWithinAt (fun s ↦ V s i)
          (scale t • mtVelRHS a κ (X t) (V t) i) (Set.Ici 0) t := by
      intro t _ i
      have hz := (TauCeti.hasDerivAt_flowOfLipschitz hLip z₀ t).hasDerivWithinAt (s := Set.Ici 0)
      have hV_deriv := L₂.hasFDerivAt.comp_hasDerivWithinAt t hz
      have hcoord := (P i).hasFDerivAt.comp_hasDerivWithinAt t hV_deriv
      have hretract : TauCeti.radialRetraction R (V t) = scale t • V t := by
        dsimp [scale]
        split_ifs with h0
        · rw [TauCeti.radialRetraction_of_norm_eq_zero h0]
          have hV0 : V t = 0 := norm_eq_zero.mp h0
          simp [hV0]
        · rw [TauCeti.radialRetraction_def, min_comm]
      have hEq : (cutoffMTField a κ R (flow t z₀)).snd i =
          scale t • mtVelRHS a κ (X t) (V t) i := by
        change mtVelRHS a κ (X t) (TauCeti.radialRetraction R (V t)) i = _
        rw [hretract]
        simp only [mtVelRHS_apply, PiLp.smul_apply]
        rw [smul_comm (scale t) κ]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_sub, smul_comm]
      exact hEq ▸ hcoord
    have hV_hull := scaled_vel_hull_bound (X := X) (V := V) ha_pos hκ hscale_nonneg hV_scaled
    have hV₀_eq : V 0 = V₀ := by simp [V, flow, z₀]
    have hX₀_eq : X 0 = X₀ := by simp [X, flow, z₀]
    have hV_norm_lt : ∀ t ≥ 0, ‖V t‖ < R := by
      intro t ht
      have hsq : ‖V t‖ ^ 2 ≤ (√(N : ℝ) * M₀) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        calc
          ∑ i : Fin N, ‖V t i‖ ^ 2 ≤ ∑ _i : Fin N, M₀ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hi := hV_hull t ht i
              rw [hV₀_eq] at hi
              exact pow_le_pow_left₀ (norm_nonneg _) hi 2
          _ = (N : ℝ) * M₀ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle := le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM₀_nonneg)
      linarith
    have hsol : IsContinuousMTSol a κ X V := by
      intro t ht
      have hz := (TauCeti.hasDerivAt_flowOfLipschitz hLip z₀ t).hasDerivWithinAt (s := Set.Ici 0)
      have hret : TauCeti.radialRetraction R (V t) = V t :=
        TauCeti.radialRetraction_of_norm_le (hV_norm_lt t ht).le
      have hx : HasDerivWithinAt X (V t) (Set.Ici 0) t := by
        have h1 := L₁.hasFDerivAt.comp_hasDerivWithinAt t hz
        have hfn : (L₁ ∘ fun t ↦ flow t z₀) = X := rfl
        have hval : L₁ (cutoffMTField a κ R (flow t z₀)) = V t := by
          change TauCeti.radialRetraction R (V t) = V t
          exact hret
        rwa [hfn, hval] at h1
      have hv : HasDerivWithinAt V (mtVelRHS a κ (X t) (V t)) (Set.Ici 0) t := by
        have h2 := L₂.hasFDerivAt.comp_hasDerivWithinAt t hz
        have hfn : (L₂ ∘ fun t ↦ flow t z₀) = V := rfl
        have hval : L₂ (cutoffMTField a κ R (flow t z₀)) = mtVelRHS a κ (X t) (V t) := by
          change mtVelRHS a κ (X t) (TauCeti.radialRetraction R (V t)) = _
          rw [hret]
        rwa [hfn, hval] at h2
      exact ⟨hx, hv⟩
    refine ⟨X, V, hX₀_eq, hV₀_eq, hsol, fun X' V' hX'0 hV'0 hsol' t ht ↦ ?_⟩
    have hV'_hull := continuousMT_norm_vel_le hsol' ha_pos hκ
    have hV'_norm_lt : ∀ τ ≥ 0, ‖V' τ‖ < R := fun τ hτ ↦ by
      have hsq : ‖V' τ‖ ^ 2 ≤ (√(N : ℝ) * M₀) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        calc
          ∑ i : Fin N, ‖V' τ i‖ ^ 2 ≤ ∑ _i : Fin N, M₀ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have hi := hV'_hull τ hτ i
              rw [hV'0] at hi
              exact pow_le_pow_left₀ (norm_nonneg _) hi 2
          _ = (N : ℝ) * M₀ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM₀_nonneg)]
    let γ' : ℝ → MTPhaseSpace N d := fun τ ↦ WithLp.toLp 2 (X' τ, V' τ)
    have hγ'_curve : IsIntegralCurveOn γ'
        (fun _ z ↦ cutoffMTField (N := N) (d := d) a κ R z) (uIcc 0 t) := by
      intro τ hτ
      rw [uIcc_of_le ht] at hτ
      have hτ0 : τ ∈ Set.Ici (0 : ℝ) := hτ.1
      have hbase := (isContinuousMTSol_iff_phaseSpace.mp hsol') τ hτ0
      have hret : TauCeti.radialRetraction R (V' τ) = V' τ :=
        TauCeti.radialRetraction_of_norm_le (hV'_norm_lt τ hτ0).le
      have hvec : mtVectorField a κ (γ' τ) = cutoffMTField a κ R (γ' τ) := by
        apply WithLp.ofLp_injective 2
        ext <;> simp [mtVectorField_fst, mtVectorField_snd, cutoffMTField, γ', hret]
      rw [hvec] at hbase
      exact hbase.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)
    have huniq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hLip hγ'_curve le_rfl
    have hγ'0 : γ' 0 = z₀ := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext hX'0 hV'0
    rw [hγ'0] at huniq
    exact ⟨congrArg WithLp.fst huniq, congrArg WithLp.snd huniq⟩

end WellPosedness

end Papers.arxiv_2408_10213
