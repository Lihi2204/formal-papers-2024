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

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Motsch–Tadmor Mono-Cluster Flocking and Asymptotic Velocities

This module formalizes Sections 3.1–3.2 and Appendix A of `arXiv:2408.10213`: the Lipschitz
estimate for the normalized communication weights (`lem:a_lip`), the triple discrepancy sum bound
(`lem: triple_delta`), the discrete dissipative inequalities (`prop: delta_xv_recurrence`),
the scalar reindexing lemma (`lem:reindex`), asymptotic mono-cluster flocking for the forward-Euler
discrete Motsch–Tadmor model (`thm: flocking`), and convergence to a common asymptotic velocity
(`cor: discrete_v_limit`).

## Main declarations

- `commWeight_sub_le_phiLip`: pairwise Lipschitz estimate `|φ_{il} - φ_{jl}| ≤ ‖φ‖_Lip ‖x_i - x_j‖`.
- `triple_delta_sum_le`, `sum_sq_vel_mul_sq_pos_le`: triple discrepancy inequality and quadratic
  companion bound.
- `discreteMT_delta_recurrence`: discrete recurrence for `(‖Δ^x(n)‖_F, ‖Δ^v(n)‖_F)`.
- `reindex_antitone_sum_le`, `discreteMT_reindex`: scalar reindexing inequality.
- `discreteMT_flocking_sharp`, `discreteMT_flocking`: uniform spatial discrepancy bound
  `‖Δ^x(n)‖_F ≤ M` and exponential velocity alignment for discrete MT solutions.
- `discreteMT_v_limit`: convergence of all particle velocities to a common asymptotic velocity with
  explicit geometric-series error rate.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`):
  - Section 3.1 (`\label{lem:a_lip}`, trailing
    Remark):
    `commWeight_sub_le_phiLip`, `triple_delta_sum_le`, `sum_sq_vel_mul_sq_pos_le`,
    `discreteMT_delta_recurrence`.
  - Appendix A: `reindex_antitone_sum_le`, `discreteMT_reindex`.
  - Section 3.2: `discreteMT_flocking_sharp`, `discreteMT_flocking`,
    `discreteMT_v_limit`.

## Formalization Notes

None. (An intermediate Cauchy–Schwarz inequality on line 425 of the proof of
`\label{lem: triple_delta}` is written in reversed direction, while the stated lemma holds sharply
and is proved directly.)
-/

@[expose] public section

open Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2408_10213

section PreparatoryLemmas

/-- Lemma 3.1:
`|φ_{il}(X) - φ_{jl}(X)| ≤ ‖φ‖_Lip ‖x_i - x_j‖` for all particles `i, j, l : Fin N`. -/
theorem commWeight_sub_le_phiLip {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (X : ParticleEnsemble N d) (i j l : Fin N) :
    |commWeight a X i l - commWeight a X j l| ≤ phiLip c₁ c₂ Lₐ N * ‖X i - X j‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₁ : 0 < c₁ := ha.c₁_pos
  have hc₂ : 0 < c₂ := ha.c₂_pos
  have hLₐ : 0 < Lₐ := ha.Lₐ_pos
  have hpair : ∀ k : Fin N, |a ‖X i - X k‖ - a ‖X j - X k‖| ≤ Lₐ * ‖X i - X j‖ := by
    intro k
    have hdiff : |‖X i - X k‖ - ‖X j - X k‖| ≤ ‖X i - X j‖ := by
      calc
        |‖X i - X k‖ - ‖X j - X k‖| ≤ ‖(X i - X k) - (X j - X k)‖ := abs_norm_sub_norm_le _ _
        _ = ‖X i - X j‖ := by congr 1; abel
    exact (ha.lipschitz _ (norm_nonneg _) _ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdiff hLₐ.le)
  let Si : ℝ := ∑ k : Fin N, a ‖X i - X k‖
  let Sj : ℝ := ∑ k : Fin N, a ‖X j - X k‖
  have hSi_lo : (N : ℝ) * c₁ ≤ Si := by
    calc
      (N : ℝ) * c₁ = ∑ _k : Fin N, c₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Si := Finset.sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).1
  have hSj_lo : (N : ℝ) * c₁ ≤ Sj := by
    calc
      (N : ℝ) * c₁ = ∑ _k : Fin N, c₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Sj := Finset.sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).1
  have hSi_pos : 0 < Si := (mul_pos hN hc₁).trans_le hSi_lo
  have hSj_pos : 0 < Sj := (mul_pos hN hc₁).trans_le hSj_lo
  have hS_diff : |Sj - Si| ≤ (N : ℝ) * Lₐ * ‖X i - X j‖ := by
    calc
      |Sj - Si| = |∑ k : Fin N, (a ‖X j - X k‖ - a ‖X i - X k‖)| := by
        dsimp [Si, Sj]; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ k : Fin N, |a ‖X j - X k‖ - a ‖X i - X k‖| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, Lₐ * ‖X i - X j‖ :=
        Finset.sum_le_sum fun k _ ↦ by simpa only [abs_sub_comm] using hpair k
      _ = (N : ℝ) * Lₐ * ‖X i - X j‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hid :
      commWeight a X i l - commWeight a X j l =
        ((a ‖X i - X l‖ - a ‖X j - X l‖) * Sj + a ‖X j - X l‖ * (Sj - Si)) / (Si * Sj) := by
    rw [commWeight_def, commWeight_def]
    change a ‖X i - X l‖ / Si - a ‖X j - X l‖ / Sj = _
    field_simp [hSi_pos.ne', hSj_pos.ne']
    ring
  have haj_nn : 0 ≤ a ‖X j - X l‖ := hc₁.le.trans (ha.bounds _ (norm_nonneg _)).1
  have haj_le : a ‖X j - X l‖ ≤ c₂ := (ha.bounds _ (norm_nonneg _)).2
  rw [hid, abs_div, abs_of_pos (mul_pos hSi_pos hSj_pos)]
  calc
    |(a ‖X i - X l‖ - a ‖X j - X l‖) * Sj + a ‖X j - X l‖ * (Sj - Si)| / (Si * Sj)
        ≤ (|(a ‖X i - X l‖ - a ‖X j - X l‖) * Sj| + |a ‖X j - X l‖ * (Sj - Si)|) / (Si * Sj) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (mul_pos hSi_pos hSj_pos).le
    _ = |a ‖X i - X l‖ - a ‖X j - X l‖| / Si + a ‖X j - X l‖ * |Sj - Si| / (Si * Sj) := by
          rw [abs_mul, abs_mul, abs_of_pos hSj_pos, abs_of_nonneg haj_nn, add_div]
          congr 1
          field_simp [hSi_pos.ne', hSj_pos.ne']
    _ ≤ (Lₐ * ‖X i - X j‖) / ((N : ℝ) * c₁) +
          c₂ * ((N : ℝ) * Lₐ * ‖X i - X j‖) / (((N : ℝ) * c₁) * ((N : ℝ) * c₁)) := by
          refine add_le_add
            (div_le_div₀ (by positivity) (hpair l) (mul_pos hN hc₁) hSi_lo)
            (div_le_div₀ (by positivity)
              (mul_le_mul haj_le hS_diff (abs_nonneg _) hc₂.le)
              (mul_pos (mul_pos hN hc₁) (mul_pos hN hc₁))
              (mul_le_mul hSi_lo hSj_lo (mul_pos hN hc₁).le hSi_pos.le))
    _ = phiLip c₁ c₂ Lₐ N * ‖X i - X j‖ := by
          rw [phiLip_def]
          field_simp [hN.ne', hc₁.ne']

/-- Lemma 3.2:
`∑_{i, j, l} ‖v_l - v_i‖ * ‖v_i - v_j‖ * ‖x_i - x_j‖ ≤ N * ‖Δ^x‖_F * ‖Δ^v‖_F^2`. -/
theorem triple_delta_sum_le {N d : ℕ} (X V : ParticleEnsemble N d) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        ‖V l - V i‖ * ‖V i - V j‖ * ‖X i - X j‖ ≤
      (N : ℝ) * frobPairNorm X * frobPairNorm V ^ 2 := by
  have hrow_v : ∀ i : Fin N,
      ∑ l : Fin N, ‖V l - V i‖ ≤ √(N : ℝ) * √(∑ j : Fin N, ‖V i - V j‖ ^ 2) := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun l ↦ ‖V l - V i‖)
    have hsum1 : ∑ _l : Fin N, (1 : ℝ) ^ 2 = (N : ℝ) := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    have hrev : ∑ l : Fin N, ‖V l - V i‖ ^ 2 = ∑ j : Fin N, ‖V i - V j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
    rw [hsum1, hrev] at hcs
    have hsq : (∑ l : Fin N, ‖V l - V i‖) ^ 2 ≤
        (√(N : ℝ) * √(∑ j : Fin N, ‖V i - V j‖ ^ 2)) ^ 2 := by
      simpa only [one_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hcs
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrow_xv : ∀ i : Fin N,
      ∑ j : Fin N, ‖V i - V j‖ * ‖X i - X j‖ ≤
        √(∑ j : Fin N, ‖V i - V j‖ ^ 2) * frobPairNorm X := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun j ↦ ‖V i - V j‖) (fun j ↦ ‖X i - X j‖)
    have hX_le : ∑ j : Fin N, ‖X i - X j‖ ^ 2 ≤ frobPairNorm X ^ 2 := by
      rw [frobPairNorm_sq]
      exact Finset.single_le_sum (f := fun r : Fin N ↦ ∑ s : Fin N, ‖X r - X s‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsq : (∑ j : Fin N, ‖V i - V j‖ * ‖X i - X j‖) ^ 2 ≤
        (√(∑ j : Fin N, ‖V i - V j‖ ^ 2) * frobPairNorm X) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hX_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (frobPairNorm_nonneg X))
  have hinner_i : ∀ i : Fin N,
      ∑ j : Fin N, ∑ l : Fin N, ‖V l - V i‖ * ‖V i - V j‖ * ‖X i - X j‖ ≤
        √(N : ℝ) * frobPairNorm X * ∑ j : Fin N, ‖V i - V j‖ ^ 2 := by
    intro i
    calc
      ∑ j : Fin N, ∑ l : Fin N, ‖V l - V i‖ * ‖V i - V j‖ * ‖X i - X j‖
          = (∑ l : Fin N, ‖V l - V i‖) * ∑ j : Fin N, ‖V i - V j‖ * ‖X i - X j‖ := by
            rw [Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ ≤ (√(N : ℝ) * √(∑ j : Fin N, ‖V i - V j‖ ^ 2)) *
            (√(∑ j : Fin N, ‖V i - V j‖ ^ 2) * frobPairNorm X) :=
            mul_le_mul (hrow_v i) (hrow_xv i)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = √(N : ℝ) * frobPairNorm X *
            (√(∑ j : Fin N, ‖V i - V j‖ ^ 2) * √(∑ j : Fin N, ‖V i - V j‖ ^ 2)) := by ring
      _ = √(N : ℝ) * frobPairNorm X * ∑ j : Fin N, ‖V i - V j‖ ^ 2 := by
            rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsqrt_le : √(N : ℝ) ≤ N := by
    by_cases hN0 : N = 0
    · simp [hN0]
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)
      have hsq : √(N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]
        nlinarith
      exact le_of_sq_le_sq hsq (Nat.cast_nonneg N)
  calc
    ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, ‖V l - V i‖ * ‖V i - V j‖ * ‖X i - X j‖
        ≤ ∑ i : Fin N, √(N : ℝ) * frobPairNorm X * ∑ j : Fin N, ‖V i - V j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hinner_i i
    _ = √(N : ℝ) * frobPairNorm X * frobPairNorm V ^ 2 := by
          rw [← Finset.mul_sum, frobPairNorm_sq]
    _ ≤ (N : ℝ) * frobPairNorm X * frobPairNorm V ^ 2 := by
          gcongr
          exact frobPairNorm_nonneg X

/-- Remark after Lemma 3.2:
`∑_{i, j} ‖Δ^v_{ij}‖^2 ‖Δ^x_{ij}‖^2 ≤ ‖Δ^v‖_F^2 𝒟(X)^2 ≤ ‖Δ^v‖_F^2 ‖Δ^x‖_F^2`. -/
theorem sum_sq_vel_mul_sq_pos_le {N d : ℕ} [NeZero N] (X V : ParticleEnsemble N d) :
    (∑ i : Fin N, ∑ j : Fin N, ‖V i - V j‖ ^ 2 * ‖X i - X j‖ ^ 2 ≤
        frobPairNorm V ^ 2 * diamEnsemble X ^ 2) ∧
      frobPairNorm V ^ 2 * diamEnsemble X ^ 2 ≤ frobPairNorm V ^ 2 * frobPairNorm X ^ 2 := by
  refine ⟨?_, ?_⟩
  · calc
      ∑ i : Fin N, ∑ j : Fin N, ‖V i - V j‖ ^ 2 * ‖X i - X j‖ ^ 2
          ≤ ∑ i : Fin N, ∑ j : Fin N, ‖V i - V j‖ ^ 2 * diamEnsemble X ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_diamEnsemble X i j) 2) (sq_nonneg _)
      _ = frobPairNorm V ^ 2 * diamEnsemble X ^ 2 := by
            rw [frobPairNorm_sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (diamEnsemble_nonneg X) (diamEnsemble_le_frobPairNorm X) 2) (sq_nonneg _)

/-- Proposition 3.4:
along a discrete MT trajectory under `IsMTKernel a c₁ c₂ Lₐ` with `0 ≤ h`, `0 ≤ κ`, and `h * κ ≤ 1`,
`‖Δ^x(n + 1)‖_F ≤ ‖Δ^x(n)‖_F + h ‖Δ^v(n)‖_F` and
`‖Δ^v(n + 1)‖_F ≤ (1 - h κ ψ(‖Δ^x(n)‖_F)) ‖Δ^v(n)‖_F`. -/
theorem discreteMT_delta_recurrence {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hh : 0 ≤ h) (hκ : 0 ≤ κ) (hhκ : h * κ ≤ 1)
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V) (n : ℕ) :
    frobPairNorm (X (n + 1)) ≤ frobPairNorm (X n) + h * frobPairNorm (V n) ∧
      frobPairNorm (V (n + 1)) ≤
        (1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) * frobPairNorm (V n) := by
  have hfor := isDiscreteMTSol_iff_forall.mp hsol n
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
  have hphi_nn : 0 ≤ phiLip c₁ c₂ Lₐ N := (phiLip_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).le
  have hx_step : frobPairNorm (X (n + 1)) ≤ frobPairNorm (X n) + h * frobPairNorm (V n) := by
    have hpair_sq : ∀ p : Fin N × Fin N,
        ‖X (n + 1) p.1 - X (n + 1) p.2‖ ^ 2 ≤
          ‖X n p.1 - X n p.2‖ ^ 2 + h ^ 2 * ‖V n p.1 - V n p.2‖ ^ 2 +
            2 * h * (‖X n p.1 - X n p.2‖ * ‖V n p.1 - V n p.2‖) := by
      intro p
      have hdiff : X (n + 1) p.1 - X (n + 1) p.2 =
          (X n p.1 - X n p.2) + h • (V n p.1 - V n p.2) := by
        rw [(hfor p.1).1, (hfor p.2).1, smul_sub]
        abel
      have htri : ‖X (n + 1) p.1 - X (n + 1) p.2‖ ≤
          ‖X n p.1 - X n p.2‖ + h * ‖V n p.1 - V n p.2‖ := by
        rw [hdiff]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg hh]
      calc
        ‖X (n + 1) p.1 - X (n + 1) p.2‖ ^ 2
            ≤ (‖X n p.1 - X n p.2‖ + h * ‖V n p.1 - V n p.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = ‖X n p.1 - X n p.2‖ ^ 2 + h ^ 2 * ‖V n p.1 - V n p.2‖ ^ 2 +
              2 * h * (‖X n p.1 - X n p.2‖ * ‖V n p.1 - V n p.2‖) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
      (fun p ↦ ‖X n p.1 - X n p.2‖) (fun p ↦ ‖V n p.1 - V n p.2‖)
    have hXsq : ∑ p : Fin N × Fin N, ‖X n p.1 - X n p.2‖ ^ 2 = frobPairNorm (X n) ^ 2 := by
      rw [frobPairNorm_sq, Fintype.sum_prod_type]
    have hVsq : ∑ p : Fin N × Fin N, ‖V n p.1 - V n p.2‖ ^ 2 = frobPairNorm (V n) ^ 2 := by
      rw [frobPairNorm_sq, Fintype.sum_prod_type]
    have hprod_sum :
        ∑ p : Fin N × Fin N, ‖X n p.1 - X n p.2‖ * ‖V n p.1 - V n p.2‖ ≤
          frobPairNorm (X n) * frobPairNorm (V n) := by
      rw [hXsq, hVsq, ← mul_pow] at hcs
      exact le_of_sq_le_sq hcs (mul_nonneg (frobPairNorm_nonneg _) (frobPairNorm_nonneg _))
    have hX1sq : ∑ p : Fin N × Fin N, ‖X (n + 1) p.1 - X (n + 1) p.2‖ ^ 2 =
        frobPairNorm (X (n + 1)) ^ 2 := by
      rw [frobPairNorm_sq, Fintype.sum_prod_type]
    have hsq : frobPairNorm (X (n + 1)) ^ 2 ≤
        (frobPairNorm (X n) + h * frobPairNorm (V n)) ^ 2 := by
      rw [← hX1sq]
      calc
        ∑ p : Fin N × Fin N, ‖X (n + 1) p.1 - X (n + 1) p.2‖ ^ 2
            ≤ ∑ p : Fin N × Fin N, (‖X n p.1 - X n p.2‖ ^ 2 + h ^ 2 * ‖V n p.1 - V n p.2‖ ^ 2 +
                2 * h * (‖X n p.1 - X n p.2‖ * ‖V n p.1 - V n p.2‖)) :=
              Finset.sum_le_sum fun p _ ↦ hpair_sq p
        _ = frobPairNorm (X n) ^ 2 + h ^ 2 * frobPairNorm (V n) ^ 2 +
              2 * h * ∑ p : Fin N × Fin N, ‖X n p.1 - X n p.2‖ * ‖V n p.1 - V n p.2‖ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hXsq, hVsq]
        _ ≤ frobPairNorm (X n) ^ 2 + h ^ 2 * frobPairNorm (V n) ^ 2 +
              2 * h * (frobPairNorm (X n) * frobPairNorm (V n)) := by gcongr
        _ = (frobPairNorm (X n) + h * frobPairNorm (V n)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq
      (add_nonneg (frobPairNorm_nonneg _) (mul_nonneg hh (frobPairNorm_nonneg _)))
  have hv_step : frobPairNorm (V (n + 1)) ≤
      (1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) * frobPairNorm (V n) := by
    let d_ij : Fin N → Fin N → EuclideanSpace ℝ (Fin d) := fun i j ↦
      ∑ l : Fin N, (commWeight a (X n) i l - commWeight a (X n) j l) • (V n l - V n i)
    have hsplit : ∀ i j : Fin N,
        V (n + 1) i - V (n + 1) j =
          (1 - h * κ) • (V n i - V n j) + (h * κ) • d_ij i j := by
      intro i j
      have hj1 : ∑ l : Fin N, commWeight a (X n) j l = 1 := sum_commWeight_eq_one ha_pos (X n) j
      have hdiff_sum :
          ∑ l : Fin N, commWeight a (X n) i l • (V n l - V n i) -
              ∑ l : Fin N, commWeight a (X n) j l • (V n l - V n j) =
            d_ij i j - (V n i - V n j) := by
        have hj_rewrite :
            ∑ l : Fin N, commWeight a (X n) j l • (V n l - V n j) =
              (∑ l : Fin N, commWeight a (X n) j l • (V n l - V n i)) + (V n i - V n j) := by
          calc
            ∑ l : Fin N, commWeight a (X n) j l • (V n l - V n j)
                = ∑ l : Fin N, commWeight a (X n) j l • ((V n l - V n i) + (V n i - V n j)) := by
                  refine Finset.sum_congr rfl fun l _ ↦ ?_
                  congr 1; abel
            _ = ∑ l : Fin N, (commWeight a (X n) j l • (V n l - V n i) +
                  commWeight a (X n) j l • (V n i - V n j)) := by
                  refine Finset.sum_congr rfl fun l _ ↦ smul_add _ _ _
            _ = (∑ l : Fin N, commWeight a (X n) j l • (V n l - V n i)) +
                  (∑ l : Fin N, commWeight a (X n) j l) • (V n i - V n j) := by
                  rw [Finset.sum_add_distrib, Finset.sum_smul]
            _ = (∑ l : Fin N, commWeight a (X n) j l • (V n l - V n i)) + (V n i - V n j) := by
                  rw [hj1, one_smul]
        rw [hj_rewrite]
        dsimp [d_ij]
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        abel
      rw [(hfor i).2, (hfor j).2]
      calc
        (V n i + (h * κ) • ∑ l : Fin N, commWeight a (X n) i l • (V n l - V n i)) -
            (V n j + (h * κ) • ∑ l : Fin N, commWeight a (X n) j l • (V n l - V n j))
            = (V n i - V n j) + (h * κ) •
                (∑ l : Fin N, commWeight a (X n) i l • (V n l - V n i) -
                  ∑ l : Fin N, commWeight a (X n) j l • (V n l - V n j)) := by
              rw [smul_sub]; abel
        _ = (V n i - V n j) + (h * κ) • (d_ij i j - (V n i - V n j)) := by rw [hdiff_sum]
        _ = (1 - h * κ) • (V n i - V n j) + (h * κ) • d_ij i j := by
              rw [smul_sub, sub_smul, one_smul]; abel
    have hd_norm : ∀ i j : Fin N,
        ‖d_ij i j‖ ≤ phiLip c₁ c₂ Lₐ N * ‖X n i - X n j‖ * ∑ l : Fin N, ‖V n l - V n i‖ := by
      intro i j
      calc
        ‖d_ij i j‖ ≤ ∑ l : Fin N, ‖(commWeight a (X n) i l - commWeight a (X n) j l) •
            (V n l - V n i)‖ := norm_sum_le _ _
        _ = ∑ l : Fin N, |commWeight a (X n) i l - commWeight a (X n) j l| * ‖V n l - V n i‖ := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ l : Fin N, (phiLip c₁ c₂ Lₐ N * ‖X n i - X n j‖) * ‖V n l - V n i‖ :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
                (commWeight_sub_le_phiLip ha (X n) i j l) (norm_nonneg _)
        _ = phiLip c₁ c₂ Lₐ N * ‖X n i - X n j‖ * ∑ l : Fin N, ‖V n l - V n i‖ := by
              rw [← Finset.mul_sum]
    have h1hκ_nn : 0 ≤ 1 - h * κ := sub_nonneg.mpr hhκ
    have hhκ_nn : 0 ≤ h * κ := mul_nonneg hh hκ
    have hpair_v : ∀ i j : Fin N,
        ‖V (n + 1) i - V (n + 1) j‖ ^ 2 ≤
          (1 - h * κ) ^ 2 * ‖V n i - V n j‖ ^ 2 +
            2 * (1 - h * κ) * (h * κ) * (phiLip c₁ c₂ Lₐ N *
              ∑ l : Fin N, ‖V n l - V n i‖ * ‖V n i - V n j‖ * ‖X n i - X n j‖) +
            (h * κ) ^ 2 * (phiLip c₁ c₂ Lₐ N ^ 2 *
              (‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2)) := by
      intro i j
      have htri : ‖V (n + 1) i - V (n + 1) j‖ ≤
          (1 - h * κ) * ‖V n i - V n j‖ + (h * κ) * ‖d_ij i j‖ := by
        rw [hsplit i j]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg h1hκ_nn, norm_smul, Real.norm_of_nonneg hhκ_nn]
      have h1 : ‖V (n + 1) i - V (n + 1) j‖ ^ 2 ≤
          (1 - h * κ) ^ 2 * ‖V n i - V n j‖ ^ 2 +
            2 * (1 - h * κ) * (h * κ) * (‖V n i - V n j‖ * ‖d_ij i j‖) +
            (h * κ) ^ 2 * ‖d_ij i j‖ ^ 2 := by
        calc
          ‖V (n + 1) i - V (n + 1) j‖ ^ 2
              ≤ ((1 - h * κ) * ‖V n i - V n j‖ + (h * κ) * ‖d_ij i j‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = (1 - h * κ) ^ 2 * ‖V n i - V n j‖ ^ 2 +
                2 * (1 - h * κ) * (h * κ) * (‖V n i - V n j‖ * ‖d_ij i j‖) +
                (h * κ) ^ 2 * ‖d_ij i j‖ ^ 2 := by ring
      have hcross : ‖V n i - V n j‖ * ‖d_ij i j‖ ≤ phiLip c₁ c₂ Lₐ N *
          ∑ l : Fin N, ‖V n l - V n i‖ * ‖V n i - V n j‖ * ‖X n i - X n j‖ := by
        calc
          ‖V n i - V n j‖ * ‖d_ij i j‖
              ≤ ‖V n i - V n j‖ *
                  (phiLip c₁ c₂ Lₐ N * ‖X n i - X n j‖ * ∑ l : Fin N, ‖V n l - V n i‖) :=
                mul_le_mul_of_nonneg_left (hd_norm i j) (norm_nonneg _)
          _ = phiLip c₁ c₂ Lₐ N *
                ∑ l : Fin N, ‖V n l - V n i‖ * ‖V n i - V n j‖ * ‖X n i - X n j‖ := by
                rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                ring
      have hquad : ‖d_ij i j‖ ^ 2 ≤
          phiLip c₁ c₂ Lₐ N ^ 2 * (‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2) := by
        calc
          ‖d_ij i j‖ ^ 2
              ≤ (phiLip c₁ c₂ Lₐ N * ‖X n i - X n j‖ * ∑ l : Fin N, ‖V n l - V n i‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hd_norm i j) 2
          _ = phiLip c₁ c₂ Lₐ N ^ 2 *
                (‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2) := by ring
      refine h1.trans (add_le_add (add_le_add le_rfl ?_) ?_)
      · exact mul_le_mul_of_nonneg_left hcross (by positivity)
      · exact mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
    have hquad_sum :
        ∑ i : Fin N, ∑ j : Fin N, ‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2 ≤
          (N : ℝ) ^ 2 * frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2 := by
      have hjens : ∀ i : Fin N,
          (∑ l : Fin N, ‖V n l - V n i‖) ^ 2 ≤ (N : ℝ) * ∑ l : Fin N, ‖V n l - V n i‖ ^ 2 := by
        intro i
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ ↦ (1 : ℝ)) (fun l ↦ ‖V n l - V n i‖)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] using hcs
      have h1 :
          ∑ i : Fin N, ∑ j : Fin N, ‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2 ≤
            (N : ℝ) * ∑ i : Fin N, (∑ j : Fin N, ‖X n i - X n j‖ ^ 2) *
              (∑ l : Fin N, ‖V n l - V n i‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_mul]
        calc
          (∑ j : Fin N, ‖X n i - X n j‖ ^ 2) * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2
              ≤ (∑ j : Fin N, ‖X n i - X n j‖ ^ 2) *
                  ((N : ℝ) * ∑ l : Fin N, ‖V n l - V n i‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hjens i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = (N : ℝ) *
                ((∑ j : Fin N, ‖X n i - X n j‖ ^ 2) * ∑ l : Fin N, ‖V n l - V n i‖ ^ 2) := by
                ring
      have h2 :
          ∑ i : Fin N, (∑ j : Fin N, ‖X n i - X n j‖ ^ 2) * (∑ l : Fin N, ‖V n l - V n i‖ ^ 2) ≤
            frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2 := by
        have hrow_x : ∀ i : Fin N, ∑ j : Fin N, ‖X n i - X n j‖ ^ 2 ≤ frobPairNorm (X n) ^ 2 := by
          intro i
          rw [frobPairNorm_sq]
          exact Finset.single_le_sum (f := fun r : Fin N ↦ ∑ s : Fin N, ‖X n r - X n s‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hV_sum : ∑ i : Fin N, ∑ l : Fin N, ‖V n l - V n i‖ ^ 2 = frobPairNorm (V n) ^ 2 := by
          rw [frobPairNorm_sq, Finset.sum_comm]
        calc
          ∑ i : Fin N, (∑ j : Fin N, ‖X n i - X n j‖ ^ 2) * (∑ l : Fin N, ‖V n l - V n i‖ ^ 2)
              ≤ ∑ i : Fin N, frobPairNorm (X n) ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖ ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow_x i)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2 := by rw [← Finset.mul_sum, hV_sum]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
      have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      calc
        ∑ i : Fin N, ∑ j : Fin N, ‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2
            ≤ (N : ℝ) * (frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
        _ ≤ (N : ℝ) ^ 2 * (frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2) :=
              mul_le_mul_of_nonneg_right hN_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (N : ℝ) ^ 2 * frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2 := by ring
    have hsq : frobPairNorm (V (n + 1)) ^ 2 ≤
        ((1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) * frobPairNorm (V n)) ^ 2 := by
      rw [frobPairNorm_sq]
      calc
        ∑ i : Fin N, ∑ j : Fin N, ‖V (n + 1) i - V (n + 1) j‖ ^ 2
            ≤ ∑ i : Fin N, ∑ j : Fin N,
                ((1 - h * κ) ^ 2 * ‖V n i - V n j‖ ^ 2 +
                  2 * (1 - h * κ) * (h * κ) * (phiLip c₁ c₂ Lₐ N *
                    ∑ l : Fin N, ‖V n l - V n i‖ * ‖V n i - V n j‖ * ‖X n i - X n j‖) +
                  (h * κ) ^ 2 * (phiLip c₁ c₂ Lₐ N ^ 2 *
                    (‖X n i - X n j‖ ^ 2 * (∑ l : Fin N, ‖V n l - V n i‖) ^ 2))) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_v i j
        _ = (1 - h * κ) ^ 2 * frobPairNorm (V n) ^ 2 +
              2 * (1 - h * κ) * (h * κ) * phiLip c₁ c₂ Lₐ N *
                ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
                  ‖V n l - V n i‖ * ‖V n i - V n j‖ * ‖X n i - X n j‖ +
              (h * κ) ^ 2 * phiLip c₁ c₂ Lₐ N ^ 2 *
                ∑ i : Fin N, ∑ j : Fin N, ‖X n i - X n j‖ ^ 2 *
                  (∑ l : Fin N, ‖V n l - V n i‖) ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← frobPairNorm_sq]
              ring
        _ ≤ (1 - h * κ) ^ 2 * frobPairNorm (V n) ^ 2 +
              2 * (1 - h * κ) * (h * κ) * phiLip c₁ c₂ Lₐ N *
                ((N : ℝ) * frobPairNorm (X n) * frobPairNorm (V n) ^ 2) +
              (h * κ) ^ 2 * phiLip c₁ c₂ Lₐ N ^ 2 *
                ((N : ℝ) ^ 2 * frobPairNorm (X n) ^ 2 * frobPairNorm (V n) ^ 2) := by
              refine add_le_add (add_le_add le_rfl ?_) ?_
              · exact mul_le_mul_of_nonneg_left (triple_delta_sum_le (X n) (V n)) (by positivity)
              · exact mul_le_mul_of_nonneg_left hquad_sum (by positivity)
        _ = ((1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) * frobPairNorm (V n)) ^ 2 := by
              rw [psiDecay_apply]; ring
    have hcoeff_nn : 0 ≤ 1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) := by
      rw [psiDecay_apply]
      have hterm : 0 ≤ h * κ * (phiLip c₁ c₂ Lₐ N * (N : ℝ) * frobPairNorm (X n)) := by
        exact mul_nonneg hhκ_nn (mul_nonneg (mul_nonneg hphi_nn (Nat.cast_nonneg N))
          (frobPairNorm_nonneg _))
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg hcoeff_nn (frobPairNorm_nonneg _))
  exact ⟨hx_step, hv_step⟩

end PreparatoryLemmas

section ReindexingLemma

/-- Appendix A, scalar sequence form: any sequence `x : ℕ → ℝ` exiting
`(−∞, M]` at first index `n_inf > 0` admits a strictly increasing reindexing `z 0 < z 1 < ... < z K`
of `{x n | n ≤ n_inf ∧ x 0 ≤ x n}` with `z 0 = x 0`, `z K = x n_inf`, and
`∑ q < K, (z (q + 1) - z q) * ψ (z q) ≤ ∑ n < n_inf, (x (n + 1) - x n) * ψ (x n)` for every
`ψ` that is antitone on `(-∞, x n_inf]`. -/
theorem reindex_antitone_sum_le {x : ℕ → ℝ} {ψ : ℝ → ℝ} {n_inf : ℕ} {M : ℝ}
    (hn_inf : 0 < n_inf) (hle : ∀ n < n_inf, x n ≤ M) (hgt : M < x n_inf)
    (hψ : AntitoneOn ψ (Set.Iic (x n_inf))) :
    ∃ (K : ℕ) (z : ℕ → ℝ),
      0 < K ∧
      z 0 = x 0 ∧
      z K = x n_inf ∧
      (∀ q < K, z q < z (q + 1)) ∧
      ((fun q : Fin (K + 1) ↦ z q) '' Set.univ =
        {r : ℝ | ∃ n ≤ n_inf, x 0 ≤ x n ∧ x n = r}) ∧
      ∑ q ∈ Finset.range K, (z (q + 1) - z q) * ψ (z q) ≤
        ∑ n ∈ Finset.range n_inf, (x (n + 1) - x n) * ψ (x n) := by
  let T_all : Finset ℝ := (Finset.range (n_inf + 1)).image x
  have hle_top : ∀ n ≤ n_inf, x n ≤ x n_inf := fun n hn ↦ by
    rcases hn.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hle n hlt).trans hgt.le
  have hx0_mem : x 0 ∈ T_all :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩
  have hxn_mem : x n_inf ∈ T_all :=
    Finset.mem_image.mpr ⟨n_inf, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
  have hT_two : 2 ≤ T_all.card := by
    have hsub : ({x 0, x n_inf} : Finset ℝ) ⊆ T_all := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact hx0_mem
      · rw [Finset.mem_singleton.mp hr2]; exact hxn_mem
    have hne : x 0 ≠ x n_inf := ((hle 0 hn_inf).trans_lt hgt).ne
    calc
      2 = ({x 0, x n_inf} : Finset ℝ).card := (Finset.card_pair hne).symm
      _ ≤ T_all.card := Finset.card_le_card hsub
  set m : ℕ := T_all.card
  set L : ℕ := m - 1
  have hL_pos : 0 < L := by omega
  let e : Fin m ↪o ℝ := T_all.orderEmbOfFin rfl
  let y : ℕ → ℝ := fun q ↦ if hq : q < m then e ⟨q, hq⟩ else x n_inf
  have hy_eq : ∀ q (hq : q < m), y q = e ⟨q, hq⟩ := fun q hq ↦
    dite_eq_left_of_eq_true (eq_true hq)
  have hy_mono : ∀ q < L, y q < y (q + 1) := fun q hq ↦ by
    rw [hy_eq q (by omega), hy_eq (q + 1) (by omega)]
    exact e.strictMono (Nat.lt_succ_self q)
  have hy_le_of_le : ∀ {a b : ℕ}, a ≤ b → b ≤ L → y a ≤ y b := fun {a b} hab hb ↦ by
    rw [hy_eq a (by omega), hy_eq b (by omega)]
    exact e.monotone hab
  have hyL : y L = x n_inf := by
    rw [hy_eq L (by omega)]
    have hlast : (⟨L, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt (by omega) (Nat.succ_pos 0)⟩ := rfl
    rw [hlast, Finset.orderEmbOfFin_last (h := rfl) (by omega)]
    refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_) (Finset.le_max' _ _ hxn_mem)
    rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
    exact hle_top n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hx_in_e : ∀ n ≤ n_inf, ∃ j : Fin m, y j.1 = x n := fun n hn ↦ by
    have hxT : x n ∈ T_all :=
      Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
    have hr : x n ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxT
    rcases hr with ⟨j, hj⟩
    exact ⟨j, by rw [hy_eq j.1 j.2]; exact hj⟩
  obtain ⟨⟨p₀, hp₀_lt⟩, hp₀_eq⟩ := hx_in_e 0 (Nat.zero_le n_inf)
  have hp₀_lt_L : p₀ < L := by
    have hlt_y : y p₀ < y L := by
      rw [hp₀_eq, hyL]
      exact (hle 0 hn_inf).trans_lt hgt
    by_contra! hge
    exact absurd hlt_y (not_lt.mpr (hy_le_of_le hge (by omega)))
  set K : ℕ := L - p₀
  have hK_pos : 0 < K := by omega
  let z : ℕ → ℝ := fun k ↦ y (p₀ + k)
  have hz0 : z 0 = x 0 := by simpa [z] using hp₀_eq
  have hzK : z K = x n_inf := by
    have hid : p₀ + K = L := by omega
    rw [← hyL]; dsimp [z]; rw [hid]
  have hz_mono : ∀ q < K, z q < z (q + 1) := fun q hq ↦ by
    dsimp [z]
    rw [show p₀ + (q + 1) = (p₀ + q) + 1 by omega]
    exact hy_mono (p₀ + q) (by omega)
  have hz_range : ((fun q : Fin (K + 1) ↦ z q) '' Set.univ) =
      {r : ℝ | ∃ n ≤ n_inf, x 0 ≤ x n ∧ x n = r} := by
    ext r
    constructor
    · rintro ⟨q, -, rfl⟩
      have hmem : y (p₀ + q.1) ∈ T_all := by
        rw [hy_eq (p₀ + q.1) (by omega)]
        exact Finset.orderEmbOfFin_mem T_all rfl _
      rcases Finset.mem_image.mp hmem with ⟨n, hn, hneq⟩
      refine ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), ?_, hneq⟩
      have hle_y : y p₀ ≤ y (p₀ + q.1) := hy_le_of_le (Nat.le_add_right p₀ q.1) (by omega)
      linarith [hp₀_eq, hneq]
    · rintro ⟨n, hn, h0n, rfl⟩
      obtain ⟨⟨j, hj_lt⟩, hj_eq⟩ := hx_in_e n hn
      have hp₀_le_j : p₀ ≤ j := by
        by_contra! hlt
        have hlt_y : y j < y p₀ := by
          rw [hy_eq j hj_lt, hy_eq p₀ hp₀_lt]
          exact e.strictMono hlt
        linarith [hp₀_eq, hj_eq]
      refine ⟨⟨j - p₀, by omega⟩, Set.mem_univ _, ?_⟩
      dsimp [z]
      rw [show p₀ + (j - p₀) = j by omega, hj_eq]
  have hy_le_top : ∀ q ≤ L, y q ≤ x n_inf := fun q hq ↦ by
    rw [← hyL]
    exact hy_le_of_le hq le_rfl
  have hy0_le : ∀ n ≤ n_inf, y 0 ≤ x n := fun n hn ↦ by
    obtain ⟨⟨j, hj_lt⟩, hj_eq⟩ := hx_in_e n hn
    rw [← hj_eq]
    exact hy_le_of_le (Nat.zero_le j) (by omega)
  let c : ℕ → ℝ → ℝ := fun q r ↦ max (y q) (min r (y (q + 1)))
  have hclamp_id : ∀ r : ℝ, y 0 ≤ r → r ≤ y L →
      ∑ q ∈ Finset.range L, (c q r - y q) = r - y 0 := by
    intro r hr0 hrL
    have hsplit : ∀ k : ℕ, k ≤ L →
        ∑ q ∈ Finset.range k, (c q r - y q) = max (y 0) (min r (y k)) - y 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
        have hyp : y p ≤ y (p + 1) := (hy_mono p hk).le
        have hy0p : y 0 ≤ y p := hy_le_of_le (Nat.zero_le p) (Nat.le_of_succ_le hk)
        dsimp [c]
        rcases le_total r (y p) with hle | hge
        · rw [min_eq_left hle, min_eq_left (hle.trans hyp), max_eq_left hle]
          ring
        · rw [min_eq_right hge, max_eq_right hy0p, max_eq_right (le_min hge hyp),
            max_eq_right (le_min (hy0p.trans hge) (hy0p.trans hyp))]
          ring
    rw [hsplit L le_rfl, min_eq_left hrL, max_eq_right hr0]
  have hterm_q : ∀ q < L, ∀ n < n_inf,
      (c q (x (n + 1)) - c q (x n)) * ψ (y q) ≤
        (c q (x (n + 1)) - c q (x n)) * ψ (x n) := by
    intro q hq n hn
    obtain ⟨⟨j, hj_lt⟩, hj_eq⟩ := hx_in_e n hn.le
    have hyp : y q ≤ y (q + 1) := (hy_mono q hq).le
    have hxn_mem_Iic : x n ∈ Set.Iic (x n_inf) := hle_top n hn.le
    have hyq_mem_Iic : y q ∈ Set.Iic (x n_inf) := hy_le_top q hq.le
    rcases (show j ≤ q ∨ q + 1 ≤ j by omega) with hjq | hqj
    · have hle_yq : x n ≤ y q := by rw [← hj_eq]; exact hy_le_of_le hjq hq.le
      have hcn : c q (x n) = y q := by
        dsimp [c]
        rw [min_eq_left (hle_yq.trans hyp), max_eq_left hle_yq]
      have hdiff_nn : 0 ≤ c q (x (n + 1)) - c q (x n) := by
        rw [hcn]; exact sub_nonneg.mpr (le_max_left _ _)
      have hψ_le : ψ (y q) ≤ ψ (x n) := hψ hxn_mem_Iic hyq_mem_Iic hle_yq
      exact mul_le_mul_of_nonneg_left hψ_le hdiff_nn
    · have hge_yq1 : y (q + 1) ≤ x n := by rw [← hj_eq]; exact hy_le_of_le hqj (by omega)
      have hcn : c q (x n) = y (q + 1) := by
        dsimp [c]
        rw [min_eq_right hge_yq1, max_eq_right hyp]
      have hc_le : c q (x (n + 1)) ≤ y (q + 1) := by
        dsimp [c]
        exact max_le hyp (min_le_right _ _)
      have hdiff_np : c q (x (n + 1)) - c q (x n) ≤ 0 := by linarith
      have hψ_le : ψ (x n) ≤ ψ (y q) := hψ hyq_mem_Iic hxn_mem_Iic (hyp.trans hge_yq1)
      nlinarith
  have hsum_step : ∀ n < n_inf,
      ∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n)) * ψ (y q) ≤
        (x (n + 1) - x n) * ψ (x n) := by
    intro n hn
    have hdiff_id : x (n + 1) - x n = ∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n)) := by
      have h1 := hclamp_id (x (n + 1)) (hy0_le (n + 1) hn) (by rw [hyL]; exact hle_top (n + 1) hn)
      have h0 := hclamp_id (x n) (hy0_le n hn.le) (by rw [hyL]; exact hle_top n hn.le)
      have hsub : ∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n)) =
          (∑ q ∈ Finset.range L, (c q (x (n + 1)) - y q)) -
            ∑ q ∈ Finset.range L, (c q (x n) - y q) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      rw [hsub, h1, h0]
      ring
    calc
      ∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n)) * ψ (y q)
          ≤ ∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n)) * ψ (x n) :=
            Finset.sum_le_sum fun q hq ↦ hterm_q q (Finset.mem_range.mp hq) n hn
      _ = (∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n))) * ψ (x n) := by
            rw [← Finset.sum_mul]
      _ = (x (n + 1) - x n) * ψ (x n) := by rw [← hdiff_id]
  have hsum_all :
      ∑ q ∈ Finset.range L, (c q (x n_inf) - c q (x 0)) * ψ (y q) ≤
        ∑ n ∈ Finset.range n_inf, (x (n + 1) - x n) * ψ (x n) := by
    have h1 :
        ∑ q ∈ Finset.range L, (c q (x n_inf) - c q (x 0)) * ψ (y q) =
          ∑ n ∈ Finset.range n_inf,
            ∑ q ∈ Finset.range L, (c q (x (n + 1)) - c q (x n)) * ψ (y q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun n ↦ c q (x n)) n_inf]
    rw [h1]
    exact Finset.sum_le_sum fun n hn ↦ hsum_step n (Finset.mem_range.mp hn)
  have h_eval : ∑ q ∈ Finset.range L, (c q (x n_inf) - c q (x 0)) * ψ (y q) =
      ∑ k ∈ Finset.range K, (z (k + 1) - z k) * ψ (z k) := by
    have hsplit_range : Finset.range L = Finset.range p₀ ∪ Finset.Ico p₀ L := by
      ext q
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range p₀) (Finset.Ico p₀ L) :=
      Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hzero : ∀ q ∈ Finset.range p₀, (c q (x n_inf) - c q (x 0)) * ψ (y q) = 0 := by
      intro q hq
      have hqp : q < p₀ := Finset.mem_range.mp hq
      have hqL : q < L := hqp.trans hp₀_lt_L
      have hq1_le : y (q + 1) ≤ y p₀ := hy_le_of_le (by omega) hp₀_lt_L.le
      have hcn0 : c q (x 0) = y (q + 1) := by
        dsimp [c]
        rw [← hp₀_eq, min_eq_right hq1_le, max_eq_right (hy_mono q hqL).le]
      have hcnInf : c q (x n_inf) = y (q + 1) := by
        dsimp [c]
        rw [← hyL, min_eq_right (hy_le_of_le (by omega) le_rfl),
          max_eq_right (hy_mono q hqL).le]
      rw [hcnInf, hcn0, sub_self, zero_mul]
    have hpos : ∀ q ∈ Finset.Ico p₀ L,
        (c q (x n_inf) - c q (x 0)) * ψ (y q) = (y (q + 1) - y q) * ψ (y q) := by
      intro q hq
      rcases Finset.mem_Ico.mp hq with ⟨hpq, hqL⟩
      have hyp : y q ≤ y (q + 1) := (hy_mono q hqL).le
      have hcn0 : c q (x 0) = y q := by
        dsimp [c]
        rw [← hp₀_eq, min_eq_left ((hy_le_of_le hpq hqL.le).trans hyp),
          max_eq_left (hy_le_of_le hpq hqL.le)]
      have hcnInf : c q (x n_inf) = y (q + 1) := by
        dsimp [c]
        rw [← hyL, min_eq_right (hy_le_of_le (by omega) le_rfl), max_eq_right hyp]
      rw [hcnInf, hcn0]
    rw [hsplit_range, Finset.sum_union hdisj, Finset.sum_eq_zero hzero, zero_add,
      Finset.sum_congr rfl hpos]
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [z]
    rw [show p₀ + (k + 1) = p₀ + k + 1 by omega]
  exact ⟨K, z, hK_pos, hz0, hzK, hz_mono, hz_range, h_eval ▸ hsum_all⟩

/-- Appendix A, Frobenius discrepancy specialization for `psiDecay`:
given a discrete configuration sequence `X` exiting `[0, M]` at first index `n_inf > 0`, there
exists a strictly increasing reindexing of `{‖Δ^x(n)‖_F : ‖Δ^x(n)‖_F ≥ ‖Δ^x(0)‖_F}_{n ≤ n_inf}`
satisfying the discrete Riemann-sum lower bound for `psiDecay`. -/
theorem discreteMT_reindex {N d : ℕ} [NeZero N] {c₁ c₂ Lₐ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLₐ : 0 < Lₐ) (X : ℕ → ParticleEnsemble N d) {n_inf : ℕ} (hn_inf : 0 < n_inf)
    (hle : ∀ n < n_inf, frobPairNorm (X n) ≤ flockingThreshold c₁ c₂ Lₐ N)
    (hgt : flockingThreshold c₁ c₂ Lₐ N < frobPairNorm (X n_inf)) :
    ∃ (K : ℕ) (z : ℕ → ℝ),
      0 < K ∧
      z 0 = frobPairNorm (X 0) ∧
      z K = frobPairNorm (X n_inf) ∧
      (∀ q < K, z q < z (q + 1)) ∧
      ((fun q : Fin (K + 1) ↦ z q) '' Set.univ =
        {r : ℝ | ∃ n ≤ n_inf, frobPairNorm (X 0) ≤ frobPairNorm (X n) ∧ frobPairNorm (X n) = r}) ∧
      ∑ q ∈ Finset.range K, (z (q + 1) - z q) * psiDecay c₁ c₂ Lₐ N (z q) ≤
        ∑ n ∈ Finset.range n_inf,
          (frobPairNorm (X (n + 1)) - frobPairNorm (X n)) *
            psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) :=
  reindex_antitone_sum_le hn_inf hle hgt
    (fun _ _ _ _ hab ↦ (psiDecay_strictAnti hc₁ hc₂ hLₐ).antitone hab)

end ReindexingLemma

section DiscreteFlockingMain

private lemma integral_psiDecay_eq {c₁ c₂ Lₐ u v : ℝ} (N : ℕ) :
    ∫ s in u..v, psiDecay c₁ c₂ Lₐ N s =
      (v - u) * (1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (u + v) / 2) := by
  have hderiv : ∀ s ∈ Set.uIcc u v,
      HasDerivAt (fun r : ℝ ↦ r - (phiLip c₁ c₂ Lₐ N * (N : ℝ) / 2) * r ^ 2)
        (psiDecay c₁ c₂ Lₐ N s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - (phiLip c₁ c₂ Lₐ N * (N : ℝ) / 2) * r ^ 2)
        (1 - (phiLip c₁ c₂ Lₐ N * (N : ℝ) / 2) * (2 * s)) s :=
      (hasDerivAt_id' s).sub (((hasDerivAt_pow 2 s).const_mul _).congr_deriv (by dsimp; ring))
    refine h1.congr_deriv ?_
    rw [psiDecay_apply]
    ring
  have hint : IntervalIntegrable (psiDecay c₁ c₂ Lₐ N) MeasureTheory.volume u v :=
    (Continuous.continuousOn
      (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma discreteMT_flocking_pos_bound {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ h : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h)
    (hhκ_lt : h * κ < 1) {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s) :
    ∀ n : ℕ, frobPairNorm (X n) ≤ flockingThreshold c₁ c₂ Lₐ N := by
  set M : ℝ := flockingThreshold c₁ c₂ Lₐ N
  have hM_pos : 0 < M := flockingThreshold_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos
  have hphi_pos : 0 < phiLip c₁ c₂ Lₐ N := phiLip_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  by_contra! hex
  let n_inf : ℕ := Nat.find hex
  have hgt : M < frobPairNorm (X n_inf) := Nat.find_spec hex
  have hle_lt : ∀ n < n_inf, frobPairNorm (X n) ≤ M := fun n hn ↦
    not_lt.mp (Nat.find_min hex hn)
  have hn_inf_pos : 0 < n_inf := by
    rcases Nat.eq_zero_or_pos n_inf with h0 | hpos
    · exfalso; rw [h0] at hgt; linarith
    · exact hpos
  have hdv_step : ∀ n < n_inf,
      frobPairNorm (V (n + 1)) - frobPairNorm (V n) ≤
        -(h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) * frobPairNorm (V n)) := by
    intro n hn
    have hrec := (discreteMT_delta_recurrence ha hh₀.le hκ.le hhκ_lt.le hsol n).2
    linarith
  have hdv_anti : ∀ n ≤ n_inf, frobPairNorm (V n) ≤ frobPairNorm (V 0) := by
    intro n hn
    induction n with
    | zero => exact le_rfl
    | succ m ih =>
      have hm_lt : m < n_inf := hn
      have hpsi_nn : 0 ≤ psiDecay c₁ c₂ Lₐ N (frobPairNorm (X m)) := by
        have hx2m : frobPairNorm (X m) < 2 * M := (hle_lt m hm_lt).trans_lt (by linarith)
        exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
          (half_lt_psiDecay_of_lt_two_mul ha.c₁_pos ha.c₂_pos ha.Lₐ_pos hx2m).le
      have hstep := hdv_step m hm_lt
      have hprod_nn : 0 ≤ h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X m)) * frobPairNorm (V m) :=
        mul_nonneg (mul_nonneg (mul_nonneg hh₀.le hκ.le) hpsi_nn) (frobPairNorm_nonneg _)
      linarith [ih hm_lt.le]
  have hv0_lt_κM : frobPairNorm (V 0) < κ * M := by
    have hint_eq : ∫ s in frobPairNorm (X 0)..M, psiDecay c₁ c₂ Lₐ N s =
        (M - frobPairNorm (X 0)) *
          (1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (frobPairNorm (X 0) + M) / 2) :=
      integral_psiDecay_eq N
    have hα_pos : 0 < phiLip c₁ c₂ Lₐ N * (N : ℝ) := mul_pos hphi_pos hN_pos
    have hsum_nn : 0 ≤ frobPairNorm (X 0) + M :=
      add_nonneg (frobPairNorm_nonneg _) hM_pos.le
    have hfac_lt1 : 1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (frobPairNorm (X 0) + M) / 2 ≤ 1 := by
      nlinarith
    have hdiff_ltM : M - frobPairNorm (X 0) ≤ M := by linarith [frobPairNorm_nonneg (X 0)]
    have hint_le_M : ∫ s in frobPairNorm (X 0)..M, psiDecay c₁ c₂ Lₐ N s ≤ M := by
      rw [hint_eq]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hx0.le) hfac_lt1).trans hdiff_ltM
    nlinarith
  have hx_inf_lt : frobPairNorm (X n_inf) < 2 * M := by
    have hn1 : n_inf - 1 < n_inf := Nat.sub_lt hn_inf_pos Nat.one_pos
    have hstep := (discreteMT_delta_recurrence ha hh₀.le hκ.le hhκ_lt.le hsol (n_inf - 1)).1
    rw [Nat.sub_add_cancel hn_inf_pos] at hstep
    have hxm : frobPairNorm (X (n_inf - 1)) ≤ M := hle_lt _ hn1
    have hvm : frobPairNorm (V (n_inf - 1)) ≤ frobPairNorm (V 0) := hdv_anti _ hn1.le
    have h1 : h * frobPairNorm (V (n_inf - 1)) < h * (κ * M) :=
      mul_lt_mul_of_pos_left (hvm.trans_lt hv0_lt_κM) hh₀
    have h2 : h * (κ * M) < M := by
      rw [← mul_assoc]
      nlinarith [hhκ_lt, hM_pos]
    linarith
  have h_telescope :
      frobPairNorm (V n_inf) - frobPairNorm (V 0) ≤
        -κ * ∑ n ∈ Finset.range n_inf,
          (frobPairNorm (X (n + 1)) - frobPairNorm (X n)) *
            psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) := by
    have hsum_v :
        frobPairNorm (V n_inf) - frobPairNorm (V 0) =
          ∑ n ∈ Finset.range n_inf, (frobPairNorm (V (n + 1)) - frobPairNorm (V n)) :=
      (Finset.sum_range_sub (fun n ↦ frobPairNorm (V n)) n_inf).symm
    have hterm_le : ∀ n ∈ Finset.range n_inf,
        frobPairNorm (V (n + 1)) - frobPairNorm (V n) ≤
          -κ * ((frobPairNorm (X (n + 1)) - frobPairNorm (X n)) *
            psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) := by
      intro n hn
      have hn_lt : n < n_inf := Finset.mem_range.mp hn
      have hstep_v := hdv_step n hn_lt
      have hstep_x := (discreteMT_delta_recurrence ha hh₀.le hκ.le hhκ_lt.le hsol n).1
      have hx2m : frobPairNorm (X n) < 2 * M := (hle_lt n hn_lt).trans_lt (by linarith)
      have hpsi_pos : 0 ≤ psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) :=
        (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
          (half_lt_psiDecay_of_lt_two_mul ha.c₁_pos ha.c₂_pos ha.Lₐ_pos hx2m).le
      have hdx : frobPairNorm (X (n + 1)) - frobPairNorm (X n) ≤ h * frobPairNorm (V n) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdx hpsi_pos) hκ.le
      have hcomm : κ * (h * frobPairNorm (V n) * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) =
          h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) * frobPairNorm (V n) := by ring
      linarith
    calc
      frobPairNorm (V n_inf) - frobPairNorm (V 0)
          = ∑ n ∈ Finset.range n_inf, (frobPairNorm (V (n + 1)) - frobPairNorm (V n)) := hsum_v
      _ ≤ ∑ n ∈ Finset.range n_inf,
            -κ * ((frobPairNorm (X (n + 1)) - frobPairNorm (X n)) *
              psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n))) := Finset.sum_le_sum hterm_le
      _ = -κ * ∑ n ∈ Finset.range n_inf,
            (frobPairNorm (X (n + 1)) - frobPairNorm (X n)) *
              psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) := by rw [← Finset.mul_sum]
  obtain ⟨K, z, hK_pos, hz0, hzK, hz_mono, _, hz_sum⟩ :=
    discreteMT_reindex ha.c₁_pos ha.c₂_pos ha.Lₐ_pos X hn_inf_pos hle_lt hgt
  have h_riem_strict :
      ∫ s in frobPairNorm (X 0)..frobPairNorm (X n_inf), psiDecay c₁ c₂ Lₐ N s <
        ∑ q ∈ Finset.range K, (z (q + 1) - z q) * psiDecay c₁ c₂ Lₐ N (z q) := by
    have h_eq_split : ∀ m : ℕ,
        ∫ s in z 0..z m, psiDecay c₁ c₂ Lₐ N s =
          ∑ q ∈ Finset.range m, ∫ s in z q..z (q + 1), psiDecay c₁ c₂ Lₐ N s := by
      have h_cont : Continuous (psiDecay c₁ c₂ Lₐ N) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      intro m
      induction m with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
          h_cont.continuousOn.intervalIntegrable h_cont.continuousOn.intervalIntegrable]
    rw [← hz0, ← hzK, h_eq_split K]
    refine Finset.sum_lt_sum (fun q hq ↦ ?_) ⟨0, Finset.mem_range.mpr hK_pos, ?_⟩
    · have hqK : q < K := Finset.mem_range.mp hq
      rw [integral_psiDecay_eq N]
      have hgap : 0 < z (q + 1) - z q := sub_pos.mpr (hz_mono q hqK)
      have hval : (z (q + 1) - z q) * psiDecay c₁ c₂ Lₐ N (z q) -
          (z (q + 1) - z q) * (1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (z q + z (q + 1)) / 2) =
          phiLip c₁ c₂ Lₐ N * (N : ℝ) * (z (q + 1) - z q) ^ 2 / 2 := by
        rw [psiDecay_apply]; ring
      have hpos : 0 < phiLip c₁ c₂ Lₐ N * (N : ℝ) * (z (q + 1) - z q) ^ 2 / 2 := by positivity
      linarith
    · rw [integral_psiDecay_eq N]
      have hgap : 0 < z 1 - z 0 := sub_pos.mpr (hz_mono 0 hK_pos)
      have hval : (z 1 - z 0) * psiDecay c₁ c₂ Lₐ N (z 0) -
          (z 1 - z 0) * (1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (z 0 + z 1) / 2) =
          phiLip c₁ c₂ Lₐ N * (N : ℝ) * (z 1 - z 0) ^ 2 / 2 := by
        rw [psiDecay_apply]; ring
      have hpos : 0 < phiLip c₁ c₂ Lₐ N * (N : ℝ) * (z 1 - z 0) ^ 2 / 2 := by positivity
      linarith
  have h_int_M_pos : 0 < ∫ s in M..frobPairNorm (X n_inf), psiDecay c₁ c₂ Lₐ N s := by
    rw [integral_psiDecay_eq N]
    have hmid : (M + frobPairNorm (X n_inf)) / 2 < 2 * M := by linarith
    have hpsi_mid : 1 / 2 < psiDecay c₁ c₂ Lₐ N ((M + frobPairNorm (X n_inf)) / 2) :=
      half_lt_psiDecay_of_lt_two_mul ha.c₁_pos ha.c₂_pos ha.Lₐ_pos hmid
    have hpos_fac : 0 < 1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (M + frobPairNorm (X n_inf)) / 2 := by
      rw [psiDecay_apply] at hpsi_mid
      linarith
    exact mul_pos (sub_pos.mpr hgt) hpos_fac
  have h_int_split :
      ∫ s in frobPairNorm (X 0)..frobPairNorm (X n_inf), psiDecay c₁ c₂ Lₐ N s =
        (∫ s in frobPairNorm (X 0)..M, psiDecay c₁ c₂ Lₐ N s) +
          ∫ s in M..frobPairNorm (X n_inf), psiDecay c₁ c₂ Lₐ N s := by
    have h_cont : Continuous (psiDecay c₁ c₂ Lₐ N) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    exact (intervalIntegral.integral_add_adjacent_intervals
      h_cont.continuousOn.intervalIntegrable h_cont.continuousOn.intervalIntegrable).symm
  have h_kappa_sum :
      frobPairNorm (V 0) <
        κ * ∑ n ∈ Finset.range n_inf,
          (frobPairNorm (X (n + 1)) - frobPairNorm (X n)) *
            psiDecay c₁ c₂ Lₐ N (frobPairNorm (X n)) := by
    have h1 : frobPairNorm (V 0) <
        κ * ∫ s in frobPairNorm (X 0)..frobPairNorm (X n_inf), psiDecay c₁ c₂ Lₐ N s := by
      rw [h_int_split, mul_add]
      linarith [mul_pos hκ h_int_M_pos]
    have h2 := h_riem_strict.trans_le hz_sum
    exact h1.trans (mul_lt_mul_of_pos_left h2 hκ)
  have hbad : frobPairNorm (V n_inf) < 0 := by nlinarith [h_telescope, h_kappa_sum]
  linarith [frobPairNorm_nonneg (V n_inf)]

/-- Sharp discrete mono-cluster flocking theorem: for any kernel
`IsMTKernel a c₁ c₂ Lₐ`, coupling `0 < κ`, step size `0 < h < min 1 (1 / κ)`, initial data
satisfying `‖Δ^x(0)‖_F < M` and `‖Δ^v(0)‖_F < κ ∫_{‖Δ^x(0)‖_F}^M ψ(s) ds`, and any decay
factor `0 < C ≤ 1`, every discrete MT solution satisfies `sup_n ‖Δ^x(n)‖_F ≤ M` and
`‖Δ^v(n)‖_F ≤ ‖Δ^v(0)‖_F * exp (-C κ ψ(M) n h)` for all `n`. -/
theorem discreteMT_flocking_sharp {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h C : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hC : C ∈ Set.Ioc 0 1) :
    (BddAbove (Set.range (fun n : ℕ ↦ frobPairNorm (X n))) ∧
      (⨆ n : ℕ, frobPairNorm (X n)) ≤ flockingThreshold c₁ c₂ Lₐ N ∧
      ∀ n : ℕ, frobPairNorm (X n) ≤ flockingThreshold c₁ c₂ Lₐ N) ∧
    ∀ n : ℕ, frobPairNorm (V n) ≤
      frobPairNorm (V 0) * Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N
        (flockingThreshold c₁ c₂ Lₐ N) * (n : ℝ) * h)) := by
  set M : ℝ := flockingThreshold c₁ c₂ Lₐ N
  have hhκ_lt : h * κ < 1 := (lt_div_iff₀ hκ).mp (hh₁.trans_le (min_le_right _ _))
  have hx_le : ∀ n : ℕ, frobPairNorm (X n) ≤ M :=
    discreteMT_flocking_pos_bound ha hκ hh₀ hhκ_lt hsol hx0 hv0
  have hxbdd : BddAbove (Set.range (fun n : ℕ ↦ frobPairNorm (X n))) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hx_le n⟩
  have hxiSup : (⨆ n : ℕ, frobPairNorm (X n)) ≤ M := ciSup_le hx_le
  have hψM_eq : psiDecay c₁ c₂ Lₐ N M = 3 / 4 :=
    psiDecay_flockingThreshold ha.c₁_pos ha.c₂_pos ha.Lₐ_pos
  have hv_le : ∀ n : ℕ, frobPairNorm (V n) ≤
      frobPairNorm (V 0) * Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * (n : ℝ) * h)) := by
    have hv_pow : ∀ n : ℕ,
        frobPairNorm (V n) ≤ frobPairNorm (V 0) * (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hstep := (discreteMT_delta_recurrence ha hh₀.le hκ.le hhκ_lt.le hsol m).2
        have hpsi_ge : psiDecay c₁ c₂ Lₐ N M ≤ psiDecay c₁ c₂ Lₐ N (frobPairNorm (X m)) :=
          (psiDecay_strictAnti ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).antitone (hx_le m)
        have hfac_le : 1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X m)) ≤
            1 - h * κ * psiDecay c₁ c₂ Lₐ N M := by
          have hhκ_nn : 0 ≤ h * κ := mul_nonneg hh₀.le hκ.le
          nlinarith
        have hfac_nn : 0 ≤ 1 - h * κ * psiDecay c₁ c₂ Lₐ N M := by
          rw [hψM_eq]; nlinarith [hhκ_lt]
        calc
          frobPairNorm (V (m + 1))
              ≤ (1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X m))) * frobPairNorm (V m) :=
                hstep
          _ ≤ (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) * frobPairNorm (V m) :=
                mul_le_mul_of_nonneg_right hfac_le (frobPairNorm_nonneg _)
          _ ≤ (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) *
                (frobPairNorm (V 0) * (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) ^ m) :=
                mul_le_mul_of_nonneg_left ih hfac_nn
          _ = frobPairNorm (V 0) * (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) ^ (m + 1) := by
                rw [pow_succ]; ring
    intro n
    have hfac_nn : 0 ≤ 1 - h * κ * psiDecay c₁ c₂ Lₐ N M := by
      rw [hψM_eq]; nlinarith [hhκ_lt]
    have hpow_exp : (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) ^ n ≤
        Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * (n : ℝ) * h)) := by
      calc
        (1 - h * κ * psiDecay c₁ c₂ Lₐ N M) ^ n
            ≤ (Real.exp (-(h * κ * psiDecay c₁ c₂ Lₐ N M))) ^ n :=
              pow_le_pow_left₀ hfac_nn
                (by linarith [Real.add_one_le_exp (-(h * κ * psiDecay c₁ c₂ Lₐ N M))]) n
        _ = Real.exp (-(κ * psiDecay c₁ c₂ Lₐ N M * (n : ℝ) * h)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * (n : ℝ) * h)) := by
              refine Real.exp_le_exp.mpr ?_
              have hnonneg : 0 ≤ κ * psiDecay c₁ c₂ Lₐ N M * (n : ℝ) * h := by
                rw [hψM_eq]; positivity
              nlinarith [hC.2]
    exact (hv_pow n).trans (mul_le_mul_of_nonneg_left hpow_exp (frobPairNorm_nonneg _))
  exact ⟨⟨hxbdd, hxiSup, hx_le⟩, hv_le⟩

/-- Theorem 3.5:
for any `0 < C < 1`, there exists `h₀ > 0` such that for all `0 < h < h₀` and any discrete MT
solution with initial data satisfying `‖Δ^x(0)‖_F < M` and
`‖Δ^v(0)‖_F < κ ∫_{‖Δ^x(0)‖_F}^M ψ(s) ds`, both `sup_n ‖Δ^x(n)‖_F ≤ M` and
`‖Δ^v(n)‖_F ≤ ‖Δ^v(0)‖_F * exp (-C κ ψ(M) n h)` hold. -/
theorem discreteMT_flocking {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ C : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hC : C ∈ Set.Ioo 0 1) :
    ∃ h₀ > 0, ∀ {h : ℝ}, 0 < h → h < h₀ →
      ∀ {X V : ℕ → ParticleEnsemble N d}, IsDiscreteMTSol a κ h X V →
        frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N →
        frobPairNorm (V 0) <
          κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        (BddAbove (Set.range (fun n : ℕ ↦ frobPairNorm (X n))) ∧
          (⨆ n : ℕ, frobPairNorm (X n)) ≤ flockingThreshold c₁ c₂ Lₐ N ∧
          ∀ n : ℕ, frobPairNorm (X n) ≤ flockingThreshold c₁ c₂ Lₐ N) ∧
        ∀ n : ℕ, frobPairNorm (V n) ≤
          frobPairNorm (V 0) * Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N
            (flockingThreshold c₁ c₂ Lₐ N) * (n : ℝ) * h)) := by
  refine ⟨min 1 (1 / κ), lt_min zero_lt_one (div_pos zero_lt_one hκ), ?_⟩
  intro h hh₀ hh₁ X V hsol hx0 hv0
  exact discreteMT_flocking_sharp ha hκ hh₀ hh₁ hsol hx0 hv0 ⟨hC.1, hC.2.le⟩

/-- Corollary 3.7:
under the hypotheses of Theorem 3.5, every particle velocity converges to a common asymptotic
velocity `V_inf : ParticleEnsemble N d` (`V_inf i = V_inf j`) at the geometric rate
`(h κ √N ‖Δ^v(0)‖_F exp(-C κ ψ(M) h n)) / (1 - exp(-C κ ψ(M) h))`. -/
theorem discreteMT_v_limit {N d : ℕ} [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ h C : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hC : C ∈ Set.Ioc 0 1) :
    ∃ V_inf : ParticleEnsemble N d,
      (∀ i : Fin N, Tendsto (fun n : ℕ ↦ V n i) atTop (𝓝 (V_inf i))) ∧
      (∀ i j : Fin N, V_inf i = V_inf j) ∧
      ∀ n : ℕ, ∀ i : Fin N,
        ‖V_inf i - V n i‖ ≤
          (h * κ * √(N : ℝ) * frobPairNorm (V 0) *
            Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) * h *
              (n : ℝ)))) /
          (1 - Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) * h))) := by
  have ha_pos : ∀ r, 0 ≤ r → 0 < a r := fun r hr ↦ ha.c₁_pos.trans_le (ha.bounds r hr).1
  set M : ℝ := flockingThreshold c₁ c₂ Lₐ N
  set r : ℝ := C * κ * psiDecay c₁ c₂ Lₐ N M * h
  set q : ℝ := Real.exp (-r)
  have hψM_pos : 0 < psiDecay c₁ c₂ Lₐ N M := by
    rw [psiDecay_flockingThreshold ha.c₁_pos ha.c₂_pos ha.Lₐ_pos]; norm_num
  have hr_pos : 0 < r := mul_pos (mul_pos (mul_pos hC.1 hκ) hψM_pos) hh₀
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)
  have hv_decay := (discreteMT_flocking_sharp ha hκ hh₀ hh₁ hsol hx0 hv0 hC).2
  have hstep_norm : ∀ i : Fin N, ∀ m : ℕ,
      ‖V (m + 1) i - V m i‖ ≤ h * κ * √(N : ℝ) * frobPairNorm (V 0) * q ^ m := by
    intro i m
    have hstep := ((isDiscreteMTSol_iff_forall.mp hsol) m i).2
    have hdiff : V (m + 1) i - V m i =
        (h * κ) • ∑ j : Fin N, commWeight a (X m) i j • (V m j - V m i) := by
      rw [hstep]; abel
    have hsum_v : ∑ j : Fin N, ‖V m j - V m i‖ ≤ √(N : ℝ) * frobPairNorm (V m) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖V m j - V m i‖)
      have hsum1 : ∑ _j : Fin N, (1 : ℝ) ^ 2 = (N : ℝ) := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have hcol : ∑ j : Fin N, ‖V m j - V m i‖ ^ 2 ≤ frobPairNorm (V m) ^ 2 := by
        rw [frobPairNorm_sq]
        have heq : ∑ j : Fin N, ‖V m j - V m i‖ ^ 2 = ∑ j : Fin N, ‖V m i - V m j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
        rw [heq]
        exact Finset.single_le_sum (f := fun r : Fin N ↦ ∑ s : Fin N, ‖V m r - V m s‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hsq : (∑ j : Fin N, ‖V m j - V m i‖) ^ 2 ≤ (√(N : ℝ) * frobPairNorm (V m)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        have h1 : (∑ j : Fin N, (1 : ℝ) * ‖V m j - V m i‖) ^ 2 ≤
            (N : ℝ) * ∑ j : Fin N, ‖V m j - V m i‖ ^ 2 := by
          simpa only [hsum1] using hcs
        simpa only [one_mul] using h1.trans (mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg N))
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (frobPairNorm_nonneg _))
    have hsum_w : ‖∑ j : Fin N, commWeight a (X m) i j • (V m j - V m i)‖ ≤
        √(N : ℝ) * frobPairNorm (V m) := by
      calc
        ‖∑ j : Fin N, commWeight a (X m) i j • (V m j - V m i)‖
            ≤ ∑ j : Fin N, ‖commWeight a (X m) i j • (V m j - V m i)‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, commWeight a (X m) i j * ‖V m j - V m i‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg
                (commWeight_nonneg (fun r hr ↦ (ha_pos r hr).le) (X m) i j)]
        _ ≤ ∑ j : Fin N, 1 * ‖V m j - V m i‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                (commWeight_le_one (fun r hr ↦ (ha_pos r hr).le) (X m) i j) (norm_nonneg _)
        _ = ∑ j : Fin N, ‖V m j - V m i‖ := by simp only [one_mul]
        _ ≤ √(N : ℝ) * frobPairNorm (V m) := hsum_v
    have hq_pow : Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * (m : ℝ) * h)) = q ^ m := by
      dsimp [q, r]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg hh₀.le hκ.le)]
    calc
      h * κ * ‖∑ j : Fin N, commWeight a (X m) i j • (V m j - V m i)‖
          ≤ h * κ * (√(N : ℝ) * frobPairNorm (V m)) :=
            mul_le_mul_of_nonneg_left hsum_w (mul_nonneg hh₀.le hκ.le)
      _ ≤ h * κ * (√(N : ℝ) * (frobPairNorm (V 0) * q ^ m)) := by
            gcongr
            exact (hv_decay m).trans_eq (by rw [hq_pow])
      _ = h * κ * √(N : ℝ) * frobPairNorm (V 0) * q ^ m := by ring
  set C₀ : ℝ := h * κ * √(N : ℝ) * frobPairNorm (V 0)
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg hh₀.le hκ.le) (Real.sqrt_nonneg _)) (frobPairNorm_nonneg _)
  have hsum_maj : Summable (fun m : ℕ ↦ C₀ * q ^ m) :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left C₀
  have hsum_norm : ∀ i : Fin N, Summable (fun m : ℕ ↦ ‖V (m + 1) i - V m i‖) := fun i ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hstep_norm i) hsum_maj
  have hsum_vec : ∀ i : Fin N, Summable (fun m : ℕ ↦ V (m + 1) i - V m i) := fun i ↦
    (hsum_norm i).of_norm
  let V_inf : ParticleEnsemble N d :=
    WithLp.toLp 2 (fun i : Fin N ↦ V 0 i + ∑' m : ℕ, (V (m + 1) i - V m i))
  have hlim : ∀ i : Fin N, Tendsto (fun n : ℕ ↦ V n i) atTop (𝓝 (V_inf i)) := by
    intro i
    have ht := (hasSum_iff_tendsto_nat_of_summable_norm (hsum_norm i)).mp (hsum_vec i).hasSum
    have hV_eq : ∀ n : ℕ, V n i = V 0 i + ∑ m ∈ Finset.range n, (V (m + 1) i - V m i) := fun n ↦ by
      rw [Finset.sum_range_sub (fun m ↦ V m i) n]; abel
    have h1 : Tendsto (fun n : ℕ ↦ V 0 i + ∑ m ∈ Finset.range n, (V (m + 1) i - V m i))
        atTop (𝓝 (V 0 i + ∑' m : ℕ, (V (m + 1) i - V m i))) :=
      tendsto_const_nhds.add ht
    exact h1.congr fun n ↦ (hV_eq n).symm
  have hagree : ∀ i j : Fin N, V_inf i = V_inf j := by
    intro i j
    have h_tend_diff : Tendsto (fun n : ℕ ↦ ‖V n i - V n j‖) atTop (𝓝 ‖V_inf i - V_inf j‖) :=
      ((hlim i).sub (hlim j)).norm
    have h_tend_zero : Tendsto (fun n : ℕ ↦ frobPairNorm (V n)) atTop (𝓝 0) := by
      have h_exp0 : Tendsto (fun n : ℕ ↦ frobPairNorm (V 0) * q ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using Tendsto.const_mul (frobPairNorm (V 0))
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1)
      refine squeeze_zero (fun n ↦ frobPairNorm_nonneg (V n)) (fun n ↦ ?_) h_exp0
      have hq_pow : Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * (n : ℝ) * h)) = q ^ n := by
        dsimp [q, r]; rw [← Real.exp_nat_mul]; congr 1; ring
      exact (hv_decay n).trans_eq (by rw [hq_pow])
    have h_le : ‖V_inf i - V_inf j‖ ≤ 0 :=
      le_of_tendsto_of_tendsto h_tend_diff h_tend_zero
        (Filter.Eventually.of_forall fun n ↦ norm_sub_le_frobPairNorm (V n) i j)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h_le)
  refine ⟨V_inf, hlim, hagree, fun n i ↦ ?_⟩
  have hsplit : V_inf i - V n i = ∑' k : ℕ, (V (n + k + 1) i - V (n + k) i) := by
    have hsum_add := (hsum_vec i).sum_add_tsum_nat_add n
    have hpartial : ∑ m ∈ Finset.range n, (V (m + 1) i - V m i) = V n i - V 0 i :=
      Finset.sum_range_sub (fun m ↦ V m i) n
    dsimp [V_inf]
    rw [← hsum_add, hpartial]
    have hshift : (∑' k : ℕ, (V (k + n + 1) i - V (k + n) i)) =
        ∑' k : ℕ, (V (n + k + 1) i - V (n + k) i) := by
      congr 1; ext k; rw [add_comm k n]
    rw [hshift]
    abel
  have hsum_shift : Summable (fun k : ℕ ↦ ‖V (n + k + 1) i - V (n + k) i‖) := by
    have h := (hsum_norm i).comp_injective (add_right_injective n)
    simpa only [Function.comp_def, add_comm _ n] using h
  have h_tsum_geom : (∑' k : ℕ, C₀ * q ^ (n + k)) = C₀ * q ^ n / (1 - q) := by
    have h1 : (fun k : ℕ ↦ C₀ * q ^ (n + k)) = fun k : ℕ ↦ (C₀ * q ^ n) * q ^ k := by
      ext k; rw [pow_add]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1, div_eq_mul_inv]
  have hq_pow_n : Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * h * (n : ℝ))) = q ^ n := by
    dsimp [q, r]; rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    ‖V_inf i - V n i‖ = ‖∑' k : ℕ, (V (n + k + 1) i - V (n + k) i)‖ := by rw [hsplit]
    _ ≤ ∑' k : ℕ, ‖V (n + k + 1) i - V (n + k) i‖ := norm_tsum_le_tsum_norm hsum_shift
    _ ≤ ∑' k : ℕ, C₀ * q ^ (n + k) :=
          hsum_shift.tsum_le_tsum (fun k ↦ hstep_norm i (n + k))
            (hsum_maj.comp_injective (add_right_injective n))
    _ = C₀ * q ^ n / (1 - q) := h_tsum_geom
    _ = (h * κ * √(N : ℝ) * frobPairNorm (V 0) *
          Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * h * (n : ℝ)))) /
          (1 - Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N M * h))) := by
          rw [hq_pow_n]

end DiscreteFlockingMain

end Papers.arxiv_2408_10213


