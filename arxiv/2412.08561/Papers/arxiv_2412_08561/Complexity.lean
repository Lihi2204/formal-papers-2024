module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_08561.GlobalConvergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Snapshot Counts, Flop Complexity, and Optimal Period Selection for GRLM

This module formalizes the snapshot count `K = ⌈T / m⌉`, the total arithmetic flop complexity
model `d³ K + d² T` (Eq. `\eqref{eq:flop}`), the AM--GM lower-bound optimization across Gram-reuse
periods `m`, and the optimal `m = Θ(ε⁻¹)` complexity `O(d³ ε⁻¹ + d² ε⁻²)`
(`Corollary \ref{col:best-m}`).

## Main declarations

- `Papers.arxiv_2412_08561.snapshotCount`, `snapshotCount_def`, `snapshotCount_zero_left`,
  `snapshotCount_one_right`, `snapshotCount_le`.
- `Papers.arxiv_2412_08561.grlmFlops`, `grlmFlops_def`.
- `Papers.arxiv_2412_08561.snapshotCount_global_bound`,
  `Papers.arxiv_2412_08561.grlmFlops_global_bound`.
- `Papers.arxiv_2412_08561.optimal_amgm_lower_bound`,
  `Papers.arxiv_2412_08561.amgm_param_lower_bound`,
  `Papers.arxiv_2412_08561.grlm_optimal_period_complexity`.

## Source correspondence

Formalizes Section 4.1 (`main.tex:455-494`) of `main.tex`
(`arXiv:2412.08561v1`):
- Snapshot count `K = ⌈T / m⌉` and Eq. (15) (`main.tex:455-478`): `snapshotCount`,
  `grlmFlops`, `snapshotCount_global_bound`, `grlmFlops_global_bound`.
- AM--GM optimality derivation (`main.tex:479-488`): `optimal_amgm_lower_bound`,
  `amgm_param_lower_bound`.
- Corollary 11 (`main.tex:490-494`): `grlm_optimal_period_complexity`.

## Formalization notes

In `main.tex` (line 484), applying AM--GM to
`d^(2 + 2 α) ε^(-2 β) + d^(2 - 0.5 α) ε^(-2.5 + 0.5 β)` writes exponent `2 + 1.25 α` on `d`
instead of `((2 + 2 α) + (2 - 0.5 α)) / 2 = 2 + 0.75 α`. `amgm_param_lower_bound` proves the sharp
`2 + 0.75 α` bound, and `ErrataWitnesses.lean` exhibits the asymptotic counterexample to the literal
`2 + 1.25 α` inequality.
-/

public section

namespace Papers.arxiv_2412_08561

/-- Number of Jacobian snapshot computations `K = ⌈T / m⌉` across `T` iterations with Gram-reuse
period `m` (`0` when `T = 0` or `m = 0`). -/
@[expose] def snapshotCount (T m : ℕ) : ℕ :=
  if m = 0 then 0 else (T + m - 1) / m

/-- Definitional unfolding of `snapshotCount`. -/
lemma snapshotCount_def (T m : ℕ) :
    snapshotCount T m = if m = 0 then 0 else (T + m - 1) / m := rfl

@[simp]
lemma snapshotCount_zero_left (m : ℕ) : snapshotCount 0 m = 0 := by
  rw [snapshotCount_def]
  split_ifs with hm
  · rfl
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    exact Nat.div_eq_of_lt (by omega)

@[simp]
lemma snapshotCount_one_right (T : ℕ) : snapshotCount T 1 = T := by
  simp [snapshotCount_def]

/-- Upper bound `snapshotCount T m ≤ T / m + 1` for `0 < m`. -/
lemma snapshotCount_le (T : ℕ) {m : ℕ} (hm : 0 < m) :
    (snapshotCount T m : ℝ) ≤ (T : ℝ) / (m : ℝ) + 1 := by
  rw [snapshotCount_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
  have hdiv : (T + m - 1) / m * m ≤ T + m - 1 := Nat.div_mul_le_self _ _
  have hnat : (T + m - 1) / m * m ≤ T + m := hdiv.trans (Nat.sub_le _ _)
  have hcast : (((T + m - 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ (T : ℝ) + (m : ℝ) := by
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc
    (((T + m - 1) / m : ℕ) : ℝ) ≤ ((T : ℝ) + (m : ℝ)) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hcast
    _ = (T : ℝ) / (m : ℝ) + 1 := by
      rw [add_div, div_self hm_pos.ne']

/-- Total flop-cost model `d³ * K + d² * T` for `T` iterations of GRLM in dimension `d` with
Gram-reuse period `m` and `K = snapshotCount T m` snapshot SVD factorizations. -/
@[expose] def grlmFlops (d m T : ℕ) : ℝ :=
  (d : ℝ) ^ 3 * (snapshotCount T m : ℝ) + (d : ℝ) ^ 2 * (T : ℝ)

/-- Definitional unfolding of `grlmFlops`. -/
lemma grlmFlops_def (d m T : ℕ) :
    grlmFlops d m T = (d : ℝ) ^ 3 * (snapshotCount T m : ℝ) + (d : ℝ) ^ 2 * (T : ℝ) := rfl

/-- Dimension-uniform snapshot-count complexity `K = ⌈T / m⌉ ≤ C * (m + m^(-3/2) ε^(-5/2))` from
`grlmSeq_global_convergence_uniform`. -/
theorem snapshotCount_global_bound
    {L₁ L₂ M Δ₀ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM : 0 < M) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > 0, ∀ (d : ℕ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (x₀ : EuclideanSpace ℝ (Fin d)),
      HasBoundedLipJacobian F L₁ L₂ → HasCubicGrowth F M → ‖F x₀‖ ^ 2 ≤ Δ₀ →
      ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
        let c := max (4 * L₁ * L₂ * m) M
        ∃ T : ℕ, 0 < T ∧
          (snapshotCount T m : ℝ) ≤
            C * ((m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
          (T : ℝ) ≤ C * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
          ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  obtain ⟨C, hC_pos, hconv⟩ := grlmSeq_global_convergence_uniform hL₁ hL₂ hM hΔ₀
  refine ⟨C + 1, by positivity, fun d F x₀ hF hM_F hinit m ε hm hε ↦ ?_⟩
  obtain ⟨T, hT_pos, hT_le, t, ht_lt, hstat⟩ := hconv d x₀ hF hM_F hinit m ε hm hε
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hK_le : (snapshotCount T m : ℝ) ≤ (T : ℝ) / (m : ℝ) + 1 := snapshotCount_le T hm
  have hT_div : (T : ℝ) / (m : ℝ) ≤
      C * ((m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hT_le hm_pos.le
    refine h1.trans_eq ?_
    have hexp : (m : ℝ) ^ (-1 / 2 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm_pos]
      norm_num
    rw [mul_div_assoc, add_div, show (m : ℝ) ^ 2 / (m : ℝ) = (m : ℝ) by field_simp [hm_pos.ne'],
      mul_div_right_comm, hexp]
  have h1_le : (1 : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by
    have hnn : 0 ≤ (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
    linarith
  have hK_final : (snapshotCount T m : ℝ) ≤
      (C + 1) * ((m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by linarith
  have hT_final : (T : ℝ) ≤
      (C + 1) * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
    have hnn : 0 ≤ (m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
    linarith
  exact ⟨T, hT_pos, hK_final, hT_final, t, ht_lt, hstat⟩

/-- Dimension-uniform flop-cost complexity bound: there exists `C > 0` independent of `d`, `F`,
`x₀` (with `‖F x₀‖² ≤ Δ₀`), `m`, and `ε` such that
`grlmFlops d m T ≤ C * (d³ m + d³ m^(-3/2) ε^(-5/2) + d² m² + d² m^(-1/2) ε^(-5/2))`. -/
theorem grlmFlops_global_bound
    {L₁ L₂ M Δ₀ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM : 0 < M) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > 0, ∀ (d : ℕ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (x₀ : EuclideanSpace ℝ (Fin d)),
      HasBoundedLipJacobian F L₁ L₂ → HasCubicGrowth F M → ‖F x₀‖ ^ 2 ≤ Δ₀ →
      ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
        let c := max (4 * L₁ * L₂ * m) M
        ∃ T : ℕ, 0 < T ∧
          grlmFlops d m T ≤
            C * ((d : ℝ) ^ 3 * (m : ℝ) +
              (d : ℝ) ^ 3 * (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) +
              (d : ℝ) ^ 2 * (m : ℝ) ^ 2 +
              (d : ℝ) ^ 2 * (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
          ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  obtain ⟨C, hC_pos, hbound⟩ := snapshotCount_global_bound hL₁ hL₂ hM hΔ₀
  refine ⟨C, hC_pos, fun d F x₀ hF hM_F hinit m ε hm hε ↦ ?_⟩
  obtain ⟨T, hT_pos, hK_le, hT_le, t, ht_lt, hstat⟩ := hbound d x₀ hF hM_F hinit m ε hm hε
  refine ⟨T, hT_pos, ?_, t, ht_lt, hstat⟩
  rw [grlmFlops_def]
  have hd3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
  have hd2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hK_le hd3
  have h2 := mul_le_mul_of_nonneg_left hT_le hd2
  linarith

/-- Weighted AM--GM optimality lower bound for the GRLM flop-cost polynomial: for all
`d₀ ≥ 0`, `m > 0`, and `ε > 0`,
`d₀³ ε⁻¹ + d₀² ε⁻² ≤ (5 / 2) * (d₀³ m + d₀³ m^(-3/2) ε^(-5/2) + d₀² m² + d₀² m^(-1/2) ε^(-5/2))`,
with equality at `m = ε⁻¹`. -/
theorem optimal_amgm_lower_bound {d₀ m ε : ℝ} (hd₀ : 0 ≤ d₀) (hm : 0 < m) (hε : 0 < ε) :
    d₀ ^ 3 * ε⁻¹ + d₀ ^ 2 * ε ^ (-2 : ℝ) ≤
      (5 / 2 : ℝ) *
        (d₀ ^ 3 * m + d₀ ^ 3 * m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) +
          d₀ ^ 2 * m ^ 2 + d₀ ^ 2 * m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
  have hm_pos : 0 < m := hm
  have hterm1 : ε⁻¹ ≤ (3 / 5 : ℝ) * m + (2 / 5 : ℝ) * (m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
    have hgm := @Real.geom_mean_le_arith_mean2_weighted (3 / 5 : ℝ) (2 / 5 : ℝ)
      m (m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) (by norm_num) (by norm_num)
      hm_pos.le (by positivity) (by norm_num)
    have hpow : m ^ (3 / 5 : ℝ) * (m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ^ (2 / 5 : ℝ) = ε⁻¹ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hε.le _),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hε.le, ← mul_assoc, ← Real.rpow_add hm_pos]
      norm_num
      rw [Real.rpow_neg_one]
    exact hpow ▸ hgm
  have hterm2 : ε ^ (-2 : ℝ) ≤
      (1 / 5 : ℝ) * m ^ 2 + (4 / 5 : ℝ) * (m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
    have hgm := @Real.geom_mean_le_arith_mean2_weighted (1 / 5 : ℝ) (4 / 5 : ℝ)
      (m ^ 2) (m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) (by norm_num) (by norm_num)
      (sq_nonneg m) (by positivity) (by norm_num)
    have hpow : (m ^ 2) ^ (1 / 5 : ℝ) * (m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ^ (4 / 5 : ℝ) =
        ε ^ (-2 : ℝ) := by
      rw [show (m ^ 2 : ℝ) = m ^ (2 : ℝ) by norm_cast,
        Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hε.le _),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hε.le,
        ← mul_assoc, ← Real.rpow_add hm_pos]
      norm_num
    exact hpow ▸ hgm
  have h1 : d₀ ^ 3 * ε⁻¹ ≤
      (5 / 2 : ℝ) * (d₀ ^ 3 * m + d₀ ^ 3 * m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
    have h1a : ε⁻¹ ≤ (5 / 2 : ℝ) * (m + m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
      have hr_nn : 0 ≤ m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
      linarith
    calc
      d₀ ^ 3 * ε⁻¹ ≤ d₀ ^ 3 * ((5 / 2 : ℝ) * (m + m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1a (pow_nonneg hd₀ 3)
      _ = (5 / 2 : ℝ) * (d₀ ^ 3 * m + d₀ ^ 3 * m ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by ring
  have h2 : d₀ ^ 2 * ε ^ (-2 : ℝ) ≤
      (5 / 2 : ℝ) * (d₀ ^ 2 * m ^ 2 + d₀ ^ 2 * m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
    have h2a : ε ^ (-2 : ℝ) ≤ (5 / 2 : ℝ) * (m ^ 2 + m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
      have hm2_nn := sq_nonneg m
      have hr_nn : 0 ≤ m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) := by positivity
      linarith
    calc
      d₀ ^ 2 * ε ^ (-2 : ℝ)
        ≤ d₀ ^ 2 * ((5 / 2 : ℝ) * (m ^ 2 + m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2a (sq_nonneg d₀)
      _ = (5 / 2 : ℝ) * (d₀ ^ 2 * m ^ 2 + d₀ ^ 2 * m ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by
          ring
  linarith

/-- Sharp AM--GM lower bound for the parametric family `m = d^α ε^(-β)`, with the
corrected exponent `2 + 0.75 α` (instead of `2 + 1.25 α`) on `d₀` in the second term. -/
theorem amgm_param_lower_bound {d₀ ε α β : ℝ} (hd₀ : 0 < d₀) (hε : 0 < ε) :
    2 * (d₀ ^ (3 - 0.25 * α) * ε ^ (-1.25 + 0.25 * β) +
        d₀ ^ (2 + 0.75 * α) * ε ^ (-1.25 - 0.75 * β)) ≤
      d₀ ^ (3 + α) * ε ^ (-β) + d₀ ^ (3 - 1.5 * α) * ε ^ (-2.5 + 1.5 * β) +
        d₀ ^ (2 + 2 * α) * ε ^ (-2 * β) + d₀ ^ (2 - 0.5 * α) * ε ^ (-2.5 + 0.5 * β) := by
  have h1 := @Real.geom_mean_le_arith_mean2_weighted (1 / 2 : ℝ) (1 / 2 : ℝ)
    (d₀ ^ (3 + α) * ε ^ (-β)) (d₀ ^ (3 - 1.5 * α) * ε ^ (-2.5 + 1.5 * β))
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  have h1_lhs : (d₀ ^ (3 + α) * ε ^ (-β)) ^ (1 / 2 : ℝ) *
      (d₀ ^ (3 - 1.5 * α) * ε ^ (-2.5 + 1.5 * β)) ^ (1 / 2 : ℝ) =
      d₀ ^ (3 - 0.25 * α) * ε ^ (-1.25 + 0.25 * β) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hε.le _),
      Real.mul_rpow (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hd₀.le, ← Real.rpow_mul hε.le,
      ← Real.rpow_mul hd₀.le, ← Real.rpow_mul hε.le]
    calc
      (d₀ ^ ((3 + α) * (1 / 2)) * ε ^ (-β * (1 / 2))) *
          (d₀ ^ ((3 - 1.5 * α) * (1 / 2)) * ε ^ ((-2.5 + 1.5 * β) * (1 / 2)))
        = (d₀ ^ ((3 + α) * (1 / 2)) * d₀ ^ ((3 - 1.5 * α) * (1 / 2))) *
            (ε ^ (-β * (1 / 2)) * ε ^ ((-2.5 + 1.5 * β) * (1 / 2))) := by ring
      _ = d₀ ^ ((3 + α) * (1 / 2) + (3 - 1.5 * α) * (1 / 2)) *
            ε ^ (-β * (1 / 2) + (-2.5 + 1.5 * β) * (1 / 2)) := by
          rw [Real.rpow_add hd₀, Real.rpow_add hε]
      _ = d₀ ^ (3 - 0.25 * α) * ε ^ (-1.25 + 0.25 * β) := by congr 2 <;> ring
  have h2 := @Real.geom_mean_le_arith_mean2_weighted (1 / 2 : ℝ) (1 / 2 : ℝ)
    (d₀ ^ (2 + 2 * α) * ε ^ (-2 * β)) (d₀ ^ (2 - 0.5 * α) * ε ^ (-2.5 + 0.5 * β))
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  have h2_lhs : (d₀ ^ (2 + 2 * α) * ε ^ (-2 * β)) ^ (1 / 2 : ℝ) *
      (d₀ ^ (2 - 0.5 * α) * ε ^ (-2.5 + 0.5 * β)) ^ (1 / 2 : ℝ) =
      d₀ ^ (2 + 0.75 * α) * ε ^ (-1.25 - 0.75 * β) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hε.le _),
      Real.mul_rpow (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hε.le _),
      ← Real.rpow_mul hd₀.le, ← Real.rpow_mul hε.le,
      ← Real.rpow_mul hd₀.le, ← Real.rpow_mul hε.le]
    calc
      (d₀ ^ ((2 + 2 * α) * (1 / 2)) * ε ^ (-2 * β * (1 / 2))) *
          (d₀ ^ ((2 - 0.5 * α) * (1 / 2)) * ε ^ ((-2.5 + 0.5 * β) * (1 / 2)))
        = (d₀ ^ ((2 + 2 * α) * (1 / 2)) * d₀ ^ ((2 - 0.5 * α) * (1 / 2))) *
            (ε ^ (-2 * β * (1 / 2)) * ε ^ ((-2.5 + 0.5 * β) * (1 / 2))) := by ring
      _ = d₀ ^ ((2 + 2 * α) * (1 / 2) + (2 - 0.5 * α) * (1 / 2)) *
            ε ^ (-2 * β * (1 / 2) + (-2.5 + 0.5 * β) * (1 / 2)) := by
          rw [Real.rpow_add hd₀, Real.rpow_add hε]
      _ = d₀ ^ (2 + 0.75 * α) * ε ^ (-1.25 - 0.75 * β) := by congr 2 <;> ring
  rw [h1_lhs] at h1
  rw [h2_lhs] at h2
  linarith

/-- **Optimal Period Flop Complexity**: for fixed smoothness constants `L₁, L₂ ≥ 0`, cubic-growth
constant `M > 0`, initial residual cap `Δ₀ ≥ 0`, and scaling bounds `0 < c₁, c₂`, there exists a
constant `C > 0` independent of dimension `d`, map `F`, initial point `x₀` (with `‖F x₀‖² ≤ Δ₀`),
period `m`, and tolerance `ε` such that choosing `m = Θ(ε⁻¹)` (`c₁ ε⁻¹ ≤ m ≤ c₂ ε⁻¹` with `0 < m`)
achieves total flop complexity `grlmFlops d m T ≤ C * (d³ ε⁻¹ + d² ε⁻²)` to find an `ε`-stationary
point. -/
theorem grlm_optimal_period_complexity
    {L₁ L₂ M Δ₀ c₁ c₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM : 0 < M) (hΔ₀ : 0 ≤ Δ₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∀ (d : ℕ) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (x₀ : EuclideanSpace ℝ (Fin d)),
      HasBoundedLipJacobian F L₁ L₂ → HasCubicGrowth F M → ‖F x₀‖ ^ 2 ≤ Δ₀ →
      ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
        c₁ * ε⁻¹ ≤ (m : ℝ) → (m : ℝ) ≤ c₂ * ε⁻¹ →
        let c := max (4 * L₁ * L₂ * m) M
        ∃ T : ℕ, 0 < T ∧
          grlmFlops d m T ≤ C * ((d : ℝ) ^ 3 * ε⁻¹ + (d : ℝ) ^ 2 * ε ^ (-2 : ℝ)) ∧
          ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  obtain ⟨C₀, hC₀_pos, hflop⟩ := grlmFlops_global_bound hL₁ hL₂ hM hΔ₀
  refine ⟨C₀ * max (c₂ + c₁ ^ (-3 / 2 : ℝ)) (c₂ ^ 2 + c₁ ^ (-1 / 2 : ℝ)), by positivity,
    fun d F x₀ hF hM_F hinit m ε hm hε hm_lb hm_ub ↦ ?_⟩
  obtain ⟨T, hT_pos, hF_le, t, ht_lt, hstat⟩ := hflop d x₀ hF hM_F hinit m ε hm hε
  refine ⟨T, hT_pos, ?_, t, ht_lt, hstat⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_neg32 : (m : ℝ) ^ (-3 / 2 : ℝ) ≤ c₁ ^ (-3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ) := by
    have h1 : (m : ℝ) ^ (-3 / 2 : ℝ) ≤ (c₁ * ε⁻¹) ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm_lb (by norm_num)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hc₁.le (inv_nonneg.mpr hε.le), ← Real.rpow_neg_one ε,
      ← Real.rpow_mul hε.le]
    congr 2
    norm_num
  have hm_neg12 : (m : ℝ) ^ (-1 / 2 : ℝ) ≤ c₁ ^ (-1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) := by
    have h1 : (m : ℝ) ^ (-1 / 2 : ℝ) ≤ (c₁ * ε⁻¹) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm_lb (by norm_num)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow hc₁.le (inv_nonneg.mpr hε.le), ← Real.rpow_neg_one ε,
      ← Real.rpow_mul hε.le]
    congr 2
    norm_num
  have hm_sq : (m : ℝ) ^ 2 ≤ c₂ ^ 2 * ε ^ (-2 : ℝ) := by
    have h1 : (m : ℝ) ^ 2 ≤ (c₂ * ε⁻¹) ^ 2 := pow_le_pow_left₀ hm_pos.le hm_ub 2
    refine h1.trans_eq ?_
    rw [mul_pow, show ε⁻¹ ^ 2 = ε ^ (-2 : ℝ) by
      rw [← Real.rpow_neg_one ε, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num]
  have ht1 : (m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) ≤
      (c₂ + c₁ ^ (-3 / 2 : ℝ)) * ε⁻¹ := by
    have hmul : (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) ≤ c₁ ^ (-3 / 2 : ℝ) * ε⁻¹ := by
      calc
        (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)
          ≤ (c₁ ^ (-3 / 2 : ℝ) * ε ^ (3 / 2 : ℝ)) * ε ^ (-5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hm_neg32 (Real.rpow_nonneg hε.le _)
        _ = c₁ ^ (-3 / 2 : ℝ) * (ε ^ (3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by ring
        _ = c₁ ^ (-3 / 2 : ℝ) * ε⁻¹ := by
            congr 1
            rw [← Real.rpow_add hε]
            norm_num
            rw [Real.rpow_neg_one]
    linarith
  have ht2 : (m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) ≤
      (c₂ ^ 2 + c₁ ^ (-1 / 2 : ℝ)) * ε ^ (-2 : ℝ) := by
    have hmul : (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) ≤
        c₁ ^ (-1 / 2 : ℝ) * ε ^ (-2 : ℝ) := by
      calc
        (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)
          ≤ (c₁ ^ (-1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) * ε ^ (-5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hm_neg12 (Real.rpow_nonneg hε.le _)
        _ = c₁ ^ (-1 / 2 : ℝ) * (ε ^ (1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := by ring
        _ = c₁ ^ (-1 / 2 : ℝ) * ε ^ (-2 : ℝ) := by
            congr 1
            rw [← Real.rpow_add hε]
            norm_num
    linarith
  have hd3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
  have hd2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
  set M₀ := max (c₂ + c₁ ^ (-3 / 2 : ℝ)) (c₂ ^ 2 + c₁ ^ (-1 / 2 : ℝ))
  have hsum :
      (d : ℝ) ^ 3 * (m : ℝ) + (d : ℝ) ^ 3 * (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) +
          (d : ℝ) ^ 2 * (m : ℝ) ^ 2 + (d : ℝ) ^ 2 * (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) ≤
        M₀ * ((d : ℝ) ^ 3 * ε⁻¹ + (d : ℝ) ^ 2 * ε ^ (-2 : ℝ)) := by
    have hA : (d : ℝ) ^ 3 * ((m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ≤
        M₀ * ((d : ℝ) ^ 3 * ε⁻¹) := by
      calc
        (d : ℝ) ^ 3 * ((m : ℝ) + (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ))
          ≤ (d : ℝ) ^ 3 * ((c₂ + c₁ ^ (-3 / 2 : ℝ)) * ε⁻¹) := mul_le_mul_of_nonneg_left ht1 hd3
        _ ≤ (d : ℝ) ^ 3 * (M₀ * ε⁻¹) := by
            gcongr
            exact le_max_left _ _
        _ = M₀ * ((d : ℝ) ^ 3 * ε⁻¹) := by ring
    have hB : (d : ℝ) ^ 2 * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ≤
        M₀ * ((d : ℝ) ^ 2 * ε ^ (-2 : ℝ)) := by
      calc
        (d : ℝ) ^ 2 * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ))
          ≤ (d : ℝ) ^ 2 * ((c₂ ^ 2 + c₁ ^ (-1 / 2 : ℝ)) * ε ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left ht2 hd2
        _ ≤ (d : ℝ) ^ 2 * (M₀ * ε ^ (-2 : ℝ)) := by
            gcongr
            exact le_max_right _ _
        _ = M₀ * ((d : ℝ) ^ 2 * ε ^ (-2 : ℝ)) := by ring
    linarith
  calc
    grlmFlops d m T
      ≤ C₀ * ((d : ℝ) ^ 3 * (m : ℝ) +
          (d : ℝ) ^ 3 * (m : ℝ) ^ (-3 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ) +
          (d : ℝ) ^ 2 * (m : ℝ) ^ 2 +
          (d : ℝ) ^ 2 * (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) := hF_le
    _ ≤ C₀ * (M₀ * ((d : ℝ) ^ 3 * ε⁻¹ + (d : ℝ) ^ 2 * ε ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum hC₀_pos.le
    _ = C₀ * M₀ * ((d : ℝ) ^ 3 * ε⁻¹ + (d : ℝ) ^ 2 * ε ^ (-2 : ℝ)) := by ring

end Papers.arxiv_2412_08561
