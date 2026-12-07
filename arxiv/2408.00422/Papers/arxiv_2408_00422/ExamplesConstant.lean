module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ginzburg--Landau Minimizers for the Constant Graphon

This module formalizes Section 7.1 of Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals
in the Large-Graph Limit*, `arXiv:2408.00422v2`), analyzing the constant graph and constant graphon
minimization problems under the mean-value constraint `(1 / n) ∑ i, u i = c`.

## Main declarations

- `Papers.arxiv_2408_00422.constGraphGL_eq`: algebraic reformulation
  `\label{eq: const discrete fnl}` of `graphGL` on the constant weighted graph `A i j = p`.
- `Papers.arxiv_2408_00422.constRescaledEnergy`,
  `Papers.arxiv_2408_00422.constGraphGL_rescaled_eq`,
  `Papers.arxiv_2408_00422.isMinOn_constGraphGL_iff_constRescaledEnergy`: rescaling
  `v i = u i / √(1 - ε * p)` and equivalence with `\label{eq: equivalent const gl fnl}`.
- `Papers.arxiv_2408_00422.constGraph_eulerLagrange`: discrete Euler--Lagrange equations
  `v i ^ 3 - v i = τ`.
- `Papers.arxiv_2408_00422.constGraph_minimizer_structure`: characterization of minimizers with at
  most 3 range values, at most one near `0`, and all others `±√(1 - ε * p) + O(1 / √n)` for `n`
  large.

(Young-measure minimizers `\label{eq: gl for nu one}`--`\label{eq: gl for nu two}` and the
oversaturated regime `\label{lem: oversaturation const case}` are formalized in
`ExamplesConstantYM.lean`.)

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`), Section 7.1, Equations
`\label{eq: const discrete fnl}`--`\label{eq: const graph EL equation}` and Proposition
`\label{prop: const gl minimizers}`.

## Formalization Notes

None in the discrete algebraic reduction and Proposition `\label{prop: const gl minimizers}`
(see `ExamplesConstantYM.lean` and `README.md#formalization-notes` for mean-constraint and
oversaturation errata
later in Section 7.1).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2408_00422

section AlgebraicReduction

/-- The rescaled constant-graph energy `E_n(v) = ∑ i, (v i ^ 2 - 1)^2`. -/
def constRescaledEnergy (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i ^ 2 - 1) ^ 2

/-- Definitional unfolding of `constRescaledEnergy`. -/
theorem constRescaledEnergy_def (n : ℕ) (v : Fin n → ℝ) :
    constRescaledEnergy n v = ∑ i : Fin n, (v i ^ 2 - 1) ^ 2 := rfl

/-- Constant-graph algebraic identity: for `0 < n` and
`ε ≠ 0`, `graphGL n (fun _ _ ↦ p) ε u` decomposes into the shifted double-well average plus the
mean-squared term and constant terms. -/
theorem constGraphGL_eq {n : ℕ} (hn : 0 < n) (p : ℝ) {ε : ℝ} (hε : ε ≠ 0) (u : Fin n → ℝ) :
    graphGL n (fun _ _ ↦ p) ε u =
      (1 / (ε * (n : ℝ))) * ∑ i : Fin n, (u i ^ 2 - (1 - ε * p)) ^ 2 -
        (2 * p / (n : ℝ) ^ 2) * (∑ i : Fin n, u i) ^ 2 -
        (1 / ε) * (1 - ε * p) ^ 2 + 1 / ε := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [graphGL_def, graphDirichlet_def]
  have hdir : ∑ i : Fin n, ∑ j : Fin n, p * (u i - u j) ^ 2 =
      2 * (n : ℝ) * p * ∑ i : Fin n, u i ^ 2 - 2 * p * (∑ i : Fin n, u i) ^ 2 := by
    have hterm : ∀ i j : Fin n, p * (u i - u j) ^ 2 =
        p * u i ^ 2 + p * u j ^ 2 - 2 * p * (u i * u j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hwell : ∑ i : Fin n, doubleWell (u i) =
      (∑ i : Fin n, u i ^ 4) - 2 * (∑ i : Fin n, u i ^ 2) + (n : ℝ) := by
    have ht : ∀ i : Fin n, doubleWell (u i) = u i ^ 4 - 2 * u i ^ 2 + 1 := fun i ↦ by
      rw [doubleWell_def]; ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hshift : ∑ i : Fin n, (u i ^ 2 - (1 - ε * p)) ^ 2 =
      (∑ i : Fin n, u i ^ 4) - 2 * (1 - ε * p) * (∑ i : Fin n, u i ^ 2) +
        (n : ℝ) * (1 - ε * p) ^ 2 := by
    have ht : ∀ i : Fin n, (u i ^ 2 - (1 - ε * p)) ^ 2 =
        u i ^ 4 - 2 * (1 - ε * p) * u i ^ 2 + (1 - ε * p) ^ 2 := fun i ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hdir, hwell, hshift]
  field_simp [hn_ne, hε]
  ring

/-- Rescaling identity under `(1 / n) * ∑ i, u i = c`:
when `0 < n`, `0 < ε`, `ε * p < 1`, and `u i = √(1 - ε * p) * v i`, `graphGL` is an affine
increasing function of `constRescaledEnergy n v`. -/
theorem constGraphGL_rescaled_eq {n : ℕ} (hn : 0 < n) (p : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε * p < 1) {c : ℝ} {u v : Fin n → ℝ}
    (huv : ∀ i, u i = Real.sqrt (1 - ε * p) * v i)
    (hmean : (1 / (n : ℝ)) * ∑ i : Fin n, u i = c) :
    graphGL n (fun _ _ ↦ p) ε u =
      ((1 - ε * p) ^ 2 / (ε * (n : ℝ))) * constRescaledEnergy n v -
        2 * p * c ^ 2 - (1 / ε) * (1 - ε * p) ^ 2 + 1 / ε := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1ep : 0 ≤ 1 - ε * p := by linarith
  have hsq : Real.sqrt (1 - ε * p) ^ 2 = 1 - ε * p := Real.sq_sqrt h1ep
  have hsum_u : ∑ i : Fin n, u i = (n : ℝ) * c := by
    rw [one_div] at hmean
    field_simp [hn_ne] at hmean
    linarith
  have hsum_shift : ∑ i : Fin n, (u i ^ 2 - (1 - ε * p)) ^ 2 =
      (1 - ε * p) ^ 2 * constRescaledEnergy n v := by
    rw [constRescaledEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [huv i, mul_pow, hsq]
    ring
  rw [constGraphGL_eq hn p hε.ne' u, hsum_u, hsum_shift]
  field_simp [hn_ne, hε.ne']

/-- Equivalence of constrained minimization between `graphGL n (fun _ _ ↦ p) ε` and
`constRescaledEnergy n`. -/
theorem isMinOn_constGraphGL_iff_constRescaledEnergy {n : ℕ} (hn : 0 < n) (p : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hεp : ε * p < 1) (c : ℝ) {u₀ : Fin n → ℝ}
    (hu₀ : (1 / (n : ℝ)) * ∑ i : Fin n, u₀ i = c) :
    IsMinOn (graphGL n (fun _ _ ↦ p) ε) {u | (1 / (n : ℝ)) * ∑ i : Fin n, u i = c} u₀ ↔
      IsMinOn (constRescaledEnergy n)
        {w | (1 / (n : ℝ)) * ∑ i : Fin n, w i = c / Real.sqrt (1 - ε * p)}
        (fun i ↦ u₀ i / Real.sqrt (1 - ε * p)) := by
  have hs_pos : 0 < Real.sqrt (1 - ε * p) := Real.sqrt_pos.mpr (by linarith)
  have hpos_coef : 0 < (1 - ε * p) ^ 2 / (ε * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos hε hn_pos)
  let s : ℝ := Real.sqrt (1 - ε * p)
  let v₀ : Fin n → ℝ := fun i ↦ u₀ i / s
  have hu₀_eq : ∀ i, u₀ i = s * v₀ i := fun i ↦ by
    dsimp only [v₀]
    exact (mul_div_cancel₀ (u₀ i) hs_pos.ne').symm
  have hmean_iff : ∀ w : Fin n → ℝ,
      (1 / (n : ℝ)) * ∑ i : Fin n, (s * w i) = c ↔
        (1 / (n : ℝ)) * ∑ i : Fin n, w i = c / s := fun w ↦ by
    rw [← Finset.mul_sum]
    have hlhs : (1 / (n : ℝ)) * (s * ∑ i : Fin n, w i) =
        s * ((1 / (n : ℝ)) * ∑ i : Fin n, w i) := by ring
    rw [hlhs, eq_div_iff hs_pos.ne', mul_comm]
  rw [IsMinOn, IsMinFilter, Filter.eventually_principal,
    IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor
  · intro hmin w hw
    change (1 / (n : ℝ)) * ∑ i : Fin n, w i = c / s at hw
    change constRescaledEnergy n v₀ ≤ constRescaledEnergy n w
    have hmean_w : (1 / (n : ℝ)) * ∑ i : Fin n, (s * w i) = c := (hmean_iff w).mpr hw
    have hle := hmin (fun i ↦ s * w i) hmean_w
    rw [constGraphGL_rescaled_eq hn p hε hεp hu₀_eq hu₀,
      constGraphGL_rescaled_eq hn p hε hεp (fun _ ↦ rfl) hmean_w] at hle
    have hmul : (1 - ε * p) ^ 2 / (ε * (n : ℝ)) * constRescaledEnergy n v₀ ≤
        (1 - ε * p) ^ 2 / (ε * (n : ℝ)) * constRescaledEnergy n w := by linarith
    exact (mul_le_mul_iff_right₀ hpos_coef).mp hmul
  · intro hmin u hu
    change (1 / (n : ℝ)) * ∑ i : Fin n, u i = c at hu
    change graphGL n (fun _ _ ↦ p) ε u₀ ≤ graphGL n (fun _ _ ↦ p) ε u
    let w : Fin n → ℝ := fun i ↦ u i / s
    have hwu : ∀ i, u i = s * w i := fun i ↦ by
      dsimp only [w]
      exact (mul_div_cancel₀ (u i) hs_pos.ne').symm
    have hw_mean : (1 / (n : ℝ)) * ∑ i : Fin n, w i = c / s := by
      refine (hmean_iff w).mp ?_
      simpa only [← hwu] using hu
    have hle := hmin w hw_mean
    rw [constGraphGL_rescaled_eq hn p hε hεp hu₀_eq hu₀,
      constGraphGL_rescaled_eq hn p hε hεp hwu hu]
    have hmul : (1 - ε * p) ^ 2 / (ε * (n : ℝ)) * constRescaledEnergy n v₀ ≤
        (1 - ε * p) ^ 2 / (ε * (n : ℝ)) * constRescaledEnergy n w :=
      mul_le_mul_of_nonneg_left hle hpos_coef.le
    linarith

end AlgebraicReduction

section EulerLagrangeAndMinimizers

private lemma linear_term_zero_of_poly4_nonneg {a b c d : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4) : a = 0 := by
  by_contra ha
  let K : ℝ := |a| + |b| + |c| + |d| + 1
  have hK : 0 < K := by positivity
  let t : ℝ := -(a / (2 * K))
  have ht_abs : |t| ≤ 1 := by
    have ha_le : |a| ≤ 2 * K := by
      have : |a| ≤ K := by dsimp only [K]; linarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
      linarith
    rw [abs_neg, abs_div, abs_of_pos (mul_pos two_pos hK), div_le_one (by positivity)]
    exact ha_le
  have ht3_le : |c * t ^ 3| ≤ |c| * t ^ 2 := by
    rw [abs_mul, abs_pow, pow_succ, ← mul_assoc, mul_comm |c| (|t| ^ 2)]
    rw [← sq_abs t]
    calc |t| ^ 2 * |c| * |t| ≤ |t| ^ 2 * |c| * 1 := by gcongr
      _ = |c| * |t| ^ 2 := by ring
  have ht4_le : |d * t ^ 4| ≤ |d| * t ^ 2 := by
    have ht2_le : |t| ^ 2 ≤ 1 := by
      have hsq : |t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      simpa using hsq
    rw [abs_mul, abs_pow, show |t| ^ 4 = |t| ^ 2 * |t| ^ 2 by ring, ← sq_abs t]
    calc |d| * (|t| ^ 2 * |t| ^ 2) ≤ |d| * (|t| ^ 2 * 1) := by gcongr
      _ = |d| * |t| ^ 2 := by ring
  have hquad : a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 ≤ a * t + K * t ^ 2 := by
    have hb : b ≤ |b| := le_abs_self b
    have hc : c * t ^ 3 ≤ |c| * t ^ 2 := (le_abs_self _).trans ht3_le
    have hd : d * t ^ 4 ≤ |d| * t ^ 2 := (le_abs_self _).trans ht4_le
    have hKge : |b| + |c| + |d| ≤ K := by
      dsimp only [K]; linarith [abs_nonneg a]
    nlinarith [sq_nonneg t]
  have hval : a * t + K * t ^ 2 = -(a ^ 2 / (4 * K)) := by
    dsimp only [t]
    field_simp [hK.ne']
    ring
  have hneg : -(a ^ 2 / (4 * K)) < 0 := by
    have : 0 < a ^ 2 / (4 * K) := div_pos (sq_pos_of_ne_zero ha) (by positivity)
    linarith
  linarith [h t]

private lemma pair_swap_eulerLagrange {n : ℕ} {v : Fin n → ℝ}
    (hmin : ∀ w : Fin n → ℝ,
      (1 / (n : ℝ)) * ∑ k : Fin n, w k = (1 / (n : ℝ)) * ∑ k : Fin n, v k →
        constRescaledEnergy n v ≤ constRescaledEnergy n w) {i j : Fin n} (hij : i ≠ j) :
    v i ^ 3 - v i = v j ^ 3 - v j := by
  let a : ℝ := 4 * ((v i ^ 3 - v i) - (v j ^ 3 - v j))
  let b : ℝ := 6 * v i ^ 2 - 2 + (6 * v j ^ 2 - 2)
  let c : ℝ := 4 * v i - 4 * v j
  let d : ℝ := 2
  have hpoly : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 := by
    intro t
    let w : Fin n → ℝ := fun k ↦ if k = i then v i + t else if k = j then v j - t else v k
    have hsum : ∑ k : Fin n, w k = ∑ k : Fin n, v k := by
      have hterm : ∀ k : Fin n, w k - v k =
          (if k = i then t else 0) + (if k = j then -t else 0) := fun k ↦ by
        dsimp only [w]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      have hdiff0 : ∑ k : Fin n, (w k - v k) = 0 := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [Finset.sum_sub_distrib] at hdiff0
      linarith
    have hmean : (1 / (n : ℝ)) * ∑ k : Fin n, w k = (1 / (n : ℝ)) * ∑ k : Fin n, v k := by
      rw [hsum]
    have hle := hmin w hmean
    have hdiff_E : constRescaledEnergy n w - constRescaledEnergy n v =
        a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 := by
      have hterm : ∀ k : Fin n, (w k ^ 2 - 1) ^ 2 - (v k ^ 2 - 1) ^ 2 =
          (if k = i then ((v i + t) ^ 2 - 1) ^ 2 - (v i ^ 2 - 1) ^ 2 else 0) +
          (if k = j then ((v j - t) ^ 2 - 1) ^ 2 - (v j ^ 2 - 1) ^ 2 else 0) := fun k ↦ by
        dsimp only [w]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      rw [constRescaledEnergy_def, constRescaledEnergy_def, ← Finset.sum_sub_distrib]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp only [a, b, c, d]
      ring
    linarith
  have ha0 : a = 0 := linear_term_zero_of_poly4_nonneg hpoly
  dsimp only [a] at ha0
  linarith

/-- Discrete Euler--Lagrange equation: every constrained
minimizer `v` of `constRescaledEnergy n` with fixed mean satisfies `v i ^ 3 - v i = τ` for a
constant Lagrange multiplier `τ`. -/
theorem constGraph_eulerLagrange {n : ℕ} (hn : 0 < n) {γ : ℝ} {v : Fin n → ℝ}
    (hv_min : IsMinOn (constRescaledEnergy n) {w | (1 / (n : ℝ)) * ∑ i : Fin n, w i = γ} v)
    (hv_mean : (1 / (n : ℝ)) * ∑ i : Fin n, v i = γ) :
    ∃ τ : ℝ, ∀ i : Fin n, v i ^ 3 - v i = τ := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨v i₀ ^ 3 - v i₀, fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · rw [hi]
  · rw [IsMinOn, IsMinFilter, Filter.eventually_principal] at hv_min
    exact pair_swap_eulerLagrange (fun w hw ↦ hv_min w (hw.trans hv_mean)) hi

private lemma exists_candidate_constRescaledEnergy_le_one {n : ℕ} (hn : 0 < n) {γ : ℝ}
    (hγ : |γ| < 1) :
    ∃ v : Fin n → ℝ, (1 / (n : ℝ)) * ∑ i : Fin n, v i = γ ∧ constRescaledEnergy n v ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hγ_bounds := abs_lt.mp hγ
  have hval_nonneg : 0 ≤ (n : ℝ) * (1 + γ) / 2 := by nlinarith
  have hval_lt : (n : ℝ) * (1 + γ) / 2 < (n : ℝ) := by nlinarith
  let k : ℕ := ⌊(n : ℝ) * (1 + γ) / 2⌋₊
  have hk_lt : k < n := (Nat.floor_lt hval_nonneg).mpr hval_lt
  have hk_le : (k : ℝ) ≤ (n : ℝ) * (1 + γ) / 2 := Nat.floor_le hval_nonneg
  have hk_lt1 : (n : ℝ) * (1 + γ) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let mid : ℝ := (n : ℝ) * γ + (n : ℝ) - 1 - 2 * (k : ℝ)
  let v : Fin n → ℝ := fun i ↦ if i.val < k then 1 else if i.val = k then mid else -1
  have hmid_abs : |mid| ≤ 1 := by
    rw [abs_le]
    constructor <;> dsimp only [mid] <;> linarith
  have hsum : ∑ i : Fin n, v i = (n : ℝ) * γ := by
    have hsplit : ∑ i : Fin n, v i =
        (∑ i : Fin n, if i.val < k then (1 : ℝ) else 0) +
        (∑ i : Fin n, if i.val = k then mid else 0) +
        (∑ i : Fin n, if k < i.val then (-1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      rcases Nat.lt_trichotomy i.val k with h1 | h2 | h3
      · have hne : i.val ≠ k := h1.ne
        have hnot : ¬(k < i.val) := h1.not_gt
        simp [h1, hne, hnot]
      · simp [h2]
      · have h1 : ¬(i.val < k) := h3.not_gt
        have h2 : i.val ≠ k := h3.ne'
        simp [h1, h2, h3]
    have hc1 : (∑ i : Fin n, if i.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
      have heq : (∑ i : Fin n, if i.val < k then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun i : Fin n ↦ i.val < k).card : ℝ) := by
        simp only [Finset.sum_boole]
      rw [heq]
      congr 1
      refine Finset.card_nbij (fun i : Fin n ↦ i.val) (fun i hi ↦ by
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_) |>.trans (Finset.card_range k)
      have hj_lt : j < k := Finset.mem_range.mp hj
      exact ⟨⟨j, hj_lt.trans hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, rfl⟩
    have hc2 : (∑ i : Fin n, if i.val = k then mid else 0) = mid := by
      let k₀ : Fin n := ⟨k, hk_lt⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro i _ hne
        have : i.val ≠ k := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    have hc3 : (∑ i : Fin n, if k < i.val then (-1 : ℝ) else 0) = -((n - 1 - k : ℕ) : ℝ) := by
      have heq : (∑ i : Fin n, if k < i.val then (-1 : ℝ) else 0) =
          -((Finset.univ.filter fun i : Fin n ↦ k < i.val).card : ℝ) := by
        have hneg : (∑ i : Fin n, if k < i.val then (-1 : ℝ) else 0) =
            -∑ i : Fin n, if k < i.val then (1 : ℝ) else 0 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hneg]
        congr 1
        simp only [Finset.sum_boole]
      rw [heq]
      congr 1
      have hcard : (Finset.univ.filter fun i : Fin n ↦ k < i.val).card =
          (Finset.Ico (k + 1) n).card := by
        refine Finset.card_nbij (fun i : Fin n ↦ i.val) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
        · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          exact ⟨⟨j, hj2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, rfl⟩
      rw [hcard, Nat.card_Ico]
      congr 1
      omega
    have hcast : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
      have hk1 : k + 1 ≤ n := hk_lt
      have hn1 : 1 ≤ n := hn
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn1, Nat.cast_one]
    rw [hsplit, hc1, hc2, hc3, hcast]
    dsimp only [mid]
    ring
  refine ⟨v, ?_, ?_⟩
  · rw [hsum, one_div]
    field_simp [hn_pos.ne']
  · have hE : constRescaledEnergy n v = (mid ^ 2 - 1) ^ 2 := by
      rw [constRescaledEnergy_def]
      let k₀ : Fin n := ⟨k, hk_lt⟩
      rw [Finset.sum_eq_single k₀]
      · simp [v, k₀]
      · intro i _ hne
        have hne_v : i.val ≠ k := fun h ↦ hne (Fin.ext h)
        dsimp only [v]
        split_ifs <;> norm_num
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    rw [hE]
    have hsq : mid ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg mid]
    have h1 : |mid ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg mid], by linarith⟩
    rw [← sq_abs (mid ^ 2 - 1)]
    nlinarith [abs_nonneg (mid ^ 2 - 1)]

private lemma cubic_root_alternatives {n : ℕ} (hn : 400 ≤ n) {τ : ℝ}
    (hτ : |τ| ≤ 3 / (2 * Real.sqrt n)) {x : ℝ} (hx : x ^ 3 - x = τ) :
    (|x - 1| ≤ 2 / Real.sqrt n ∧ 9 / 10 ≤ x) ∨
      (|x + 1| ≤ 2 / Real.sqrt n ∧ x ≤ -9 / 10) ∨
      (|x| ≤ 2 / Real.sqrt n ∧ |x| ≤ 1 / 10 ∧ 1 / 2 < (x ^ 2 - 1) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_ge : 20 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast (by omega : 400 ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have h2_le : 2 / Real.sqrt n ≤ 1 / 10 := by
    rw [div_le_iff₀ hsqrt_pos]
    linarith
  have hfac : x * (x - 1) * (x + 1) = τ := by linarith
  by_cases hhi : 1 / 2 < x
  · refine Or.inl ?_
    have hden : 3 / 4 < x * (x + 1) := by nlinarith
    have hxm1 : |x - 1| = |τ| / (x * (x + 1)) := by
      rw [eq_div_iff (by linarith)]
      have heq : |x - 1| * (x * (x + 1)) = |τ| := by
        rw [← abs_of_pos (by linarith : 0 < x * (x + 1)), ← abs_mul,
          show (x - 1) * (x * (x + 1)) = τ by linarith]
      exact heq
    have hbound : |x - 1| ≤ 2 / Real.sqrt n := by
      rw [hxm1, div_le_iff₀ (by linarith)]
      calc |τ| ≤ 3 / (2 * Real.sqrt n) := hτ
        _ = (2 / Real.sqrt n) * (3 / 4) := by ring
        _ ≤ (2 / Real.sqrt n) * (x * (x + 1)) :=
            mul_le_mul_of_nonneg_left hden.le (by positivity)
    exact ⟨hbound, by linarith [(abs_le.mp (hbound.trans h2_le)).1]⟩
  · by_cases hlo : x < -1 / 2
    · refine Or.inr (Or.inl ?_)
      have hden : 3 / 4 < |x * (x - 1)| := by
        have hpos : 3 / 4 < x * (x - 1) := by nlinarith
        exact hpos.trans_le (le_abs_self _)
      have hxp1 : |x + 1| = |τ| / |x * (x - 1)| := by
        rw [eq_div_iff (by linarith), ← abs_mul,
          show (x + 1) * (x * (x - 1)) = τ by linarith]
      have hbound : |x + 1| ≤ 2 / Real.sqrt n := by
        rw [hxp1, div_le_iff₀ (by linarith)]
        calc |τ| ≤ 3 / (2 * Real.sqrt n) := hτ
          _ = (2 / Real.sqrt n) * (3 / 4) := by ring
          _ ≤ (2 / Real.sqrt n) * |x * (x - 1)| :=
              mul_le_mul_of_nonneg_left hden.le (by positivity)
      exact ⟨hbound, by linarith [(abs_le.mp (hbound.trans h2_le)).2]⟩
    · push Not at hhi hlo
      refine Or.inr (Or.inr ?_)
      have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hden : 3 / 4 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg x]
      have hx_eq : |x| = |τ| / (1 - x ^ 2) := by
        rw [eq_div_iff (by linarith), ← abs_of_pos (by linarith : 0 < 1 - x ^ 2),
          ← abs_mul, show x * (1 - x ^ 2) = -τ by linarith, abs_neg]
      have hbound : |x| ≤ 2 / Real.sqrt n := by
        rw [hx_eq, div_le_iff₀ (by linarith)]
        calc |τ| ≤ 3 / (2 * Real.sqrt n) := hτ
          _ = (2 / Real.sqrt n) * (3 / 4) := by ring
          _ ≤ (2 / Real.sqrt n) * (1 - x ^ 2) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
      have hx10 : |x| ≤ 1 / 10 := hbound.trans h2_le
      have hx2 : x ^ 2 ≤ 1 / 100 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      have hwell : 1 / 2 < (x ^ 2 - 1) ^ 2 := by nlinarith
      exact ⟨hbound, hx10, hwell⟩

private lemma cubic_root_unique_region {τ x y : ℝ} (hx : x ^ 3 - x = τ) (hy : y ^ 3 - y = τ)
    (hreg : (9 / 10 ≤ x ∧ 9 / 10 ≤ y) ∨ (x ≤ -9 / 10 ∧ y ≤ -9 / 10) ∨
      (|x| ≤ 1 / 10 ∧ |y| ≤ 1 / 10)) : x = y := by
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact sub_eq_zero.mp h0
  · exfalso
    rcases hreg with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩ | ⟨hx3, hy3⟩
    · nlinarith
    · nlinarith
    · have h1x : x ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have h1y : y ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      have hxy : |x * y| ≤ 1 / 100 := by
        rw [abs_mul]
        nlinarith [abs_nonneg x, abs_nonneg y]
      linarith [(abs_le.mp hxy).2]

/-- **Proposition**: for sufficiently large `n` (`n ≥ 400`),
`0 < ε`, `ε * p < 1`, and `|c| < √(1 - ε * p)`, any constrained minimizer `u` of the constant-graph
Ginzburg--Landau functional `graphGL n (fun _ _ ↦ p) ε` with mean `(1 / n) ∑ i, u i = c` takes
at most three distinct values `zPos, zNeg, zMid`: `zPos` within `(2 √(1 - ε p)) / √n` of
`√(1 - ε p)`, `zNeg` within `(2 √(1 - ε p)) / √n` of `-√(1 - ε p)`, and at most one node taking
`zMid` within `(2 √(1 - ε p)) / √n` of `0`. -/
theorem constGraph_minimizer_structure {n : ℕ} (hn : 400 ≤ n) (p : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε * p < 1) {c : ℝ} (hc : |c| < Real.sqrt (1 - ε * p)) {u : Fin n → ℝ}
    (hu_min : IsMinOn (graphGL n (fun _ _ ↦ p) ε) {w | (1 / (n : ℝ)) * ∑ i : Fin n, w i = c} u)
    (hu_mean : (1 / (n : ℝ)) * ∑ i : Fin n, u i = c) :
    let s := Real.sqrt (1 - ε * p)
    ∃ zPos zNeg zMid : ℝ,
      |zPos - s| ≤ (2 * s) / Real.sqrt n ∧
      |zNeg + s| ≤ (2 * s) / Real.sqrt n ∧
      |zMid| ≤ (2 * s) / Real.sqrt n ∧
      (∀ i : Fin n, u i = zPos ∨ u i = zNeg ∨ u i = zMid) ∧
      (Finset.univ.filter fun i : Fin n ↦ u i = zMid).card ≤ 1 := by
  intro s
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  let γ : ℝ := c / s
  have hγ_lt : |γ| < 1 := by
    rw [abs_div, abs_of_pos hs_pos, div_lt_one hs_pos]
    exact hc
  let v : Fin n → ℝ := fun i ↦ u i / s
  have hv_min : IsMinOn (constRescaledEnergy n) {w | (1 / (n : ℝ)) * ∑ i : Fin n, w i = γ} v :=
    (isMinOn_constGraphGL_iff_constRescaledEnergy hn_pos p hε hεp c hu_mean).mp hu_min
  have hv_mean : (1 / (n : ℝ)) * ∑ i : Fin n, v i = γ := by
    dsimp only [v, γ]
    have heq : (1 / (n : ℝ)) * ∑ i : Fin n, (u i / s) = ((1 / (n : ℝ)) * ∑ i : Fin n, u i) / s := by
      rw [← Finset.sum_div]; ring
    rw [heq, hu_mean]
  obtain ⟨vtilde, hvt_mean, hvt_E⟩ := exists_candidate_constRescaledEnergy_le_one hn_pos hγ_lt
  have hv_E : constRescaledEnergy n v ≤ 1 := (hv_min hvt_mean).trans hvt_E
  obtain ⟨τ, hτ_eq⟩ := constGraph_eulerLagrange hn_pos hv_min hv_mean
  have hex_j : ∃ j : Fin n, (v j ^ 2 - 1) ^ 2 ≤ 1 / (n : ℝ) := by
    by_contra! hgt
    have hsum_gt : ∑ _i : Fin n, (1 / (n : ℝ)) < ∑ i : Fin n, (v i ^ 2 - 1) ^ 2 :=
      Finset.sum_lt_sum (fun i _ ↦ (hgt i).le) ⟨⟨0, hn_pos⟩, Finset.mem_univ _, hgt ⟨0, hn_pos⟩⟩
    have hsum1 : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnr_pos.ne']
    rw [constRescaledEnergy_def] at hv_E
    linarith
  obtain ⟨j, hj⟩ := hex_j
  have hsqrt_ge : 20 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    refine Real.sqrt_le_sqrt ?_
    exact_mod_cast (by omega : 400 ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  have hsq_j : |v j ^ 2 - 1| ≤ 1 / Real.sqrt n := by
    calc |v j ^ 2 - 1| = Real.sqrt ((v j ^ 2 - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hj
      _ = 1 / Real.sqrt n := by rw [Real.sqrt_div (by positivity), Real.sqrt_one]
  have hvj_abs : |v j| ≤ 3 / 2 := by
    have h1 : v j ^ 2 ≤ 1 + 1 / Real.sqrt n := by linarith [(abs_le.mp hsq_j).2]
    have h2 : 1 / Real.sqrt n ≤ 1 / 20 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) hsqrt_ge
    have h3 : v j ^ 2 ≤ (3 / 2) ^ 2 := by linarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt h3
  have hτ_bd : |τ| ≤ 3 / (2 * Real.sqrt n) := by
    rw [← hτ_eq j, show v j ^ 3 - v j = (v j ^ 2 - 1) * v j by ring, abs_mul]
    calc |v j ^ 2 - 1| * |v j| ≤ (1 / Real.sqrt n) * (3 / 2) :=
          mul_le_mul hsq_j hvj_abs (abs_nonneg _) (by positivity)
      _ = 3 / (2 * Real.sqrt n) := by ring
  have hclass : ∀ i : Fin n,
      (|v i - 1| ≤ 2 / Real.sqrt n ∧ 9 / 10 ≤ v i) ∨
      (|v i + 1| ≤ 2 / Real.sqrt n ∧ v i ≤ -9 / 10) ∨
      (|v i| ≤ 2 / Real.sqrt n ∧ |v i| ≤ 1 / 10 ∧ 1 / 2 < (v i ^ 2 - 1) ^ 2) := fun i ↦
    cubic_root_alternatives hn hτ_bd (hτ_eq i)
  classical
  have hzP : ∃ zP : ℝ, |zP - 1| ≤ 2 / Real.sqrt n ∧ 9 / 10 ≤ zP ∧
      ∀ i : Fin n, 9 / 10 ≤ v i → v i = zP := by
    by_cases h : ∃ i : Fin n, 9 / 10 ≤ v i
    · obtain ⟨i₀, hi₀⟩ := h
      rcases hclass i₀ with hP | hN | hM
      · refine ⟨v i₀, hP.1, hi₀, fun j hj' ↦ cubic_root_unique_region (hτ_eq j) (hτ_eq i₀)
          (Or.inl ⟨hj', hi₀⟩)⟩
      · linarith [hN.2]
      · linarith [(abs_le.mp hM.2.1).2]
    · exact ⟨1, by rw [sub_self, abs_zero]; positivity, by norm_num,
        fun i hi ↦ False.elim (h ⟨i, hi⟩)⟩
  have hzN : ∃ zN : ℝ, |zN + 1| ≤ 2 / Real.sqrt n ∧ zN ≤ -9 / 10 ∧
      ∀ i : Fin n, v i ≤ -9 / 10 → v i = zN := by
    by_cases h : ∃ i : Fin n, v i ≤ -9 / 10
    · obtain ⟨i₀, hi₀⟩ := h
      rcases hclass i₀ with hP | hN | hM
      · linarith [hP.2]
      · refine ⟨v i₀, hN.1, hi₀, fun j hj' ↦ cubic_root_unique_region (hτ_eq j) (hτ_eq i₀)
          (Or.inr (Or.inl ⟨hj', hi₀⟩))⟩
      · linarith [(abs_le.mp hM.2.1).1]
    · exact ⟨-1, by rw [neg_add_cancel, abs_zero]; positivity, by norm_num,
        fun i hi ↦ False.elim (h ⟨i, hi⟩)⟩
  have hzM : ∃ zM : ℝ, |zM| ≤ 2 / Real.sqrt n ∧ |zM| ≤ 1 / 10 ∧
      ∀ i : Fin n, |v i| ≤ 1 / 10 → v i = zM := by
    by_cases h : ∃ i : Fin n, |v i| ≤ 1 / 10
    · obtain ⟨i₀, hi₀⟩ := h
      rcases hclass i₀ with hP | hN | hM
      · linarith [(abs_le.mp hi₀).2, hP.2]
      · linarith [(abs_le.mp hi₀).1, hN.2]
      · refine ⟨v i₀, hM.1, hi₀, fun j hj' ↦ cubic_root_unique_region (hτ_eq j) (hτ_eq i₀)
          (Or.inr (Or.inr ⟨hj', hi₀⟩))⟩
    · exact ⟨0, by rw [abs_zero]; positivity, by norm_num, fun i hi ↦ False.elim (h ⟨i, hi⟩)⟩
  obtain ⟨zP, hzP_bd, hzP_ge, hzP_eq⟩ := hzP
  obtain ⟨zN, hzN_bd, hzN_le, hzN_eq⟩ := hzN
  obtain ⟨zM, hzM_bd, hzM_le, hzM_eq⟩ := hzM
  refine ⟨s * zP, s * zN, s * zM, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show s * zP - s = s * (zP - 1) by ring, abs_mul, abs_of_pos hs_pos]
    calc s * |zP - 1| ≤ s * (2 / Real.sqrt n) := mul_le_mul_of_nonneg_left hzP_bd hs_pos.le
      _ = (2 * s) / Real.sqrt n := by ring
  · rw [show s * zN + s = s * (zN + 1) by ring, abs_mul, abs_of_pos hs_pos]
    calc s * |zN + 1| ≤ s * (2 / Real.sqrt n) := mul_le_mul_of_nonneg_left hzN_bd hs_pos.le
      _ = (2 * s) / Real.sqrt n := by ring
  · rw [abs_mul, abs_of_pos hs_pos]
    calc s * |zM| ≤ s * (2 / Real.sqrt n) := mul_le_mul_of_nonneg_left hzM_bd hs_pos.le
      _ = (2 * s) / Real.sqrt n := by ring
  · intro i
    have hui : u i = s * v i := (mul_div_cancel₀ (u i) hs_pos.ne').symm
    rw [hui]
    rcases hclass i with hP | hN | hM
    · exact Or.inl (congrArg (s * ·) (hzP_eq i hP.2))
    · exact Or.inr (Or.inl (congrArg (s * ·) (hzN_eq i hN.2)))
    · exact Or.inr (Or.inr (congrArg (s * ·) (hzM_eq i hM.2.1)))
  · by_contra! hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt
    have heq1 : u i₁ = s * zM := (Finset.mem_filter.mp hi₁).2
    have heq2 : u i₂ = s * zM := (Finset.mem_filter.mp hi₂).2
    have hv1 : v i₁ = zM := by dsimp only [v]; rw [heq1]; field_simp [hs_pos.ne']
    have hv2 : v i₂ = zM := by dsimp only [v]; rw [heq2]; field_simp [hs_pos.ne']
    have hzM2 : (zM ^ 2 - 1) ^ 2 > 1 / 2 := by
      have hz2 : zM ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg zM]
      nlinarith
    have hpair_le : (v i₁ ^ 2 - 1) ^ 2 + (v i₂ ^ 2 - 1) ^ 2 ≤ constRescaledEnergy n v := by
      have hs := Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ (v k ^ 2 - 1) ^ 2)
        (Finset.mem_univ i₁)
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
      have hsingle : (v i₂ ^ 2 - 1) ^ 2 ≤
          ∑ k ∈ Finset.univ.erase i₁, (v k ^ 2 - 1) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin n ↦ (v k ^ 2 - 1) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hi₂_mem
      rw [constRescaledEnergy_def, ← hs]
      linarith
    rw [hv1, hv2] at hpair_le
    linarith

end EulerLagrangeAndMinimizers

end Papers.arxiv_2408_00422

