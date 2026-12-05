/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08263.RemovableClusters

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section VI Erratum 3 Counterexample and Multi-Cluster Stabilization Witness

Formalization of the Section VI vertex-disjointness counterexample and positive multi-cluster
witness for *Vibrational Control of Complex Networks* (`arXiv:2408.08263v2`):

1. **Erratum 3 counterexample (`erratum_3_edge_disjoint_shared_vertex_counterexample`)**:
   3-node matrix `A` with `a_{ii} = -1 < 0` and edge-disjoint (vertex-sharing) driver sets
   `{(0, 1)}` and `{(1, 2)}` leaving a DAG (`Coro:removable(i)(a)`), where combining `V^{(1)} +
   V^{(2)}` at incommensurable frequencies `β₁ = 1, β₂ = √(3/2)` (as prescribed by Algorithm 1,
   `main.tex:639–652`, `main.tex:637`, and the simultaneous block-diagonalization proof step in
   Appendices D–E, `main.tex:970–991, 1004`) creates an unintended edge `(0, 2)` of weight
   `-12 ≠ 0` (`¬ RealizesAveragedMatrix A V (A + ∑ p, Δ p)`) with `det(Abar) = 59 > 0`
   (`¬ Abar.IsHurwitzStable`).
2. **Multi-cluster vertex-disjoint stabilization witness
   (`example_vertex_disjoint_stabilization_witness`)**.

## Source correspondence

- `main.tex:626–652` (Section VI.A, Theorem 3, Algorithm 1), `main.tex:715–722` (Section VI.B,
  Theorem 4), and `main.tex:968–1005` (Appendices D–E).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 3).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

section ErratumThree

private lemma isAcyclic_of_rank {m : ℕ} (D : Digraph (Fin m)) (rk : Fin m → ℕ)
    (hrk : ∀ j i, D.Adj j i → rk i < rk j) : D.IsAcyclic := by
  have htrans : ∀ j i, Relation.TransGen D.Adj j i → rk i < rk j := by
    intro j i h
    induction h with
    | single hadj => exact hrk _ _ hadj
    | tail _ hadj ih => exact (hrk _ _ hadj).trans ih
  exact fun v hv ↦ Nat.lt_irrefl (rk v) (htrans v v hv)

private lemma irrational_sqrt_three_halves : Irrational (Real.sqrt (3 / 2)) := by
  have h6 : ¬ IsSquare (6 : ℕ) := by
    rintro ⟨k, hk⟩
    by_cases hk2 : k ≤ 2 <;> nlinarith
  have hirr6 : Irrational (Real.sqrt 6) := by
    simpa only [Nat.cast_ofNat] using irrational_sqrt_natCast_iff.mpr h6
  have heq : Real.sqrt (3 / 2 : ℝ) = Real.sqrt 6 / ((2 : ℕ) : ℝ) := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [heq]
  exact hirr6.div_natCast (by norm_num)

private lemma hasBoundedPrimitive_congr {f g : ℝ → ℝ} (hf : ODE.HasBoundedPrimitive f)
    (hfg : ∀ s : ℝ, f s = g s) : ODE.HasBoundedPrimitive g := by
  have h : f = g := funext hfg
  exact h ▸ hf

private lemma erratum_3_realizes :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![1, -1, -6], ![0, -6, -1]]
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 0], ![Real.sqrt 2, 0, 0], ![0, Real.sqrt 3, 0]]
    let freq : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, Real.sqrt (3 / 2), 1]]
    let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := mkSinMatrix U freq
    let Abar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![0, -1, -6], ![-12, 0, -1]]
    RealizesAveragedMatrix A V Abar := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![1, -1, -6], ![0, -6, -1]]
  set U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![Real.sqrt 2, 0, 0], ![0, Real.sqrt 3, 0]]
  set freq : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, Real.sqrt (3 / 2), 1]]
  set V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := mkSinMatrix U freq
  set Abar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![0, -1, -6], ![-12, 0, -1]]
  let β₂ : ℝ := Real.sqrt (3 / 2)
  let α : ℝ := β₂ + 1
  let γ : ℝ := β₂ - 1
  have hβ₂_sq : β₂ ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hβ₂_pos : 0 < β₂ := Real.sqrt_pos.mpr (by norm_num)
  have h1_lt_β₂ : 1 < β₂ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hβ₂_ne_two : β₂ ≠ 2 := fun h ↦ by nlinarith [hβ₂_sq]
  have hsqrt32 : 2 * β₂ = Real.sqrt 3 * Real.sqrt 2 := by
    refine sq_eq_sq₀ (by linarith) (by positivity) |>.mp ?_
    rw [mul_pow, mul_pow, hβ₂_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by
    fin_cases k <;> simp
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k ↦ by
    fin_cases k <;> simp
  let ω : Fin 4 → ℝ := ![1, β₂, α, γ]
  have hω_pos : ∀ k : Fin 4, 0 < ω k := fun k ↦ by
    rcases hfin4 k with rfl | rfl | rfl | rfl
    · exact one_pos
    · exact hβ₂_pos
    · exact hα_pos
    · exact hγ_pos
  have hβ₂_lt_two : β₂ < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hω_lt : ω 3 < ω 0 ∧ ω 0 < ω 1 ∧ ω 1 < ω 2 := by
    have h0 : ω 0 = 1 := by simp [ω]
    have h1 : ω 1 = β₂ := by simp [ω]
    have h2 : ω 2 = α := by simp [ω]
    have h3 : ω 3 = γ := by simp [ω]
    rw [h0, h1, h2, h3]
    dsimp [α, γ]
    refine ⟨by linarith, h1_lt_β₂, by linarith⟩
  have hω_inj : Function.Injective ω := by
    intro k l hkl
    rcases hfin4 k with rfl | rfl | rfl | rfl <;> rcases hfin4 l with rfl | rfl | rfl | rfl
    all_goals first | rfl | (exfalso; linarith [hω_lt.1, hω_lt.2.1, hω_lt.2.2, hkl])
  let p10 : ℝ → ℝ := fun s ↦ -Real.sqrt 2 * Real.cos (ω 0 * s)
  let p21 : ℝ → ℝ := fun s ↦ -Real.sqrt 2 * Real.cos (ω 1 * s)
  let p20 : ℝ → ℝ := fun s ↦ (β₂ / α) * Real.cos (ω 2 * s) + (β₂ / γ) * Real.cos (ω 3 * s)
  let q : ℝ → ℝ := fun s ↦ (1 - β₂ / α) * Real.cos (ω 2 * s) + (1 - β₂ / γ) * Real.cos (ω 3 * s)
  have hq_eq : ∀ s : ℝ, p21 s * p10 s - p20 s = q s := fun s ↦ by
    have hcos_prod : 2 * Real.cos (β₂ * s) * Real.cos s =
        Real.cos (α * s) + Real.cos (γ * s) := by
      have ha : α * s = β₂ * s + s := by dsimp [α]; ring
      have hg : γ * s = β₂ * s - s := by dsimp [γ]; ring
      rw [ha, hg, Real.cos_add, Real.cos_sub]; ring
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    dsimp [p21, p10, p20, q, ω]
    calc (-Real.sqrt 2 * Real.cos (β₂ * s)) * (-Real.sqrt 2 * Real.cos (1 * s)) -
          ((β₂ / α) * Real.cos (α * s) + (β₂ / γ) * Real.cos (γ * s))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.cos (β₂ * s) * Real.cos s -
            ((β₂ / α) * Real.cos (α * s) + (β₂ / γ) * Real.cos (γ * s)) := by
          rw [one_mul]; ring
      _ = 2 * Real.cos (β₂ * s) * Real.cos s -
            ((β₂ / α) * Real.cos (α * s) + (β₂ / γ) * Real.cos (γ * s)) := by rw [h2]
      _ = (Real.cos (α * s) + Real.cos (γ * s)) -
            ((β₂ / α) * Real.cos (α * s) + (β₂ / γ) * Real.cos (γ * s)) := by rw [hcos_prod]
      _ = (1 - β₂ / α) * Real.cos (α * s) + (1 - β₂ / γ) * Real.cos (γ * s) := by ring
  let Ψ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ Matrix.of ![![1, 0, 0], ![p10 s, 1, 0], ![p20 s, p21 s, 1]]
  let Ψinv : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ Matrix.of ![![1, 0, 0], ![-p10 s, 1, 0], ![q s, -p21 s, 1]]
  have hp10_c : Continuous p10 := by dsimp [p10]; fun_prop
  have hp21_c : Continuous p21 := by dsimp [p21]; fun_prop
  have hp20_c : Continuous p20 := by dsimp [p20]; fun_prop
  have hq_c : Continuous q := by dsimp [q]; fun_prop
  have hΨ_cont : Continuous Ψ := continuous_matrix fun i j ↦ by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · simpa [Ψ] using continuous_const
    · simpa [Ψ] using continuous_const
    · simpa [Ψ] using continuous_const
    · simpa [Ψ] using hp10_c
    · simpa [Ψ] using continuous_const
    · simpa [Ψ] using continuous_const
    · simpa [Ψ] using hp20_c
    · simpa [Ψ] using hp21_c
    · simpa [Ψ] using continuous_const
  have hΨinv_cont : Continuous Ψinv := continuous_matrix fun i j ↦ by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · simpa [Ψinv] using continuous_const
    · simpa [Ψinv] using continuous_const
    · simpa [Ψinv] using continuous_const
    · simpa [Ψinv] using hp10_c.neg
    · simpa [Ψinv] using continuous_const
    · simpa [Ψinv] using continuous_const
    · simpa [Ψinv] using hq_c
    · simpa [Ψinv] using hp21_c.neg
    · simpa [Ψinv] using continuous_const
  have hΨ_deriv : ∀ s : ℝ, ∀ i j, HasDerivAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) s := by
    intro s i j
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · simpa [Ψ, V, U, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
    · simpa [Ψ, V, U, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · simpa [Ψ, V, U, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · have hd : HasDerivAt (fun r ↦ -Real.sqrt 2 * Real.cos r) (Real.sqrt 2 * Real.sin s) s :=
        ((Real.hasDerivAt_cos s).const_mul (-Real.sqrt 2)).congr_deriv (by ring)
      simpa [Ψ, p10, ω, V, U, freq, Matrix.mul_apply, Fin.sum_univ_three] using hd
    · simpa [Ψ, V, U, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
    · simpa [Ψ, V, U, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (0 : ℝ)
    · have hda : HasDerivAt (fun r ↦ (β₂ / α) * Real.cos (α * r)) (-β₂ * Real.sin (α * s)) s := by
        have hc := (Real.hasDerivAt_cos (α * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul α)
        refine (hc.const_mul (β₂ / α)).congr_deriv ?_
        field_simp [hα_ne]
      have hdg : HasDerivAt (fun r ↦ (β₂ / γ) * Real.cos (γ * r)) (-β₂ * Real.sin (γ * s)) s := by
        have hc := (Real.hasDerivAt_cos (γ * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul γ)
        refine (hc.const_mul (β₂ / γ)).congr_deriv ?_
        field_simp [hγ_ne]
      refine (hda.add hdg).congr_deriv ?_
      have hsin_sum :
          Real.sin (α * s) + Real.sin (γ * s) = 2 * Real.sin (β₂ * s) * Real.cos s := by
        have ha : α * s = β₂ * s + s := by dsimp [α]; ring
        have hg : γ * s = β₂ * s - s := by dsimp [γ]; ring
        rw [ha, hg, Real.sin_add, Real.sin_sub]; ring
      have hrhs : (V s * Ψ s) 2 0 = Real.sqrt 3 * Real.sin (β₂ * s) * p10 s := by
        simp [V, U, freq, Ψ, β₂, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hrhs]
      dsimp [p10, ω]
      calc -β₂ * Real.sin (α * s) + -β₂ * Real.sin (γ * s)
          = -β₂ * (Real.sin (α * s) + Real.sin (γ * s)) := by ring
        _ = -β₂ * (2 * Real.sin (β₂ * s) * Real.cos s) := by rw [hsin_sum]
        _ = -(2 * β₂) * Real.sin (β₂ * s) * Real.cos (1 * s) := by rw [one_mul]; ring
        _ = -(Real.sqrt 3 * Real.sqrt 2) * Real.sin (β₂ * s) * Real.cos (1 * s) := by rw [hsqrt32]
        _ = Real.sqrt 3 * Real.sin (β₂ * s) * (-Real.sqrt 2 * Real.cos (1 * s)) := by ring
    · have hda : HasDerivAt (fun r ↦ -Real.sqrt 2 * Real.cos (β₂ * r))
          (Real.sqrt 3 * Real.sin (β₂ * s)) s := by
        have hc := (Real.hasDerivAt_cos (β₂ * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul β₂)
        refine (hc.const_mul (-Real.sqrt 2)).congr_deriv ?_
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (-Real.sqrt 2) * (-Real.sin (β₂ * s) * β₂)
            = (2 * β₂) / Real.sqrt 2 * Real.sin (β₂ * s) := by
              have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
              field_simp [hs2ne]
              rw [hsq2]; ring
          _ = (Real.sqrt 3 * Real.sqrt 2) / Real.sqrt 2 * Real.sin (β₂ * s) := by rw [hsqrt32]
          _ = Real.sqrt 3 * Real.sin (β₂ * s) := by
              have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
              field_simp [hs2ne]
      simpa [Ψ, p21, ω, V, U, freq, β₂, Matrix.mul_apply, Fin.sum_univ_three] using hda
    · simpa [Ψ, V, U, Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s (1 : ℝ)
  have hΨ_mul : ∀ s : ℝ, Ψ s * Ψinv s = 1 := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_three, ← hq_eq s]; ring
  have hΨinv_mul : ∀ s : ℝ, Ψinv s * Ψ s = 1 := fun s ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_three, ← hq_eq s]; ring
  let M : ℝ := 1 + Real.sqrt 2 + β₂ / α + β₂ / γ
  have hM_bdd : ∀ s : ℝ, ∀ i j, |Ψ s i j| ≤ M ∧ |Ψinv s i j| ≤ M := fun s i j ↦ by
    have hp10 : |p10 s| ≤ Real.sqrt 2 := by
      dsimp [p10]; rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    have hp21 : |p21 s| ≤ Real.sqrt 2 := by
      dsimp [p21]; rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    have hp20 : |p20 s| ≤ β₂ / α + β₂ / γ := by
      dsimp [p20]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (div_nonneg hβ₂_pos.le hα_pos.le)]
        exact mul_le_of_le_one_right (div_nonneg hβ₂_pos.le hα_pos.le) (Real.abs_cos_le_one _)
      · rw [abs_mul, abs_of_nonneg (div_nonneg hβ₂_pos.le hγ_pos.le)]
        exact mul_le_of_le_one_right (div_nonneg hβ₂_pos.le hγ_pos.le) (Real.abs_cos_le_one _)
    have hq_b : |q s| ≤ M := by
      rw [← hq_eq s]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      calc |p21 s * p10 s - p20 s|
          ≤ |p21 s * p10 s| + |p20 s| := abs_sub _ _
        _ ≤ Real.sqrt 2 * Real.sqrt 2 + (β₂ / α + β₂ / γ) := by
            gcongr
            rw [abs_mul]
            exact mul_le_mul hp21 hp10 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ (1 + Real.sqrt 2) + (β₂ / α + β₂ / γ) := by linarith [h2, h1lt2]
        _ = M := by dsimp [M]; ring
    have h0M : (0 : ℝ) ≤ M := by
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have : 0 ≤ β₂ / α := div_nonneg hβ₂_pos.le hα_pos.le
      have : 0 ≤ β₂ / γ := div_nonneg hβ₂_pos.le hγ_pos.le
      dsimp [M]; linarith
    have h1M : (1 : ℝ) ≤ M := by
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have : 0 ≤ β₂ / α := div_nonneg hβ₂_pos.le hα_pos.le
      have : 0 ≤ β₂ / γ := div_nonneg hβ₂_pos.le hγ_pos.le
      dsimp [M]; linarith
    have hs2M : Real.sqrt 2 ≤ M := by
      have : 0 ≤ β₂ / α := div_nonneg hβ₂_pos.le hα_pos.le
      have : 0 ≤ β₂ / γ := div_nonneg hβ₂_pos.le hγ_pos.le
      dsimp [M]; linarith
    have hp20M : β₂ / α + β₂ / γ ≤ M := by
      have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      dsimp [M]; linarith
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · simpa [Ψ, Ψinv] using h1M
    · simpa [Ψ, Ψinv] using h0M
    · simpa [Ψ, Ψinv] using h0M
    · simpa [Ψ, Ψinv] using hp10.trans hs2M
    · simpa [Ψ, Ψinv] using h1M
    · simpa [Ψ, Ψinv] using h0M
    · simpa [Ψ, Ψinv] using ⟨hp20.trans hp20M, hq_b⟩
    · simpa [Ψ, Ψinv] using hp21.trans hs2M
    · simpa [Ψ, Ψinv] using h1M
  have hc : ∀ k : Fin 4, ∀ c : ℝ, ODE.HasBoundedPrimitive (fun s ↦ c * Real.cos (ω k * s)) :=
    fun k c ↦ (ODE.hasBoundedPrimitive_cos (hω_pos k).ne').const_mul c
  have hΨ_mean : ∀ i j, ODE.HasBoundedPrimitive (fun s ↦ (Ψ s - 1) i j) := fun i j ↦ by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · exact hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ by simp [Ψ]
    · exact hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ by simp [Ψ]
    · exact hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ by simp [Ψ]
    · exact hasBoundedPrimitive_congr (hc 0 (-Real.sqrt 2)) fun s ↦ by simp [Ψ, p10]
    · exact hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ by simp [Ψ]
    · exact hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ by simp [Ψ]
    · exact hasBoundedPrimitive_congr ((hc 2 (β₂ / α)).add (hc 3 (β₂ / γ))) fun s ↦ by
        simp [Ψ, p20]
    · exact hasBoundedPrimitive_congr (hc 1 (-Real.sqrt 2)) fun s ↦ by simp [Ψ, p21]
    · exact hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ by simp [Ψ]
  refine realizesAveragedMatrix_of_hasBoundedPrimitive hΨ_cont hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul
    (fun s i j ↦ (hM_bdd s i j).1) (fun s i j ↦ (hM_bdd s i j).2) hΨ_mean fun i j ↦ ?_
  have hsq : ∀ k : Fin 4, ∀ c : ℝ,
      ODE.HasBoundedPrimitive (fun s ↦ c * (Real.cos (ω k * s) ^ 2 - 1 / 2)) :=
    fun k c ↦ (ODE.hasBoundedPrimitive_cos_sq_sub_half (hω_pos k).ne').const_mul c
  have hmul : ∀ k l : Fin 4, k ≠ l → ∀ c : ℝ,
      ODE.HasBoundedPrimitive (fun s ↦ c * (Real.cos (ω k * s) * Real.cos (ω l * s))) :=
    fun k l hkl c ↦ (ODE.hasBoundedPrimitive_cos_mul_cos (hω_pos k) (hω_pos l)
      (fun h ↦ hkl (hω_inj h))).const_mul c
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hconst20 : (1 / 2 : ℝ) * ((1 - β₂ / α) * (β₂ / α) + (1 - β₂ / γ) * (β₂ / γ)) + 12 = 0 := by
    have hcalc : (1 - β₂ / α) * (β₂ / α) + (1 - β₂ / γ) * (β₂ / γ) =
        (-4 * β₂ ^ 2) / ((α * γ) ^ 2) := by
      dsimp [α, γ]; field_simp [hα_ne, hγ_ne]; ring
    have hag : α * γ = 1 / 2 := by dsimp [α, γ]; linarith [hβ₂_sq]
    rw [hcalc, hag, hβ₂_sq]
    norm_num
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
  · refine hasBoundedPrimitive_congr (((hc 0 (-Real.sqrt 2)).add (hc 2 (β₂ / α))).add
        (hc 3 (β₂ / γ))) fun s ↦ ?_
    simp [Ψ, Ψinv, A, Abar]
    dsimp [p10, p20]
    ring
  · refine hasBoundedPrimitive_congr (hc 1 (-Real.sqrt 2)) fun s ↦ ?_
    simp [Ψ, Ψinv, A, Abar]
    dsimp [p21]
    ring
  · refine hasBoundedPrimitive_congr ODE.hasBoundedPrimitive_zero fun s ↦ ?_
    simp [Ψ, Ψinv, A, Abar]
  · refine hasBoundedPrimitive_congr (((((hsq 0 (-2)).add (hc 2 (-6 * (β₂ / α)))).add
        (hc 3 (-6 * (β₂ / γ)))).add (hmul 0 2 (by decide) (Real.sqrt 2 * (β₂ / α)))).add
        (hmul 0 3 (by decide) (Real.sqrt 2 * (β₂ / γ)))) fun s ↦ ?_
    have hmat : (Ψinv s * A * Ψ s - Abar) 1 0 =
        1 - p10 s * p10 s - 6 * p20 s - p10 s * p20 s := by
      simp [Ψ, Ψinv, A, Abar]; ring
    rw [hmat]
    dsimp [p10, p20]
    calc -2 * (Real.cos (ω 0 * s) ^ 2 - 1 / 2) + -6 * (β₂ / α) * Real.cos (ω 2 * s) +
          -6 * (β₂ / γ) * Real.cos (ω 3 * s) +
          Real.sqrt 2 * (β₂ / α) * (Real.cos (ω 0 * s) * Real.cos (ω 2 * s)) +
          Real.sqrt 2 * (β₂ / γ) * (Real.cos (ω 0 * s) * Real.cos (ω 3 * s))
        = 1 - (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ω 0 * s) ^ 2 -
            6 * (β₂ / α * Real.cos (ω 2 * s) + β₂ / γ * Real.cos (ω 3 * s)) +
            Real.sqrt 2 * Real.cos (ω 0 * s) *
              (β₂ / α * Real.cos (ω 2 * s) + β₂ / γ * Real.cos (ω 3 * s)) := by
          rw [hs2]; ring
      _ = _ := by ring
  · refine hasBoundedPrimitive_congr (((hc 0 (Real.sqrt 2)).add (hc 1 (-6 * -Real.sqrt 2))).add
        (hmul 0 1 (by decide) (-2))) fun s ↦ ?_
    have hmat : (Ψinv s * A * Ψ s - Abar) 1 1 = -p10 s - 6 * p21 s - p10 s * p21 s := by
      simp [Ψ, Ψinv, A, Abar]; ring
    rw [hmat]
    dsimp [p10, p21]
    calc Real.sqrt 2 * Real.cos (ω 0 * s) + -6 * -Real.sqrt 2 * Real.cos (ω 1 * s) +
          -2 * (Real.cos (ω 0 * s) * Real.cos (ω 1 * s))
        = Real.sqrt 2 * Real.cos (ω 0 * s) + 6 * Real.sqrt 2 * Real.cos (ω 1 * s) -
            (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ω 0 * s) * Real.cos (ω 1 * s) := by
          rw [hs2]; ring
      _ = _ := by ring
  · refine hasBoundedPrimitive_congr (hc 0 (Real.sqrt 2)) fun s ↦ ?_
    simp [Ψ, Ψinv, A, Abar]
    dsimp [p10]
    ring
  · refine hasBoundedPrimitive_congr (((((((((hc 0 (6 * Real.sqrt 2)).add
        (hc 1 (Real.sqrt 2))).add (hsq 2 ((1 - β₂ / α) * (β₂ / α)))).add
        (hsq 3 ((1 - β₂ / γ) * (β₂ / γ)))).add
        (hmul 0 2 (by decide) (-Real.sqrt 2 * (1 - β₂ / α)))).add
        (hmul 0 3 (by decide) (-Real.sqrt 2 * (1 - β₂ / γ)))).add
        (hmul 1 2 (by decide) (-6 * Real.sqrt 2 * (β₂ / α)))).add
        (hmul 1 3 (by decide) (-6 * Real.sqrt 2 * (β₂ / γ)))).add
        (hmul 2 3 (by decide) ((1 - β₂ / α) * (β₂ / γ) + (1 - β₂ / γ) * (β₂ / α))))
        fun s ↦ ?_
    have hmat : (Ψinv s * A * Ψ s - Abar) 2 0 =
        q s * p10 s + q s * p20 s - p21 s + 6 * p21 s * p20 s - 6 * p10 s + 12 := by
      have hsub : (Ψinv s * A * Ψ s - Abar) 2 0 =
          q s * (-1 + p10 s + p20 s) - p21 s * (1 - p10 s - 6 * p20 s) +
            (-6 * p10 s - p20 s) + 12 := by
        simp [Ψ, Ψinv, A, Abar]; ring
      rw [hsub]
      linear_combination hq_eq s
    rw [hmat]
    dsimp [p10, p21, p20, q]
    calc 6 * Real.sqrt 2 * Real.cos (ω 0 * s) + Real.sqrt 2 * Real.cos (ω 1 * s) +
          (1 - β₂ / α) * (β₂ / α) * (Real.cos (ω 2 * s) ^ 2 - 1 / 2) +
          (1 - β₂ / γ) * (β₂ / γ) * (Real.cos (ω 3 * s) ^ 2 - 1 / 2) +
          -Real.sqrt 2 * (1 - β₂ / α) * (Real.cos (ω 0 * s) * Real.cos (ω 2 * s)) +
          -Real.sqrt 2 * (1 - β₂ / γ) * (Real.cos (ω 0 * s) * Real.cos (ω 3 * s)) +
          -6 * Real.sqrt 2 * (β₂ / α) * (Real.cos (ω 1 * s) * Real.cos (ω 2 * s)) +
          -6 * Real.sqrt 2 * (β₂ / γ) * (Real.cos (ω 1 * s) * Real.cos (ω 3 * s)) +
          ((1 - β₂ / α) * (β₂ / γ) + (1 - β₂ / γ) * (β₂ / α)) *
            (Real.cos (ω 2 * s) * Real.cos (ω 3 * s))
        = (6 * Real.sqrt 2 * Real.cos (ω 0 * s) + Real.sqrt 2 * Real.cos (ω 1 * s) +
            (1 - β₂ / α) * (β₂ / α) * Real.cos (ω 2 * s) ^ 2 +
            (1 - β₂ / γ) * (β₂ / γ) * Real.cos (ω 3 * s) ^ 2 -
            Real.sqrt 2 * (1 - β₂ / α) * (Real.cos (ω 0 * s) * Real.cos (ω 2 * s)) -
            Real.sqrt 2 * (1 - β₂ / γ) * (Real.cos (ω 0 * s) * Real.cos (ω 3 * s)) -
            6 * Real.sqrt 2 * (β₂ / α) * (Real.cos (ω 1 * s) * Real.cos (ω 2 * s)) -
            6 * Real.sqrt 2 * (β₂ / γ) * (Real.cos (ω 1 * s) * Real.cos (ω 3 * s)) +
            ((1 - β₂ / α) * (β₂ / γ) + (1 - β₂ / γ) * (β₂ / α)) *
              (Real.cos (ω 2 * s) * Real.cos (ω 3 * s)) + 12) -
            ((1 / 2 : ℝ) * ((1 - β₂ / α) * (β₂ / α) + (1 - β₂ / γ) * (β₂ / γ)) + 12) := by ring
      _ = ((1 - β₂ / α) * Real.cos (ω 2 * s) + (1 - β₂ / γ) * Real.cos (ω 3 * s)) *
              (-Real.sqrt 2 * Real.cos (ω 0 * s)) +
            ((1 - β₂ / α) * Real.cos (ω 2 * s) + (1 - β₂ / γ) * Real.cos (ω 3 * s)) *
              (β₂ / α * Real.cos (ω 2 * s) + β₂ / γ * Real.cos (ω 3 * s)) -
            -Real.sqrt 2 * Real.cos (ω 1 * s) +
            6 * (-Real.sqrt 2 * Real.cos (ω 1 * s)) *
              (β₂ / α * Real.cos (ω 2 * s) + β₂ / γ * Real.cos (ω 3 * s)) -
            6 * (-Real.sqrt 2 * Real.cos (ω 0 * s)) + 12 := by
          rw [hconst20, sub_zero]; ring
  · refine hasBoundedPrimitive_congr (((((hc 2 (1 - β₂ / α)).add (hc 3 (1 - β₂ / γ))).add
        (hsq 1 12)).add (hmul 1 2 (by decide) (-Real.sqrt 2 * (1 - β₂ / α)))).add
        (hmul 1 3 (by decide) (-Real.sqrt 2 * (1 - β₂ / γ)))) fun s ↦ ?_
    have hmat : (Ψinv s * A * Ψ s - Abar) 2 1 =
        q s + q s * p21 s + 6 * (p21 s * p21 s) - 6 := by
      simp [Ψ, Ψinv, A, Abar]; ring
    rw [hmat]
    dsimp [q, p21]
    calc (1 - β₂ / α) * Real.cos (ω 2 * s) + (1 - β₂ / γ) * Real.cos (ω 3 * s) +
          12 * (Real.cos (ω 1 * s) ^ 2 - 1 / 2) +
          -Real.sqrt 2 * (1 - β₂ / α) * (Real.cos (ω 1 * s) * Real.cos (ω 2 * s)) +
          -Real.sqrt 2 * (1 - β₂ / γ) * (Real.cos (ω 1 * s) * Real.cos (ω 3 * s))
        = (1 - β₂ / α) * Real.cos (ω 2 * s) + (1 - β₂ / γ) * Real.cos (ω 3 * s) - 6 +
            6 * (Real.sqrt 2 * Real.sqrt 2) * Real.cos (ω 1 * s) ^ 2 -
            Real.sqrt 2 * (1 - β₂ / α) * (Real.cos (ω 1 * s) * Real.cos (ω 2 * s)) -
            Real.sqrt 2 * (1 - β₂ / γ) * (Real.cos (ω 1 * s) * Real.cos (ω 3 * s)) := by
          rw [hs2]; ring
      _ = _ := by ring
  · refine hasBoundedPrimitive_congr (((hc 1 (-6 * Real.sqrt 2)).add (hc 2 (1 - β₂ / α))).add
        (hc 3 (1 - β₂ / γ))) fun s ↦ ?_
    have hmat : (Ψinv s * A * Ψ s - Abar) 2 2 = q s + 6 * p21 s := by
      simp [Ψ, Ψinv, A, Abar]; ring
    rw [hmat]
    dsimp [q, p21]
    ring

/-- **Erratum 3 counterexample (`main.tex:631, 637, 639–652, 720, 970–991, 1004`)**:
Replacing vertex-disjointness of driver sets (`IsVertexDisjointDriverSets`) by mere mutual
edge-disjointness (`Disjoint`) invalidates Algorithm 1 (`\label{control:placement}`,
`main.tex:639–652`), the inline multi-cluster superposition claim (`main.tex:637`), and the
simultaneous block-diagonalization / arbitrary-incommensurable-frequency proof step in Appendices
D–E (`main.tex:970–991, 1004`).
On the 3-node network `A = [[-1, 1, 1], [1, -1, -6], [0, -6, -1]]`:
- all diagonal entries are negative (`∀ i, A i i < 0`) and `A` is unstable (`det(A) = 30 > 0`);
- removing `E_rmv 0 = {(0, 1)}` and `E_rmv 1 = {(1, 2)}` (both directly removable via
  Corollary 4(i)(a), and matching `Δ` satisfying `IsClusterRealizable` with stabilizing
  `A + ∑ p, Δ p`) leaves a DAG, while their driver sets `{(0, 1)}` and `{(1, 2)}` are mutually
  edge-disjoint yet share vertex `1`;
- combining the prescribed sinusoidal controls at incommensurable frequencies `β₁ = 1` and
  `β₂ = √(3/2)` yields an admissible vibration `V` uniquely realizing
  `Abar = [[-1, 1, 1], [0, -1, -6], [-12, 0, -1]]` (`¬ RealizesAveragedMatrix A V (A + ∑ p, Δ p)`),
  which removes `(0, 1)` and `(1, 2)` yet creates an unintended edge `(0, 2)` (`Abar 2 0 = -12 ≠ 0`,
  destroying the DAG structure) and remains unstable (`det(Abar) = 59 > 0`). -/
theorem erratum_3_edge_disjoint_shared_vertex_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![1, -1, -6], ![0, -6, -1]]
    let E_rmv : Fin 2 → Set (Fin 3 × Fin 3) := ![{(0, 1)}, {(1, 2)}]
    let Δ : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![(-1 : ℝ) • Matrix.single 1 0 1, (6 : ℝ) • Matrix.single 2 1 1]
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 0], ![Real.sqrt 2, 0, 0], ![0, Real.sqrt 3, 0]]
    let freq : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, Real.sqrt (3 / 2), 1]]
    let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := mkSinMatrix U freq
    let Abar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![0, -1, -6], ![-12, 0, -1]]
    (∀ i, A i i < 0) ∧
      ¬ A.IsHurwitzStable ∧
      (∀ p, E_rmv p ⊆ (networkDigraph A).arcSet) ∧
      (∀ p, IsRemovableCluster A (E_rmv p)) ∧
      (∀ p, IsRemovableWithDriverSet A (E_rmv p) (E_rmv p)) ∧
      (∀ p, IsClusterRealizable A (Δ p) (E_rmv p)) ∧
      (A + ∑ p : Fin 2, Δ p).IsHurwitzStable ∧
      (⟨fun j i : Fin 3 ↦ (networkDigraph A).Adj j i ∧
        ∀ p : Fin 2, (j, i) ∉ E_rmv p⟩ : Digraph (Fin 3)).IsAcyclic ∧
      (Pairwise fun p q ↦ Disjoint (E_rmv p) (E_rmv q)) ∧
      ¬ IsVertexDisjointDriverSets E_rmv ∧
      Irrational (freq 2 1 / freq 1 0) ∧
      (U 1 0 / freq 1 0) ^ 2 = 2 * A 1 0 / A 0 1 ∧
      (U 2 1 / freq 2 1) ^ 2 = 2 * A 2 1 / A 1 2 ∧
      IsAdmissibleVibration A V ∧
      RealizesAveragedMatrix A V Abar ∧
      ¬ RealizesAveragedMatrix A V (A + ∑ p : Fin 2, Δ p) ∧
      Abar 1 0 = 0 ∧
      Abar 2 1 = 0 ∧
      Abar 2 0 = -12 ∧
      (networkDigraph Abar).Adj 0 2 ∧
      ¬ Abar.IsHurwitzStable := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![1, -1, -6], ![0, -6, -1]]
  set E_rmv : Fin 2 → Set (Fin 3 × Fin 3) := ![{(0, 1)}, {(1, 2)}]
  set Δ : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![(-1 : ℝ) • Matrix.single 1 0 1, (6 : ℝ) • Matrix.single 2 1 1]
  set U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![Real.sqrt 2, 0, 0], ![0, Real.sqrt 3, 0]]
  set freq : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, Real.sqrt (3 / 2), 1]]
  set V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := mkSinMatrix U freq
  set Abar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 1], ![0, -1, -6], ![-12, 0, -1]]
  have hdiag : ∀ i, A i i < 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hdetA : A.det = 30 := by rw [Matrix.det_fin_three]; norm_num [A]
  have hnot_hur_A : ¬ A.IsHurwitzStable := fun h ↦ by
    have hneg := h.det_neg_of_odd (by rw [Fintype.card_fin]; exact ⟨1, rfl⟩)
    linarith
  have h01_dir : (0, 1) ∈ directlyRemovableEdges A := by
    refine ⟨hasTwoCycle_iff.mpr ⟨by decide, by simp [A], by simp [A]⟩, ?_⟩
    simp [A]
  have h12_dir : (1, 2) ∈ directlyRemovableEdges A := by
    refine ⟨hasTwoCycle_iff.mpr ⟨by decide, by simp [A], by simp [A]⟩, ?_⟩
    simp [A]
  have hsub : ∀ p, E_rmv p ⊆ (networkDigraph A).arcSet := fun p ↦ by
    fin_cases p
    · exact Set.singleton_subset_iff.mpr h01_dir.1.1
    · exact Set.singleton_subset_iff.mpr h12_dir.1.1
  have hrmv_c : ∀ p, IsRemovableCluster A (E_rmv p) := fun p ↦ by
    fin_cases p
    · exact Or.inl ⟨0, 1, rfl, Or.inl h01_dir⟩
    · exact Or.inl ⟨1, 2, rfl, Or.inl h12_dir⟩
  have hrmv_d : ∀ p, IsRemovableWithDriverSet A (E_rmv p) (E_rmv p) := fun p ↦ by
    fin_cases p
    · exact Or.inl ⟨0, 1, rfl, Or.inl ⟨h01_dir, rfl⟩⟩
    · exact Or.inl ⟨1, 2, rfl, Or.inl ⟨h12_dir, rfl⟩⟩
  have hclust : ∀ p, IsClusterRealizable A (Δ p) (E_rmv p) := fun p ↦ by
    fin_cases p <;> dsimp only
    · refine isClusterRealizable_single_direct (by decide) (by simp [Δ])
        (fun a b hab ↦ ?_) (mem_unidirectionalEdges.mpr ⟨h01_dir.1.1, h01_dir.1.2.2⟩) ?_
      · rcases hab with h | h <;> simp [Δ, Matrix.single, h.symm]
      · rw [unidirectionalMatrix_apply_eq_sign
          (mem_unidirectionalEdges.mpr ⟨h01_dir.1.1, h01_dir.1.2.2⟩)]
        simp [Δ, A, Real.sign_neg]
    · refine isClusterRealizable_single_direct (by decide) (by simp [Δ])
        (fun a b hab ↦ ?_) (mem_unidirectionalEdges.mpr ⟨h12_dir.1.1, h12_dir.1.2.2⟩) ?_
      · rcases hab with h | h <;> simp [Δ, Matrix.single, h.symm]
      · rw [unidirectionalMatrix_apply_eq_sign
          (mem_unidirectionalEdges.mpr ⟨h12_dir.1.1, h12_dir.1.2.2⟩)]
        simp [Δ, A, Real.sign_of_pos, Real.sign_of_neg]
  have hsum_hur : (A + ∑ p : Fin 2, Δ p).IsHurwitzStable := by
    refine (lemma_stable_dag (fun i ↦ by fin_cases i <;> simp [A, Δ, Fin.sum_univ_two]) ?_).1
    refine isAcyclic_of_rank _ (fun i ↦ i.1) fun j i hji ↦ ?_
    fin_cases j <;> fin_cases i <;>
      simp [networkDigraph_adj, A, Δ, Fin.sum_univ_two] at hji ⊢
  have hacyc : (⟨fun j i : Fin 3 ↦ (networkDigraph A).Adj j i ∧
      ∀ p : Fin 2, (j, i) ∉ E_rmv p⟩ : Digraph (Fin 3)).IsAcyclic := by
    refine isAcyclic_of_rank _ (fun i ↦ i.1) fun j i ⟨hji, hnot⟩ ↦ ?_
    have h0 := hnot 0
    have h1 := hnot 1
    fin_cases j <;> fin_cases i <;> simp [E_rmv, networkDigraph_adj, A] at hji h0 h1 ⊢
  have hdisj_edge : Pairwise fun p q ↦ Disjoint (E_rmv p) (E_rmv q) := by
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
    intro p q hpq
    rcases hfin2 p with rfl | rfl <;> rcases hfin2 q with rfl | rfl
    · exact False.elim (hpq rfl)
    · simp only [E_rmv, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Set.disjoint_singleton]; decide
    · simp only [E_rmv, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Set.disjoint_singleton]; decide
    · exact False.elim (hpq rfl)
  have hnot_vdisj : ¬ IsVertexDisjointDriverSets E_rmv := fun h ↦ by
    have hd := h (by decide : (0 : Fin 2) ≠ 1)
    have hv0 : (1 : Fin 3) ∈ edgeVertices (E_rmv 0) := ⟨0, Or.inl rfl⟩
    have hv1 : (1 : Fin 3) ∈ edgeVertices (E_rmv 1) := ⟨2, Or.inr rfl⟩
    exact hd.notMem_of_mem_left hv0 hv1
  have hirr : Irrational (freq 2 1 / freq 1 0) := by
    simpa [freq] using irrational_sqrt_three_halves
  have hrat10 : (U 1 0 / freq 1 0) ^ 2 = 2 * A 1 0 / A 0 1 := by
    simp only [U, freq, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hrat21 : (U 2 1 / freq 2 1) ^ 2 = 2 * A 2 1 / A 1 2 := by
    simp only [U, freq, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hVad : IsAdmissibleVibration A V := by
    refine isAdmissibleVibration_mkSinMatrix (fun i j ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> fin_cases j <;> simp [freq]
    · fin_cases i <;> fin_cases j <;> simp [A, U] at hij ⊢
  have hreal_Abar : RealizesAveragedMatrix A V Abar := erratum_3_realizes
  have hnot_real_sum : ¬ RealizesAveragedMatrix A V (A + ∑ p : Fin 2, Δ p) := fun h ↦ by
    have heq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 0) (hreal_Abar.unique h)
    simp [Abar, A, Δ, Fin.sum_univ_two, Matrix.single] at heq
  have hdet_Abar : Abar.det = 59 := by rw [Matrix.det_fin_three]; norm_num [Abar]
  have hnot_hur_Abar : ¬ Abar.IsHurwitzStable := fun h ↦ by
    have hneg := h.det_neg_of_odd (by rw [Fintype.card_fin]; exact ⟨1, rfl⟩)
    linarith
  exact ⟨hdiag, hnot_hur_A, hsub, hrmv_c, hrmv_d, hclust, hsum_hur, hacyc, hdisj_edge,
    hnot_vdisj, hirr, hrat10, hrat21, hVad, hreal_Abar, hnot_real_sum, by simp [Abar],
    by simp [Abar], by simp [Abar], ⟨by decide, by norm_num [Abar]⟩, hnot_hur_Abar⟩

/-- Multi-cluster vertex-disjoint stabilization witness on a 5-node unstable network with negative
diagonal entries `a_{ii} = -1 < 0`:
- `A` is unstable (`A *ᵥ ![2, 2, 0, 0, 0] = 1 • ![2, 2, 0, 0, 0]`, so `¬ A.IsHurwitzStable`);
- removing vertex-disjoint clusters `E_rmv 0 = {(0, 1)}` (direct removal) and
  `E_rmv 1 = {(2, 3), (4, 3)}` (multi-edge cluster with unique 2-cycle edge `(2, 3)`) leaves
  a DAG, so `IsVibrationallyStabilizable A` holds via `theorem_structural_stabilizability_repaired`
  (and via `theorem_stabilizability_general_repaired` with cluster perturbations `Δ 0, Δ 1`). -/
theorem example_vertex_disjoint_stabilization_witness :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
      ![![-1, 2, 0, 0, 0],
        ![2, -1, 1, 0, 0],
        ![0, 0, -1, 2, 0],
        ![0, 0, 2, -1, 1],
        ![0, 0, 0, 0, -1]]
    let E_rmv : Fin 2 → Set (Fin 5 × Fin 5) := ![{(0, 1)}, {(2, 3), (4, 3)}]
    let Δ : Fin 2 → Matrix (Fin 5) (Fin 5) ℝ :=
      ![(-2 : ℝ) • Matrix.single 1 0 1,
        (-2 : ℝ) • Matrix.single 3 2 1 + (-1 : ℝ) • Matrix.single 3 4 1]
    (∀ i, A i i < 0) ∧
      ¬ A.IsHurwitzStable ∧
      (∀ p, IsRemovableCluster A (E_rmv p)) ∧
      (∀ p, IsRemovableWithDriverSet A (E_rmv p) (E_rmv p)) ∧
      (∀ p, IsClusterRealizable A (Δ p) (E_rmv p)) ∧
      (A + ∑ p : Fin 2, Δ p).IsHurwitzStable ∧
      IsVertexDisjointDriverSets E_rmv ∧
      IsVibrationallyStabilizable A := by
  dsimp only
  set A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![-1, 2, 0, 0, 0],
      ![2, -1, 1, 0, 0],
      ![0, 0, -1, 2, 0],
      ![0, 0, 2, -1, 1],
      ![0, 0, 0, 0, -1]]
  set E_rmv : Fin 2 → Set (Fin 5 × Fin 5) := ![{(0, 1)}, {(2, 3), (4, 3)}]
  set Δ : Fin 2 → Matrix (Fin 5) (Fin 5) ℝ :=
    ![(-2 : ℝ) • Matrix.single 1 0 1,
      (-2 : ℝ) • Matrix.single 3 2 1 + (-1 : ℝ) • Matrix.single 3 4 1]
  have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := fun k ↦ by
    fin_cases k <;> simp
  have hdiag : ∀ i, A i i < 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hnot_hur : ¬ A.IsHurwitzStable := by
    intro hHur
    let v : Fin 5 → ℂ := ![2, 2, 0, 0, 0]
    have hv : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0
      norm_num [v] at this
    have hmv : A.map (algebraMap ℝ ℂ) *ᵥ v = (1 : ℂ) • v := by
      ext i; fin_cases i <;>
        simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
    have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hHur 1 v hv hmv
    norm_num at hre
  have h01_dir : (0, 1) ∈ directlyRemovableEdges A := by
    refine ⟨hasTwoCycle_iff.mpr ⟨by decide, by simp [A], by simp [A]⟩, ?_⟩
    simp [A]
  have h23_dir : (2, 3) ∈ directlyRemovableEdges A := by
    refine ⟨hasTwoCycle_iff.mpr ⟨by decide, by simp [A], by simp [A]⟩, ?_⟩
    simp [A]
  have h43_adj : (networkDigraph A).Adj 4 3 := ⟨by decide, by simp [A]⟩
  have h43_no2 : ¬ HasTwoCycle A 4 3 := by
    intro h2; have := h2.2.2; simp [A] at this
  have hsub : ∀ p, E_rmv p ⊆ (networkDigraph A).arcSet := fun p ↦ by
    fin_cases p <;> dsimp only
    · exact Set.singleton_subset_iff.mpr h01_dir.1.1
    · rintro e (rfl | rfl)
      · exact h23_dir.1.1
      · exact h43_adj
  have hrmv_c : ∀ p, IsRemovableCluster A (E_rmv p) := fun p ↦ by
    fin_cases p <;> dsimp only
    · exact Or.inl ⟨0, 1, rfl, Or.inl h01_dir⟩
    · refine Or.inr (Or.inr (Or.inl ⟨2, 3, Or.inl rfl, h23_dir, ?_, Or.inl ?_⟩))
      · rintro j i (he | he) hne
        · exact False.elim (hne he)
        · rcases Prod.ext_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩
          exact h43_no2
      · rintro j i (he | he) <;> exact congrArg Prod.snd he
  have hrmv_d : ∀ p, IsRemovableWithDriverSet A (E_rmv p) (E_rmv p) := fun p ↦ by
    fin_cases p <;> dsimp only
    · exact Or.inl ⟨0, 1, rfl, Or.inl ⟨h01_dir, rfl⟩⟩
    · refine Or.inr (Or.inr (Or.inl ⟨2, 3, Or.inl rfl, h23_dir, ?_, Or.inl ?_, rfl⟩))
      · rintro j i (he | he) hne
        · exact False.elim (hne he)
        · rcases Prod.ext_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩
          exact h43_no2
      · rintro j i (he | he) <;> exact congrArg Prod.snd he
  have hclust : ∀ p, IsClusterRealizable A (Δ p) (E_rmv p) := fun p ↦ by
    fin_cases p <;> dsimp only
    · refine isClusterRealizable_single_direct (by decide) (by simp [Δ])
        (fun a b hab ↦ ?_) (mem_unidirectionalEdges.mpr ⟨h01_dir.1.1, h01_dir.1.2.2⟩) ?_
      · rcases hab with h | h <;> simp [Δ, Matrix.single, h.symm]
      · rw [unidirectionalMatrix_apply_eq_sign
          (mem_unidirectionalEdges.mpr ⟨h01_dir.1.1, h01_dir.1.2.2⟩)]
        simp [Δ, A, Real.sign_neg]
    · have harc1 : (networkDigraph (Δ 1)).arcSet = E_rmv 1 := by
        ext ⟨j, i⟩
        fin_cases j <;> fin_cases i <;>
          simp [E_rmv, networkDigraph_adj, Δ, Matrix.single]
      have hΔ23 : (networkDigraph (Δ 1)).Adj 2 3 :=
        ⟨by decide, by simp [Δ, Matrix.single]⟩
      refine isClusterRealizable_multi_joint (fun i ↦ by fin_cases i <;> simp [Δ, Matrix.single])
        (harc1 ▸ hsub 1) h23_dir.1 hΔ23 ?_ ?_ (Or.inl ?_) harc1.symm
      · rw [unidirectionalMatrix_apply_eq_sign
          (mem_unidirectionalEdges.mpr ⟨h23_dir.1.1, h23_dir.1.2.2⟩)]
        simp [Δ, A, Matrix.single, Real.sign_neg]
      · intro j i hji hne
        rcases (harc1 ▸ hji : (j, i) ∈ E_rmv 1) with he | he
        · exact False.elim (hne he)
        · rcases Prod.ext_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩
          exact h43_no2
      · intro j i hji
        rcases (harc1 ▸ hji : (j, i) ∈ E_rmv 1) with he | he <;> exact congrArg Prod.snd he
  have hsum_hur : (A + ∑ p : Fin 2, Δ p).IsHurwitzStable := by
    let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
      ![![-1, 2, 0, 0, 0],
        ![0, -1, 1, 0, 0],
        ![0, 0, -1, 2, 0],
        ![0, 0, 0, -1, 0],
        ![0, 0, 0, 0, -1]]
    have hB_eq : A + ∑ p : Fin 2, Δ p = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Δ, B, Fin.sum_univ_two]
    rw [hB_eq]
    refine (lemma_stable_dag (fun i ↦ by fin_cases i <;> norm_num [B]) ?_).1
    refine isAcyclic_of_rank _ (fun i ↦ i.1) fun j i hji ↦ ?_
    by_contra hle
    have hij : j.1 < i.1 := lt_of_le_of_ne (Nat.le_of_not_lt hle) (fun h ↦ hji.1 (Fin.ext h))
    apply hji.2
    rcases hfin5 j with rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
    all_goals try (exfalso; revert hij; decide)
    all_goals simp [B]
  have hdisj : IsVertexDisjointDriverSets E_rmv := by
    have hv0 : ∀ x ∈ edgeVertices (E_rmv 0), x.1 ≤ 1 := by
      rintro x ⟨u, h | h⟩ <;> simp only [E_rmv, Matrix.cons_val_zero,
        Set.mem_singleton_iff] at h <;>
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩ <;> decide
    have hv1 : ∀ x ∈ edgeVertices (E_rmv 1), 2 ≤ x.1 := by
      rintro x ⟨u, h | h⟩ <;> simp only [E_rmv, Matrix.cons_val_one, Matrix.cons_val_zero,
        Set.mem_insert_iff, Set.mem_singleton_iff] at h <;>
        rcases h with h | h <;> rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩ <;> decide
    intro p q hpq
    rw [Set.disjoint_left]
    intro x hx1 hx2
    fin_cases p <;> fin_cases q
    · exact hpq rfl
    · have := hv0 x hx1; have := hv1 x hx2; omega
    · have := hv1 x hx1; have := hv0 x hx2; omega
    · exact hpq rfl
  have hacyc : (⟨fun j i : Fin 5 ↦ (networkDigraph A).Adj j i ∧
      ∀ p : Fin 2, (j, i) ∉ E_rmv p⟩ : Digraph (Fin 5)).IsAcyclic := by
    refine isAcyclic_of_rank _ (fun i ↦ i.1) fun j i ⟨hji, hnot⟩ ↦ ?_
    by_contra hle
    have hij : j.1 < i.1 := lt_of_le_of_ne (Nat.le_of_not_lt hle) (fun h ↦ hji.1 (Fin.ext h))
    have h0 : (j, i) ∉ E_rmv 0 := hnot 0
    have h1 : (j, i) ∉ E_rmv 1 := hnot 1
    apply hji.2
    rcases hfin5 j with rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
    all_goals try (exfalso; revert hij; decide)
    all_goals try (exfalso; apply h0; simp [E_rmv]; done)
    all_goals try (exfalso; apply h1; simp [E_rmv]; done)
    all_goals simp [A]
  exact ⟨hdiag, hnot_hur, hrmv_c, hrmv_d, hclust, hsum_hur, hdisj,
    theorem_structural_stabilizability_repaired hdiag hsub hrmv_d hacyc hdisj⟩

end ErratumThree

end Papers.arxiv_2408_08263
