module

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2410_02032.CassaigneDegenerate
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs
public import Papers.arxiv_2410_02032.EquivalenceClasses
public import Papers.arxiv_2410_02032.LargeComplexity
public import Papers.arxiv_2410_02032.TriangleComplexity
public import Papers.arxiv_2410_02032.TripE13EComplexity
public import Papers.arxiv_2410_02032.TripE13EDynamics
public import Papers.arxiv_2410_02032.TripE23E

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Unconditional Non-Vacuity Witnesses

Constructive and existential witnesses showing that all main theorems of `arXiv:2410.02032` with
local joint hypotheses (`th_main_eee`, `factorComplexity_eeeClass_bounds`,
`factorComplexity_cassaigneClass_eq`, `factorComplexity_degenerate_eq`,
`th_large_complexity_sharp`, `th_large_complexity`, `th_13_vs_31`, `prop_e13e_R2_B`,
`prop_e13e_R2_A`, `fareySeq_eq_of_piB_eq`, `fareySeq_eq_of_piA_eq`, `conj_e13e_of_gauss`,
`conj_e13e_of_tripEquiv`, `biExtensions_ante_doubleGaussLang0E23E`) have non-degenerate,
unconditionally satisfiable hypotheses and non-trivial conclusions.

All witnesses use the real root `α ∈ (7/5, 3/2)` of `α ^ 3 - α ^ 2 - 1 = 0` (whose powers
`![α, 1, α ^ 2]` form a `ℚ`-linearly independent Perron–Frobenius eigenvector of `fareyMatrix0`),
avoiding any vacuous or degenerate instantiations.
-/

public section

namespace Papers.arxiv_2410_02032

open scoped Matrix

/-! ### 1. Tribonacci-type Cubic Root `α ^ 3 - α ^ 2 - 1 = 0` and `ℚ`-Linear Independence -/

private lemma exists_triboAlpha :
    ∃ α : ℝ, (7 / 5 : ℝ) < α ∧ α < 3 / 2 ∧ α ^ 3 - α ^ 2 - 1 = 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 - t ^ 2 - 1
  have hcont : ContinuousOn g (Set.Icc (7 / 5 : ℝ) (3 / 2)) := by fun_prop
  have hle : (7 / 5 : ℝ) ≤ 3 / 2 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (g (7 / 5)) (g (3 / 2)) := by
    constructor <;> dsimp only [g] <;> norm_num
  obtain ⟨α, hmem, hroot⟩ := intermediate_value_Icc hle hcont h0
  have hne1 : α ≠ 7 / 5 := by
    intro h; subst h; dsimp only [g] at hroot; norm_num at hroot
  have hne2 : α ≠ 3 / 2 := by
    intro h; subst h; dsimp only [g] at hroot; norm_num at hroot
  exact ⟨α, lt_of_le_of_ne hmem.1 hne1.symm, lt_of_le_of_ne hmem.2 hne2, hroot⟩

private noncomputable def triboAlpha : ℝ := Classical.choose exists_triboAlpha

private lemma triboAlpha_spec :
    (7 / 5 : ℝ) < triboAlpha ∧ triboAlpha < 3 / 2 ∧ triboAlpha ^ 3 - triboAlpha ^ 2 - 1 = 0 :=
  Classical.choose_spec exists_triboAlpha

private lemma triboAlpha_gt_one : 1 < triboAlpha := by linarith [triboAlpha_spec.1]
private lemma triboAlpha_lt_two : triboAlpha < 2 := by linarith [triboAlpha_spec.2.1]
private lemma triboAlpha_pos : 0 < triboAlpha := lt_trans zero_lt_one triboAlpha_gt_one
private lemma triboAlpha_cube : triboAlpha ^ 3 = triboAlpha ^ 2 + 1 := by
  linarith [triboAlpha_spec.2.2]

private lemma tribo_rat_eq_zero (p q : ℤ) (h : p ^ 3 - p ^ 2 * q - q ^ 3 = 0) :
    p = 0 ∧ q = 0 := by
  suffices H : ∀ n : ℕ, ∀ p q : ℤ, p.natAbs + q.natAbs ≤ n →
      p ^ 3 - p ^ 2 * q - q ^ 3 = 0 → p = 0 ∧ q = 0 from
    H (p.natAbs + q.natAbs) p q le_rfl h
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro p q hle hpq
    by_cases h0 : p = 0 ∧ q = 0
    · exact h0
    · have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
      have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hp2 with hp0 | hp1 <;> rcases hq2 with hq0 | hq1
      · obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' := ⟨p / 2, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' := ⟨q / 2, by omega⟩
        have hsub : p' ^ 3 - p' ^ 2 * q' - q' ^ 3 = 0 := by linarith
        have hlt : p'.natAbs + q'.natAbs < n := by omega
        obtain ⟨hp', hq'⟩ := ih _ hlt p' q' le_rfl hsub
        exact ⟨by omega, by omega⟩
      · obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' := ⟨p / 2, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' + 1 := ⟨q / 2, by omega⟩
        ring_nf at hpq; omega
      · obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' + 1 := ⟨p / 2, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' := ⟨q / 2, by omega⟩
        ring_nf at hpq; omega
      · obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' + 1 := ⟨p / 2, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' + 1 := ⟨q / 2, by omega⟩
        ring_nf at hpq; omega

private lemma tribo_quad_eq_zero (a b : ℤ) (h : a ^ 3 - a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3 = 0) :
    a = 0 ∧ b = 0 := by
  suffices H : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n →
      a ^ 3 - a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3 = 0 → a = 0 ∧ b = 0 from
    H (a.natAbs + b.natAbs) a b le_rfl h
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b hle hab
    by_cases h0 : a = 0 ∧ b = 0
    · exact h0
    · have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
      · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
        have hsub : a' ^ 3 - a' ^ 2 * b' - 2 * a' * b' ^ 2 - b' ^ 3 = 0 := by linarith
        have hlt : a'.natAbs + b'.natAbs < n := by omega
        obtain ⟨ha', hb'⟩ := ih _ hlt a' b' le_rfl hsub
        exact ⟨by omega, by omega⟩
      · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
        ring_nf at hab; omega
      · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
        ring_nf at hab; omega
      · obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
        obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
        ring_nf at hab; omega

private lemma tribo_int_comb_eq_zero {a b c : ℤ}
    (h : (a : ℝ) * triboAlpha ^ 2 + (b : ℝ) * triboAlpha + (c : ℝ) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hlin : ∀ u v : ℤ, (u : ℝ) * triboAlpha + (v : ℝ) = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    have hpow : (((-v : ℤ) ^ 3 - (-v : ℤ) ^ 2 * u - u ^ 3 : ℤ) : ℝ) = 0 := by
      have hnv : -(v : ℝ) = (u : ℝ) * triboAlpha := by linarith
      push_cast
      rw [hnv]
      have hα := triboAlpha_cube
      calc ((u : ℝ) * triboAlpha) ^ 3 - ((u : ℝ) * triboAlpha) ^ 2 * (u : ℝ) - (u : ℝ) ^ 3
          = (u : ℝ) ^ 3 * (triboAlpha ^ 3 - triboAlpha ^ 2 - 1) := by ring
        _ = 0 := by rw [hα]; ring
    have hz : (-v) ^ 3 - (-v) ^ 2 * u - u ^ 3 = 0 := by exact_mod_cast hpow
    obtain ⟨hv, hu⟩ := tribo_rat_eq_zero (-v) u hz
    exact ⟨hu, by omega⟩
  set A₁ : ℤ := a * c - (a + b) * b
  set B₁ : ℤ := a ^ 2 - (a + b) * c
  have hAB : (A₁ : ℝ) * triboAlpha + (B₁ : ℝ) = 0 := by
    push_cast [A₁, B₁]
    have hα := triboAlpha_cube
    calc ((a : ℝ) * c - (a + b) * b) * triboAlpha + (a ^ 2 - (a + b) * c)
        = (a : ℝ) * (triboAlpha * ((a : ℝ) * triboAlpha ^ 2 + b * triboAlpha + c) -
            a * (triboAlpha ^ 3 - triboAlpha ^ 2 - 1)) -
            (a + b) * (a * triboAlpha ^ 2 + b * triboAlpha + c) := by ring
      _ = 0 := by rw [h, hα]; ring
  obtain ⟨hA1_R, hB1_R⟩ := hlin A₁ B₁ hAB
  have hA1 : a * c = (a + b) * b := by omega
  have hB1 : a ^ 2 = (a + b) * c := by omega
  by_cases ha : a = 0
  · subst ha
    have hc0 : (b : ℝ) * triboAlpha + (c : ℝ) = 0 := by simpa using h
    obtain ⟨hb, hc⟩ := hlin b c hc0
    exact ⟨rfl, hb, hc⟩
  · have hcab : a * (c ^ 2 - a * b) = 0 := by
      calc a * (c ^ 2 - a * b) = c * (a * c) - b * a ^ 2 := by ring
        _ = c * ((a + b) * b) - b * ((a + b) * c) := by rw [hA1, hB1]
        _ = 0 := by ring
    have hc2 : c ^ 2 = a * b := sub_eq_zero.mp ((mul_eq_zero.mp hcab).resolve_left ha)
    by_cases hb : b = 0
    · subst hb; have : c = 0 := by nlinarith
      subst this; exfalso; apply ha; nlinarith
    · have hq : b * (a ^ 3 - a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3) = 0 := by
        calc b * (a ^ 3 - a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3)
            = a ^ 2 * (a * b) - (b * (a + b)) ^ 2 := by ring
          _ = a ^ 2 * c ^ 2 - (a * c) ^ 2 := by
              rw [hc2, show b * (a + b) = a * c by rw [hA1, mul_comm]]
          _ = 0 := by ring
      have hq0 : a ^ 3 - a ^ 2 * b - 2 * a * b ^ 2 - b ^ 3 = 0 :=
        (mul_eq_zero.mp hq).resolve_left hb
      exact absurd (tribo_quad_eq_zero a b hq0).1 ha

private lemma linearIndependent_tribo_basis :
    LinearIndependent ℚ ![triboAlpha, (1 : ℝ), triboAlpha ^ 2] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  set d0 : ℕ := (g 0).den; set d1 : ℕ := (g 1).den; set d2 : ℕ := (g 2).den
  have hd0 : (d0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g 0).den_nz
  have hd1 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g 1).den_nz
  have hd2 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g 2).den_nz
  set a : ℤ := (g 2).num * ((d0 : ℤ) * d1)
  set b : ℤ := (g 0).num * ((d1 : ℤ) * d2)
  set c : ℤ := (g 1).num * ((d0 : ℤ) * d2)
  have hmul : ((d0 : ℚ) * d1 * d2 : ℝ) *
      (g 0 • triboAlpha + g 1 • (1 : ℝ) + g 2 • (triboAlpha ^ 2)) =
      (a : ℝ) * triboAlpha ^ 2 + (b : ℝ) * triboAlpha + (c : ℝ) := by
    have hq0 : (g 0 : ℝ) * d0 = (g 0).num := by exact_mod_cast Rat.mul_den_eq_num (g 0)
    have hq1 : (g 1 : ℝ) * d1 = (g 1).num := by exact_mod_cast Rat.mul_den_eq_num (g 1)
    have hq2 : (g 2 : ℝ) * d2 = (g 2).num := by exact_mod_cast Rat.mul_den_eq_num (g 2)
    simp only [Rat.smul_def, a, b, c]
    push_cast
    linear_combination triboAlpha * d1 * d2 * hq0 + d0 * d2 * hq1 + triboAlpha ^ 2 * d0 * d1 * hq2
  have hzero : (a : ℝ) * triboAlpha ^ 2 + (b : ℝ) * triboAlpha + (c : ℝ) = 0 := by
    rw [← hmul]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    rw [hg, mul_zero]
  obtain ⟨ha, hb, hc⟩ := tribo_int_comb_eq_zero hzero
  have hg0 : g 0 = 0 := by
    have hq0 := Rat.mul_den_eq_num (g 0)
    have hn0 : (g 0).num = 0 := (mul_eq_zero.mp hb).resolve_right (by positivity)
    rw [hn0, Int.cast_zero] at hq0
    exact (mul_eq_zero.mp hq0).resolve_right hd0
  have hg1 : g 1 = 0 := by
    have hq1 := Rat.mul_den_eq_num (g 1)
    have hn1 : (g 1).num = 0 := (mul_eq_zero.mp hc).resolve_right (by positivity)
    rw [hn1, Int.cast_zero] at hq1
    exact (mul_eq_zero.mp hq1).resolve_right hd1
  have hg2 : g 2 = 0 := by
    have hq2 := Rat.mul_den_eq_num (g 2)
    have hn2 : (g 2).num = 0 := (mul_eq_zero.mp ha).resolve_right (by positivity)
    rw [hn2, Int.cast_zero] at hq2
    exact (mul_eq_zero.mp hq2).resolve_right hd2
  intro i; fin_cases i <;> assumption

private lemma linearIndependent_smul_ne {c : ℝ} (hc : c ≠ 0) {x : Fin 3 → ℝ}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℚ (c • x) := by
  rw [Fintype.linearIndependent_iff] at hx ⊢; intro g hg i
  exact hx g (mul_eq_zero.mp (by
    rw [Finset.mul_sum]
    simpa only [Pi.smul_apply, smul_eq_mul, Rat.smul_def, mul_left_comm] using hg)
    |>.resolve_left hc) i

private lemma linearIndependent_ratMat {A B : Matrix (Fin 3) (Fin 3) ℚ} (hAB : A * B = 1)
    {y : Fin 3 → ℝ} (hy : LinearIndependent ℚ y) :
    LinearIndependent ℚ (A.map (Rat.cast : ℚ → ℝ) *ᵥ y) := by
  rw [Fintype.linearIndependent_iff] at hy ⊢; intro g hg i
  have hsum : ∑ j : Fin 3, (Aᵀ *ᵥ g) j • y j = 0 := by
    rw [show ∑ j : Fin 3, (Aᵀ *ᵥ g) j • y j =
        ∑ k : Fin 3, g k • ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ y) k by
      simp only [Matrix.mulVec_apply, Matrix.transpose_apply, dotProduct, Matrix.row_apply,
        Matrix.map_apply, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact hg
  have hmul : Bᵀ *ᵥ (Aᵀ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB, Matrix.transpose_one, Matrix.one_mulVec]
  rw [← hmul, show Aᵀ *ᵥ g = 0 from funext fun j ↦ hy (Aᵀ *ᵥ g) hsum j,
    Matrix.mulVec_zero, Pi.zero_apply]

private lemma pos_of_li_projectiveTriangle {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle)
    (hx : LinearIndependent ℚ x) (j : Fin 3) : 0 < x j := by
  refine lt_of_le_of_ne (htri.1 j) (fun h0 ↦ ?_)
  rw [Fintype.linearIndependent_iff] at hx
  have h := hx (fun k ↦ if k = j then (1 : ℚ) else 0) (Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : k = j
    · subst hk; simp [← h0]
    · simp [hk]) j
  simp at h

/-! ### 2. Fixed Point of `T(e, e, e)` and Witness for `th_main_eee` & Section 8 -/

private noncomputable def x₀EEE : Fin 3 → ℝ :=
  (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ • ![triboAlpha, 1, triboAlpha ^ 2]

private lemma x₀EEE_pos (j : Fin 3) : 0 < x₀EEE j := by
  have ha := triboAlpha_pos
  have hden : 0 < triboAlpha + 1 + triboAlpha ^ 2 := by positivity
  simp only [x₀EEE, Pi.smul_apply, smul_eq_mul]
  fin_cases j
  · change 0 < (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha; positivity
  · change 0 < (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1; positivity
  · change 0 < (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2; positivity

private lemma x₀EEE_mem_projectiveTriangle : x₀EEE ∈ projectiveTriangle := by
  refine ⟨fun j ↦ (x₀EEE_pos j).le, ?_⟩
  have ha := triboAlpha_pos
  have hden : triboAlpha + 1 + triboAlpha ^ 2 ≠ 0 := by positivity
  rw [Fin.sum_univ_three]
  change (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha +
      (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1 +
      (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2 = 1
  field_simp

private lemma x₀EEE_li : LinearIndependent ℚ x₀EEE := by
  have hden : (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (by linarith [triboAlpha_pos, sq_nonneg triboAlpha])
  exact linearIndependent_smul_ne hden linearIndependent_tribo_basis

private lemma fareyMatrix0_mulVec_x₀EEE :
    fareyMatrix0 *ᵥ x₀EEE = triboAlpha • x₀EEE := by
  have hα := triboAlpha_cube
  ext i
  simp only [x₀EEE, Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Fin.sum_univ_three,
    fareyMatrix0_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change (0 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha) +
        0 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1) +
        1 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2)) =
      triboAlpha * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha)
    ring
  · change (1 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha) +
        0 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1) +
        0 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2)) =
      triboAlpha * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1)
    ring
  · rw [← sub_eq_zero]
    have hsum : (0 : ℝ) * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha) +
          1 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1) +
          1 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2) -
        triboAlpha * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2) = 0 := by
      calc
        (0 : ℝ) * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha) +
            1 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * 1) +
            1 * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2) -
          triboAlpha * ((triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * triboAlpha ^ 2)
          = (triboAlpha + 1 + triboAlpha ^ 2)⁻¹ * (1 + triboAlpha ^ 2 - triboAlpha ^ 3) := by ring
        _ = 0 := by rw [hα]; ring
    exact hsum

private lemma leftEig_dot_fareyMatrix0 (v : Fin 3 → ℝ) :
    (![(1 : ℝ), triboAlpha, triboAlpha ^ 2]) ⬝ᵥ (fareyMatrix0 *ᵥ v) =
      triboAlpha * ((![(1 : ℝ), triboAlpha, triboAlpha ^ 2]) ⬝ᵥ v) := by
  have hα := triboAlpha_cube
  simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Fin.sum_univ_three,
    fareyMatrix0_apply]
  have hsum : (1 : ℝ) * (0 * v 0 + 0 * v 1 + 1 * v 2) +
        triboAlpha * (1 * v 0 + 0 * v 1 + 0 * v 2) +
        triboAlpha ^ 2 * (0 * v 0 + 1 * v 1 + 1 * v 2) =
      triboAlpha * (1 * v 0 + triboAlpha * v 1 + triboAlpha ^ 2 * v 2) := by
    linear_combination -v 2 * hα
  exact hsum

private lemma fareyMatrix0_pow4 :
    fareyMatrix0 ^ 4 = !![(1 : ℝ), 1, 2; 1, 1, 1; 1, 2, 3] := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma ratio_oscillation_step (v : Fin 3 → ℝ) :
    let A := fareyMatrix0 ^ 4
    let xMin := Finset.univ.inf' Finset.univ_nonempty x₀EEE
    let ε := xMin / triboAlpha ^ 4
    let rmin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v j / x₀EEE j)
    let rmax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v j / x₀EEE j)
    let v' := (triboAlpha ^ 4)⁻¹ • (A *ᵥ v)
    let rmin' := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v' j / x₀EEE j)
    let rmax' := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v' j / x₀EEE j)
    rmin + ε * (rmax - rmin) ≤ rmin' ∧ rmax' ≤ rmax - ε * (rmax - rmin) := by
  intro A xMin ε rmin rmax v' rmin' rmax'
  have ha := triboAlpha_pos
  have ha4 : 0 < triboAlpha ^ 4 := pow_pos ha 4
  have hxMin_pos : 0 < xMin := (Finset.lt_inf'_iff _).2 fun j _ ↦ x₀EEE_pos j
  have hA_ge : ∀ i j : Fin 3, 1 ≤ A i j := fun i j ↦ by
    change 1 ≤ (fareyMatrix0 ^ 4) i j
    rw [fareyMatrix0_pow4]
    fin_cases i <;> fin_cases j <;> norm_num
  have hA_eig : A *ᵥ x₀EEE = (triboAlpha ^ 4) • x₀EEE := by
    change fareyMatrix0 ^ 4 *ᵥ x₀EEE = (triboAlpha ^ 4) • x₀EEE
    have hstep : ∀ k : ℕ, fareyMatrix0 ^ k *ᵥ x₀EEE = (triboAlpha ^ k) • x₀EEE := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, fareyMatrix0_mulVec_x₀EEE, Matrix.mulVec_smul, ih,
          smul_smul, ← pow_succ']
    exact hstep 4
  have hle_max : ∀ j, v j ≤ rmax * x₀EEE j := fun j ↦
    (div_le_iff₀ (x₀EEE_pos j)).1 (Finset.le_sup' (fun k ↦ v k / x₀EEE k) (Finset.mem_univ j))
  have hmin_le : ∀ j, rmin * x₀EEE j ≤ v j := fun j ↦
    (le_div_iff₀ (x₀EEE_pos j)).1 (Finset.inf'_le (fun k ↦ v k / x₀EEE k) (Finset.mem_univ j))
  have hgap : 0 ≤ rmax - rmin :=
    sub_nonneg.2
      ((Finset.inf'_le (fun j ↦ v j / x₀EEE j) (Finset.mem_univ 0)).trans
        (Finset.le_sup' (fun j ↦ v j / x₀EEE j) (Finset.mem_univ 0)))
  have hx_le1 : ∀ i, x₀EEE i ≤ 1 := fun i ↦
    x₀EEE_mem_projectiveTriangle.2 ▸
      Finset.single_le_sum (fun j _ ↦ (x₀EEE_pos j).le) (Finset.mem_univ i)
  obtain ⟨j₁, _, hj₁⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ v j / x₀EEE j)
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ v j / x₀EEE j)
  have hv₁ : v j₁ = rmax * x₀EEE j₁ := (div_eq_iff (x₀EEE_pos j₁).ne').1 hj₁.symm
  have hv₀ : v j₀ = rmin * x₀EEE j₀ := (div_eq_iff (x₀EEE_pos j₀).ne').1 hj₀.symm
  refine ⟨Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_,
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_⟩
  · have hsum_x : ∑ j : Fin 3, A i j * x₀EEE j = triboAlpha ^ 4 * x₀EEE i := by
      simpa [Matrix.mulVec_apply, Matrix.row_apply, dotProduct] using congrArg (· i) hA_eig
    have hlow : rmin * (triboAlpha ^ 4 * x₀EEE i) + A i j₁ * x₀EEE j₁ * (rmax - rmin) ≤
        (A *ᵥ v) i := by
      rw [Matrix.mulVec_apply, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      have hterm : ∑ j ∈ Finset.univ.erase j₁, A i j * (rmin * x₀EEE j) ≤
          ∑ j ∈ Finset.univ.erase j₁, A i j * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmin_le j)
          (le_trans zero_le_one (hA_ge i j))
      have hsum_er : ∑ j ∈ Finset.univ.erase j₁, A i j * (rmin * x₀EEE j) =
          rmin * (triboAlpha ^ 4 * x₀EEE i) - rmin * (A i j₁ * x₀EEE j₁) := by
        have hpart : ∑ j ∈ Finset.univ.erase j₁, A i j * x₀EEE j =
            triboAlpha ^ 4 * x₀EEE i - A i j₁ * x₀EEE j₁ := by
          rw [← hsum_x, eq_sub_iff_add_eq', Finset.add_sum_erase (Finset.univ)
            (fun j ↦ A i j * x₀EEE j) (Finset.mem_univ j₁)]
        calc ∑ j ∈ Finset.univ.erase j₁, A i j * (rmin * x₀EEE j)
            = rmin * ∑ j ∈ Finset.univ.erase j₁, A i j * x₀EEE j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = rmin * (triboAlpha ^ 4 * x₀EEE i) - rmin * (A i j₁ * x₀EEE j₁) := by rw [hpart]; ring
      change rmin * (triboAlpha ^ 4 * x₀EEE i) + A i j₁ * x₀EEE j₁ * (rmax - rmin) ≤
          A i j₁ * v j₁ + ∑ x ∈ Finset.univ.erase j₁, A i x * v x
      rw [hv₁]; linarith
    have heps : ε * (triboAlpha ^ 4 * x₀EEE i) ≤ A i j₁ * x₀EEE j₁ := by
      have h1 : xMin ≤ x₀EEE j₁ := Finset.inf'_le x₀EEE (Finset.mem_univ j₁)
      have h2 : ε * (triboAlpha ^ 4 * x₀EEE i) ≤ xMin := by
        dsimp only [ε]; rw [← mul_assoc, div_mul_cancel₀ _ ha4.ne']
        exact mul_le_of_le_one_right hxMin_pos.le (hx_le1 i)
      exact le_trans h2 (le_trans h1 (le_mul_of_one_le_left (x₀EEE_pos j₁).le (hA_ge i j₁)))
    have hlow2 : (rmin + ε * (rmax - rmin)) * (triboAlpha ^ 4 * x₀EEE i) ≤ (A *ᵥ v) i := by
      have := mul_le_mul_of_nonneg_right heps hgap
      linarith
    rw [le_div_iff₀ (x₀EEE_pos i)]
    change (rmin + ε * (rmax - rmin)) * x₀EEE i ≤ (triboAlpha ^ 4)⁻¹ * (A *ᵥ v) i
    rw [← div_eq_inv_mul, le_div_iff₀ ha4]
    linarith
  · have hsum_x : ∑ j : Fin 3, A i j * x₀EEE j = triboAlpha ^ 4 * x₀EEE i := by
      simpa [Matrix.mulVec_apply, Matrix.row_apply, dotProduct] using congrArg (· i) hA_eig
    have hhi : (A *ᵥ v) i ≤
        rmax * (triboAlpha ^ 4 * x₀EEE i) - A i j₀ * x₀EEE j₀ * (rmax - rmin) := by
      rw [Matrix.mulVec_apply, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hterm : ∑ j ∈ Finset.univ.erase j₀, A i j * v j ≤
          ∑ j ∈ Finset.univ.erase j₀, A i j * (rmax * x₀EEE j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_max j)
          (le_trans zero_le_one (hA_ge i j))
      have hsum_er : ∑ j ∈ Finset.univ.erase j₀, A i j * (rmax * x₀EEE j) =
          rmax * (triboAlpha ^ 4 * x₀EEE i) - rmax * (A i j₀ * x₀EEE j₀) := by
        have hpart : ∑ j ∈ Finset.univ.erase j₀, A i j * x₀EEE j =
            triboAlpha ^ 4 * x₀EEE i - A i j₀ * x₀EEE j₀ := by
          rw [← hsum_x, eq_sub_iff_add_eq', Finset.add_sum_erase Finset.univ
            (fun j ↦ A i j * x₀EEE j) (Finset.mem_univ j₀)]
        calc ∑ j ∈ Finset.univ.erase j₀, A i j * (rmax * x₀EEE j)
            = rmax * ∑ j ∈ Finset.univ.erase j₀, A i j * x₀EEE j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = rmax * (triboAlpha ^ 4 * x₀EEE i) - rmax * (A i j₀ * x₀EEE j₀) := by rw [hpart]; ring
      change A i j₀ * v j₀ + ∑ x ∈ Finset.univ.erase j₀, A i x * v x ≤
          rmax * (triboAlpha ^ 4 * x₀EEE i) - A i j₀ * x₀EEE j₀ * (rmax - rmin)
      rw [hv₀]; linarith
    have heps : ε * (triboAlpha ^ 4 * x₀EEE i) ≤ A i j₀ * x₀EEE j₀ := by
      have h1 : xMin ≤ x₀EEE j₀ := Finset.inf'_le x₀EEE (Finset.mem_univ j₀)
      have h2 : ε * (triboAlpha ^ 4 * x₀EEE i) ≤ xMin := by
        dsimp only [ε]; rw [← mul_assoc, div_mul_cancel₀ _ ha4.ne']
        exact mul_le_of_le_one_right hxMin_pos.le (hx_le1 i)
      exact le_trans h2 (le_trans h1 (le_mul_of_one_le_left (x₀EEE_pos j₀).le (hA_ge i j₀)))
    have hhi2 : (A *ᵥ v) i ≤ (rmax - ε * (rmax - rmin)) * (triboAlpha ^ 4 * x₀EEE i) := by
      have := mul_le_mul_of_nonneg_right heps hgap
      linarith
    rw [div_le_iff₀ (x₀EEE_pos i)]
    change (triboAlpha ^ 4)⁻¹ * (A *ᵥ v) i ≤ (rmax - ε * (rmax - rmin)) * x₀EEE i
    rw [← div_eq_inv_mul, div_le_iff₀ ha4]
    linarith

private lemma iInter_tripCylinderTriangle_const0_eq :
    (⋂ m : ℕ, tripCylinderTriangle 1 1 1 (List.infSlice (fun _ : ℕ ↦ (0 : Fin 2)) 0 m)) =
      {x₀EEE} := by
  have hslice : ∀ m : ℕ, List.infSlice (fun _ : ℕ ↦ (0 : Fin 2)) 0 m = List.replicate m 0 := by
    intro m; induction m with
    | zero => exact List.infSlice_zero_right _ 0
    | succ m ih => rw [List.infSlice_succ, ih, List.replicate_succ']
  have hcmat : ∀ m : ℕ, tripCylinderMatrix 1 1 1 (List.replicate m 0) = fareyMatrix0 ^ m := by
    intro m; induction m with
    | zero => exact tripCylinderMatrix_nil 1 1 1
    | succ m ih =>
      rw [List.replicate_succ, show (0 : Fin 2) :: List.replicate m 0 = [0] ++ List.replicate m 0
        from rfl, tripCylinderMatrix_append, ih, tripCylinderMatrix_def, List.map_singleton,
        List.prod_singleton, tripMatrix_zero, tripMatrix0_def, permMatrix_one, Matrix.one_mul,
        Matrix.mul_one, pow_succ']
  have hmem : x₀EEE ∈
      ⋂ m : ℕ, tripCylinderTriangle 1 1 1 (List.infSlice (fun _ : ℕ ↦ (0 : Fin 2)) 0 m) := by
    rw [Set.mem_iInter]; intro m; rw [hslice m, mem_tripCylinderTriangle_iff,
      mem_tripCylinderCone_iff, mem_coneOfMatrix_iff, hcmat m]
    refine ⟨⟨(triboAlpha ^ m)⁻¹ • x₀EEE, fun j ↦
      mul_nonneg (inv_nonneg.mpr (pow_nonneg triboAlpha_pos.le m)) (x₀EEE_pos j).le, ?_⟩,
      x₀EEE_mem_projectiveTriangle⟩
    have hpow : fareyMatrix0 ^ m *ᵥ x₀EEE = (triboAlpha ^ m) • x₀EEE := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, fareyMatrix0_mulVec_x₀EEE, Matrix.mulVec_smul, ih,
          smul_smul, ← pow_succ']
    rw [Matrix.mulVec_smul, hpow, smul_smul, inv_mul_cancel₀ (pow_ne_zero m triboAlpha_pos.ne'),
      one_smul]
  refine Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr hmem)
  rw [Set.mem_iInter] at hy
  have hy_tri : y ∈ projectiveTriangle := by
    have h0 := hy 0; rw [mem_tripCylinderTriangle_iff] at h0; exact h0.2
  let xMin := Finset.univ.inf' Finset.univ_nonempty x₀EEE
  let ε := xMin / triboAlpha ^ 4
  have ha4 : 0 < triboAlpha ^ 4 := pow_pos triboAlpha_pos 4
  have hxMin_pos : 0 < xMin := (Finset.lt_inf'_iff _).2 fun j _ ↦ x₀EEE_pos j
  have h3eps : 3 * ε ≤ 1 := by
    have hsum_x : ∑ j : Fin 3, (fareyMatrix0 ^ 4) 0 j * x₀EEE j = triboAlpha ^ 4 * x₀EEE 0 := by
      have hstep : fareyMatrix0 ^ 4 *ᵥ x₀EEE = (triboAlpha ^ 4) • x₀EEE := by
        have hpow : ∀ k : ℕ, fareyMatrix0 ^ k *ᵥ x₀EEE = (triboAlpha ^ k) • x₀EEE := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, ← Matrix.mulVec_mulVec, fareyMatrix0_mulVec_x₀EEE, Matrix.mulVec_smul,
              ih, smul_smul, ← pow_succ']
        exact hpow 4
      simpa [Matrix.mulVec_apply, dotProduct] using congrArg (· 0) hstep
    have hle_sum : 3 * xMin ≤ triboAlpha ^ 4 * x₀EEE 0 := by
      have hA_ge : ∀ j : Fin 3, 1 ≤ (fareyMatrix0 ^ 4) 0 j := fun j ↦ by
        rw [fareyMatrix0_pow4]; fin_cases j <;> norm_num
      have hterm : ∀ j : Fin 3, xMin ≤ (fareyMatrix0 ^ 4) 0 j * x₀EEE j := fun j ↦
        le_trans (Finset.inf'_le x₀EEE (Finset.mem_univ j))
          (le_mul_of_one_le_left (x₀EEE_pos j).le (hA_ge j))
      calc 3 * xMin = ∑ _j : Fin 3, xMin := by simp
        _ ≤ ∑ j : Fin 3, (fareyMatrix0 ^ 4) 0 j * x₀EEE j := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = triboAlpha ^ 4 * x₀EEE 0 := hsum_x
    have hx0_le1 : x₀EEE 0 ≤ 1 :=
      x₀EEE_mem_projectiveTriangle.2 ▸
        Finset.single_le_sum (fun j _ ↦ (x₀EEE_pos j).le) (Finset.mem_univ 0)
    have h3 : 3 * xMin ≤ triboAlpha ^ 4 := le_trans hle_sum (mul_le_of_le_one_right ha4.le hx0_le1)
    dsimp only [ε]; rw [← mul_div_assoc, div_le_one ha4]; exact h3
  have heps_pos : 0 < ε := div_pos hxMin_pos ha4
  have h1m2 : 0 ≤ 1 - 2 * ε ∧ 1 - 2 * ε < 1 := ⟨by linarith, by linarith⟩
  have hbound : ∀ k : ℕ, ∀ i : Fin 3,
      |y i / x₀EEE i - 1| ≤ triboAlpha ^ 2 / xMin * (1 - 2 * ε) ^ k := by
    intro k i
    have hyk := hy (4 * k)
    rw [hslice, mem_tripCylinderTriangle_iff, mem_tripCylinderCone_iff,
      mem_coneOfMatrix_iff, hcmat (4 * k)] at hyk
    rcases hyk.1 with ⟨a, ha_nn, ha_eq⟩
    have hs_pos : 0 < ∑ j : Fin 3, a j := by
      by_contra! hle
      have h0 : ∑ j : Fin 3, a j = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun j _ ↦ ha_nn j)
      have ha0 : a = 0 := funext fun j ↦ le_antisymm
        (le_of_le_of_eq (Finset.single_le_sum (fun r _ ↦ ha_nn r) (Finset.mem_univ j)) h0)
        (ha_nn j)
      have hy0 : y = 0 := by rw [ha_eq, ha0, Matrix.mulVec_zero]
      have hs1 := hy_tri.2; rw [hy0] at hs1; simp at hs1
    set s := ∑ j : Fin 3, a j
    let a₀ : Fin 3 → ℝ := s⁻¹ • a
    have ha₀_nn : ∀ j, 0 ≤ a₀ j := fun j ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (ha_nn j)
    have ha₀_sum : ∑ j : Fin 3, a₀ j = 1 := by
      simp only [a₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hs_pos.ne'
    let z : ℕ → (Fin 3 → ℝ) := fun r ↦
      ((triboAlpha ^ 4)⁻¹ ^ r) • ((fareyMatrix0 ^ 4) ^ r *ᵥ a₀)
    have hz_succ : ∀ r, z (r + 1) = (triboAlpha ^ 4)⁻¹ • ((fareyMatrix0 ^ 4) *ᵥ z r) := by
      intro r
      simp only [z, pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_smul]
    have hosc : ∀ r,
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z r j / x₀EEE j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z r j / x₀EEE j) ≤
          (1 - 2 * ε) ^ r * (1 / xMin) := by
      intro r; induction r with
      | zero =>
        rw [pow_zero, one_mul]
        have hz0 : z 0 = a₀ := by simp [z]
        have hmin0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z 0 j / x₀EEE j) :=
          Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
            div_nonneg (hz0 ▸ ha₀_nn j) (x₀EEE_pos j).le
        have hmax0 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z 0 j / x₀EEE j) ≤ 1 / xMin :=
          Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
            have ha₀_le1 : a₀ j ≤ 1 :=
              ha₀_sum ▸ Finset.single_le_sum (fun m _ ↦ ha₀_nn m) (Finset.mem_univ j)
            rw [hz0]
            exact div_le_div₀ zero_le_one ha₀_le1 hxMin_pos
              (Finset.inf'_le x₀EEE (Finset.mem_univ j))
        linarith
      | succ r ih =>
        have hstep := ratio_oscillation_step (z r)
        dsimp only at hstep
        rw [← hz_succ r] at hstep
        have hdiff : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z (r + 1) j / x₀EEE j) -
            Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z (r + 1) j / x₀EEE j) ≤
            (1 - 2 * ε) *
              (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z r j / x₀EEE j) -
               Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z r j / x₀EEE j)) := by
          linarith [hstep.1, hstep.2]
        calc Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z (r + 1) j / x₀EEE j) -
              Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z (r + 1) j / x₀EEE j)
            ≤ (1 - 2 * ε) *
                (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z r j / x₀EEE j) -
                 Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z r j / x₀EEE j)) := hdiff
          _ ≤ (1 - 2 * ε) * ((1 - 2 * ε) ^ r * (1 / xMin)) :=
              mul_le_mul_of_nonneg_left ih h1m2.1
          _ = (1 - 2 * ε) ^ (r + 1) * (1 / xMin) := by rw [pow_succ']; ring
    let u : Fin 3 → ℝ := ![1, triboAlpha, triboAlpha ^ 2]
    have hu_dot : ∀ r, u ⬝ᵥ z r = u ⬝ᵥ a₀ := fun r ↦ by
      induction r with
      | zero => simp [z]
      | succ r ih =>
        have hF4 : ∀ v : Fin 3 → ℝ, u ⬝ᵥ ((fareyMatrix0 ^ 4) *ᵥ v) =
            triboAlpha ^ 4 * (u ⬝ᵥ v) := fun v ↦ by
          have hFk : ∀ t : ℕ, u ⬝ᵥ (fareyMatrix0 ^ t *ᵥ v) = triboAlpha ^ t * (u ⬝ᵥ v) := by
            intro t; induction t with
            | zero => simp
            | succ t iht =>
              rw [pow_succ', ← Matrix.mulVec_mulVec, leftEig_dot_fareyMatrix0, iht, pow_succ']; ring
          exact hFk 4
        rw [hz_succ, dotProduct_smul, hF4, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ ha4.ne', one_mul, ih]
    have hzk_nn : ∀ j, 0 ≤ z k j := fun j ↦ by
      have hmat_nn : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), (∀ r s, 0 ≤ M r s) →
          ∀ t, ∀ r s, 0 ≤ (M ^ t) r s := fun M hM t ↦ by
        induction t with
        | zero => intro r s; simp [Matrix.one_apply]; split_ifs <;> norm_num
        | succ t iht =>
          intro r s; rw [pow_succ', Matrix.mul_apply]
          exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hM r w) (iht w s)
      have hF0_nn : ∀ r s : Fin 3, 0 ≤ fareyMatrix0 r s := fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp
      have hA_nn : ∀ r s : Fin 3, 0 ≤ ((fareyMatrix0 ^ 4) ^ k) r s :=
        hmat_nn _ (hmat_nn _ hF0_nn 4) k
      simp only [z, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply, dotProduct]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ha4.le) k)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hA_nn j s) (ha₀_nn s))
    have hzk_sum : 1 / triboAlpha ^ 2 ≤ ∑ j : Fin 3, z k j := by
      have h1 : 1 ≤ u ⬝ᵥ a₀ := by
        rw [← ha₀_sum, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        have ha1 : 1 ≤ triboAlpha := triboAlpha_gt_one.le
        have ha2 : 1 ≤ triboAlpha ^ 2 := by nlinarith [triboAlpha_gt_one]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [ha₀_nn 0, ha₀_nn 1, ha₀_nn 2]
      have h2 : u ⬝ᵥ z k ≤ triboAlpha ^ 2 * ∑ j : Fin 3, z k j := by
        rw [dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        have ha1 : 1 ≤ triboAlpha := triboAlpha_gt_one.le
        have ha2 : 1 ≤ triboAlpha ^ 2 := by nlinarith [triboAlpha_gt_one]
        have ha12 : triboAlpha ≤ triboAlpha ^ 2 := by nlinarith [triboAlpha_gt_one]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hzk_nn 0, hzk_nn 1, hzk_nn 2, ha1, ha2, ha12]
      rw [hu_dot] at h2
      rw [div_le_iff₀ (pow_pos triboAlpha_pos 2)]
      linarith
    have hy_zk : y = (∑ j : Fin 3, z k j)⁻¹ • z k := by
      have hyz : y = (s * triboAlpha ^ (4 * k)) • z k := by
        have ha_smul : a = s • a₀ := by
          simp only [a₀, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        simp only [z, smul_smul]
        rw [ha_eq, ha_smul, Matrix.mulVec_smul, ← pow_mul,
          show s * triboAlpha ^ (4 * k) * ((triboAlpha ^ 4)⁻¹ ^ k) = s by
            rw [inv_pow, ← pow_mul, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero (4 * k) triboAlpha_pos.ne'), mul_one]]
      have hsum_y : ∑ j : Fin 3, y j = (s * triboAlpha ^ (4 * k)) * ∑ j : Fin 3, z k j := by
        rw [hyz]; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [hy_tri.2] at hsum_y
      have hfac : s * triboAlpha ^ (4 * k) = (∑ j : Fin 3, z k j)⁻¹ :=
        eq_inv_of_mul_eq_one_left hsum_y.symm
      rw [hyz, hfac]
    set sz := ∑ j : Fin 3, z k j
    have hsz_pos : 0 < sz := lt_of_lt_of_le (div_pos one_pos (pow_pos triboAlpha_pos 2)) hzk_sum
    have hy_osc :
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j / x₀EEE j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j / x₀EEE j) ≤
          triboAlpha ^ 2 / xMin * (1 - 2 * ε) ^ k := by
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j / x₀EEE j) =
          sz⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j) := by
        apply le_antisymm
        · exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
            rw [hy_zk, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ z k j / x₀EEE j) (Finset.mem_univ j))
              (inv_nonneg.mpr hsz_pos.le)
        · obtain ⟨j, _, hj⟩ :=
            Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j)
          rw [hj, ← mul_div_assoc]
          have hmem_j : (sz⁻¹ * z k j) / x₀EEE j = y j / x₀EEE j := by
            rw [hy_zk, Pi.smul_apply, smul_eq_mul]
          rw [hmem_j]
          exact Finset.le_sup' (fun r ↦ y r / x₀EEE r) (Finset.mem_univ j)
      have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j / x₀EEE j) =
          sz⁻¹ * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j) := by
        apply le_antisymm
        · obtain ⟨j, _, hj⟩ :=
            Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j)
          rw [hj, ← mul_div_assoc]
          have hmem_j : (sz⁻¹ * z k j) / x₀EEE j = y j / x₀EEE j := by
            rw [hy_zk, Pi.smul_apply, smul_eq_mul]
          rw [hmem_j]
          exact Finset.inf'_le (fun r ↦ y r / x₀EEE r) (Finset.mem_univ j)
        · exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
            rw [hy_zk, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (Finset.inf'_le (fun j ↦ z k j / x₀EEE j) (Finset.mem_univ j))
              (inv_nonneg.mpr hsz_pos.le)
      rw [hsup, hinf, ← mul_sub]
      have hsz_inv : sz⁻¹ ≤ triboAlpha ^ 2 := by
        rw [inv_le_comm₀ hsz_pos (pow_pos triboAlpha_pos 2), ← one_div]
        exact hzk_sum
      have hosc_k := hosc k
      have hosc_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j) -
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j) :=
        sub_nonneg.2
          ((Finset.inf'_le (fun j ↦ z k j / x₀EEE j) (Finset.mem_univ 0)).trans
            (Finset.le_sup' (fun j ↦ z k j / x₀EEE j) (Finset.mem_univ 0)))
      calc sz⁻¹ * (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j) -
            Finset.univ.inf' Finset.univ_nonempty (fun j ↦ z k j / x₀EEE j))
          ≤ triboAlpha ^ 2 * ((1 - 2 * ε) ^ k * (1 / xMin)) :=
            mul_le_mul hsz_inv hosc_k hosc_nn (pow_nonneg triboAlpha_pos.le 2)
        _ = triboAlpha ^ 2 / xMin * (1 - 2 * ε) ^ k := by ring
    have hrmin_le1 : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j / x₀EEE j) ≤ 1 := by
      by_contra! hgt
      have hy_gt : ∀ j : Fin 3, x₀EEE j < y j := fun j ↦ by
        have h1 : 1 * x₀EEE j < y j := (lt_div_iff₀ (x₀EEE_pos j)).1
          (lt_of_lt_of_le hgt (Finset.inf'_le (fun r ↦ y r / x₀EEE r) (Finset.mem_univ j)))
        simpa only [one_mul] using h1
      have hsum_gt : ∑ j : Fin 3, x₀EEE j < ∑ j : Fin 3, y j :=
        Finset.sum_lt_sum (fun j _ ↦ (hy_gt j).le) ⟨0, Finset.mem_univ 0, hy_gt 0⟩
      linarith [x₀EEE_mem_projectiveTriangle.2, hy_tri.2]
    have h1_le_rmax : 1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j / x₀EEE j) := by
      by_contra! hlt
      have hy_lt : ∀ j : Fin 3, y j < x₀EEE j := fun j ↦ by
        have h1 : y j < 1 * x₀EEE j := (div_lt_iff₀ (x₀EEE_pos j)).1
          (lt_of_le_of_lt (Finset.le_sup' (fun r ↦ y r / x₀EEE r) (Finset.mem_univ j)) hlt)
        simpa only [one_mul] using h1
      have hsum_lt : ∑ j : Fin 3, y j < ∑ j : Fin 3, x₀EEE j :=
        Finset.sum_lt_sum (fun j _ ↦ (hy_lt j).le) ⟨0, Finset.mem_univ 0, hy_lt 0⟩
      linarith [x₀EEE_mem_projectiveTriangle.2, hy_tri.2]
    have hri_ge := Finset.inf'_le (fun j ↦ y j / x₀EEE j) (Finset.mem_univ i)
    have hri_le := Finset.le_sup' (fun j ↦ y j / x₀EEE j) (Finset.mem_univ i)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  ext i
  have hlim : Filter.Tendsto (fun k : ℕ ↦ triboAlpha ^ 2 / xMin * (1 - 2 * ε) ^ k)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1m2.1 h1m2.2).const_mul (triboAlpha ^ 2 / xMin)
  have hzero : |y i / x₀EEE i - 1| = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun k ↦ hbound k i))
      (abs_nonneg _)
  have hdiv : y i / x₀EEE i = 1 := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  exact (div_eq_one_iff_eq (x₀EEE_pos i).ne').1 hdiv

private lemma substWord_prefix {σ : Substitution (Fin 3)} {v w : List (Fin 3)} (h : v <+: w) :
    substWord σ v <+: substWord σ w := by
  rcases h with ⟨t, rfl⟩
  exact ⟨substWord σ t, (substWord_append σ v t).symm⟩

private lemma length_substWord_ge_two_mul {σ : Substitution (Fin 3)}
    (hσ : ∀ c : Fin 3, 2 ≤ (σ c).length) (w : List (Fin 3)) :
    2 * w.length ≤ (substWord σ w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [substWord_cons, List.length_append, List.length_cons]
    have ha := hσ a; omega

private lemma exists_fixedPoint_tripSubst0 :
    ∃ u₀ : InfWord3, HasCodingSeq u₀ (fun _ : ℕ ↦ tripSubst 1 1 1 0) := by
  set σ₀ : Substitution (Fin 3) := tripSubst 1 1 1 0
  set τ : Substitution (Fin 3) := compSubst σ₀ (compSubst σ₀ σ₀)
  have hσ₀_ne : NonErasing σ₀ := tripSubst_nonErasing 1 1 1 0
  have hτ_val : ∀ a : Fin 3, τ a = match a with
      | 0 => [0, 2] | 1 => [1, 0, 2] | 2 => [2, 1, 0, 2] := by
    intro a; fin_cases a <;> decide
  have hτ_ne : NonErasing τ := fun a ↦ by fin_cases a <;> simp [hτ_val]
  have hτ_len : ∀ a : Fin 3, 2 ≤ (τ a).length := fun a ↦ by fin_cases a <;> simp [hτ_val]
  let approx : ℕ → List (Fin 3) := fun n ↦ iterSubst τ n 0
  have happrox_zero : approx 0 = [0] := rfl
  have happrox_succ : ∀ n, approx (n + 1) = substWord τ (approx n) := fun n ↦ by
    simp only [approx, iterSubst_succ, compSubst_apply]
  have happrox_step : ∀ n, approx n <+: approx (n + 1) := fun n ↦ by
    induction n with
    | zero => rw [happrox_zero, happrox_succ, happrox_zero, substWord_singleton, hτ_val 0]; simp
    | succ n ih => rw [happrox_succ, happrox_succ]; exact substWord_prefix ih
  have happrox_mono : ∀ {m n : ℕ}, m ≤ n → approx m <+: approx n := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step n _ ih => exact ih.trans (happrox_step n)
  have happrox_len : ∀ n : ℕ, n + 1 ≤ (approx n).length := fun n ↦ by
    induction n with
    | zero => simp [happrox_zero]
    | succ n ih =>
      rw [happrox_succ]
      have h2 := length_substWord_ge_two_mul hτ_len (approx n)
      omega
  let u₀ : InfWord3 := fun n ↦ (approx n)[n]'(by have := happrox_len n; omega)
  have hu₀_approx : ∀ m k (hk : k < (approx m).length), u₀ k = (approx m)[k]'hk := by
    intro m k hk
    by_cases hkm : k ≤ m
    · change (approx k)[k]'(by have := happrox_len k; omega) = (approx m)[k]'hk
      exact (happrox_mono hkm).getElem (by have := happrox_len k; omega)
    · have hmk : m ≤ k := by omega
      change (approx k)[k]'(by have := happrox_len k; omega) = (approx m)[k]'hk
      exact ((happrox_mono hmk).getElem hk).symm
  have hslice_eq : ∀ m : ℕ, List.infSlice u₀ 0 (approx m).length = approx m := fun m ↦ by
    apply List.ext_getElem
    · rw [List.length_infSlice]
    · intro k hk1 hk2
      rw [List.getElem_infSlice, Nat.zero_add]
      exact hu₀_approx m k hk2
  have hfix : substInfWord τ u₀ = u₀ := by
    funext n
    have hinf := infSlice_substInfWord_prefix hτ_ne u₀ (approx n).length
    rw [hslice_eq n, ← happrox_succ n] at hinf
    have hn_lt : n < (approx (n + 1)).length := by have := happrox_len (n + 1); omega
    have hn_l : n < (List.infSlice (substInfWord τ u₀) 0 (approx (n + 1)).length).length := by
      rw [List.length_infSlice]; exact hn_lt
    have hget := congrArg (fun l : List (Fin 3) ↦ l[n]?) hinf
    rw [List.getElem?_eq_getElem hn_l, List.getElem?_eq_getElem hn_lt, Option.some.injEq,
      List.getElem_infSlice, Nat.zero_add] at hget
    exact hget.trans (hu₀_approx (n + 1) n hn_lt).symm
  have hcomp_ne : NonErasing (compSubst σ₀ σ₀) := fun a ↦ by
    fin_cases a <;> decide
  let w : ℕ → InfWord3 := fun m ↦
    if m % 3 = 0 then u₀
    else if m % 3 = 1 then substInfWord (compSubst σ₀ σ₀) u₀
    else substInfWord σ₀ u₀
  refine ⟨u₀, fun _ ↦ hσ₀_ne, w, by simp [w], fun m ↦ ?_⟩
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm3 with h0 | h1 | h2
  · have h1' : (m + 1) % 3 = 1 := by omega
    simp only [w, h0, h1', ↓reduceIte, Nat.one_ne_zero]
    rw [← substInfWord_comp hσ₀_ne hcomp_ne u₀]
    exact hfix.symm
  · have h2' : (m + 1) % 3 = 2 := by omega
    simp only [w, h1, h2', ↓reduceIte, Nat.one_ne_zero,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    exact substInfWord_comp hσ₀_ne hσ₀_ne u₀
  · have h0' : (m + 1) % 3 = 0 := by omega
    simp only [w, h2, h0', ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]

/-- Unconditional non-vacuity witness for `th_main_eee` (`TriangleComplexity.lean`): constructs
an `(e, e, e)` Trip word `u` with coding sequence `fun _ ↦ 0` whose frequency vector `f = x₀EEE`
is `ℚ`-linearly independent, satisfying `2n + 1 ≤ p_u(n) ≤ 3n` for all `n ≥ 1`. -/
theorem witness_th_main_eee :
    ∃ (u : InfWord3) (i : ℕ → Fin 2) (f : Fin 3 → ℝ),
      HasCodingSeq u (fun m ↦ tripSubst 1 1 1 (i m)) ∧
      HasFreqVector u f ∧
      LinearIndependent ℚ f ∧
      (∀ n : ℕ, 1 ≤ n →
        2 * n + 1 ≤ factorComplexity (wordLanguage u) n ∧
          factorComplexity (wordLanguage u) n ≤ 3 * n ∧
          2 * n + 1 ≤ wordComplexity u n ∧
          wordComplexity u n ≤ 3 * n) := by
  obtain ⟨u₀, hu₀⟩ := exists_fixedPoint_tripSubst0
  have hfreq : HasFreqVector u₀ x₀EEE :=
    tendsto_freq_of_iInter_tripCylinderTriangle_eq_singleton
      iInter_tripCylinderTriangle_const0_eq hu₀
  exact ⟨u₀, fun _ ↦ 0, x₀EEE, hu₀, hfreq, x₀EEE_li,
    fun n hn ↦ th_main_eee hu₀ hfreq x₀EEE_li hn⟩

/-- Unconditional non-vacuity witness for `factorComplexity_eeeClass_bounds`
(`CassaigneDegenerate.lean`) at a non-identity triple `(perm12, perm12, perm12) ∈ eeeEquivTriples`.
-/
theorem witness_factorComplexity_eeeClass_bounds :
    ∃ (t : TripTriple) (x : Fin 3 → ℝ) (seq : ℕ → Fin 2),
      t ∈ eeeEquivTriples ∧ t ≠ (1, 1, 1) ∧
      x ∈ projectiveTriangle ∧ LinearIndependent ℚ x ∧ IsFareySeq t.1 t.2.1 t.2.2 x seq ∧
      (∀ n : ℕ, 1 ≤ n →
        let L := codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))
        2 * n + 1 ≤ factorComplexity L n ∧ factorComplexity L n ≤ 3 * n) := by
  let t : TripTriple := (perm12, perm12, perm12)
  have ht : t ∈ eeeEquivTriples := (mem_eeeEquivTriples_iff t).2 ⟨perm12, Or.inl (by decide)⟩
  have hne : t ≠ (1, 1, 1) := by decide
  let x := permMatrix perm12 *ᵥ x₀EEE
  have htri : x ∈ projectiveTriangle :=
    (permMatrix_mulVec_mem_projectiveTriangle_iff perm12 x₀EEE).2 x₀EEE_mem_projectiveTriangle
  have hli : LinearIndependent ℚ x := (linearIndependent_permMatrix_iff perm12 x₀EEE).2 x₀EEE_li
  have hseq : IsFareySeq t.1 t.2.1 t.2.2 x (fareySeq t.1 t.2.1 t.2.2 x) :=
    isFareySeq_fareySeq_of_linearIndependent t.1 t.2.1 t.2.2 htri hli
  exact ⟨t, x, fareySeq t.1 t.2.1 t.2.2 x, ht, hne, htri, hli, hseq,
    fun n hn ↦ factorComplexity_eeeClass_bounds ht htri hli hseq hn⟩

/-- Unconditional non-vacuity witness for `factorComplexity_cassaigneClass_eq`
(`CassaigneDegenerate.lean`) at `(perm23, 1, 1) ∈ cassaigneEquivTriples`. -/
theorem witness_factorComplexity_cassaigneClass_eq :
    ∃ (t : TripTriple) (x : Fin 3 → ℝ) (seq : ℕ → Fin 2),
      t ∈ cassaigneEquivTriples ∧ t ≠ (1, perm23, perm23) ∧
      x ∈ projectiveTriangle ∧ LinearIndependent ℚ x ∧ IsFareySeq t.1 t.2.1 t.2.2 x seq ∧
      (∀ n : ℕ,
        factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n =
          2 * n + 1) := by
  let t : TripTriple := (perm23, 1, 1)
  have ht : t ∈ cassaigneEquivTriples :=
    (mem_cassaigneEquivTriples_iff t).2 ⟨perm23, Or.inl (by decide)⟩
  have hne : t ≠ (1, perm23, perm23) := by decide
  have hseq : IsFareySeq t.1 t.2.1 t.2.2 x₀EEE (fareySeq t.1 t.2.1 t.2.2 x₀EEE) :=
    isFareySeq_fareySeq_of_linearIndependent t.1 t.2.1 t.2.2
      x₀EEE_mem_projectiveTriangle x₀EEE_li
  exact ⟨t, x₀EEE, fareySeq t.1 t.2.1 t.2.2 x₀EEE, ht, hne, x₀EEE_mem_projectiveTriangle,
    x₀EEE_li, hseq, fun n ↦ factorComplexity_cassaigneClass_eq ht
      x₀EEE_mem_projectiveTriangle x₀EEE_li hseq n⟩

/-- Unconditional non-vacuity witness for `factorComplexity_degenerate_eq`
(`CassaigneDegenerate.lean`). -/
theorem witness_factorComplexity_degenerate_eq :
    ∃ (t : TripTriple) (x : Fin 3 → ℝ) (seq : ℕ → Fin 2),
      t ∈ degenerateEquivTriples ∧
      x ∈ projectiveTriangle ∧ LinearIndependent ℚ x ∧ IsFareySeq t.1 t.2.1 t.2.2 x seq ∧
      (∀ n : ℕ,
        factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n =
          if n = 1 then 3 else n + 1) := by
  let t : TripTriple := (1, perm12, 1)
  have ht : t ∈ degenerateEquivTriples :=
    (mem_degenerateEquivTriples_iff t).2
      ⟨t, by rw [degenerateBaseTriples_def]; simp [t], TripEquiv.refl t⟩
  have hseq : IsFareySeq t.1 t.2.1 t.2.2 x₀EEE (fareySeq t.1 t.2.1 t.2.2 x₀EEE) :=
    isFareySeq_fareySeq_of_linearIndependent t.1 t.2.1 t.2.2
      x₀EEE_mem_projectiveTriangle x₀EEE_li
  exact ⟨t, x₀EEE, fareySeq t.1 t.2.1 t.2.2 x₀EEE, ht, x₀EEE_mem_projectiveTriangle, x₀EEE_li,
    hseq, fun n ↦ factorComplexity_degenerate_eq ht x₀EEE_mem_projectiveTriangle x₀EEE_li hseq n⟩

/-- Unconditional non-vacuity witness for `th_large_complexity_sharp`, `th_large_complexity`, and
`th_13_vs_31` (`LargeComplexity.lean`) at `(1, 1, perm12)`. -/
theorem witness_th_large_complexity_and_th_13_vs_31 :
    let t : TripTriple := (1, 1, perm12)
    (∀ i ∈ ({0, 1, 2, 3, 5, 12, 16} : Finset (Fin 21)), ¬ TripEquiv (tripRep21 i) t) ∧
    (∀ i ∈ ({0, 1, 2, 3, 5, 12, 16, 18} : Finset (Fin 21)), ¬ TripEquiv (tripRep21 i) t) ∧
    (∀ i ∈ ({1, 5, 12} : Finset (Fin 21)), ¬ TripEquiv (tripRep21 i) t) ∧
    (∃ seq : ℕ → Fin 2, ∃ n ≥ 1,
      3 * n < factorComplexity (codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))) n) ∧
    (∃ seq : ℕ → Fin 2, ∃ n ≥ 1,
      3 * n <
        factorComplexity (codingLanguage (fun m ↦ tripSubstAlt t.1 t.2.1 t.2.2 (seq m))) n) := by
  intro t
  have hnot : ∀ i : Fin 21, i ∈ ({0, 1, 2, 3, 5, 12, 16, 18} : Finset (Fin 21)) →
      ¬ TripEquiv (tripRep21 i) t := by
    intro i hi heq
    have ht6 : TripEquiv (tripRep21 6) t := by
      rw [show tripRep21 6 = t from by decide]
    have h6 : i = 6 := (existsUnique_tripRep21 t).unique heq ht6
    subst h6; simp at hi
  have hsub7 : ({0, 1, 2, 3, 5, 12, 16} : Finset (Fin 21)) ⊆ {0, 1, 2, 3, 5, 12, 16, 18} := by
    decide
  have hsub3 : ({1, 5, 12} : Finset (Fin 21)) ⊆ {0, 1, 2, 3, 5, 12, 16, 18} := by decide
  have h7 : ∀ i ∈ ({0, 1, 2, 3, 5, 12, 16} : Finset (Fin 21)), ¬ TripEquiv (tripRep21 i) t :=
    fun i hi ↦ hnot i (hsub7 hi)
  have h8 : ∀ i ∈ ({0, 1, 2, 3, 5, 12, 16, 18} : Finset (Fin 21)),
      ¬ TripEquiv (tripRep21 i) t := hnot
  have h3 : ∀ i ∈ ({1, 5, 12} : Finset (Fin 21)), ¬ TripEquiv (tripRep21 i) t :=
    fun i hi ↦ hnot i (hsub3 hi)
  exact ⟨h7, h8, h3, th_large_complexity_sharp 1 1 perm12 h7, th_13_vs_31 1 1 perm12 h3⟩

/-! ### 3. Section 9 Witnesses: `(e, 13, e)` Dynamics, Fibers, and Gauss Dichotomy -/

private lemma gaussMapE13E_orbit_li {p : Fin 3 → ℝ} (htri : p ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ p) (m : ℕ) :
    gaussMapE13E^[m] p ∈ projectiveTriangle ∧ LinearIndependent ℚ (gaussMapE13E^[m] p) := by
  induction m with
  | zero => exact ⟨htri, hli⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hpos := fun j ↦ pos_of_li_projectiveTriangle ih.1 ih.2 j
    refine ⟨gaussMapE13E_mem_projectiveTriangle ih.1 (hpos 2), ?_⟩
    set q := gaussMapE13E^[m] p
    set k := gaussIdxE13E q
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, -(k : ℚ); -1, 0, (k : ℚ) + 1; 0, 1, 0]
    let B : Matrix (Fin 3) (Fin 3) ℚ := !![(k : ℚ) + 1, (k : ℚ), 0; 0, 0, 1; 1, 1, 0]
    have hAB : A * B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    have hq_eq : gaussMapE13E q = (q 1 + q 2)⁻¹ • (A.map (Rat.cast : ℚ → ℝ) *ᵥ q) := by
      rw [gaussMapE13E_apply, gaussMapE13EPiece_apply]
      ext i; fin_cases i
      · simp [A, k, gaussIdxE13E_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
        ring
      · simp [A, k, gaussIdxE13E_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
        ring
      · simp [A, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [hq_eq]
    exact linearIndependent_smul_ne (inv_ne_zero (add_pos (hpos 1) (hpos 2)).ne')
      (linearIndependent_ratMat hAB ih.2)

private lemma gaussMapE13E_orbit_pos_of_li {p : Fin 3 → ℝ} (htri : p ∈ projectiveTriangle)
    (hli : LinearIndependent ℚ p) (m : ℕ) (j : Fin 3) : 0 < (gaussMapE13E^[m] p) j :=
  have h := gaussMapE13E_orbit_li htri hli m
  pos_of_li_projectiveTriangle h.1 h.2 j

private noncomputable def pBE13E : Fin 3 → ℝ :=
  (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ • ![1, triboAlpha ^ 2, triboAlpha]

private noncomputable def qBE13E : Fin 3 → ℝ :=
  (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ • ![1, 2 * triboAlpha ^ 2, triboAlpha]

private noncomputable def pAE13E : Fin 3 → ℝ :=
  (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ • ![1, triboAlpha, 1 + triboAlpha ^ 2]

private noncomputable def qAE13E : Fin 3 → ℝ :=
  (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ • ![1, triboAlpha, 2 + triboAlpha ^ 2]

private lemma pBE13E_mem : pBE13E ∈ regionB_E13E := by
  have ha := triboAlpha_gt_one
  have hap := triboAlpha_pos
  have hden : 0 < 1 + triboAlpha ^ 2 + triboAlpha := by positivity
  rw [mem_regionB_E13E_iff]
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [pBE13E, Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change 0 ≤ (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * 1; positivity
    · change 0 ≤ (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha ^ 2; positivity
    · change 0 ≤ (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha; positivity
  · rw [Fin.sum_univ_three]
    change (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * 1 +
        (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha ^ 2 +
        (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha = 1
    field_simp
  · change (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha ≤
      (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha ^ 2
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hden.le)

private lemma qBE13E_mem : qBE13E ∈ regionB_E13E := by
  have ha := triboAlpha_gt_one
  have hap := triboAlpha_pos
  have hden : 0 < 1 + 2 * triboAlpha ^ 2 + triboAlpha := by positivity
  rw [mem_regionB_E13E_iff]
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [qBE13E, Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change 0 ≤ (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * 1; positivity
    · change 0 ≤ (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * (2 * triboAlpha ^ 2); positivity
    · change 0 ≤ (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha; positivity
  · rw [Fin.sum_univ_three]
    change (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * 1 +
        (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * (2 * triboAlpha ^ 2) +
        (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha = 1
    field_simp
  · change (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * triboAlpha ≤
      (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ * (2 * triboAlpha ^ 2)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hden.le)

private lemma pAE13E_mem : pAE13E ∈ regionA_E13E := by
  have ha := triboAlpha_gt_one
  have hap := triboAlpha_pos
  have hden : 0 < 1 + triboAlpha + (1 + triboAlpha ^ 2) := by positivity
  rw [mem_regionA_E13E_iff]
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [pAE13E, Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change 0 ≤ (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * 1; positivity
    · change 0 ≤ (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * triboAlpha; positivity
    · change 0 ≤ (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * (1 + triboAlpha ^ 2); positivity
  · rw [Fin.sum_univ_three]
    change (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * 1 +
        (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * triboAlpha +
        (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * (1 + triboAlpha ^ 2) = 1
    field_simp
  · change (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * 1 +
        (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * triboAlpha ≤
      (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ * (1 + triboAlpha ^ 2)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hden.le)

private lemma qAE13E_mem : qAE13E ∈ regionA_E13E := by
  have ha := triboAlpha_gt_one
  have hap := triboAlpha_pos
  have hden : 0 < 1 + triboAlpha + (2 + triboAlpha ^ 2) := by positivity
  rw [mem_regionA_E13E_iff]
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [qAE13E, Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change 0 ≤ (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * 1; positivity
    · change 0 ≤ (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * triboAlpha; positivity
    · change 0 ≤ (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * (2 + triboAlpha ^ 2); positivity
  · rw [Fin.sum_univ_three]
    change (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * 1 +
        (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * triboAlpha +
        (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * (2 + triboAlpha ^ 2) = 1
    field_simp
  · change (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * 1 +
        (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * triboAlpha ≤
      (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ * (2 + triboAlpha ^ 2)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hden.le)

private lemma pBE13E_li : LinearIndependent ℚ pBE13E := by
  have ha := triboAlpha_pos
  have hM : ![(1 : ℝ), triboAlpha ^ 2, triboAlpha] =
      (!![(0 : ℚ), 1, 0; 0, 0, 1; 1, 0, 0].map (Rat.cast : ℚ → ℝ)) *ᵥ
        ![triboAlpha, 1, triboAlpha ^ 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  have hAB : (!![(0 : ℚ), 1, 0; 0, 0, 1; 1, 0, 0] *
      !![(0 : ℚ), 0, 1; 1, 0, 0; 0, 1, 0]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hden : (1 + triboAlpha ^ 2 + triboAlpha)⁻¹ ≠ 0 := by positivity
  rw [pBE13E, hM]
  exact linearIndependent_smul_ne hden (linearIndependent_ratMat hAB linearIndependent_tribo_basis)

private lemma qBE13E_li : LinearIndependent ℚ qBE13E := by
  have ha := triboAlpha_pos
  have hM : ![(1 : ℝ), 2 * triboAlpha ^ 2, triboAlpha] =
      (!![(0 : ℚ), 1, 0; 0, 0, 2; 1, 0, 0].map (Rat.cast : ℚ → ℝ)) *ᵥ
        ![triboAlpha, 1, triboAlpha ^ 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  have hAB : (!![(0 : ℚ), 1, 0; 0, 0, 2; 1, 0, 0] *
      !![(0 : ℚ), 0, 1; 1, 0, 0; 0, (1 / 2 : ℚ), 0]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hden : (1 + 2 * triboAlpha ^ 2 + triboAlpha)⁻¹ ≠ 0 := by positivity
  rw [qBE13E, hM]
  exact linearIndependent_smul_ne hden (linearIndependent_ratMat hAB linearIndependent_tribo_basis)

private lemma pAE13E_li : LinearIndependent ℚ pAE13E := by
  have ha := triboAlpha_pos
  have hM : ![(1 : ℝ), triboAlpha, 1 + triboAlpha ^ 2] =
      (!![(0 : ℚ), 1, 0; 1, 0, 0; 0, 1, 1].map (Rat.cast : ℚ → ℝ)) *ᵥ
        ![triboAlpha, 1, triboAlpha ^ 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  have hAB : (!![(0 : ℚ), 1, 0; 1, 0, 0; 0, 1, 1] *
      !![(0 : ℚ), 1, 0; 1, 0, 0; -1, 0, 1]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hden : (1 + triboAlpha + (1 + triboAlpha ^ 2))⁻¹ ≠ 0 := by positivity
  rw [pAE13E, hM]
  exact linearIndependent_smul_ne hden (linearIndependent_ratMat hAB linearIndependent_tribo_basis)

private lemma qAE13E_li : LinearIndependent ℚ qAE13E := by
  have ha := triboAlpha_pos
  have hM : ![(1 : ℝ), triboAlpha, 2 + triboAlpha ^ 2] =
      (!![(0 : ℚ), 1, 0; 1, 0, 0; 0, 2, 1].map (Rat.cast : ℚ → ℝ)) *ᵥ
        ![triboAlpha, 1, triboAlpha ^ 2] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  have hAB : (!![(0 : ℚ), 1, 0; 1, 0, 0; 0, 2, 1] *
      !![(0 : ℚ), 1, 0; 1, 0, 0; -2, 0, 1]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hden : (1 + triboAlpha + (2 + triboAlpha ^ 2))⁻¹ ≠ 0 := by positivity
  rw [qAE13E, hM]
  exact linearIndependent_smul_ne hden (linearIndependent_ratMat hAB linearIndependent_tribo_basis)

/-- Unconditional non-vacuity witness for `prop_e13e_R2_B` (`TripE13EDynamics.lean`) via the
`ℚ`-linearly independent point `pBE13E ∈ regionB_E13E`. -/
theorem witness_prop_e13e_R2_B :
    ∃ p : Fin 3 → ℝ, p ∈ regionB_E13E ∧ LinearIndependent ℚ p ∧
      (∀ m j, 0 < (gaussMapE13E^[m] p) j) ∧
      piB p ∈ Set.Ioo 0 1 ∧
      (∀ m, fMap^[m] (piB p) ∈ Set.Ioo 0 1) ∧
      (∀ m, piB (gaussMapE13E^[2 * m] p) = fMap^[m] (piB p)) ∧
      (∀ m, piA (gaussMapE13E^[2 * m + 1] p) = fMap^[m + 1] (piB p)) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m] p) = fCodingSeq (piB p) m) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m + 1] p) = 0) ∧
      HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m) = fCodingSeq (piB p) m) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m + 1) = 0) :=
  let hpos := gaussMapE13E_orbit_pos_of_li ((mem_regionB_E13E_iff _).1 pBE13E_mem).1 pBE13E_li
  ⟨pBE13E, pBE13E_mem, pBE13E_li, hpos, prop_e13e_R2_B pBE13E_mem hpos⟩

/-- Unconditional non-vacuity witness for `prop_e13e_R2_A` (`TripE13EDynamics.lean`) via the
`ℚ`-linearly independent point `pAE13E ∈ regionA_E13E`. -/
theorem witness_prop_e13e_R2_A :
    ∃ p : Fin 3 → ℝ, p ∈ regionA_E13E ∧ LinearIndependent ℚ p ∧
      (∀ m j, 0 < (gaussMapE13E^[m] p) j) ∧
      piA p ∈ Set.Ioo 0 1 ∧
      (∀ m, fMap^[m] (piA p) ∈ Set.Ioo 0 1) ∧
      (∀ m, piA (gaussMapE13E^[2 * m] p) = fMap^[m] (piA p)) ∧
      (∀ m, piB (gaussMapE13E^[2 * m + 1] p) = fMap^[m] (piA p)) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m] p) = 0) ∧
      (∀ m, gaussIdxE13E (gaussMapE13E^[2 * m + 1] p) = fCodingSeq (piA p) m) ∧
      HasInfinitelyManyZeros (fareySeq 1 perm13 1 p) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m) = 0) ∧
      (∀ m, gaussSeq (fareySeq 1 perm13 1 p) (2 * m + 1) = fCodingSeq (piA p) m) :=
  let hpos := gaussMapE13E_orbit_pos_of_li ((mem_regionA_E13E_iff _).1 pAE13E_mem).1 pAE13E_li
  ⟨pAE13E, pAE13E_mem, pAE13E_li, hpos, prop_e13e_R2_A pAE13E_mem hpos⟩

/-- Unconditional non-vacuity witness for `fareySeq_eq_of_piB_eq` (`TripE13EDynamics.lean`) using
distinct `ℚ`-linearly independent points `pBE13E ≠ qBE13E` on the same `π_B`-fiber in `B`. -/
theorem witness_fareySeq_eq_of_piB_eq :
    ∃ p q : Fin 3 → ℝ, p ≠ q ∧ p ∈ regionB_E13E ∧ q ∈ regionB_E13E ∧
      LinearIndependent ℚ p ∧ LinearIndependent ℚ q ∧
      (∀ m j, 0 < (gaussMapE13E^[m] p) j) ∧ (∀ m j, 0 < (gaussMapE13E^[m] q) j) ∧
      piB p = piB q ∧ fareySeq 1 perm13 1 p = fareySeq 1 perm13 1 q := by
  have hne : pBE13E ≠ qBE13E := by
    intro h
    have h0 := congrArg (· (0 : Fin 3)) h
    have ha := triboAlpha_pos
    simp only [pBE13E, qBE13E, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    have hinv := inv_inj.mp h0
    nlinarith
  have hpi : piB pBE13E = piB qBE13E := by
    have ha := triboAlpha_pos
    simp only [piB_apply, pBE13E, qBE13E, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val]
    field_simp
  have hposp := gaussMapE13E_orbit_pos_of_li ((mem_regionB_E13E_iff _).1 pBE13E_mem).1 pBE13E_li
  have hposq := gaussMapE13E_orbit_pos_of_li ((mem_regionB_E13E_iff _).1 qBE13E_mem).1 qBE13E_li
  exact ⟨pBE13E, qBE13E, hne, pBE13E_mem, qBE13E_mem, pBE13E_li, qBE13E_li, hposp, hposq, hpi,
    fareySeq_eq_of_piB_eq pBE13E_mem qBE13E_mem hposp hposq hpi⟩

/-- Unconditional non-vacuity witness for `fareySeq_eq_of_piA_eq` (`TripE13EDynamics.lean`) using
distinct `ℚ`-linearly independent points `pAE13E ≠ qAE13E` on the same `π_A`-fiber in `A`. -/
theorem witness_fareySeq_eq_of_piA_eq :
    ∃ p q : Fin 3 → ℝ, p ≠ q ∧ p ∈ regionA_E13E ∧ q ∈ regionA_E13E ∧
      LinearIndependent ℚ p ∧ LinearIndependent ℚ q ∧
      (∀ m j, 0 < (gaussMapE13E^[m] p) j) ∧ (∀ m j, 0 < (gaussMapE13E^[m] q) j) ∧
      piA p = piA q ∧ fareySeq 1 perm13 1 p = fareySeq 1 perm13 1 q := by
  have hne : pAE13E ≠ qAE13E := by
    intro h
    have h0 := congrArg (· (0 : Fin 3)) h
    simp only [pAE13E, qAE13E, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    have hinv := inv_inj.mp h0
    linarith
  have hpi : piA pAE13E = piA qAE13E := by
    have ha := triboAlpha_pos
    simp only [piA_apply, pAE13E, qAE13E, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
  have hposp := gaussMapE13E_orbit_pos_of_li ((mem_regionA_E13E_iff _).1 pAE13E_mem).1 pAE13E_li
  have hposq := gaussMapE13E_orbit_pos_of_li ((mem_regionA_E13E_iff _).1 qAE13E_mem).1 qAE13E_li
  exact ⟨pAE13E, qAE13E, hne, pAE13E_mem, qAE13E_mem, pAE13E_li, qAE13E_li, hposp, hposq, hpi,
    fareySeq_eq_of_piA_eq pAE13E_mem qAE13E_mem hposp hposq hpi⟩

/-- Unconditional non-vacuity witness for `conj_e13e_of_gauss` and `conj_e13e_of_tripEquiv`
(`TripE13EComplexity.lean`), witnessed along the Farey sequence of `pBE13E` at a non-identity
conjugate of `(e, 13, e)`. -/
theorem witness_conj_e13e_of_gauss_and_tripEquiv :
    ∃ (t : TripTriple) (seq : ℕ → Fin 2),
      t ≠ (1, perm13, 1) ∧
      TripEquiv (1, perm13, 1) t ∧
      (((∃ ρ : Equiv.Perm (Fin 3), t = tripConjugate ρ (1, perm13, 1)) ∧
          HasInfinitelyManyZeros seq) ∨
        ((∃ ρ : Equiv.Perm (Fin 3), t = tripConjugate ρ (tripTwin (1, perm13, 1))) ∧
          HasInfinitelyManyZeros (fun m ↦ 1 - seq m))) ∧
      (∀ ρ, t = tripConjugate ρ (1, perm13, 1) → HasInfinitelyManyZeros seq) ∧
      (∀ ρ, t = tripConjugate ρ (tripTwin (1, perm13, 1)) →
        HasInfinitelyManyZeros (fun m ↦ 1 - seq m)) ∧
      (let L := codingLanguage (fun m ↦ tripSubst t.1 t.2.1 t.2.2 (seq m))
      (∀ n : ℕ, factorComplexity L n = 2 * n + 1) ∨
      (∃ c : ℕ, ∀ n : ℕ, factorComplexity L n = min (2 * n + 1) (n + c)) ∨
      (∃ c₁ c₂ : ℕ, ∀ n : ℕ, factorComplexity L n = min (2 * n + 1) (min (n + c₁) c₂))) := by
  let t : TripTriple := tripConjugate perm12 (1, perm13, 1)
  let seq : ℕ → Fin 2 := fareySeq 1 perm13 1 pBE13E
  have ht_ne : t ≠ (1, perm13, 1) := by decide
  have ht_eq : TripEquiv (1, perm13, 1) t := tripEquiv_tripConjugate perm12 (1, perm13, 1)
  have hpos := gaussMapE13E_orbit_pos_of_li ((mem_regionB_E13E_iff _).1 pBE13E_mem).1 pBE13E_li
  have hzeros : HasInfinitelyManyZeros seq := (prop_e13e_R2_B pBE13E_mem hpos).2.2.2.2.2.2.1
  have hnot_twin : ∀ ρ : Equiv.Perm (Fin 3), t ≠ tripConjugate ρ (tripTwin (1, perm13, 1)) := by
    intro ρ h
    have h6 : ρ = 1 ∨ ρ = perm12 ∨ ρ = perm13 ∨ ρ = perm23 ∨ ρ = perm123 ∨ ρ = perm132 := by
      have hu : ({1, perm12, perm13, perm23, perm123, perm132} :
          Finset (Equiv.Perm (Fin 3))) = Finset.univ := by decide
      have hm : ρ ∈ ({1, perm12, perm13, perm23, perm123, perm132} :
          Finset (Equiv.Perm (Fin 3))) := by rw [hu]; exact Finset.mem_univ ρ
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  have hgauss : ((∃ ρ : Equiv.Perm (Fin 3), t = tripConjugate ρ (1, perm13, 1)) ∧
      HasInfinitelyManyZeros seq) ∨
    ((∃ ρ : Equiv.Perm (Fin 3), t = tripConjugate ρ (tripTwin (1, perm13, 1))) ∧
      HasInfinitelyManyZeros (fun m ↦ 1 - seq m)) := Or.inl ⟨⟨perm12, rfl⟩, hzeros⟩
  have hteq_hyps : (∀ ρ, t = tripConjugate ρ (1, perm13, 1) → HasInfinitelyManyZeros seq) ∧
      (∀ ρ, t = tripConjugate ρ (tripTwin (1, perm13, 1)) →
        HasInfinitelyManyZeros (fun m ↦ 1 - seq m)) :=
    ⟨fun _ _ ↦ hzeros, fun ρ h ↦ absurd h (hnot_twin ρ)⟩
  exact ⟨t, seq, ht_ne, ht_eq, hgauss, hteq_hyps.1, hteq_hyps.2, conj_e13e_of_gauss hgauss⟩

/-! ### 4. Section 10 Witness: `(e, 23, e)` Bispecial Extension Set Formula -/

/-- Unconditional non-vacuity witness for `biExtensions_ante_doubleGaussLang0E23E` (`TripE23E.lean`)
with non-zero parameters `jseq 0 = 1`, `kseq 0 = 1`, non-empty antecedent `v = [0]`, and non-empty
`biExtensions` set containing `(1, 0)`. -/
theorem witness_biExtensions_ante_doubleGaussLang0E23E :
    ∃ (jseq kseq : ℕ → ℕ) (v a b : Word3),
      jseq 0 ≠ 0 ∧ kseq 0 ≠ 0 ∧ v ≠ [] ∧
      (a = List.replicate (jseq 0) 0 ++ [2] ∨
        a = List.replicate (kseq 0) 1 ++ List.replicate (jseq 0) 0 ++ [2]) ∧
      (b = [] ∨ b = List.replicate (jseq 0) 0 ∨ b = List.replicate (kseq 0) 1) ∧
      (biExtensions (doubleGaussLang0E23E jseq kseq)
        (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b)).Nonempty ∧
      biExtensions (doubleGaussLang0E23E jseq kseq)
          (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) =
        {p : Fin 3 × Fin 3 | ∃ c d : Fin 3,
          (c, d) ∈ biExtensions (doubleGaussLangE23E jseq kseq 1) v ∧
          leftExtMapE23E (kseq 0) a c = some p.1 ∧
          rightExtMapE23E (jseq 0) (kseq 0) b d = some p.2} := by
  let jseq : ℕ → ℕ := fun _ ↦ 1
  let kseq : ℕ → ℕ := fun _ ↦ 1
  let v : Word3 := [0]
  let a : Word3 := [0, 2]
  let b : Word3 := [1]
  have ha : a = List.replicate (jseq 0) 0 ++ [2] ∨
      a = List.replicate (kseq 0) 1 ++ List.replicate (jseq 0) 0 ++ [2] := Or.inl rfl
  have hb : b = [] ∨ b = List.replicate (jseq 0) 0 ∨ b = List.replicate (kseq 0) 1 :=
    Or.inr (Or.inr rfl)
  have hmem : (1, 0) ∈ biExtensions (doubleGaussLang0E23E jseq kseq)
      (a ++ substWord (doubleGaussSubstE23E (jseq 0) (kseq 0)) v ++ b) := by
    rw [mem_biExtensions_iff, doubleGaussLang0E23E_def, mem_doubleGaussLangE23E_iff]
    refine ⟨2, 1, ?_⟩
    have hcod : codingSubst (fun r ↦ doubleGaussSubstE23E (jseq (0 + r)) (kseq (0 + r))) 2 1 =
        [1, 1, 0, 2, 1, 1, 0, 2, 0, 0, 2, 1, 0, 2] := by
      simp only [jseq, kseq, codingSubst_succ, codingSubst_zero, compSubst_apply,
        substWord_apply, doubleGaussSubstE23E_def]
      decide
    rw [hcod]
    refine ⟨[1, 1, 0, 2, 1], [2], ?_⟩
    simp only [v, a, b, substWord_apply, doubleGaussSubstE23E_def]
    decide
  exact ⟨jseq, kseq, v, a, b, by decide, by decide, by decide, ha, hb, ⟨(1, 0), hmem⟩,
    biExtensions_ante_doubleGaussLang0E23E jseq kseq ha hb⟩

end Papers.arxiv_2410_02032
