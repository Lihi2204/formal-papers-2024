module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.VertexCriteria

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Criteria Branch Dichotomy & Scenario A Classification

This module formalizes the reduction of the three squared conditions (Equations (40)–(42))
into Scenarios A and B (Equations (45)–(46)) and the complete solution of Scenario A
(Equations (47)–(48)) in Section 5 and Appendix B of Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v3`), under standard Lean axioms.

## Main declarations

- `squareCondition1_sin_eq_zero`, `squareCondition2_sin_eq_zero`, `squareCondition3_sin_eq_zero`,
  `vertexCriteria_branch_dichotomy`: reduction of Equations (40)–(42) to Scenarios A and B up to
  direction permutations.
- `IsVertexScenarioA`, `IsVertexScenarioB`: permutation-covariant definitions of the two branches
  (Equations (45)–(46)).
- `vertexScenarioA_classification`, `vertexCriteriaSystem_of_even_halfPi`: complete solution of
  Scenario A, proving $w_j \in \frac{\pi}{2}\mathbb{Z}$ with an even number congruent to
  $0 \pmod{\pi}$ and $A = \pm 1$ (Equations (45), (47)–(48)).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

private lemma cos_sq_sub_cos_sq (x y : ℂ) :
    Complex.cos x ^ 2 - Complex.cos y ^ 2 = -(Complex.sin (x - y) * Complex.sin (x + y)) := by
  rw [Complex.sin_sub, Complex.sin_add]
  have h1 : Complex.sin x ^ 2 + Complex.cos x ^ 2 = 1 := Complex.sin_sq_add_cos_sq x
  have h2 : Complex.sin y ^ 2 + Complex.cos y ^ 2 = 1 := Complex.sin_sq_add_cos_sq y
  linear_combination (Complex.cos y ^ 2) * h1 - (Complex.cos x ^ 2) * h2

private lemma cos_sq_eq_cos_sq_iff (x y : ℂ) :
    Complex.cos x ^ 2 = Complex.cos y ^ 2 ↔ Complex.sin (x - y) * Complex.sin (x + y) = 0 := by
  rw [← sub_eq_zero, cos_sq_sub_cos_sq, neg_eq_zero]

private lemma sin_two_mul_eq_zero_iff (z : ℂ) :
    Complex.sin (2 * z) = 0 ↔ ∃ k : ℤ, z = (k : ℂ) * (Real.pi / 2) := by
  rw [Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hdiv : z = (k : ℂ) * Real.pi / 2 := by linear_combination hk / 2
    rw [hdiv]; ring
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Equation (40) reduces to $\sin(2(w_1 + w_2))\sin(2(w_3 + w_4)) = 0$, i.e.
$w_1 + w_2 \equiv 0$ or $w_3 + w_4 \equiv 0 \pmod{\frac{\pi}{2}}$. -/
theorem squareCondition1_sin_eq_zero (w : Fin 4 → ℂ) :
    (Complex.cos (-w 0 - w 1 + w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 ↔
      Complex.sin (2 * (w 0 + w 1)) * Complex.sin (2 * (w 2 + w 3)) = 0) ∧
    (Complex.sin (2 * (w 0 + w 1)) * Complex.sin (2 * (w 2 + w 3)) = 0 ↔
      (∃ k : ℤ, w 0 + w 1 = (k : ℂ) * (Real.pi / 2)) ∨
        (∃ k : ℤ, w 2 + w 3 = (k : ℂ) * (Real.pi / 2))) := by
  refine ⟨?_, ?_⟩
  · rw [vertexPhaseA_def, cos_sq_eq_cos_sq_iff]
    have hsub : -w 0 - w 1 + w 2 + w 3 - (w 0 + w 1 + w 2 + w 3) = -(2 * (w 0 + w 1)) := by ring
    have hadd : -w 0 - w 1 + w 2 + w 3 + (w 0 + w 1 + w 2 + w 3) = 2 * (w 2 + w 3) := by ring
    rw [hsub, hadd, Complex.sin_neg, neg_mul, neg_eq_zero]
  · rw [mul_eq_zero, sin_two_mul_eq_zero_iff, sin_two_mul_eq_zero_iff]

/-- Equation (41) reduces to $\sin(2(w_1 + w_4))\sin(2(w_2 + w_3)) = 0$, i.e.
$w_1 + w_4 \equiv 0$ or $w_2 + w_3 \equiv 0 \pmod{\frac{\pi}{2}}$. -/
theorem squareCondition2_sin_eq_zero (w : Fin 4 → ℂ) :
    (Complex.cos (w 0 - w 1 - w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 ↔
      Complex.sin (2 * (w 0 + w 3)) * Complex.sin (2 * (w 1 + w 2)) = 0) ∧
    (Complex.sin (2 * (w 0 + w 3)) * Complex.sin (2 * (w 1 + w 2)) = 0 ↔
      (∃ k : ℤ, w 0 + w 3 = (k : ℂ) * (Real.pi / 2)) ∨
        (∃ k : ℤ, w 1 + w 2 = (k : ℂ) * (Real.pi / 2))) := by
  refine ⟨?_, ?_⟩
  · rw [vertexPhaseA_def, cos_sq_eq_cos_sq_iff]
    have hsub : w 0 - w 1 - w 2 + w 3 - (w 0 + w 1 + w 2 + w 3) = -(2 * (w 1 + w 2)) := by ring
    have hadd : w 0 - w 1 - w 2 + w 3 + (w 0 + w 1 + w 2 + w 3) = 2 * (w 0 + w 3) := by ring
    rw [hsub, hadd, Complex.sin_neg, neg_mul, mul_comm, neg_eq_zero]
  · rw [mul_eq_zero, sin_two_mul_eq_zero_iff, sin_two_mul_eq_zero_iff]

/-- Equation (42) reduces to $\sin(2(w_1 + w_3))\sin(2(w_2 + w_4)) = 0$, i.e.
$w_1 + w_3 \equiv 0$ or $w_2 + w_4 \equiv 0 \pmod{\frac{\pi}{2}}$. -/
theorem squareCondition3_sin_eq_zero (w : Fin 4 → ℂ) :
    (Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 = (vertexPhaseA w) ^ 2 ↔
      Complex.sin (2 * (w 0 + w 2)) * Complex.sin (2 * (w 1 + w 3)) = 0) ∧
    (Complex.sin (2 * (w 0 + w 2)) * Complex.sin (2 * (w 1 + w 3)) = 0 ↔
      (∃ k : ℤ, w 0 + w 2 = (k : ℂ) * (Real.pi / 2)) ∨
        (∃ k : ℤ, w 1 + w 3 = (k : ℂ) * (Real.pi / 2))) := by
  refine ⟨?_, ?_⟩
  · rw [vertexPhaseA_def, cos_sq_eq_cos_sq_iff]
    have hsub : w 0 - w 1 + w 2 - w 3 - (w 0 + w 1 + w 2 + w 3) = -(2 * (w 1 + w 3)) := by ring
    have hadd : w 0 - w 1 + w 2 - w 3 + (w 0 + w 1 + w 2 + w 3) = 2 * (w 0 + w 2) := by ring
    rw [hsub, hadd, Complex.sin_neg, neg_mul, mul_comm, neg_eq_zero]
  · rw [mul_eq_zero, sin_two_mul_eq_zero_iff, sin_two_mul_eq_zero_iff]

private lemma half_pi_sum_triple {a b c : ℂ} {k1 k2 k3 : ℤ}
    (hab : a + b = (k1 : ℂ) * (Real.pi / 2))
    (hac : a + c = (k2 : ℂ) * (Real.pi / 2))
    (hbc : b + c = (k3 : ℂ) * (Real.pi / 2)) :
    ∃ (w_base : ℂ) (m0 m1 m2 : ℤ),
      a = w_base + (m0 : ℂ) * (Real.pi / 2) ∧
      b = w_base + (m1 : ℂ) * (Real.pi / 2) ∧
      c = w_base + (m2 : ℂ) * (Real.pi / 2) ∧
      ((∃ k : ℤ, w_base = (k : ℂ) * (Real.pi / 2)) ∨
       (∃ k : ℤ, w_base = Real.pi / 4 + (k : ℂ) * (Real.pi / 2))) := by
  set n : ℤ := k1 + k2 - k3
  have h2a : 2 * a = (n : ℂ) * (Real.pi / 2) := by
    simp only [n, Int.cast_sub, Int.cast_add]
    linear_combination hab + hac - hbc
  rcases Int.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have ha : a = (q : ℂ) * (Real.pi / 2) := by
      have hq' : (n : ℂ) = 2 * (q : ℂ) := by exact_mod_cast (by omega : n = 2 * q)
      rw [hq'] at h2a; linear_combination h2a / 2
    refine ⟨(q : ℂ) * (Real.pi / 2), 0, k1 - 2 * q, k2 - 2 * q, ?_, ?_, ?_, Or.inl ⟨q, rfl⟩⟩
    · simp [ha]
    · push_cast; linear_combination hab - ha
    · push_cast; linear_combination hac - ha
  · have ha : a = Real.pi / 4 + (q : ℂ) * (Real.pi / 2) := by
      have hq' : (n : ℂ) = 2 * (q : ℂ) + 1 := by exact_mod_cast hq
      rw [hq'] at h2a
      have : 2 * a = 2 * (Real.pi / 4 + (q : ℂ) * (Real.pi / 2)) := by rw [h2a]; ring
      linear_combination this / 2
    refine ⟨Real.pi / 4 + (q : ℂ) * (Real.pi / 2), 0, k1 - (2 * q + 1), k2 - (2 * q + 1),
      ?_, ?_, ?_, Or.inr ⟨q, rfl⟩⟩
    · simp [ha]
    · push_cast; linear_combination hab - ha
    · push_cast; linear_combination hac - ha

/-- Scenario A branch of Equation (45): up to index permutation,
$-w_1 = w_2 = w_3 = w_4 \pmod{\pi/2}$. -/
def IsVertexScenarioA (w : Fin 4 → ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (w_base : ℂ) (m : Fin 4 → ℤ),
    w (σ 0) = -w_base + (m 0 : ℂ) * (Real.pi / 2) ∧
    w (σ 1) = w_base + (m 1 : ℂ) * (Real.pi / 2) ∧
    w (σ 2) = w_base + (m 2 : ℂ) * (Real.pi / 2) ∧
    w (σ 3) = w_base + (m 3 : ℂ) * (Real.pi / 2)

/-- Scenario B branch of Equation (46): up to index permutation, three weights equal
$w_{\mathrm{base}} \pmod{\pi/2}$ with $w_{\mathrm{base}} \equiv 0$ or $\frac{\pi}{4}
\pmod{\frac{\pi}{2}}$, while the fourth weight is free. -/
def IsVertexScenarioB (w : Fin 4 → ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (w_base : ℂ) (m0 m1 m2 : ℤ),
    w (σ 0) = w_base + (m0 : ℂ) * (Real.pi / 2) ∧
    w (σ 1) = w_base + (m1 : ℂ) * (Real.pi / 2) ∧
    w (σ 2) = w_base + (m2 : ℂ) * (Real.pi / 2) ∧
    ((∃ k : ℤ, w_base = (k : ℂ) * (Real.pi / 2)) ∨
     (∃ k : ℤ, w_base = Real.pi / 4 + (k : ℂ) * (Real.pi / 2)))

/-- Definitional expansion of `IsVertexScenarioA`. -/
lemma isVertexScenarioA_def (w : Fin 4 → ℂ) :
    IsVertexScenarioA w ↔
      ∃ (σ : Equiv.Perm (Fin 4)) (w_base : ℂ) (m : Fin 4 → ℤ),
        w (σ 0) = -w_base + (m 0 : ℂ) * (Real.pi / 2) ∧
        w (σ 1) = w_base + (m 1 : ℂ) * (Real.pi / 2) ∧
        w (σ 2) = w_base + (m 2 : ℂ) * (Real.pi / 2) ∧
        w (σ 3) = w_base + (m 3 : ℂ) * (Real.pi / 2) :=
  Iff.rfl

/-- Definitional expansion of `IsVertexScenarioB`. -/
lemma isVertexScenarioB_def (w : Fin 4 → ℂ) :
    IsVertexScenarioB w ↔
      ∃ (σ : Equiv.Perm (Fin 4)) (w_base : ℂ) (m0 m1 m2 : ℤ),
        w (σ 0) = w_base + (m0 : ℂ) * (Real.pi / 2) ∧
        w (σ 1) = w_base + (m1 : ℂ) * (Real.pi / 2) ∧
        w (σ 2) = w_base + (m2 : ℂ) * (Real.pi / 2) ∧
        ((∃ k : ℤ, w_base = (k : ℂ) * (Real.pi / 2)) ∨
         (∃ k : ℤ, w_base = Real.pi / 4 + (k : ℂ) * (Real.pi / 2))) :=
  Iff.rfl

/-- Dichotomy from the three squared conditions (Equations (40)–(42)) into Scenario A or
Scenario B modulo $\frac{\pi}{2}$ shifts and index permutation (Equations (45)–(46)). -/
theorem vertexCriteria_branch_dichotomy {w : Fin 4 → ℂ} (hCrit : VertexCriteriaSystem w) :
    IsVertexScenarioA w ∨ IsVertexScenarioB w := by
  rw [vertexCriteriaSystem_def] at hCrit
  obtain ⟨_, _, h21, h22, h23, _, _⟩ := hCrit
  have hd1 := ((squareCondition1_sin_eq_zero w).2).mp (((squareCondition1_sin_eq_zero w).1).mp h21)
  have hd2 := ((squareCondition2_sin_eq_zero w).2).mp (((squareCondition2_sin_eq_zero w).1).mp h22)
  have hd3 := ((squareCondition3_sin_eq_zero w).2).mp (((squareCondition3_sin_eq_zero w).1).mp h23)
  rcases hd1 with ⟨k1, h01⟩ | ⟨k1, h23'⟩
  · rcases hd2 with ⟨k2, h03⟩ | ⟨k2, h12⟩
    · rcases hd3 with ⟨k3, h02⟩ | ⟨k3, h13⟩
      · refine Or.inl ⟨Equiv.refl _, -w 0,
          fun j ↦ match j with | 0 => 0 | 1 => k1 | 2 => k3 | 3 => k2, ?_, ?_, ?_, ?_⟩
        · simp
        · simp only [Equiv.refl_apply]; linear_combination h01
        · simp only [Equiv.refl_apply]; linear_combination h02
        · simp only [Equiv.refl_apply]; linear_combination h03
      · obtain ⟨wb, m0, m1, m2, ha, hb, hc, hwb⟩ := half_pi_sum_triple h01 h03 h13
        exact Or.inr ⟨Equiv.swap 2 3, wb, m0, m1, m2, ha, hb, hc, hwb⟩
    · rcases hd3 with ⟨k3, h02⟩ | ⟨k3, h13⟩
      · obtain ⟨wb, m0, m1, m2, ha, hb, hc, hwb⟩ := half_pi_sum_triple h01 h02 h12
        exact Or.inr ⟨Equiv.refl _, wb, m0, m1, m2, ha, hb, hc, hwb⟩
      · refine Or.inl ⟨Equiv.swap 0 1, -w 1,
          fun j ↦ match j with | 0 => 0 | 1 => k1 | 2 => k2 | 3 => k3, ?_, ?_, ?_, ?_⟩
        · simp
        · simp only [Equiv.swap_apply_right]; linear_combination h01
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0)
            (by decide : (2 : Fin 4) ≠ 1)]
          linear_combination h12
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0)
            (by decide : (3 : Fin 4) ≠ 1)]
          linear_combination h13
  · rcases hd2 with ⟨k2, h03⟩ | ⟨k2, h12⟩
    · rcases hd3 with ⟨k3, h02⟩ | ⟨k3, h13⟩
      · obtain ⟨wb, m0, m1, m2, ha, hb, hc, hwb⟩ := half_pi_sum_triple h02 h03 h23'
        exact Or.inr ⟨Equiv.swap 1 3, wb, m0, m2, m1, ha, hc, hb, hwb⟩
      · refine Or.inl ⟨Equiv.swap 0 3, -w 3,
          fun j ↦ match j with | 0 => 0 | 1 => k3 | 2 => k1 | 3 => k2, ?_, ?_, ?_, ?_⟩
        · simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0)
            (by decide : (1 : Fin 4) ≠ 3)]
          linear_combination h13
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0)
            (by decide : (2 : Fin 4) ≠ 3)]
          linear_combination h23'
        · simp only [Equiv.swap_apply_right]; linear_combination h03
    · rcases hd3 with ⟨k3, h02⟩ | ⟨k3, h13⟩
      · refine Or.inl ⟨Equiv.swap 0 2, -w 2,
          fun j ↦ match j with | 0 => 0 | 1 => k2 | 2 => k3 | 3 => k1, ?_, ?_, ?_, ?_⟩
        · simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0)
            (by decide : (1 : Fin 4) ≠ 2)]
          linear_combination h12
        · simp only [Equiv.swap_apply_right]; linear_combination h02
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0)
            (by decide : (3 : Fin 4) ≠ 2)]
          linear_combination h23'
      · obtain ⟨wb, m0, m1, m2, ha, hb, hc, hwb⟩ := half_pi_sum_triple h12 h13 h23'
        exact Or.inr ⟨Equiv.swap 0 3, wb, m2, m0, m1, hc, ha, hb, hwb⟩

/-! ### Shared Trigonometric & Permutation Helpers -/

lemma cos_add_int_mul_pi (z : ℂ) (k : ℤ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + (((n : ℤ) + 1 : ℤ) : ℂ) * Real.pi =
        (z + ((n : ℤ) : ℂ) * Real.pi) + Real.pi := by push_cast; ring
    rw [h1, Complex.cos_add_pi, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
  | pred n ih =>
    have h1 : z + ((-n - 1 : ℤ) : ℂ) * Real.pi = (z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi := by
      push_cast; ring
    have h2 : Complex.cos ((z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi) =
        -Complex.cos (z + ((-n : ℤ) : ℂ) * Real.pi) := by
      have h := Complex.cos_add_pi (z + ((-n : ℤ) : ℂ) * Real.pi - Real.pi)
      simp only [sub_add_cancel] at h
      rw [h, neg_neg]
    rw [h1, h2, ih, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; norm_num; ring

private lemma cos_int_mul_half_pi_eq_zero_iff (n : ℤ) :
    Complex.cos ((n : ℂ) * (Real.pi / 2)) = 0 ↔ ¬Even n := by
  rcases Int.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq' : (n : ℂ) * (Real.pi / 2) = 0 + (q : ℂ) * Real.pi := by
      have : (n : ℂ) = 2 * (q : ℂ) := by exact_mod_cast (by omega : n = 2 * q)
      rw [this]; ring
    rw [hq', cos_add_int_mul_pi, Complex.cos_zero, mul_one]
    have hne : (-1 : ℂ) ^ q ≠ 0 := zpow_ne_zero q (by norm_num)
    exact ⟨fun h ↦ False.elim (hne h), fun h ↦ False.elim (h ⟨q, hq⟩)⟩
  · have hq' : (n : ℂ) * (Real.pi / 2) = Real.pi / 2 + (q : ℂ) * Real.pi := by
      have : (n : ℂ) = 2 * (q : ℂ) + 1 := by exact_mod_cast hq
      rw [this]; ring
    rw [hq', cos_add_int_mul_pi, Complex.cos_pi_div_two, mul_zero]
    simp [hq]

lemma neg_one_zpow_even {n : ℤ} (hn : Even n) : (-1 : ℂ) ^ n = 1 := by
  rcases hn with ⟨q, rfl⟩
  have h2 : (q + q : ℤ) = 2 * q := by omega
  rw [h2, zpow_mul]; norm_num

lemma neg_one_zpow_eq_one_or_neg_one (n : ℤ) :
    (-1 : ℂ) ^ n = 1 ∨ (-1 : ℂ) ^ n = -1 := by
  rcases Int.even_or_odd n with hn | ⟨q, rfl⟩
  · exact Or.inl (neg_one_zpow_even hn)
  · rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_one_zpow_even ⟨q, by omega⟩, zpow_one]
    norm_num

lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rcases neg_one_zpow_eq_one_or_neg_one k with hk | hk <;>
    rw [zpow_neg, hk] <;> norm_num

lemma vertexPhaseA_comp_perm (w : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    vertexPhaseA (w ∘ σ) = vertexPhaseA w := by
  rw [vertexPhaseA_def, vertexPhaseA_def]
  simp only [Function.comp_apply]
  rw [show w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) = ∑ j : Fin 4, w (σ j) by
      rw [Fin.sum_univ_four],
    Equiv.sum_comp σ w, Fin.sum_univ_four]

lemma vertexFourCosProd_comp_perm (w : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    Complex.cos (-w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3)) *
      Complex.cos (w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3)) *
      Complex.cos (w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3)) *
      Complex.cos (w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3)) =
    Complex.cos (-w 0 + w 1 + w 2 + w 3) *
      Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) *
      Complex.cos (w 0 + w 1 + w 2 - w 3) := by
  let S : ℂ := ∑ i : Fin 4, w i
  have hS : ∑ i : Fin 4, w (σ i) = S := Equiv.sum_comp σ w
  have hf (f : Fin 4 → ℂ) :
      Complex.cos (-f 0 + f 1 + f 2 + f 3) * Complex.cos (f 0 - f 1 + f 2 + f 3) *
        Complex.cos (f 0 + f 1 - f 2 + f 3) * Complex.cos (f 0 + f 1 + f 2 - f 3) =
      ∏ j : Fin 4, Complex.cos ((∑ i : Fin 4, f i) - 2 * f j) := by
    rw [Fin.prod_univ_four, Fin.sum_univ_four]
    congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;> congr 1 <;> ring
  have h1 := hf (w ∘ σ)
  simp only [Function.comp_apply] at h1
  rw [h1, hf w]
  change (∏ j : Fin 4, Complex.cos (∑ i : Fin 4, w (σ i) - 2 * w (σ j))) =
    ∏ j : Fin 4, Complex.cos (S - 2 * w j)
  rw [hS]
  exact Equiv.prod_comp σ (fun j ↦ Complex.cos (S - 2 * w j))

/-! ### Scenario A Complete Classification (Equations (45), (47)–(48)) -/

/-- **Complete Classification of Scenario A (Equations (45), (47)–(48))**:
Under `VertexCriteriaSystem w` and `IsVertexScenarioA w`:
1. For every Scenario A representation $(\sigma, w_{\mathrm{base}}, m)$, $M = m_0 + m_1 + m_2 + m_3$
   is even, $\cos(4 w_{\mathrm{base}}) = \cos^4(2 w_{\mathrm{base}})$ (Equation (48)),
   $\cos(4 w_{\mathrm{base}}) = 1$, and $w_{\mathrm{base}} \in \frac{\pi}{2}\mathbb{Z}$.
2. Every $w_j = n_j \frac{\pi}{2}$ ($n_j \in \mathbb{Z}$) with $n_0 + n_1 + n_2 + n_3$ even, so
   an even number of $(w_0, w_1, w_2, w_3)$ are congruent to $0 \pmod{\pi}$ while the rest are
   congruent to $\frac{\pi}{2} \pmod{\pi}$, and $A = \pm 1$. -/
theorem vertexScenarioA_classification {w : Fin 4 → ℂ}
    (hCrit : VertexCriteriaSystem w) (hScen : IsVertexScenarioA w) :
    (∀ (σ : Equiv.Perm (Fin 4)) (w_base : ℂ) (m : Fin 4 → ℤ),
      w (σ 0) = -w_base + (m 0 : ℂ) * (Real.pi / 2) →
      w (σ 1) = w_base + (m 1 : ℂ) * (Real.pi / 2) →
      w (σ 2) = w_base + (m 2 : ℂ) * (Real.pi / 2) →
      w (σ 3) = w_base + (m 3 : ℂ) * (Real.pi / 2) →
      Even (m 0 + m 1 + m 2 + m 3) ∧
      Complex.cos (4 * w_base) = Complex.cos (2 * w_base) ^ 4 ∧
      Complex.cos (4 * w_base) = 1 ∧
      ∃ k : ℤ, w_base = (k : ℂ) * (Real.pi / 2)) ∧
    (∃ n : Fin 4 → ℤ,
      (∀ j : Fin 4, w j = (n j : ℂ) * (Real.pi / 2)) ∧
      Even (n 0 + n 1 + n 2 + n 3) ∧
      Even (Finset.univ.filter fun j : Fin 4 ↦ Even (n j)).card ∧
      (vertexPhaseA w = 1 ∨ vertexPhaseA w = -1)) := by
  rw [vertexCriteriaSystem_def] at hCrit
  obtain ⟨hA, h20, _, _, _, _, _⟩ := hCrit
  have hpart1 :
      ∀ (σ : Equiv.Perm (Fin 4)) (w_base : ℂ) (m : Fin 4 → ℤ),
        w (σ 0) = -w_base + (m 0 : ℂ) * (Real.pi / 2) →
        w (σ 1) = w_base + (m 1 : ℂ) * (Real.pi / 2) →
        w (σ 2) = w_base + (m 2 : ℂ) * (Real.pi / 2) →
        w (σ 3) = w_base + (m 3 : ℂ) * (Real.pi / 2) →
        Even (m 0 + m 1 + m 2 + m 3) ∧
        Complex.cos (4 * w_base) = Complex.cos (2 * w_base) ^ 4 ∧
        Complex.cos (4 * w_base) = 1 ∧
        ∃ k : ℤ, w_base = (k : ℂ) * (Real.pi / 2) := by
    intro σ w_base m hw0 hw1 hw2 hw3
    set M : ℤ := m 0 + m 1 + m 2 + m 3
    have hsumA : w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) =
        2 * w_base + (M : ℂ) * (Real.pi / 2) := by
      simp only [M, Int.cast_add]; rw [hw0, hw1, hw2, hw3]; ring
    have ha0 : -w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) =
        4 * w_base + ((M - 2 * m 0 : ℤ) : ℂ) * (Real.pi / 2) := by
      simp only [M, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [hw0, hw1, hw2, hw3]; ring
    have ha1 : w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3) =
        ((M - 2 * m 1 : ℤ) : ℂ) * (Real.pi / 2) := by
      simp only [M, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [hw0, hw1, hw2, hw3]; ring
    have ha2 : w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3) =
        ((M - 2 * m 2 : ℤ) : ℂ) * (Real.pi / 2) := by
      simp only [M, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [hw0, hw1, hw2, hw3]; ring
    have ha3 : w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3) =
        ((M - 2 * m 3 : ℤ) : ℂ) * (Real.pi / 2) := by
      simp only [M, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      rw [hw0, hw1, hw2, hw3]; ring
    have hA' : vertexPhaseA (w ∘ σ) ≠ 0 := by rwa [vertexPhaseA_comp_perm]
    have h20' : Complex.cos (-w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3)) *
        Complex.cos (w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3)) *
        Complex.cos (w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3)) *
        Complex.cos (w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3)) = (vertexPhaseA (w ∘ σ)) ^ 4 := by
      rw [vertexFourCosProd_comp_perm, vertexPhaseA_comp_perm, h20]
    have hc1_ne : Complex.cos (((M - 2 * m 1 : ℤ) : ℂ) * (Real.pi / 2)) ≠ 0 := by
      intro hzero; apply pow_ne_zero 4 hA'; rw [← h20', ha1, hzero]; ring
    have hM_even : Even M := by
      have hev1 : Even (M - 2 * m 1) := by
        by_contra hodd; exact hc1_ne ((cos_int_mul_half_pi_eq_zero_iff _).mpr hodd)
      rcases hev1 with ⟨r, hr⟩; exact ⟨r + m 1, by omega⟩
    rcases hM_even with ⟨q, hq⟩
    have hqM : M = 2 * q := by omega
    have hcA : vertexPhaseA (w ∘ σ) = (-1 : ℂ) ^ q * Complex.cos (2 * w_base) := by
      rw [vertexPhaseA_def]
      change Complex.cos (w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3)) = _
      rw [hsumA]
      have harg : 2 * w_base + (M : ℂ) * (Real.pi / 2) = 2 * w_base + (q : ℂ) * Real.pi := by
        have : (M : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hqM
        rw [this]; ring
      rw [harg, cos_add_int_mul_pi]
    have hc0 : Complex.cos (-w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3)) =
        (-1 : ℂ) ^ (q - m 0) * Complex.cos (4 * w_base) := by
      rw [ha0]
      have harg : 4 * w_base + ((M - 2 * m 0 : ℤ) : ℂ) * (Real.pi / 2) =
          4 * w_base + ((q - m 0 : ℤ) : ℂ) * Real.pi := by
        have : ((M - 2 * m 0 : ℤ) : ℂ) = 2 * ((q - m 0 : ℤ) : ℂ) := by
          exact_mod_cast (by omega : M - 2 * m 0 = 2 * (q - m 0))
        rw [this]; ring
      rw [harg, cos_add_int_mul_pi]
    have hcm (j : Fin 4) :
        Complex.cos (((M - 2 * m j : ℤ) : ℂ) * (Real.pi / 2)) = (-1 : ℂ) ^ (q - m j) := by
      have harg : ((M - 2 * m j : ℤ) : ℂ) * (Real.pi / 2) =
          0 + ((q - m j : ℤ) : ℂ) * Real.pi := by
        have : ((M - 2 * m j : ℤ) : ℂ) = 2 * ((q - m j : ℤ) : ℂ) := by
          exact_mod_cast (by omega : M - 2 * m j = 2 * (q - m j))
        rw [this]; ring
      rw [harg, cos_add_int_mul_pi, Complex.cos_zero, mul_one]
    have hc1 : Complex.cos (w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3)) = (-1 : ℂ) ^ (q - m 1) := by
      rw [ha1]; exact hcm 1
    have hc2 : Complex.cos (w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3)) = (-1 : ℂ) ^ (q - m 2) := by
      rw [ha2]; exact hcm 2
    have hc3 : Complex.cos (w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3)) = (-1 : ℂ) ^ (q - m 3) := by
      rw [ha3]; exact hcm 3
    have hsign_prod : (-1 : ℂ) ^ (q - m 0) * (-1 : ℂ) ^ (q - m 1) *
        (-1 : ℂ) ^ (q - m 2) * (-1 : ℂ) ^ (q - m 3) = 1 := by
      have hne : (-1 : ℂ) ≠ 0 := by norm_num
      rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
      exact neg_one_zpow_even ⟨q, by omega⟩
    have hcos4 : Complex.cos (4 * w_base) = Complex.cos (2 * w_base) ^ 4 := by
      have hL : Complex.cos (-w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3)) *
          Complex.cos (w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3)) *
          Complex.cos (w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3)) *
          Complex.cos (w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3)) = Complex.cos (4 * w_base) := by
        rw [hc0, hc1, hc2, hc3]
        linear_combination Complex.cos (4 * w_base) * hsign_prod
      have hR : (vertexPhaseA (w ∘ σ)) ^ 4 = Complex.cos (2 * w_base) ^ 4 := by
        rw [hcA, mul_pow, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨2 * q, by omega⟩, one_mul]
      rw [← hL, ← hR, h20']
    have hcos4_one : Complex.cos (4 * w_base) = 1 := by
      have hdbl : Complex.cos (4 * w_base) = 2 * Complex.cos (2 * w_base) ^ 2 - 1 := by
        rw [show 4 * w_base = 2 * (2 * w_base) by ring, Complex.cos_two_mul]
      have hsq : (Complex.cos (2 * w_base) ^ 2 - 1) ^ 2 = 0 := by
        linear_combination hdbl - hcos4
      have hcsq1 : Complex.cos (2 * w_base) ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hdbl, hcsq1]; ring
    have hw_base : ∃ k : ℤ, w_base = (k : ℂ) * (Real.pi / 2) := by
      rw [Complex.cos_eq_one_iff] at hcos4_one
      obtain ⟨k, hk⟩ := hcos4_one
      refine ⟨k, ?_⟩
      have hdiv : w_base = (k : ℂ) * (2 * Real.pi) / 4 := by linear_combination -hk / 4
      rw [hdiv]; ring
    exact ⟨⟨q, hq⟩, hcos4, hcos4_one, hw_base⟩
  refine ⟨hpart1, ?_⟩
  obtain ⟨σ, w_base, m, hw0, hw1, hw2, hw3⟩ := hScen
  obtain ⟨hM_even, _, _, ⟨k, hk⟩⟩ := hpart1 σ w_base m hw0 hw1 hw2 hw3
  let n' : Fin 4 → ℤ := fun j ↦ if j = 0 then m 0 - k else m j + k
  let n : Fin 4 → ℤ := fun j ↦ n' (σ.symm j)
  have hwn' : ∀ i : Fin 4, w (σ i) = (n' i : ℂ) * (Real.pi / 2) := fun i ↦ by
    fin_cases i <;> simp [n', hw0, hw1, hw2, hw3, hk] <;> ring
  have hwn : ∀ j : Fin 4, w j = (n j : ℂ) * (Real.pi / 2) := fun j ↦ by
    simpa [n] using hwn' (σ.symm j)
  have hnsum_perm : n 0 + n 1 + n 2 + n 3 = n' 0 + n' 1 + n' 2 + n' 3 := by
    rw [← Fin.sum_univ_four n, ← Fin.sum_univ_four n']
    exact Equiv.sum_comp σ.symm n'
  have hnsum_even : Even (n 0 + n 1 + n 2 + n 3) := by
    rcases hM_even with ⟨q, hq⟩
    rw [hnsum_perm]
    refine ⟨q + k, ?_⟩
    simp only [n', ↓reduceIte, Fin.reduceEq]
    omega
  have hcard_even' : Even (Finset.univ.filter fun i : Fin 4 ↦ Even (n' i)).card := by
    have hsum_mod : (n' 0 + n' 1 + n' 2 + n' 3) % 2 = 0 :=
      Int.even_iff.mp (hnsum_perm ▸ hnsum_even)
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [huniv]
    by_cases h0 : n' 0 % 2 = 0 <;> by_cases h1 : n' 1 % 2 = 0 <;>
      by_cases h2 : n' 2 % 2 = 0 <;> by_cases h3 : n' 3 % 2 = 0
    all_goals
      first
      | exact absurd hsum_mod (by omega)
      | {
          have e0 : Even (n' 0) ↔ n' 0 % 2 = 0 := Int.even_iff
          have e1 : Even (n' 1) ↔ n' 1 % 2 = 0 := Int.even_iff
          have e2 : Even (n' 2) ↔ n' 2 % 2 = 0 := Int.even_iff
          have e3 : Even (n' 3) ↔ n' 3 % 2 = 0 := Int.even_iff
          simp only [Finset.filter_insert, Finset.filter_singleton, e0, e1, e2, e3,
            h0, h1, h2, h3, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
            Fin.reduceEq, or_self, not_false_eq_true, Finset.card_insert_of_notMem,
            Finset.card_singleton, Finset.card_empty]
          decide
        }
  have hcard_even : Even (Finset.univ.filter fun j : Fin 4 ↦ Even (n j)).card := by
    have hmap : (Finset.univ.filter fun j : Fin 4 ↦ Even (n j)) =
        (Finset.univ.filter fun i : Fin 4 ↦ Even (n' i)).map σ.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, n]
      exact ⟨fun h ↦ ⟨σ.symm j, h, σ.apply_symm_apply j⟩,
        fun ⟨i, hi, hij⟩ ↦ by simpa [← hij] using hi⟩
    rw [hmap, Finset.card_map]
    exact hcard_even'
  have hAval : vertexPhaseA w = 1 ∨ vertexPhaseA w = -1 := by
    rcases hnsum_even with ⟨r, hr⟩
    rw [vertexPhaseA_def, hwn 0, hwn 1, hwn 2, hwn 3]
    have harg : (n 0 : ℂ) * (Real.pi / 2) + (n 1 : ℂ) * (Real.pi / 2) +
        (n 2 : ℂ) * (Real.pi / 2) + (n 3 : ℂ) * (Real.pi / 2) = 0 + (r : ℂ) * Real.pi := by
      have : ((n 0 + n 1 + n 2 + n 3 : ℤ) : ℂ) = 2 * (r : ℂ) := by
        exact_mod_cast (by omega : n 0 + n 1 + n 2 + n 3 = 2 * r)
      push_cast at this
      calc
        (n 0 : ℂ) * (Real.pi / 2) + (n 1 : ℂ) * (Real.pi / 2) +
            (n 2 : ℂ) * (Real.pi / 2) + (n 3 : ℂ) * (Real.pi / 2)
          = ((n 0 : ℂ) + (n 1 : ℂ) + (n 2 : ℂ) + (n 3 : ℂ)) * (Real.pi / 2) := by ring
        _ = (2 * (r : ℂ)) * (Real.pi / 2) := by rw [this]
        _ = 0 + (r : ℂ) * Real.pi := by ring
    rw [harg, cos_add_int_mul_pi, Complex.cos_zero, mul_one]
    exact neg_one_zpow_eq_one_or_neg_one r
  exact ⟨n, hwn, hnsum_even, hcard_even, hAval⟩

/-- Sufficiency of Scenario A: whenever $w_j = n_j \frac{\pi}{2}$ ($n_j \in \mathbb{Z}$) with
$n_0 + n_1 + n_2 + n_3$ even, the system `VertexCriteriaSystem w` holds. -/
theorem vertexCriteriaSystem_of_even_halfPi {w : Fin 4 → ℂ} (n : Fin 4 → ℤ)
    (hw : ∀ j : Fin 4, w j = (n j : ℂ) * (Real.pi / 2))
    (heven : Even (n 0 + n 1 + n 2 + n 3)) :
    VertexCriteriaSystem w := by
  rcases heven with ⟨q, hq⟩
  have hcos_signed : ∀ (s0 s1 s2 s3 : ℤ) (r : ℤ),
      s0 * n 0 + s1 * n 1 + s2 * n 2 + s3 * n 3 = 2 * r →
      Complex.cos ((s0 : ℂ) * w 0 + (s1 : ℂ) * w 1 + (s2 : ℂ) * w 2 + (s3 : ℂ) * w 3) =
        (-1 : ℂ) ^ r := by
    intro s0 s1 s2 s3 r hr
    rw [hw 0, hw 1, hw 2, hw 3]
    have harg : (s0 : ℂ) * ((n 0 : ℂ) * (Real.pi / 2)) +
        (s1 : ℂ) * ((n 1 : ℂ) * (Real.pi / 2)) +
        (s2 : ℂ) * ((n 2 : ℂ) * (Real.pi / 2)) +
        (s3 : ℂ) * ((n 3 : ℂ) * (Real.pi / 2)) = 0 + (r : ℂ) * Real.pi := by
      have : ((s0 * n 0 + s1 * n 1 + s2 * n 2 + s3 * n 3 : ℤ) : ℂ) = 2 * (r : ℂ) := by
        exact_mod_cast hr
      push_cast at this
      calc
        (s0 : ℂ) * ((n 0 : ℂ) * (Real.pi / 2)) + (s1 : ℂ) * ((n 1 : ℂ) * (Real.pi / 2)) +
            (s2 : ℂ) * ((n 2 : ℂ) * (Real.pi / 2)) + (s3 : ℂ) * ((n 3 : ℂ) * (Real.pi / 2))
          = ((s0 : ℂ) * (n 0 : ℂ) + (s1 : ℂ) * (n 1 : ℂ) +
              (s2 : ℂ) * (n 2 : ℂ) + (s3 : ℂ) * (n 3 : ℂ)) * (Real.pi / 2) := by ring
        _ = (2 * (r : ℂ)) * (Real.pi / 2) := by rw [this]
        _ = 0 + (r : ℂ) * Real.pi := by ring
    rw [harg, cos_add_int_mul_pi, Complex.cos_zero, mul_one]
  have hA_eq : vertexPhaseA w = (-1 : ℂ) ^ q := by
    rw [vertexPhaseA_def]; simpa using hcos_signed 1 1 1 1 q (by omega)
  have hc0 : Complex.cos (-w 0 + w 1 + w 2 + w 3) = (-1 : ℂ) ^ (q - n 0) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed (-1) 1 1 1 (q - n 0) (by omega)
  have hc1 : Complex.cos (w 0 - w 1 + w 2 + w 3) = (-1 : ℂ) ^ (q - n 1) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed 1 (-1) 1 1 (q - n 1) (by omega)
  have hc2 : Complex.cos (w 0 + w 1 - w 2 + w 3) = (-1 : ℂ) ^ (q - n 2) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed 1 1 (-1) 1 (q - n 2) (by omega)
  have hc3 : Complex.cos (w 0 + w 1 + w 2 - w 3) = (-1 : ℂ) ^ (q - n 3) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed 1 1 1 (-1) (q - n 3) (by omega)
  have hb1 : Complex.cos (-w 0 - w 1 + w 2 + w 3) = (-1 : ℂ) ^ (q - n 0 - n 1) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed (-1) (-1) 1 1 (q - n 0 - n 1) (by omega)
  have hb2 : Complex.cos (w 0 - w 1 - w 2 + w 3) = (-1 : ℂ) ^ (q - n 1 - n 2) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed 1 (-1) (-1) 1 (q - n 1 - n 2) (by omega)
  have hb3 : Complex.cos (w 0 - w 1 + w 2 - w 3) = (-1 : ℂ) ^ (q - n 1 - n 3) := by
    simpa [sub_eq_add_neg, neg_one_mul] using hcos_signed 1 (-1) 1 (-1) (q - n 1 - n 3) (by omega)
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have hA4 : (vertexPhaseA w) ^ 4 = 1 := by
    rw [hA_eq, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨2 * q, by omega⟩]
  have hA2 : (vertexPhaseA w) ^ 2 = 1 := by
    rw [hA_eq, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨q, by omega⟩]
  rw [vertexCriteriaSystem_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA_eq]; exact zpow_ne_zero q hne
  · rw [hc0, hc1, hc2, hc3, hA4, ← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
    exact neg_one_zpow_even ⟨q, by omega⟩
  · rw [hb1, hA2, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨q - n 0 - n 1, by omega⟩]
  · rw [hb2, hA2, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨q - n 1 - n 2, by omega⟩]
  · rw [hb3, hA2, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨q - n 1 - n 3, by omega⟩]
  · rw [hc1, hc3, hA4]
    calc
      ((-1 : ℂ) ^ (q - n 1)) ^ 2 * ((-1 : ℂ) ^ (q - n 3)) ^ 2
        = (-1 : ℂ) ^ ((q - n 1) * 2 + (q - n 3) * 2) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hne]
            norm_cast
      _ = 1 := neg_one_zpow_even ⟨q - n 1 + (q - n 3), by omega⟩
  · rw [hc0, hc2, hA4]
    calc
      ((-1 : ℂ) ^ (q - n 0)) ^ 2 * ((-1 : ℂ) ^ (q - n 2)) ^ 2
        = (-1 : ℂ) ^ ((q - n 0) * 2 + (q - n 2) * 2) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hne]
            norm_cast
      _ = 1 := neg_one_zpow_even ⟨q - n 0 + (q - n 2), by omega⟩

end

end Papers.arxiv_2407_01451
