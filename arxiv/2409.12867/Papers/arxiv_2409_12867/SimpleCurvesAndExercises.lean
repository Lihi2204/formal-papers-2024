module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Simple Plane Curves, Three-Term Equations, and Torus-Dense Arcs (`arXiv:2409.12867v1`)

This module formalizes Sections 4 and 5 (Exercises 5.1 and 5.10) of Vahagn Aslanyan,
*Complex solutions of polynomial equations on the unit circle* (`arXiv:2409.12867v1`, CC BY 4.0):

1. **One- and two-term equations (§4, `tori.tex:571`)**: empty solution set of `c z^a w^b = 0`
   (`c ≠ 0`) on `𝕊₁²`, solvability criterion `α ∈ 𝕊₁` for `z^a w^b = α`, and fiber cardinality
   `|b|`.
2. **Linear three-term equations and Figure 1 circle intersections (§4, `tori.tex:578-590`)**:
   equivalence of `z + α w = β` on `𝕊₁²` with `S(β, |α|) ∩ 𝕊₁`, the repaired sharp trichotomy
   (`0`, `1`, or `2` solutions according to `| |α| - 1 |` vs `|β|` vs `|α| + 1`), and explicit
   counterexamples `(α, β) = (5, 1)` (`0` solutions) and `(3, 2)` (`1` solution) to the unrepaired
   claim at `tori.tex:589`.
3. **General three-term equations (§4, `tori.tex:574-576, 632-634`)**: reduction of
   `ξ z^{a₁} w^{b₁} + η z^{a₂} w^{b₂} + ζ z^{a₃} w^{b₃} = 0` to `z^a w^b + α z^c w^d = β`,
   finiteness for `ad - bc ≠ 0`, and infinitude when `ad - bc = 0` and a solution exists (with
   empty witness `z^2 + z^4 = 1`).
4. **Exercises 5.1 and 5.10 (`tori.tex:643, 661`)**: exact two-point solution of
   `2 z^2 w^3 + 3 i z w^2 = 6/5 + 23/5 i` in `𝕊₁²`, and Zariski-dense real-dimension-`1` curves
   `S_n = {(e^{it}, ..., e^{it^n}) | t ∈ [0, 1]} ⊆ 𝕊₁^n`.
-/

public section

namespace Papers.arxiv_2409_12867

open Complex Filter Metric Set

/-! ### Section 4: One- and Two-Term Equations (`tori.tex:571`) -/

/-- One-term equation on `𝕊₁²`: `c z^a w^b = 0` with `c ≠ 0` has no solutions in `𝕊₁²`
(`tori.tex:571`). -/
theorem one_term_unitTorus_empty {c : ℂ} (hc : c ≠ 0) (a b : ℤ) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ c * p 0 ^ a * p 1 ^ b = 0} = ∅ := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp hmul
  have hp0 : p 0 ≠ 0 := ne_zero_of_mem_unitCircle ((mem_unitTorus_iff.1 hp) 0)
  have hp1 : p 1 ≠ 0 := ne_zero_of_mem_unitCircle ((mem_unitTorus_iff.1 hp) 1)
  exact mul_ne_zero (mul_ne_zero hc (zpow_ne_zero a hp0)) (zpow_ne_zero b hp1) hmul

private lemma norm_eq_one_of_zpow_mem_unitCircle {w u : ℂ} {b : ℤ} (hb : b ≠ 0)
    (hu : u ∈ unitCircle) (hw : w ^ b = u) : w ∈ unitCircle := by
  have hnorm_u : ‖u‖ = 1 := mem_unitCircle_iff.1 hu
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_zpow b hb] at hw
    exact ne_zero_of_mem_unitCircle hu hw.symm
  have hpow : ‖w‖ ^ b = 1 := by rw [← norm_zpow, hw, hnorm_u]
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [mem_unitCircle_iff]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have : 1 < ‖w‖ ^ b := one_lt_zpow_of_neg₀ hpos hlt hb_neg
      linarith
    · have : ‖w‖ ^ b < 1 := zpow_lt_one₀ hpos hlt hb_pos
      linarith
  · rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have : ‖w‖ ^ b < 1 := zpow_lt_one_of_neg₀ hgt hb_neg
      linarith
    · have : 1 < ‖w‖ ^ b := one_lt_zpow₀ hgt hb_pos
      linarith

private lemma zpow_set_finite_and_ncard {b : ℤ} (hb : b ≠ 0) {u : ℂ} (hu : u ∈ unitCircle) :
    {w : ℂ | w ^ b = u}.Finite ∧ {w : ℂ | w ^ b = u}.ncard = b.natAbs := by
  classical
  let n : ℕ := b.natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.2 hb
  let u' : ℂ := if 0 ≤ b then u else u⁻¹
  have hu' : u' ∈ unitCircle := by
    dsimp [u']; split_ifs <;> [exact hu; exact inv_mem_unitCircle hu]
  have hu'_ne : u' ≠ 0 := ne_zero_of_mem_unitCircle hu'
  have hset_eq : {w : ℂ | w ^ b = u} = {w : ℂ | w ^ n = u'} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    by_cases hb0 : 0 ≤ b
    · have hbn : b = (n : ℤ) := by
        dsimp [n]
        omega
      simp [u', hbn, zpow_natCast]
    · have hbn : b = -(n : ℤ) := by
        dsimp [n]
        omega
      have hu'_eq : u' = u⁻¹ := ite_eq_right_iff.2 fun h ↦ absurd h hb0
      rw [hu'_eq, hbn, zpow_neg, zpow_natCast]
      exact ⟨fun h ↦ by rw [← h, inv_inv], fun h ↦ by rw [h, inv_inv]⟩
  rw [hset_eq]
  let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C u'
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) h0
    have hXn : (Polynomial.X ^ n : Polynomial ℂ).coeff n = 1 := by simp
    have hC : (Polynomial.C u').coeff n = 0 := by
      rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h hn_pos.ne']
    simp [P, hXn, hC] at hcoeff
  have hP_sub : {w : ℂ | w ^ n = u'} ⊆ (P.roots.toFinset : Set ℂ) := by
    intro w hw
    change w ^ n = u' at hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hw]
  have hfin : {w : ℂ | w ^ n = u'}.Finite := P.roots.toFinset.finite_toSet.subset hP_sub
  refine ⟨hfin, le_antisymm ?_ ?_⟩
  · calc {w : ℂ | w ^ n = u'}.ncard
        ≤ (P.roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hP_sub P.roots.toFinset.finite_toSet
      _ = P.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ n := by
          dsimp [P]
          compute_degree!
  · let w₀ : ℂ := Complex.exp (((Complex.arg u' / (n : ℝ) : ℝ) : ℂ) * Complex.I)
    have hw₀_pow : w₀ ^ n = u' := by
      dsimp [w₀]
      rw [← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      push_cast
      rw [← mul_assoc, div_eq_mul_inv, mul_comm (u'.arg : ℂ) (n : ℂ)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hn0, one_mul]
      have hnorm : ‖u'‖ = 1 := mem_unitCircle_iff.1 hu'
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I u'
    let f : Fin n → ℂ := fun k ↦ w₀ * Complex.exp (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) *
      Complex.I)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have heq' : Complex.exp (((2 * Real.pi * (k₁.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (k₂.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) heq
      have hdiv : Complex.exp
          ((((2 * Real.pi * ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have harg : ((((2 * Real.pi * ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ)) * Complex.I) =
            (((2 * Real.pi * (k₁.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) -
              (((2 * Real.pi * (k₂.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_sub, heq', div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hdiv
      rw [show (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hm
      have hm_real := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hm)
      have hm_eq : ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) = (m : ℝ) := by
        rw [mul_div_assoc, mul_comm (m : ℝ) (2 * Real.pi)] at hm_real
        exact mul_left_cancel₀ Real.two_pi_pos.ne' hm_real
      have hlt : |(k₁.1 : ℝ) - (k₂.1 : ℝ)| < (n : ℝ) := by
        rw [abs_lt]
        have hk1 : (k₁.1 : ℝ) < (n : ℝ) := by exact_mod_cast k₁.2
        have hk2 : (k₂.1 : ℝ) < (n : ℝ) := by exact_mod_cast k₂.2
        have h1 : (0 : ℝ) ≤ k₁.1 := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ k₂.1 := Nat.cast_nonneg _
        constructor <;> linarith
      have hm0 : m = 0 := by
        by_contra hm_ne
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
        have hposn : (0 : ℝ) < n := by exact_mod_cast hn_pos
        have hdiv_lt : |((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ)| < 1 := by
          rw [abs_div, abs_of_pos hposn, div_lt_one hposn]
          exact hlt
        rw [hm_eq] at hdiv_lt
        linarith
      subst hm0
      simp only [Int.cast_zero, div_eq_zero_iff, sub_eq_zero] at hm_eq
      rcases hm_eq with hdiff | hn0
      · exact Fin.ext (Nat.cast_injective hdiff)
      · exact absurd hn0 (Nat.cast_ne_zero.2 hn_pos.ne')
    have hf_mem : ∀ k : Fin n, f k ∈ {w : ℂ | w ^ n = u'} := by
      intro k
      dsimp [f]
      rw [mul_pow, hw₀_pow, ← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      have harg : ((n : ℕ) : ℂ) *
          (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          (k.1 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hn0]
      have h1 : Complex.exp (((n : ℕ) : ℂ) *
          (((2 * Real.pi * (k.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) = 1 := by
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, mul_one]
    calc n = (Set.range f).ncard := by rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
      _ ≤ {w : ℂ | w ^ n = u'}.ncard := Set.ncard_le_ncard (Set.range_subset_iff.2 hf_mem) hfin

/-- Two-term equation `z^a w^b = α` (`(a, b) ≠ (0, 0)`) has a solution in `𝕊₁²` iff `α ∈ 𝕊₁`
(`tori.tex:571`). -/
theorem two_term_unitTorus_nonempty_iff {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) (α : ℂ) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 ^ a * p 1 ^ b = α}.Nonempty ↔ α ∈ unitCircle := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpT := mem_unitTorus_iff.1 hp
    exact mul_mem_unitCircle (zpow_mem_unitCircle (hpT 0) a) (zpow_mem_unitCircle (hpT 1) b)
  · intro hα
    rcases hab with ha | hb
    · let z : ℂ := Complex.exp (((Complex.arg α / (a : ℝ) : ℝ) : ℂ) * Complex.I)
      have hz_pow : z ^ a = α := by
        dsimp [z]
        rw [← Complex.exp_int_mul]
        have ha0 : (a : ℂ) ≠ 0 := Int.cast_ne_zero.2 ha
        push_cast
        rw [← mul_assoc, div_eq_mul_inv, mul_comm (α.arg : ℂ) (a : ℂ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ ha0, one_mul]
        simpa [mem_unitCircle_iff.1 hα] using Complex.norm_mul_exp_arg_mul_I α
      refine ⟨![z, 1], ?_, by simp [hz_pow]⟩
      rw [mem_unitTorus_iff]; intro i; fin_cases i
      · exact exp_I_mul_mem_unitCircle _
      · exact one_mem_unitCircle
    · let w : ℂ := Complex.exp (((Complex.arg α / (b : ℝ) : ℝ) : ℂ) * Complex.I)
      have hw_pow : w ^ b = α := by
        dsimp [w]
        rw [← Complex.exp_int_mul]
        have hb0 : (b : ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
        push_cast
        rw [← mul_assoc, div_eq_mul_inv, mul_comm (α.arg : ℂ) (b : ℂ)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hb0, one_mul]
        simpa [mem_unitCircle_iff.1 hα] using Complex.norm_mul_exp_arg_mul_I α
      refine ⟨![1, w], ?_, by simp [hw_pow]⟩
      rw [mem_unitTorus_iff]; intro i; fin_cases i
      · exact one_mem_unitCircle
      · exact exp_I_mul_mem_unitCircle _

/-- Fiber characterization and exact cardinality `|b|` for `z^a w^b = α` (`b ≠ 0`, `α ∈ 𝕊₁`)
above any `z ∈ 𝕊₁` (`tori.tex:571`). -/
theorem two_term_unitTorus_fiber_ncard (a : ℤ) {b : ℤ} (hb : b ≠ 0) {α z : ℂ}
    (hα : α ∈ unitCircle) (hz : z ∈ unitCircle) :
    (∀ w : ℂ, (w ∈ unitCircle ∧ z ^ a * w ^ b = α) ↔ w ^ b = α * z⁻¹ ^ a) ∧
      {w : ℂ | w ∈ unitCircle ∧ z ^ a * w ^ b = α}.ncard = b.natAbs := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircle hz
  have hu : α * z⁻¹ ^ a ∈ unitCircle :=
    mul_mem_unitCircle hα (zpow_mem_unitCircle (inv_mem_unitCircle hz) a)
  have hiff : ∀ w : ℂ, (w ∈ unitCircle ∧ z ^ a * w ^ b = α) ↔ w ^ b = α * z⁻¹ ^ a := by
    intro w
    constructor
    · rintro ⟨_, h⟩
      calc w ^ b = (z ^ a)⁻¹ * (z ^ a * w ^ b) := by
            rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero a hz0), one_mul]
        _ = (z ^ a)⁻¹ * α := by rw [h]
        _ = α * z⁻¹ ^ a := by rw [inv_zpow, mul_comm]
    · intro hw
      refine ⟨norm_eq_one_of_zpow_mem_unitCircle hb hu hw, ?_⟩
      rw [hw, ← mul_assoc, mul_comm (z ^ a) α, mul_assoc, ← mul_zpow,
        mul_inv_cancel₀ hz0, one_zpow, mul_one]
  refine ⟨hiff, ?_⟩
  have hset : {w : ℂ | w ∈ unitCircle ∧ z ^ a * w ^ b = α} = {w : ℂ | w ^ b = α * z⁻¹ ^ a} := by
    ext w; exact hiff w
  rw [hset]
  exact (zpow_set_finite_and_ncard hb hu).2

/-! ### Section 4 & Figure 1: Linear Three-Term Equations `z + α w = β` (`tori.tex:578-630`) -/

/-- Circle-intersection equivalence (`tori.tex:581` & Figure 1): for `α ≠ 0`, `(z, w) ∈ 𝕊₁²`
solves `z + α w = β` iff `z ∈ S(β, |α|) ∩ 𝕊₁` (`‖β - z‖ = ‖α‖`) and `w = (β - z) / α`. -/
theorem linear_three_term_circle_equiv {α β : ℂ} (hα : α ≠ 0) (p : Fin 2 → ℂ) :
    (p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β) ↔
      (p 0 ∈ unitCircle ∧ ‖β - p 0‖ = ‖α‖ ∧ p 1 = (β - p 0) / α) := by
  constructor
  · rintro ⟨hp, heq⟩
    have hpT := mem_unitTorus_iff.1 hp
    have hw : p 1 = (β - p 0) / α := by
      apply mul_left_cancel₀ hα
      rw [mul_div_cancel₀ _ hα]
      linear_combination heq
    have hnorm : ‖β - p 0‖ = ‖α‖ := by
      have h1 : ‖p 1‖ = 1 := mem_unitCircle_iff.1 (hpT 1)
      have h2 : ‖β - p 0‖ = ‖α * p 1‖ := by rw [show β - p 0 = α * p 1 by linear_combination -heq]
      rw [norm_mul, h1, mul_one] at h2
      exact h2
    exact ⟨hpT 0, hnorm, hw⟩
  · rintro ⟨hz, hnorm, hw⟩
    have hwT : p 1 ∈ unitCircle := by
      rw [hw, mem_unitCircle_iff, norm_div, hnorm, div_self (norm_ne_zero_iff.2 hα)]
    refine ⟨?_, ?_⟩
    · rw [mem_unitTorus_iff]; intro i; fin_cases i <;> assumption
    · rw [hw, mul_div_cancel₀ _ hα]; ring

private lemma circle_inter_rotate_iff {α β : ℂ} (hβ : β ≠ 0) (z : ℂ) :
    (z ∈ unitCircle ∧ ‖β - z‖ = ‖α‖) ↔
      ∃ y : ℝ, y ^ 2 = 1 - ((‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)) ^ 2 ∧
        z = (β / (‖β‖ : ℂ)) * (((‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖) : ℂ) +
          (y : ℂ) * Complex.I) := by
  let u₀ : ℂ := β / (‖β‖ : ℂ)
  let x₀ : ℝ := (‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have hβ_c : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ_pos.ne'
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le, div_self hβ_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu₀_norm]; norm_num)
  have hβ_eq : β = (‖β‖ : ℂ) * u₀ := by dsimp [u₀]; field_simp [hβ_c]
  constructor
  · rintro ⟨hz, hdist⟩
    let ζ : ℂ := z / u₀
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, mem_unitCircle_iff.1 hz, hu₀_norm, div_one]
    have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq ζ
      rw [hζ_norm, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      exact h
    have hdist_sq : ‖(‖β‖ : ℂ) - ζ‖ ^ 2 = ‖α‖ ^ 2 := by
      have hz_eq : z = u₀ * ζ := by dsimp [ζ]; field_simp [hu₀_ne]
      have hsub : u₀ * ((‖β‖ : ℂ) - ζ) = β - z := by (conv_rhs => rw [hβ_eq, hz_eq]); ring
      calc ‖(‖β‖ : ℂ) - ζ‖ ^ 2
          = (‖u₀‖ * ‖(‖β‖ : ℂ) - ζ‖) ^ 2 := by rw [hu₀_norm, one_mul]
        _ = ‖u₀ * ((‖β‖ : ℂ) - ζ)‖ ^ 2 := by rw [norm_mul]
        _ = ‖β - z‖ ^ 2 := by rw [hsub]
        _ = ‖α‖ ^ 2 := by rw [hdist]
    have hdist_re : (‖β‖ - ζ.re) ^ 2 + ζ.im ^ 2 = ‖α‖ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq ((‖β‖ : ℂ) - ζ)
      rw [hdist_sq, Complex.normSq_apply] at h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        zero_sub, neg_sq, ← sq] at h
      exact h
    have hre_eq : ζ.re = x₀ := by
      dsimp [x₀]
      have hlin : 2 * ‖β‖ * ζ.re = ‖β‖ ^ 2 + 1 - ‖α‖ ^ 2 := by linarith
      field_simp [hβ_pos.ne']
      linarith
    have hx₀_c : (x₀ : ℂ) = (↑‖β‖ ^ 2 + 1 - ↑‖α‖ ^ 2) / (2 * ↑‖β‖) := by
      dsimp [x₀]; push_cast; rfl
    refine ⟨ζ.im, by change ζ.im ^ 2 = 1 - x₀ ^ 2; rw [← hre_eq]; linarith [hζ_sq], ?_⟩
    have hζ_eq : ζ = (x₀ : ℂ) + (ζ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre_eq]
    calc z = u₀ * ζ := by dsimp [ζ]; field_simp [hu₀_ne]
      _ = u₀ * ((x₀ : ℂ) + (ζ.im : ℂ) * Complex.I) := congrArg (u₀ * ·) hζ_eq
      _ = (β / (‖β‖ : ℂ)) * (((‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖) : ℂ) +
            (ζ.im : ℂ) * Complex.I) := by rw [hx₀_c]
  · rintro ⟨y, hy, rfl⟩
    let ζ : ℂ := (x₀ : ℂ) + (y : ℂ) * Complex.I
    have hx₀_c : (x₀ : ℂ) = (↑‖β‖ ^ 2 + 1 - ↑‖α‖ ^ 2) / (2 * ↑‖β‖) := by
      dsimp [x₀]; push_cast; rfl
    have hζ_re : ζ.re = x₀ := by simp [ζ]
    have hζ_im : ζ.im = y := by simp [ζ]
    have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      rw [hζ_re, hζ_im]
      dsimp [x₀]
      linarith
    have hζ_norm : ‖ζ‖ = 1 := by
      have h := Complex.normSq_eq_norm_sq ζ
      rw [Complex.normSq_apply, ← sq, ← sq, hζ_sq] at h
      nlinarith [norm_nonneg ζ]
    refine ⟨?_, ?_⟩
    · rw [← hx₀_c]
      change u₀ * ζ ∈ unitCircle
      rw [mem_unitCircle_iff, norm_mul, hu₀_norm, hζ_norm, mul_one]
    · rw [← hx₀_c]
      change ‖β - u₀ * ζ‖ = ‖α‖
      have hsub : β - u₀ * ζ = u₀ * ((‖β‖ : ℂ) - ζ) := by (conv_lhs => rw [hβ_eq]); ring
      have hsq : ‖(‖β‖ : ℂ) - ζ‖ ^ 2 = ‖α‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
          hζ_re, hζ_im, zero_sub, neg_sq, ← sq]
        have hx0_mul : 2 * ‖β‖ * x₀ = ‖β‖ ^ 2 + 1 - ‖α‖ ^ 2 := by
          dsimp [x₀]; field_simp [hβ_pos.ne']
        have hy' : y ^ 2 = 1 - x₀ ^ 2 := hy
        nlinarith [hy', hx0_mul]
      rw [hsub, norm_mul, hu₀_norm, one_mul]
      have hα_pos : 0 ≤ ‖α‖ := norm_nonneg α
      have h_pos : 0 ≤ ‖(‖β‖ : ℂ) - ζ‖ := norm_nonneg _
      nlinarith

private lemma one_sub_x0_sq_eq (α β : ℂ) (hβ : β ≠ 0) :
    1 - ((‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)) ^ 2 =
      ((‖α‖ + 1) ^ 2 - ‖β‖ ^ 2) * (‖β‖ ^ 2 - |‖α‖ - 1| ^ 2) / (4 * ‖β‖ ^ 2) := by
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.2 hβ
  rw [sq_abs]
  field_simp [hβ_pos.ne']
  ring

private lemma linear_three_term_sol_eq_image {α β : ℂ} (hα : α ≠ 0) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β} =
      (fun z : ℂ ↦ ![z, (β - z) / α]) '' {z : ℂ | z ∈ unitCircle ∧ ‖β - z‖ = ‖α‖} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, linear_three_term_circle_equiv hα]
  constructor
  · rintro ⟨hz, hn, hw⟩
    refine ⟨p 0, ⟨hz, hn⟩, ext_fin_two (by simp) (by simp [hw])⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    exact ⟨hz, hn, rfl⟩
where
  ext_fin_two {a b : Fin 2 → ℂ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
    ext i; fin_cases i <;> assumption

/-- Linear three-term equation (`tori.tex:585`): empty (`0` solutions) when `‖α‖ + 1 < ‖β‖` or
`‖β‖ < |‖α‖ - 1|`. -/
theorem linear_three_term_ncard_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ‖α‖ + 1 < ‖β‖ ∨ ‖β‖ < |‖α‖ - 1|) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β} = ∅ ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard = 0 := by
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hneg : 1 - ((‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)) ^ 2 < 0 := by
    rw [one_sub_x0_sq_eq α β hβ]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    rcases h with h1 | h2
    · have hf1 : (‖α‖ + 1) ^ 2 - ‖β‖ ^ 2 < 0 := by nlinarith
      have hf2 : 0 < ‖β‖ ^ 2 - |‖α‖ - 1| ^ 2 := by
        rw [sq_abs]
        have : |‖α‖ - 1| < ‖β‖ := by rw [abs_lt]; constructor <;> linarith
        nlinarith [abs_nonneg (‖α‖ - 1)]
      exact mul_neg_of_neg_of_pos hf1 hf2
    · have hf1 : 0 < (‖α‖ + 1) ^ 2 - ‖β‖ ^ 2 := by
        have : ‖β‖ < ‖α‖ + 1 := lt_of_lt_of_le h2 (by
          rcases le_or_gt 1 ‖α‖ with ha | ha <;> [rw [abs_of_nonneg (by linarith)];
            rw [abs_of_neg (by linarith)]] <;> linarith)
        nlinarith
      have hf2 : ‖β‖ ^ 2 - |‖α‖ - 1| ^ 2 < 0 := by
        nlinarith [abs_nonneg (‖α‖ - 1)]
      exact mul_neg_of_pos_of_neg hf1 hf2
  have hemp : {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β} = ∅ := by
    rw [linear_three_term_sol_eq_image hα]
    refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
    obtain ⟨y, hy, -⟩ := (circle_inter_rotate_iff hβ z).1 hz
    linarith [sq_nonneg y]
  exact ⟨hemp, by rw [hemp, Set.ncard_empty]⟩

/-- Linear three-term equation (`tori.tex:587` & Figure 1): unique (`1`) solution when
`‖β‖ = ‖α‖ + 1` or `‖β‖ = |‖α‖ - 1|` (`α, β ≠ 0`). -/
theorem linear_three_term_ncard_one {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ‖β‖ = ‖α‖ + 1 ∨ ‖β‖ = |‖α‖ - 1|) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard = 1 := by
  have hzero : 1 - ((‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)) ^ 2 = 0 := by
    rw [one_sub_x0_sq_eq α β hβ]
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  let x₀ : ℝ := (‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)
  let z₀ : ℂ := (β / (‖β‖ : ℂ)) * (x₀ : ℂ)
  have hC : {z : ℂ | z ∈ unitCircle ∧ ‖β - z‖ = ‖α‖} = {z₀} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [circle_inter_rotate_iff hβ z]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y = 0 := sq_eq_zero_iff.1 (by linarith)
      simp [z₀, x₀, hy0]
    · rintro rfl
      exact ⟨0, by linarith, by simp [z₀, x₀]⟩
  rw [linear_three_term_sol_eq_image hα, hC, Set.image_singleton, Set.ncard_singleton]

/-- Linear three-term equation (`tori.tex:589` & Figure 1): exactly `2` solutions when
`|‖α‖ - 1| < ‖β‖` and `‖β‖ < ‖α‖ + 1` (`α, β ≠ 0`). -/
theorem linear_three_term_ncard_two {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hlo : |‖α‖ - 1| < ‖β‖) (hhi : ‖β‖ < ‖α‖ + 1) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard = 2 := by
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.2 hβ
  let x₀ : ℝ := (‖β‖ ^ 2 + 1 - ‖α‖ ^ 2) / (2 * ‖β‖)
  have hpos : 0 < 1 - x₀ ^ 2 := by
    dsimp [x₀]
    rw [one_sub_x0_sq_eq α β hβ]
    refine div_pos (mul_pos ?_ ?_) (by positivity)
    · nlinarith
    · nlinarith [abs_nonneg (‖α‖ - 1)]
  let y₀ : ℝ := √(1 - x₀ ^ 2)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.2 hpos
  have hy₀_sq : y₀ ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt hpos.le
  let u₀ : ℂ := β / (‖β‖ : ℂ)
  let z₁ : ℂ := u₀ * ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)
  let z₂ : ℂ := u₀ * ((x₀ : ℂ) - (y₀ : ℂ) * Complex.I)
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have hβ_c : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ_pos.ne'
    have hu₀_ne : u₀ ≠ 0 := div_ne_zero hβ hβ_c
    have heq' := mul_left_cancel₀ hu₀_ne heq
    have him : y₀ = -y₀ := by simpa using congrArg Complex.im heq'
    linarith
  have hC : {z : ℂ | z ∈ unitCircle ∧ ‖β - z‖ = ‖α‖} = {z₁, z₂} := by
    have hx₀_c : (x₀ : ℂ) = (↑‖β‖ ^ 2 + 1 - ↑‖α‖ ^ 2) / (2 * ↑‖β‖) := by
      dsimp [x₀]; push_cast; rfl
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [circle_inter_rotate_iff hβ z]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsq : y ^ 2 = y₀ ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with rfl | rfl
      · exact Or.inl (by dsimp [z₁]; rw [hx₀_c])
      · exact Or.inr (by dsimp [z₂]; rw [hx₀_c, sub_eq_add_neg]; push_cast; ring)
    · rintro (rfl | rfl)
      · exact ⟨y₀, hy₀_sq, by dsimp [z₁]; rw [hx₀_c]⟩
      · exact ⟨-y₀, by simpa using hy₀_sq, by
          dsimp [z₂]; rw [hx₀_c, sub_eq_add_neg]; push_cast; ring⟩
  rw [linear_three_term_sol_eq_image hα, hC]
  have hf_inj : Set.InjOn (fun z : ℂ ↦ ![z, (β - z) / α]) (({z₁, z₂} : Finset ℂ) : Set ℂ) :=
    fun a _ b _ h ↦ congrFun h 0
  have himg : ((fun z : ℂ ↦ ![z, (β - z) / α]) '' {z₁, z₂}) =
      ((({z₁, z₂} : Finset ℂ).image fun z : ℂ ↦ ![z, (β - z) / α] :
        Finset (Fin 2 → ℂ)) : Set (Fin 2 → ℂ)) := by
    simp
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hf_inj, Finset.card_pair hz_ne]

/-- Every linear three-term equation `z + α w = β` (`α, β ≠ 0`) has finite solution set in `𝕊₁²`
with at most `2` solutions (`tori.tex:585-590`). -/
theorem linear_three_term_finite {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.Finite ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard ≤ 2 := by
  have hfin : {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.Finite := by
    rcases lt_trichotomy ‖β‖ (‖α‖ + 1) with hlt | heq | hgt
    · rcases lt_trichotomy ‖β‖ |‖α‖ - 1| with hlt' | heq' | hgt'
      · rw [(linear_three_term_ncard_zero hα hβ (Or.inr hlt')).1]; exact Set.finite_empty
      · exact Set.finite_of_ncard_pos (by
          rw [linear_three_term_ncard_one hα hβ (Or.inr heq')]; omega)
      · exact Set.finite_of_ncard_pos (by
          rw [linear_three_term_ncard_two hα hβ hgt' hlt]; omega)
    · exact Set.finite_of_ncard_pos (by
        rw [linear_three_term_ncard_one hα hβ (Or.inl heq)]; omega)
    · rw [(linear_three_term_ncard_zero hα hβ (Or.inl hgt)).1]; exact Set.finite_empty
  refine ⟨hfin, ?_⟩
  rcases lt_trichotomy ‖β‖ (‖α‖ + 1) with hlt | heq | hgt
  · rcases lt_trichotomy ‖β‖ |‖α‖ - 1| with hlt' | heq' | hgt'
    · rw [(linear_three_term_ncard_zero hα hβ (Or.inr hlt')).2]; omega
    · rw [linear_three_term_ncard_one hα hβ (Or.inr heq')]; omega
    · rw [linear_three_term_ncard_two hα hβ hgt' hlt]
  · rw [linear_three_term_ncard_one hα hβ (Or.inl heq)]; omega
  · rw [(linear_three_term_ncard_zero hα hβ (Or.inl hgt)).2]; omega

/-- Erratum 5 disproof (`tori.tex:589`), Part 1: `(α, β) = (5, 1)` satisfies `α, β ≠ 0` and
`‖α‖ + 1 > ‖β‖`, yet `z + 5 w = 1` has `0` solutions in `𝕊₁²`. -/
theorem linear_three_term_unrepaired_counterexample_zero :
    let α : ℂ := 5
    let β : ℂ := 1
    α ≠ 0 ∧ β ≠ 0 ∧ ‖α‖ + 1 > ‖β‖ ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β} = ∅ ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard = 0 := by
  intro α β
  have hα : α ≠ 0 := by norm_num [α]
  have hβ : β ≠ 0 := by norm_num [β]
  have hlt : ‖β‖ < |‖α‖ - 1| := by norm_num [α, β]
  refine ⟨hα, hβ, by norm_num [α, β], linear_three_term_ncard_zero hα hβ (Or.inr hlt)⟩

/-- Erratum 5 disproof (`tori.tex:589`), Part 2: `(α, β) = (3, 2)` satisfies `α, β ≠ 0` and
`‖α‖ + 1 > ‖β‖`, yet `z + 3 w = 2` has `1` solution `(-1, 1)` in `𝕊₁²` (not `2`). -/
theorem linear_three_term_unrepaired_counterexample_one :
    let α : ℂ := 3
    let β : ℂ := 2
    α ≠ 0 ∧ β ≠ 0 ∧ ‖α‖ + 1 > ‖β‖ ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard = 1 ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 + α * p 1 = β}.ncard ≠ 2 := by
  intro α β
  have hα : α ≠ 0 := by norm_num [α]
  have hβ : β ≠ 0 := by norm_num [β]
  have heq : ‖β‖ = |‖α‖ - 1| := by norm_num [α, β]
  have hc := linear_three_term_ncard_one hα hβ (Or.inr heq)
  exact ⟨hα, hβ, by norm_num [α, β], hc, by omega⟩

/-! ### Section 4: General Three-Term Equations (`tori.tex:574-576, 632-634`) -/

/-- General three-term reduction (`tori.tex:632-633`): dividing
`ξ z^{a₁} w^{b₁} + η z^{a₂} w^{b₂} + ζ z^{a₃} w^{b₃} = 0` (`ξ ≠ 0`) by `ξ z^{a₃} w^{b₃}`
yields `z^{a₁ - a₃} w^{b₁ - b₃} + (η / ξ) z^{a₂ - a₃} w^{b₂ - b₃} = -(ζ / ξ)` on `𝕊₁²`. -/
theorem general_three_term_reduction {ξ η ζ : ℂ} (hξ : ξ ≠ 0) (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ)
    {p : Fin 2 → ℂ} (hp : p ∈ unitTorus 2) :
    (ξ * p 0 ^ a₁ * p 1 ^ b₁ + η * p 0 ^ a₂ * p 1 ^ b₂ + ζ * p 0 ^ a₃ * p 1 ^ b₃ = 0) ↔
      (p 0 ^ (a₁ - a₃) * p 1 ^ (b₁ - b₃) +
        (η / ξ) * (p 0 ^ (a₂ - a₃) * p 1 ^ (b₂ - b₃)) = -(ζ / ξ)) := by
  have hp0 : p 0 ≠ 0 := ne_zero_of_mem_unitCircle ((mem_unitTorus_iff.1 hp) 0)
  have hp1 : p 1 ≠ 0 := ne_zero_of_mem_unitCircle ((mem_unitTorus_iff.1 hp) 1)
  have hfac : ξ * (p 0 ^ a₃ * p 1 ^ b₃) ≠ 0 :=
    mul_ne_zero hξ (mul_ne_zero (zpow_ne_zero a₃ hp0) (zpow_ne_zero b₃ hp1))
  have h1 : p 0 ^ a₁ * p 1 ^ b₁ =
      (p 0 ^ (a₁ - a₃) * p 1 ^ (b₁ - b₃)) * (p 0 ^ a₃ * p 1 ^ b₃) := by
    rw [mul_mul_mul_comm, ← zpow_add₀ hp0, ← zpow_add₀ hp1, sub_add_cancel, sub_add_cancel]
  have h2 : p 0 ^ a₂ * p 1 ^ b₂ =
      (p 0 ^ (a₂ - a₃) * p 1 ^ (b₂ - b₃)) * (p 0 ^ a₃ * p 1 ^ b₃) := by
    rw [mul_mul_mul_comm, ← zpow_add₀ hp0, ← zpow_add₀ hp1, sub_add_cancel, sub_add_cancel]
  have hcomb : ξ * p 0 ^ a₁ * p 1 ^ b₁ + η * p 0 ^ a₂ * p 1 ^ b₂ + ζ * p 0 ^ a₃ * p 1 ^ b₃ =
      (p 0 ^ (a₁ - a₃) * p 1 ^ (b₁ - b₃) +
        (η / ξ) * (p 0 ^ (a₂ - a₃) * p 1 ^ (b₂ - b₃)) + ζ / ξ) *
        (ξ * (p 0 ^ a₃ * p 1 ^ b₃)) := by
    rw [mul_assoc ξ (p 0 ^ a₁), mul_assoc η (p 0 ^ a₂), mul_assoc ζ (p 0 ^ a₃), h1, h2]
    field_simp [hξ]
  rw [hcomb, mul_eq_zero]
  constructor
  · rintro (h | h0)
    · exact eq_neg_of_add_eq_zero_left h
    · exact absurd h0 hfac
  · intro heq
    exact Or.inl (by rw [heq, neg_add_cancel])

/-- General three-term finiteness (`tori.tex:634`): if `α, β ≠ 0` and `a * d - b * c ≠ 0`, then
`z^a w^b + α z^c w^d = β` has only finitely many solutions `(z, w) ∈ 𝕊₁²`. -/
theorem general_three_term_finite_of_det_ne_zero {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {a b c d : ℤ} (hdet : a * d - b * c ≠ 0) :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 ^ a * p 1 ^ b + α * (p 0 ^ c * p 1 ^ d) = β}.Finite := by
  let S : Set (Fin 2 → ℂ) :=
    {p | p ∈ unitTorus 2 ∧ p 0 ^ a * p 1 ^ b + α * (p 0 ^ c * p 1 ^ d) = β}
  let L : Set (Fin 2 → ℂ) := {q | q ∈ unitTorus 2 ∧ q 0 + α * q 1 = β}
  have hL_fin : L.Finite := (linear_three_term_finite hα hβ).1
  let Δ : ℤ := a * d - b * c
  let fiber : (Fin 2 → ℂ) → Set (Fin 2 → ℂ) := fun q ↦
    (fun uv : ℂ × ℂ ↦ ![uv.1, uv.2]) ''
      ({z : ℂ | z ^ Δ = q 0 ^ d * q 1 ^ (-b)} ×ˢ {w : ℂ | w ^ Δ = q 0 ^ (-c) * q 1 ^ a})
  have hfiber_fin : ∀ q ∈ L, (fiber q).Finite := by
    rintro q ⟨hqT, _⟩
    have hq0 := (mem_unitTorus_iff.1 hqT) 0
    have hq1 := (mem_unitTorus_iff.1 hqT) 1
    have hu1 : q 0 ^ d * q 1 ^ (-b) ∈ unitCircle :=
      mul_mem_unitCircle (zpow_mem_unitCircle hq0 d) (zpow_mem_unitCircle hq1 (-b))
    have hu2 : q 0 ^ (-c) * q 1 ^ a ∈ unitCircle :=
      mul_mem_unitCircle (zpow_mem_unitCircle hq0 (-c)) (zpow_mem_unitCircle hq1 a)
    exact ((zpow_set_finite_and_ncard hdet hu1).1.prod
      (zpow_set_finite_and_ncard hdet hu2).1).image _
  have hsub : S ⊆ ⋃ q ∈ L, fiber q := by
    intro p ⟨hpT, heq⟩
    have hp0T := (mem_unitTorus_iff.1 hpT) 0
    have hp1T := (mem_unitTorus_iff.1 hpT) 1
    have hp0 : p 0 ≠ 0 := ne_zero_of_mem_unitCircle hp0T
    have hp1 : p 1 ≠ 0 := ne_zero_of_mem_unitCircle hp1T
    let q : Fin 2 → ℂ := ![p 0 ^ a * p 1 ^ b, p 0 ^ c * p 1 ^ d]
    have hqL : q ∈ L := by
      refine ⟨?_, by simpa [q] using heq⟩
      rw [mem_unitTorus_iff]; intro i; fin_cases i
      · exact mul_mem_unitCircle (zpow_mem_unitCircle hp0T a) (zpow_mem_unitCircle hp1T b)
      · exact mul_mem_unitCircle (zpow_mem_unitCircle hp0T c) (zpow_mem_unitCircle hp1T d)
    refine Set.mem_iUnion₂.2 ⟨q, hqL, ⟨(p 0, p 1), ⟨?_, ?_⟩, ?_⟩⟩
    · have h0d : (p 0 ^ a * p 1 ^ b) ^ d = p 0 ^ (a * d) * p 1 ^ (b * d) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul]
      have h1b : (p 0 ^ c * p 1 ^ d) ^ (-b) = p 0 ^ (-b * c) * p 1 ^ (-b * d) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, show c * -b = -b * c by ring,
          show d * -b = -b * d by ring]
      dsimp [q, Δ]
      rw [h0d, h1b, mul_mul_mul_comm, ← zpow_add₀ hp0, ← zpow_add₀ hp1]
      simp [sub_eq_add_neg]
    · have h0c : (p 0 ^ a * p 1 ^ b) ^ (-c) = p 0 ^ (-c * a) * p 1 ^ (-c * b) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, show a * -c = -c * a by ring,
          show b * -c = -c * b by ring]
      have h1a : (p 0 ^ c * p 1 ^ d) ^ a = p 0 ^ (c * a) * p 1 ^ (d * a) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul]
      dsimp [q, Δ]
      rw [h0c, h1a, mul_mul_mul_comm, ← zpow_add₀ hp0, ← zpow_add₀ hp1]
      have hsum0 : -c * a + c * a = 0 := by ring
      have hsum1 : -c * b + d * a = a * d - b * c := by ring
      rw [hsum0, hsum1, zpow_zero, one_mul]
    · ext i; fin_cases i <;> rfl
  exact (hL_fin.biUnion hfiber_fin).subset hsub

/-- When `a * d - b * c = 0`, any solvable equation `z^a w^b + α z^c w^d = β` in `𝕊₁²` has
infinitely many solutions (`tori.tex:634`). -/
theorem general_three_term_infinite_of_nonempty_of_det_eq_zero (α β : ℂ) {a b c d : ℤ}
    (hdet : a * d - b * c = 0)
    (hne : {p : Fin 2 → ℂ |
      p ∈ unitTorus 2 ∧ p 0 ^ a * p 1 ^ b + α * (p 0 ^ c * p 1 ^ d) = β}.Nonempty) :
    {p : Fin 2 → ℂ |
      p ∈ unitTorus 2 ∧ p 0 ^ a * p 1 ^ b + α * (p 0 ^ c * p 1 ^ d) = β}.Infinite := by
  obtain ⟨p₀, hp₀T, hp₀eq⟩ := hne
  let S : Set (Fin 2 → ℂ) :=
    {p | p ∈ unitTorus 2 ∧ p 0 ^ a * p 1 ^ b + α * (p 0 ^ c * p 1 ^ d) = β}
  by_cases hab0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · rcases hab0 with ⟨rfl, rfl, rfl, rfl⟩
    have hconst : (1 : ℂ) + α * 1 = β := by simpa using hp₀eq
    have heq : S = unitTorus 2 := by
      ext p; simp [S, ← hconst]
    change S.Infinite
    rw [heq]
    have hsub : (fun z : ℂ ↦ ![z, 1]) '' unitCircle ⊆ unitTorus 2 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_unitTorus_iff]; intro i; fin_cases i <;> [exact hz; exact one_mem_unitCircle]
    exact (infinite_unitCircle.image (fun _ _ _ _ h ↦ congrFun h 0)).mono hsub
  · have hker : ∃ m k : ℤ, (m ≠ 0 ∨ k ≠ 0) ∧ a * m + b * k = 0 ∧ c * m + d * k = 0 := by
      by_cases hab : a ≠ 0 ∨ b ≠ 0
      · refine ⟨-b, a, by rcases hab with h | h <;> [right; left] <;> omega, by ring, ?_⟩
        linear_combination hdet
      · push Not at hab
        have hcd : c ≠ 0 ∨ d ≠ 0 := by
          by_contra h0; push Not at h0; exact hab0 ⟨hab.1, hab.2, h0.1, h0.2⟩
        refine ⟨-d, c, by rcases hcd with h | h <;> [right; left] <;> omega, ?_, by ring⟩
        rw [hab.1, hab.2]; ring
    obtain ⟨m, k, hmk, h1, h2⟩ := hker
    let g : ℂ → (Fin 2 → ℂ) := fun ζ ↦ ![p₀ 0 * ζ ^ m, p₀ 1 * ζ ^ k]
    have hg_mem : Set.MapsTo g unitCircle S := by
      intro ζ hζ
      have hp0T := (mem_unitTorus_iff.1 hp₀T) 0
      have hp1T := (mem_unitTorus_iff.1 hp₀T) 1
      have hp0 : p₀ 0 ≠ 0 := ne_zero_of_mem_unitCircle hp0T
      have hp1 : p₀ 1 ≠ 0 := ne_zero_of_mem_unitCircle hp1T
      have hζ0 : ζ ≠ 0 := ne_zero_of_mem_unitCircle hζ
      refine ⟨?_, ?_⟩
      · rw [mem_unitTorus_iff]; intro i; fin_cases i
        · exact mul_mem_unitCircle hp0T (zpow_mem_unitCircle hζ m)
        · exact mul_mem_unitCircle hp1T (zpow_mem_unitCircle hζ k)
      · change (p₀ 0 * ζ ^ m) ^ a * (p₀ 1 * ζ ^ k) ^ b +
            α * ((p₀ 0 * ζ ^ m) ^ c * (p₀ 1 * ζ ^ k) ^ d) = β
        rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        have ha1 : ζ ^ (m * a) * ζ ^ (k * b) = 1 := by
          rw [← zpow_add₀ hζ0, show m * a + k * b = a * m + b * k by ring, h1, zpow_zero]
        have ha2 : ζ ^ (m * c) * ζ ^ (k * d) = 1 := by
          rw [← zpow_add₀ hζ0, show m * c + k * d = c * m + d * k by ring, h2, zpow_zero]
        calc (p₀ 0 ^ a * ζ ^ (m * a)) * (p₀ 1 ^ b * ζ ^ (k * b)) +
              α * ((p₀ 0 ^ c * ζ ^ (m * c)) * (p₀ 1 ^ d * ζ ^ (k * d)))
            = (p₀ 0 ^ a * p₀ 1 ^ b) * (ζ ^ (m * a) * ζ ^ (k * b)) +
                α * ((p₀ 0 ^ c * p₀ 1 ^ d) * (ζ ^ (m * c) * ζ ^ (k * d))) := by ring
          _ = p₀ 0 ^ a * p₀ 1 ^ b + α * (p₀ 0 ^ c * p₀ 1 ^ d) := by rw [ha1, ha2, mul_one, mul_one]
          _ = β := hp₀eq
    have hp0_ne : p₀ 0 ≠ 0 := ne_zero_of_mem_unitCircle ((mem_unitTorus_iff.1 hp₀T) 0)
    have hp1_ne : p₀ 1 ≠ 0 := ne_zero_of_mem_unitCircle ((mem_unitTorus_iff.1 hp₀T) 1)
    by_contra hS_not_inf
    rw [Set.not_infinite] at hS_not_inf
    rcases hmk with hm0 | hk0
    · have hfin_fib : ∀ y ∈ g '' unitCircle, (unitCircle ∩ g ⁻¹' {y}).Finite := by
        rintro _ ⟨ζ₁, hζ₁, rfl⟩
        refine ((zpow_set_finite_and_ncard hm0 (zpow_mem_unitCircle hζ₁ m)).1).subset ?_
        rintro ζ ⟨_, heq⟩
        have h0 := congrFun heq 0
        exact mul_left_cancel₀ hp0_ne (by simpa [g] using h0)
      have himg_fin : (g '' unitCircle).Finite := hS_not_inf.subset hg_mem.image_subset
      have huc_fin : unitCircle.Finite := by
        have hcov : unitCircle ⊆ ⋃ y ∈ g '' unitCircle, unitCircle ∩ g ⁻¹' {y} :=
          fun ζ hζ ↦ Set.mem_iUnion₂.2 ⟨g ζ, ⟨ζ, hζ, rfl⟩, ⟨hζ, rfl⟩⟩
        exact (himg_fin.biUnion hfin_fib).subset hcov
      exact infinite_unitCircle huc_fin
    · have hfin_fib : ∀ y ∈ g '' unitCircle, (unitCircle ∩ g ⁻¹' {y}).Finite := by
        rintro _ ⟨ζ₁, hζ₁, rfl⟩
        refine ((zpow_set_finite_and_ncard hk0 (zpow_mem_unitCircle hζ₁ k)).1).subset ?_
        rintro ζ ⟨_, heq⟩
        have h1' := congrFun heq 1
        exact mul_left_cancel₀ hp1_ne (by simpa [g] using h1')
      have himg_fin : (g '' unitCircle).Finite := hS_not_inf.subset hg_mem.image_subset
      have huc_fin : unitCircle.Finite := by
        have hcov : unitCircle ⊆ ⋃ y ∈ g '' unitCircle, unitCircle ∩ g ⁻¹' {y} :=
          fun ζ hζ ↦ Set.mem_iUnion₂.2 ⟨g ζ, ⟨ζ, hζ, rfl⟩, ⟨hζ, rfl⟩⟩
        exact (himg_fin.biUnion hfin_fib).subset hcov
      exact infinite_unitCircle huc_fin

/-- Degenerate `ad - bc = 0` three-term witness with empty solution set: `z^2 + z^4 = 1`
satisfies `2 * 0 - 0 * 4 = 0`, `α = β = 1 ≠ 0`, and `|‖α‖ - 1| ≤ ‖β‖ ≤ ‖α‖ + 1`, yet has no
solutions in `𝕊₁²`. -/
theorem general_three_term_det_eq_zero_empty_witness :
    (2 : ℤ) * 0 - 0 * 4 = 0 ∧ (1 : ℂ) ≠ 0 ∧
      |‖(1 : ℂ)‖ - 1| ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ)‖ + 1 ∧
      {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧ p 0 ^ (2 : ℤ) * p 1 ^ (0 : ℤ) +
        (1 : ℂ) * (p 0 ^ (4 : ℤ) * p 1 ^ (0 : ℤ)) = 1} = ∅ := by
  refine ⟨rfl, one_ne_zero, by norm_num, by norm_num, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp h
  have hp0T : p 0 ∈ unitCircle := (mem_unitTorus_iff.1 hp) 0
  have heq : p 0 ^ 2 + p 0 ^ 4 = 1 := by simpa using h
  let u : ℂ := p 0 ^ 2
  have hu_norm : ‖u‖ = 1 := by simp [u, mem_unitCircle_iff.1 hp0T]
  have hu_sq : u + u ^ 2 = 1 := by dsimp [u]; linear_combination heq
  have him : u.im * (2 * u.re + 1) = 0 := by
    have h0 := congrArg Complex.im hu_sq
    simp only [Complex.add_im, sq, Complex.mul_im, Complex.one_im] at h0
    linarith
  have hnorm_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h0 := Complex.normSq_eq_norm_sq u
    rw [hu_norm, one_pow, Complex.normSq_apply, ← sq, ← sq] at h0
    exact h0
  have hre : u.re + (u.re ^ 2 - u.im ^ 2) = 1 := by
    have h0 := congrArg Complex.re hu_sq
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re] at h0
    linarith
  rcases mul_eq_zero.1 him with him0 | hre_half
  · rw [him0] at hnorm_sq hre
    have hre1 : u.re = 1 ∨ u.re = -1 := sq_eq_one_iff.1 (by linarith)
    rcases hre1 with h1 | h1 <;> rw [h1] at hre <;> norm_num at hre
  · have hre_val : u.re = -1 / 2 := by linarith
    rw [hre_val] at hnorm_sq hre
    nlinarith

/-! ### Section 5: Exercise 5.1 (`tori.tex:643`) -/

/-- Exercise 5.1 (`tori.tex:643`): the exact solution set of
`2 z^2 w^3 + 3 i z w^2 = 6/5 + 23/5 i` in `𝕊₁²` consists of the two points
`(-7/25 + 24/25 i, 3/5 - 4/5 i)` and `(3173/14125 - 13764/14125 i, -2583/2825 - 1144/2825 i)`. -/
theorem exercise_5_1 :
    {p : Fin 2 → ℂ | p ∈ unitTorus 2 ∧
        2 * p 0 ^ 2 * p 1 ^ 3 + 3 * Complex.I * p 0 * p 1 ^ 2 = 6 / 5 + 23 / 5 * Complex.I} =
      {![-7 / 25 + 24 / 25 * Complex.I, 3 / 5 - 4 / 5 * Complex.I],
       ![3173 / 14125 - 13764 / 14125 * Complex.I,
          -2583 / 2825 - 1144 / 2825 * Complex.I]} := by
  let p₁ : Fin 2 → ℂ := ![-7 / 25 + 24 / 25 * Complex.I, 3 / 5 - 4 / 5 * Complex.I]
  let p₂ : Fin 2 → ℂ :=
    ![3173 / 14125 - 13764 / 14125 * Complex.I, -2583 / 2825 - 1144 / 2825 * Complex.I]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpT, heq⟩
    have hzT : p 0 ∈ unitCircle := (mem_unitTorus_iff.1 hpT) 0
    have hwT : p 1 ∈ unitCircle := (mem_unitTorus_iff.1 hpT) 1
    have hz0 : p 0 ≠ 0 := ne_zero_of_mem_unitCircle hzT
    have hw0 : p 1 ≠ 0 := ne_zero_of_mem_unitCircle hwT
    let u : ℂ := p 0 ^ 2 * p 1 ^ 3
    let v : ℂ := p 0 * p 1 ^ 2
    have huT : u ∈ unitCircle := mul_mem_unitCircle
      (mem_unitCircle_iff.2 (by simp [mem_unitCircle_iff.1 hzT]))
      (mem_unitCircle_iff.2 (by simp [mem_unitCircle_iff.1 hwT]))
    have hvT : v ∈ unitCircle := mul_mem_unitCircle hzT
      (mem_unitCircle_iff.2 (by simp [mem_unitCircle_iff.1 hwT]))
    have huv_eq : u + (3 / 2 * Complex.I) * v = 3 / 5 + 23 / 10 * Complex.I := by
      dsimp [u, v]
      linear_combination heq / 2
    have hv_norm : ‖(3 / 5 + 23 / 10 * Complex.I) - u‖ = 3 / 2 := by
      have hsub : (3 / 5 + 23 / 10 * Complex.I) - u = (3 / 2 * Complex.I) * v := by
        linear_combination -huv_eq
      rw [hsub, norm_mul, mem_unitCircle_iff.1 hvT, mul_one]
      simp [Complex.norm_I]
    have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq u
      rw [mem_unitCircle_iff.1 huT, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
      exact h
    have hdist_sq : (3 / 5 - u.re) ^ 2 + (23 / 10 - u.im) ^ 2 = 9 / 4 := by
      have h := Complex.normSq_eq_norm_sq ((3 / 5 + 23 / 10 * Complex.I) - u)
      rw [hv_norm, Complex.normSq_apply] at h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.sub_im, Complex.add_im, Complex.mul_im] at h
      norm_num at h
      nlinarith
    have hlin : 6 * u.re + 23 * u.im = 22 := by linarith
    have hquad : (5 * u.re - 3) * (113 * u.re + 15) = 0 := by nlinarith
    have hz_rec : p 0 = u ^ 2 * v⁻¹ ^ 3 := by
      dsimp [u, v]
      field_simp [hz0, hw0]
    have hw_rec : p 1 = u⁻¹ * v ^ 2 := by
      dsimp [u, v]
      field_simp [hz0, hw0]
    rcases mul_eq_zero.1 hquad with h1 | h2
    · left
      have hre : u.re = 3 / 5 := by linarith
      have him : u.im = 4 / 5 := by linarith
      have hu_val : u = 3 / 5 + 4 / 5 * Complex.I := Complex.ext (by simp [hre]) (by simp [him])
      have hv_val : v = 1 := by
        apply mul_left_cancel₀ (show (3 / 2 * Complex.I) ≠ 0 by
          exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
        calc (3 / 2 * Complex.I) * v = (3 / 5 + 23 / 10 * Complex.I) - u := by
              linear_combination huv_eq
          _ = (3 / 5 + 23 / 10 * Complex.I) - (3 / 5 + 4 / 5 * Complex.I) := by rw [hu_val]
          _ = (3 / 2 * Complex.I) * 1 := by ring
      ext i; fin_cases i
      · change p 0 = p₁ 0
        rw [hz_rec, hu_val, hv_val]
        dsimp only [p₁, Matrix.cons_val_zero]
        rw [Complex.ext_iff]
        norm_num [pow_two, pow_three, Complex.normSq_apply, Complex.inv_re, Complex.inv_im]
      · change p 1 = p₁ 1
        rw [hw_rec, hu_val, hv_val]
        dsimp only [p₁, Matrix.cons_val_one, Matrix.head_cons]
        rw [Complex.ext_iff]
        norm_num [pow_two, pow_three, Complex.normSq_apply, Complex.inv_re, Complex.inv_im]
    · right
      have hre : u.re = -15 / 113 := by linarith
      have him : u.im = 112 / 113 := by linarith
      have hu_val : u = -15 / 113 + 112 / 113 * Complex.I :=
        Complex.ext (by simp [hre]) (by simp [him])
      have hv_val : v = 493 / 565 - 276 / 565 * Complex.I := by
        apply mul_left_cancel₀ (show (3 / 2 * Complex.I) ≠ 0 by
          exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
        have hid : (3 / 2 * Complex.I) * (493 / 565 - 276 / 565 * Complex.I) =
            (3 / 5 + 23 / 10 * Complex.I) - (-15 / 113 + 112 / 113 * Complex.I) := by
          rw [Complex.ext_iff]; norm_num
        rw [hid, ← hu_val]
        linear_combination huv_eq
      ext i; fin_cases i
      · change p 0 = p₂ 0
        rw [hz_rec, hu_val, hv_val]
        dsimp only [p₂, Matrix.cons_val_zero]
        rw [Complex.ext_iff]
        norm_num [pow_two, pow_three, Complex.normSq_apply, Complex.inv_re, Complex.inv_im]
      · change p 1 = p₂ 1
        rw [hw_rec, hu_val, hv_val]
        dsimp only [p₂, Matrix.cons_val_one, Matrix.head_cons]
        rw [Complex.ext_iff]
        norm_num [pow_two, pow_three, Complex.normSq_apply, Complex.inv_re, Complex.inv_im]
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [mem_unitTorus_iff]; intro i; fin_cases i <;>
          (rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply];
           dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
      · rw [Complex.ext_iff]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num [pow_two, pow_three]
    · refine ⟨?_, ?_⟩
      · rw [mem_unitTorus_iff]; intro i; fin_cases i <;>
          (rw [mem_unitCircle_iff, Complex.norm_def, Complex.normSq_apply];
           dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; norm_num)
      · rw [Complex.ext_iff]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num [pow_two, pow_three]

/-! ### Section 5: Exercise 5.10 (`tori.tex:661`) -/

private lemma exists_dominant_polynomial_atTop (s : Finset (Polynomial ℝ)) (hs : s.Nonempty)
    (h0 : ∀ P ∈ s, P.coeff 0 = 0) :
    ∃ P₀ ∈ s, ∀ Q ∈ s, Q ≠ P₀ →
      Filter.Tendsto (fun u : ℝ ↦ P₀.eval u - Q.eval u) Filter.atTop Filter.atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert P s hPs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨P, Finset.mem_singleton_self P, fun Q hQ hQP ↦ absurd (Finset.mem_singleton.1 hQ) hQP⟩
    · obtain ⟨P₀, hP₀s, hP₀_dom⟩ := ih hs_ne fun Q hQ ↦ h0 Q (Finset.mem_insert_of_mem hQ)
      have hdiff_ne : P - P₀ ≠ 0 := sub_ne_zero.2 fun heq ↦ hPs (heq ▸ hP₀s)
      have hdiff_deg : 0 < (P - P₀).degree := by
        refine Polynomial.natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero fun hd ↦ hdiff_ne ?_)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.coeff_sub,
          h0 P (Finset.mem_insert_self P s), h0 P₀ (Finset.mem_insert_of_mem hP₀s), sub_self,
          map_zero]
      rcases le_total 0 (P - P₀).leadingCoeff with hlead | hlead
      · refine ⟨P, Finset.mem_insert_self P s, fun Q hQ hQP ↦ ?_⟩
        have hP_P₀ :
            Filter.Tendsto (fun u : ℝ ↦ P.eval u - P₀.eval u) Filter.atTop Filter.atTop := by
          simpa using (P - P₀).tendsto_atTop_of_leadingCoeff_nonneg hdiff_deg hlead
        rcases Finset.mem_insert.1 hQ with hQ_eq | hQs
        · exact absurd hQ_eq hQP
        · by_cases hQP₀ : Q = P₀
          · exact hQP₀ ▸ hP_P₀
          · simpa only [sub_add_sub_cancel] using hP_P₀.atTop_add_atTop (hP₀_dom Q hQs hQP₀)
      · refine ⟨P₀, Finset.mem_insert_of_mem hP₀s, fun Q hQ hQP₀ ↦ ?_⟩
        rcases Finset.mem_insert.1 hQ with hQ_eq | hQs
        · have hlead' : 0 ≤ (P₀ - P).leadingCoeff := by
            rw [show P₀ - P = -(P - P₀) from (neg_sub P P₀).symm, Polynomial.leadingCoeff_neg]
            linarith
          have hdeg' : 0 < (P₀ - P).degree := by
            rw [show P₀ - P = -(P - P₀) from (neg_sub P P₀).symm, Polynomial.degree_neg]
            exact hdiff_deg
          rw [hQ_eq]; simpa using (P₀ - P).tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlead'
        · exact hP₀_dom Q hQs hQP₀

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun u ↦ ∑ i ∈ s, f i u) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simpa [Finset.sum_insert has] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma complexToReal_apply_eq {n : ℕ} (z : Fin n → ℂ) (i : Fin (2 * n)) :
    complexToReal n z i =
      if i.1 % 2 = 0 then (z ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩).re
      else (z ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩).im := by
  let k : Fin n := ⟨i.1 / 2, Nat.div_lt_of_lt_mul i.2⟩
  by_cases h : i.1 % 2 = 0
  · have hi : i = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ite_eq_left h]
    conv_lhs => rw [hi, complexToReal_even z k]
  · have hi : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [ite_eq_right h]
    conv_lhs => rw [hi, complexToReal_odd z k]

/-- Exercise 5.10 (general `n ≥ 1`): for every `n ≥ 1`,
`S_n = {(e^{it}, e^{it²}, ..., e^{it^n}) | t ∈ [0, 1]} ⊆ 𝕊₁^n` has real dimension `1` yet is
Zariski dense in `ℂ^n` (`tori.tex`, Exercise 5.10). -/
theorem exercise_5_10 {n : ℕ} (hn : 1 ≤ n) :
    let S : Set (Fin n → ℂ) :=
      {z | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        z = fun k : Fin n ↦ Complex.exp ((t ^ (k.1 + 1) : ℝ) * Complex.I)}
    S ⊆ unitTorus n ∧ realDim (complexToReal n '' S) = 1 ∧ ZariskiDenseIn S Set.univ := by
  intro S
  have hS_ut : S ⊆ unitTorus n := by
    rintro _ ⟨t, _, rfl⟩; rw [mem_unitTorus_iff]; intro k; exact exp_I_mul_mem_unitCircle _
  have hdim_ge : (1 : WithBot ℕ∞) ≤ realDim (complexToReal n '' S) := by
    let κ : Fin 1 ↪ Fin (2 * n) := ⟨fun _ ↦ ⟨0, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩
    refine le_realDim_of_interior_nonempty (κ := κ) (by omega) ?_
    let U : Set (Fin 1 → ℝ) := {y | y 0 ∈ Set.Ioo (Real.cos 1) (Real.cos 0)}
    have hU_sub : U ⊆ (fun x i ↦ x (κ i)) '' (complexToReal n '' S) := fun y hy ↦ by
      obtain ⟨t, ht, hcost⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
        Real.continuous_cos.continuousOn ⟨hy.1.le, hy.2.le⟩
      refine ⟨complexToReal n (fun k : Fin n ↦ Complex.exp ((t ^ (k.1 + 1) : ℝ) * Complex.I)),
        ⟨_, ⟨t, ht, rfl⟩, rfl⟩, funext fun i ↦ ?_⟩
      fin_cases i
      change complexToReal n _ (κ ⟨0, by omega⟩) = y ⟨0, by omega⟩
      rw [show κ ⟨0, by omega⟩ = ⟨2 * (⟨0, hn⟩ : Fin n).1, by omega⟩ from rfl,
        complexToReal_even]
      simpa [Complex.exp_ofReal_mul_I_re] using hcost
    exact ⟨fun _ ↦ (Real.cos 1 + Real.cos 0) / 2, mem_interior.2 ⟨U, hU_sub,
      isOpen_Ioo.preimage (continuous_apply 0), by
        have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨zero_le_one, le_trans one_le_two Real.two_le_pi⟩ zero_lt_one
        exact ⟨by linarith, by linarith⟩⟩⟩
  have hdim_le : realDim (complexToReal n '' S) ≤ 1 := by
    refine realDim_le_of_forall_empty fun k hk h1k κ ↦ ?_
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    let f : ℝ → (Fin k → ℝ) := fun t i ↦
      if (κ i).1 % 2 = 0 then
        (Complex.exp ((t ^ (((κ i).1 / 2) + 1) : ℝ) * Complex.I)).re
      else
        (Complex.exp ((t ^ (((κ i).1 / 2) + 1) : ℝ) * Complex.I)).im
    have hf : Differentiable ℝ f := differentiable_pi.2 fun i ↦ by
      have hcoord : ∀ j : ℕ, Differentiable ℝ
          (fun t : ℝ ↦ Complex.exp ((t ^ (j + 1) : ℝ) * Complex.I)) := fun j ↦
        Complex.differentiable_exp.comp
          ((Complex.ofRealCLM.differentiable.comp (differentiable_id.pow (j + 1))).mul_const
            Complex.I)
      by_cases hev : (κ i).1 % 2 = 0
      · have hfn : (fun t ↦ f t i) = fun t ↦
            (Complex.exp ((t ^ (((κ i).1 / 2) + 1) : ℝ) * Complex.I)).re :=
          funext fun t ↦ ite_eq_left_iff.2 fun h0 ↦ absurd hev h0
        rw [hfn]; exact Complex.reCLM.differentiable.comp (hcoord _)
      · have hfn : (fun t ↦ f t i) = fun t ↦
            (Complex.exp ((t ^ (((κ i).1 / 2) + 1) : ℝ) * Complex.I)).im :=
          funext fun t ↦ ite_eq_right_iff.2 fun h0 ↦ absurd h0 hev
        rw [hfn]; exact Complex.imCLM.differentiable.comp (hcoord _)
    have himg : (fun x i ↦ x (κ i)) '' (complexToReal n '' S) = f '' Set.Icc 0 1 := by
      have hpt : ∀ t : ℝ, (fun i ↦ complexToReal n
          (fun j : Fin n ↦ Complex.exp ((t ^ (j.1 + 1) : ℝ) * Complex.I)) (κ i)) = f t :=
        fun t ↦ funext fun i ↦ by simp only [complexToReal_apply_eq, f]
      ext z; constructor
      · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, (hpt t).symm⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hpt t⟩
    have hpos := isOpen_interior.measure_pos MeasureTheory.volume ⟨y, hy⟩
    have hle0 : MeasureTheory.volume
        (interior ((fun x i ↦ x (κ i)) '' (complexToReal n '' S))) ≤ 0 := by
      refine le_trans (MeasureTheory.measure_mono interior_subset) ?_
      rw [himg]
      have hzero : MeasureTheory.volume (f '' Set.Icc (0 : ℝ) 1) = 0 :=
        hf.differentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank MeasureTheory.volume
          (by simp only [Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
              exact h1k)
      exact hzero.le
    exact absurd (lt_of_lt_of_le hpos hle0) (lt_irrefl 0)
  have hzd : ZariskiDenseIn S Set.univ := by
    rw [zariskiDenseIn_iff]
    refine ⟨Set.subset_univ _, fun p hp x _ ↦ ?_⟩
    by_contra hx0
    have hp0 : p ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
    let f : ℂ → ℂ := fun t ↦
      MvPolynomial.eval (fun k : Fin n ↦ Complex.exp (t ^ (k.1 + 1) * Complex.I)) p
    have hf_an : AnalyticOnNhd ℂ f Set.univ := by
      have hterm : ∀ q : MvPolynomial (Fin n) ℂ, AnalyticOnNhd ℂ
          (fun t : ℂ ↦
            MvPolynomial.eval (fun k : Fin n ↦ Complex.exp (t ^ (k.1 + 1) * Complex.I)) q)
          Set.univ := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C c => simpa using analyticOnNhd_const
        | add q₁ q₂ h₁ h₂ =>
          convert h₁.add h₂ using 1; ext t; exact map_add _ _ _
        | mul_X q₁ k h₁ =>
          simp only [map_mul, MvPolynomial.eval_X]
          exact h₁.mul
            (AnalyticOnNhd.cexp ((analyticOnNhd_id.pow (k.1 + 1)).mul analyticOnNhd_const))
      exact hterm p
    have hf_freq : ∃ᶠ t in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f t = 0 := by
      rw [Metric.nhdsWithin_basis_ball.frequently_iff]
      intro ε hε
      let r : ℝ := min (ε / 2) 1
      have hr0 : 0 < r := lt_min (half_pos hε) zero_lt_one
      refine ⟨(r : ℂ), ⟨?_, Complex.ofReal_ne_zero.2 hr0.ne'⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · have heq : (fun k : Fin n ↦ Complex.exp (((r : ℂ) ^ (k.1 + 1)) * Complex.I)) =
            fun k : Fin n ↦ Complex.exp ((r ^ (k.1 + 1) : ℝ) * Complex.I) := by
          ext k; push_cast; rfl
        dsimp only [f]; rw [heq]; exact hp _ ⟨r, ⟨hr0.le, min_le_right _ _⟩, rfl⟩
    have hf0 : ∀ t : ℂ, f t = 0 := fun t ↦
      congrFun (hf_an.eq_of_frequently_eq analyticOnNhd_const hf_freq) t
    let θ : ℝ := Real.pi / (4 * (n : ℝ))
    let ζ : ℂ := Complex.exp ((-(θ : ℂ)) * Complex.I)
    let c : Fin n → ℝ := fun k ↦ Real.sin ((k.1 + 1 : ℝ) * θ)
    have hc_pos : ∀ k : Fin n, 0 < c k := fun k ↦ by
      have hk : (k.1 + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have harg_lt : (k.1 + 1 : ℝ) * θ < Real.pi := by
        calc (k.1 + 1 : ℝ) * θ ≤ n * (Real.pi / (4 * n)) :=
              mul_le_mul_of_nonneg_right hk (by positivity)
          _ = Real.pi / 4 := by field_simp [hn0.ne']
          _ < Real.pi := by linarith [Real.pi_pos]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) harg_lt
    let P : (Fin n →₀ ℕ) → Polynomial ℝ := fun m ↦
      ∑ k : Fin n, Polynomial.C ((m k : ℝ) * c k) * Polynomial.X ^ (k.1 + 1)
    have hP_inj : Set.InjOn P (p.support : Set (Fin n →₀ ℕ)) := fun m₁ _ m₂ _ heq ↦ by
      ext k
      have hcf := congrArg (fun g : Polynomial ℝ ↦ Polynomial.lcoeff ℝ (k.1 + 1) g) heq
      have hsum (m : Fin n →₀ ℕ) :
          Polynomial.lcoeff ℝ (k.1 + 1) (P m) = (m k : ℝ) * c k := by
        simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single k
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hj)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hsum m₁, hsum m₂] at hcf
      exact Nat.cast_injective (mul_right_cancel₀ (hc_pos k).ne' hcf)
    have hP0 : ∀ Q ∈ p.support.image P, Q.coeff 0 = 0 := by
      rintro Q hQ; obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hQ
      rw [← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
    obtain ⟨Q₀, hQ₀, hQ₀_dom⟩ := exists_dominant_polynomial_atTop (p.support.image P)
      ((MvPolynomial.support_nonempty.2 hp0).image P) hP0
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.mem_image.1 hQ₀
    subst hm₀_eq
    have hexp_eval : ∀ (u : ℝ) (m : Fin n →₀ ℕ),
        ‖Complex.exp (∑ k : Fin n, (m k : ℂ) * ((((u : ℂ) * ζ) ^ (k.1 + 1)) * Complex.I))‖ =
          Real.exp ((P m).eval u) := fun u m ↦ by
      rw [Complex.norm_exp]; congr 1
      rw [Complex.re_sum]
      change _ = (Polynomial.evalRingHom u) (∑ k : Fin n,
        Polynomial.C ((m k : ℝ) * c k) * Polynomial.X ^ (k.1 + 1))
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hζpow : ζ ^ (k.1 + 1) =
          Complex.exp (((-((k.1 + 1 : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
        simp only [ζ, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [mul_pow, ← Complex.ofReal_pow, hζpow, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.natCast_im, Real.sin_neg, c]
      ring
    have hbound : ∀ u : ℝ, ‖p.coeff m₀‖ ≤
        ∑ m ∈ p.support.erase m₀,
          ‖p.coeff m‖ * Real.exp ((P m).eval u - (P m₀).eval u) := fun u ↦ by
      let t := (u : ℂ) * ζ
      let E : (Fin n →₀ ℕ) → ℂ := fun m ↦
        Complex.exp (∑ k : Fin n, (m k : ℂ) * (t ^ (k.1 + 1) * Complex.I))
      have hfu : f t = ∑ m ∈ p.support, p.coeff m * E m := by
        dsimp only [f]; rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; simp only [E, Complex.exp_sum, ← Complex.exp_nat_mul]
      have hsplit : p.coeff m₀ * E m₀ = - ∑ m ∈ p.support.erase m₀, p.coeff m * E m := by
        have h0 := hf0 t; rw [hfu, ← Finset.add_sum_erase p.support _ hm₀] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hdiv : p.coeff m₀ = - ∑ m ∈ p.support.erase m₀, p.coeff m * (E m / E m₀) := by
        rw [← mul_inv_cancel_right₀ (Complex.exp_ne_zero _) (p.coeff m₀),
          show p.coeff m₀ * E m₀ * (E m₀)⁻¹ = (- ∑ m ∈ p.support.erase m₀, p.coeff m * E m) *
            (E m₀)⁻¹ from congrArg (· * (E m₀)⁻¹) hsplit, neg_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
      calc ‖p.coeff m₀‖
          = ‖∑ m ∈ p.support.erase m₀, p.coeff m * (E m / E m₀)‖ := by rw [hdiv, norm_neg]
        _ ≤ ∑ m ∈ p.support.erase m₀, ‖p.coeff m * (E m / E m₀)‖ := norm_sum_le _ _
        _ = ∑ m ∈ p.support.erase m₀, ‖p.coeff m‖ * Real.exp ((P m).eval u - (P m₀).eval u) :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [norm_mul, norm_div, hexp_eval u m, hexp_eval u m₀, Real.exp_sub]
    have htend0 : Filter.Tendsto (fun u : ℝ ↦
        ∑ m ∈ p.support.erase m₀, ‖p.coeff m‖ * Real.exp ((P m).eval u - (P m₀).eval u))
        Filter.atTop (nhds 0) :=
      tendsto_finset_sum_zero (p.support.erase m₀) _ fun m hm ↦ by
        have hne : P m ≠ P m₀ := fun heq ↦
          (Finset.mem_erase.1 hm).1 (hP_inj (Finset.mem_erase.1 hm).2 hm₀ heq)
        have hneg := Filter.tendsto_neg_atTop_atBot.comp
          (hQ₀_dom (P m) (Finset.mem_image_of_mem P (Finset.mem_erase.1 hm).2) hne)
        have htend_neg : Filter.Tendsto (fun u : ℝ ↦ (P m).eval u - (P m₀).eval u)
            Filter.atTop Filter.atBot := by simpa [Function.comp_def, neg_sub] using hneg
        simpa using Filter.Tendsto.const_mul ‖p.coeff m‖ (Real.tendsto_exp_atBot.comp htend_neg)
    exact (MvPolynomial.mem_support_iff.1 hm₀)
      (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 hbound))
  exact ⟨hS_ut, le_antisymm hdim_le hdim_ge, hzd⟩

/-- Exercise 5.10 (`n = 2` special case): `{(e^{it}, e^{it²}) | t ∈ [0, 1]} ⊆ 𝕊₁²` has real
dimension `1` and is Zariski dense in `ℂ²` (`tori.tex`, Exercise 5.10). -/
theorem exercise_5_10_finTwo :
    let S : Set (Fin 2 → ℂ) :=
      {z | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        z = fun k : Fin 2 ↦ Complex.exp ((t ^ (k.1 + 1) : ℝ) * Complex.I)}
    S ⊆ unitTorus 2 ∧ realDim (complexToReal 2 '' S) = 1 ∧ ZariskiDenseIn S Set.univ :=
  exercise_5_10 (by omega)

end Papers.arxiv_2409_12867

end
