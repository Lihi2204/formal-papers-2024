module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Defs
import CslibFrontier.Computability.QueryComplexity.Threshold
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_08385.AndOrSimulation
import Papers.arxiv_2407_08385.FullSignDegree
import Papers.arxiv_2407_08385.MajorityAmplification
import Papers.arxiv_2407_08385.MajorityFormulas
import Papers.arxiv_2407_08385.Robustification
import Papers.arxiv_2407_08385.TreeUpperBounds

/-!
# Approximate degree composition for recursive Boolean functions

This module proves Theorem 1.2 (composition for `Maj_3^d` and `(AND_2 ∘ OR_2)^d`) and Theorem 1.1
(composition for general recursive functions `h^d` as inner or outer function, for all
`h ∉ {AND_t, OR_t}`; the outer `h ∈ {AND_t, OR_t}` case is completed via Theorem 2.10 in
`SymmetricComposition`).

## Main results

* `Papers.arxiv_2407_08385.theorem_1_2_recMaj_inner`,
  `Papers.arxiv_2407_08385.theorem_1_2_recMaj_outer`,
  `Papers.arxiv_2407_08385.theorem_1_2_andOr_inner`,
  `Papers.arxiv_2407_08385.theorem_1_2_andOr_outer`: Theorem 1.2.
* `Papers.arxiv_2407_08385.theorem_1_1_inner`,
  `Papers.arxiv_2407_08385.theorem_1_1_inner_polylog`: Theorem 1.1 (part 2, inner `h^d`).
* `Papers.arxiv_2407_08385.theorem_1_1_outer_non_and_or`,
  `Papers.arxiv_2407_08385.theorem_1_1_outer_non_and_or_polylog`: Theorem 1.1 (part 1, outer
  `h^d` for `h ∉ {AND_t, OR_t}`).
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Helper lemmas for composition and recursive powers -/

private theorem approxDegree_eq_zero_of_const {n : ℕ} {f : BooleanFunction n}
    (hf : ∀ x y : BitString n, f x = f y) (ε : ℝ≥0) : approxDegree ε f = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Nat.le_zero.1 (by simpa using approxDegree_le_card (ε := ε) (f := f))
  · refine Nat.le_zero.1 (approxDegree_le_of_mem_lowDegree
      (p := fun _ => bitVal ℝ (f (fun _ => false)))
      (const_mem_lowDegree 0 _) fun x => ?_)
    rw [hf x (fun _ => false), sub_self, abs_zero]
    exact ε.coe_nonneg

private theorem exists_bool_of_approxDegree_pos {n : ℕ} {f : BooleanFunction n} {ε : ℝ≥0}
    (hpos : 0 < approxDegree ε f) :
    (∃ x₀ : BitString n, f x₀ = false) ∧ (∃ x₁ : BitString n, f x₁ = true) := by
  have hnc : ¬∀ x y : BitString n, f x = f y := fun hc =>
    Nat.ne_of_gt hpos (approxDegree_eq_zero_of_const hc ε)
  push Not at hnc
  obtain ⟨x, y, hxy⟩ := hnc
  cases hx : f x <;> cases hy : f y
  · exact absurd (hx.trans hy.symm) hxy
  · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
  · exact absurd (hx.trans hy.symm) hxy

private theorem isProjection_recBool_cast {t a b : ℕ} (h : BooleanFunction t) (hab : a = b) :
    IsProjection (recBool h a) (recBool h b) := by
  subst hab
  exact IsProjection.refl _

private theorem approxDegree_boolComp_recBool_comm_inner {n t r d : ℕ}
    (f : BooleanFunction n) (h : BooleanFunction t) (ε : ℝ≥0) :
    approxDegree ε (boolComp f (boolComp (recBool h r) (recBool h d))) =
      approxDegree ε (boolComp (boolComp f (recBool h d)) (recBool h r)) := by
  have h1 : IsProjection (boolComp f (boolComp (recBool h r) (recBool h d)))
      (boolComp (boolComp f (recBool h d)) (recBool h r)) := by
    refine (IsProjection.boolComp_right f (isProjection_comp_to_recBool_add h r d)).trans ?_
    refine (IsProjection.boolComp_right f
      (isProjection_recBool_cast h (Nat.add_comm r d))).trans ?_
    refine (IsProjection.boolComp_right f (isProjection_recBool_add_to_comp h d r)).trans ?_
    exact isProjection_boolComp_assoc_left f (recBool h d) (recBool h r)
  have h2 : IsProjection (boolComp (boolComp f (recBool h d)) (recBool h r))
      (boolComp f (boolComp (recBool h r) (recBool h d))) := by
    refine (isProjection_boolComp_assoc_right f (recBool h d) (recBool h r)).trans ?_
    refine (IsProjection.boolComp_right f (isProjection_comp_to_recBool_add h d r)).trans ?_
    refine (IsProjection.boolComp_right f
      (isProjection_recBool_cast h (Nat.add_comm d r))).trans ?_
    exact IsProjection.boolComp_right f (isProjection_recBool_add_to_comp h r d)
  exact le_antisymm (h1.approxDegree_le ε) (h2.approxDegree_le ε)

private theorem approxDegree_boolComp_recBool_comm_outer {m t r d : ℕ}
    (h : BooleanFunction t) (g : BooleanFunction m) (ε : ℝ≥0) :
    approxDegree ε (boolComp (recBool h d) (boolComp (recBool h r) g)) =
      approxDegree ε (boolComp (recBool h r) (boolComp (recBool h d) g)) := by
  have key (a b : ℕ) :
      approxDegree ε (boolComp (recBool h a) (boolComp (recBool h b) g)) ≤
        approxDegree ε (boolComp (recBool h b) (boolComp (recBool h a) g)) := by
    by_cases hsurj : (∃ x₀, g x₀ = false) ∧ (∃ x₁, g x₁ = true)
    · have hproj : IsProjection (boolComp (recBool h a) (boolComp (recBool h b) g))
          (boolComp (recBool h b) (boolComp (recBool h a) g)) := by
        refine (isProjection_boolComp_assoc_left (recBool h a) (recBool h b) g).trans ?_
        refine (IsProjection.boolComp_left g (isProjection_comp_to_recBool_add h a b)
          hsurj.1 hsurj.2).trans ?_
        refine (IsProjection.boolComp_left g (isProjection_recBool_cast h (Nat.add_comm a b))
          hsurj.1 hsurj.2).trans ?_
        refine (IsProjection.boolComp_left g (isProjection_recBool_add_to_comp h b a)
          hsurj.1 hsurj.2).trans ?_
        exact isProjection_boolComp_assoc_right (recBool h b) (recBool h a) g
      exact hproj.approxDegree_le ε
    · have hconst : ∀ x y : BitString m, g x = g y := by
        intro x y
        by_contra hne
        apply hsurj
        cases hx : g x <;> cases hy : g y
        · exact absurd (hx.trans hy.symm) hne
        · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        · exact absurd (hx.trans hy.symm) hne
      have hzero : approxDegree ε (boolComp (recBool h a) (boolComp (recBool h b) g)) = 0 := by
        refine approxDegree_eq_zero_of_const (fun x y => ?_) ε
        simp only [boolComp_apply]
        congr 1; funext i; congr 1; funext j; exact hconst _ _
      rw [hzero]; exact Nat.zero_le _
  exact le_antisymm (key d r) (key r d)

private theorem two_pow_clog_le (k : ℕ) : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
  rcases le_or_gt k 1 with hk | hk
  · interval_cases k <;> simp
  · have hlt : Nat.clog 2 k - 1 < Nat.clog 2 k :=
      Nat.sub_lt (Nat.clog_pos (by decide) hk) Nat.one_pos
    have hpow : 2 ^ (Nat.clog 2 k - 1) < k :=
      (Nat.lt_clog_iff_pow_lt (by decide)).1 hlt
    have h1 : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      have hpos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) hk
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ, mul_comm]
    omega

private theorem maj3_surj :
    (∃ x₀ : BitString 3, maj3 x₀ = false) ∧ (∃ x₁ : BitString 3, maj3 x₁ = true) :=
  ⟨⟨fun _ => false, by rw [maj3_apply]; decide⟩,
   ⟨fun _ => true, by rw [maj3_apply]; decide⟩⟩

private theorem andOr2_surj :
    (∃ x₀ : BitString 4, andOr2 x₀ = false) ∧ (∃ x₁ : BitString 4, andOr2 x₁ = true) :=
  ⟨⟨fun _ => false, by rw [andOr2_apply]; decide⟩,
   ⟨fun _ => true, by rw [andOr2_apply]; decide⟩⟩

/-! ### Theorem 1.2: Composition for recursive Majority and alternating AND-OR trees -/

private theorem recBool_inner_comp_step {n t d r k B C₁ C₂ : ℕ}
    (f : BooleanFunction n) (h : BooleanFunction t)
    (hsurj : (∃ x₀, h x₀ = false) ∧ (∃ x₁, h x₁ = true))
    (hproj : IsProjection (majority (2 * k + 1)) (recBool h r))
    (hB : approxDegree (1 / 3) (recBool h r) ≤ B)
    (hamp : approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d) ≤
      C₁ * approxDegree (1 / 3) (boolComp f (boolComp (majority (2 * k + 1)) (recBool h d))))
    (hrob : approxDegree (1 / 3) (boolComp (boolComp f (recBool h d)) (recBool h r)) ≤
      C₂ * approxDegree (1 / 3) (boolComp f (recBool h d)) * approxDegree (1 / 3) (recBool h r)) :
    approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d) ≤
      C₁ * C₂ * B * approxDegree (1 / 3) (boolComp f (recBool h d)) := by
  obtain ⟨hx0, hx1⟩ := exists_recBool_eq hsurj.1 hsurj.2 d
  have hstep1 :
      approxDegree (1 / 3) (boolComp f (boolComp (majority (2 * k + 1)) (recBool h d))) ≤
        approxDegree (1 / 3) (boolComp f (boolComp (recBool h r) (recBool h d))) :=
    (IsProjection.boolComp_right f
      (IsProjection.boolComp_left (recBool h d) hproj hx0 hx1)).approxDegree_le _
  rw [approxDegree_boolComp_recBool_comm_inner] at hstep1
  calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d)
      ≤ C₁ * approxDegree (1 / 3) (boolComp f (boolComp (majority (2 * k + 1)) (recBool h d))) :=
        hamp
    _ ≤ C₁ * approxDegree (1 / 3) (boolComp (boolComp f (recBool h d)) (recBool h r)) :=
        Nat.mul_le_mul_left _ hstep1
    _ ≤ C₁ * (C₂ * approxDegree (1 / 3) (boolComp f (recBool h d)) *
          approxDegree (1 / 3) (recBool h r)) :=
        Nat.mul_le_mul_left _ hrob
    _ ≤ C₁ * (C₂ * approxDegree (1 / 3) (boolComp f (recBool h d)) * B) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB)
    _ = C₁ * C₂ * B * approxDegree (1 / 3) (boolComp f (recBool h d)) := by ring

private theorem recBool_outer_comp_step {m t d r k B C₁ C₂ : ℕ}
    (h : BooleanFunction t) (g : BooleanFunction m)
    (hproj : IsProjection (majority (2 * k + 1)) (recBool h r))
    (hB : approxDegree (1 / 3) (recBool h r) ≤ B)
    (hamp : approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g ≤
      C₁ * approxDegree (1 / 3) (boolComp (recBool h d) (boolComp (majority (2 * k + 1)) g)))
    (hrob : approxDegree (1 / 3) (boolComp (recBool h r) (boolComp (recBool h d) g)) ≤
      C₂ * approxDegree (1 / 3) (recBool h r) * approxDegree (1 / 3) (boolComp (recBool h d) g)) :
    approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g ≤
      C₁ * C₂ * B * approxDegree (1 / 3) (boolComp (recBool h d) g) := by
  rcases Nat.eq_zero_or_pos (approxDegree (1 / 3) g) with hg0 | hgpos
  · rw [hg0, mul_zero]; exact Nat.zero_le _
  · obtain ⟨hx0, hx1⟩ := exists_bool_of_approxDegree_pos hgpos
    have hstep1 :
        approxDegree (1 / 3) (boolComp (recBool h d) (boolComp (majority (2 * k + 1)) g)) ≤
          approxDegree (1 / 3) (boolComp (recBool h d) (boolComp (recBool h r) g)) :=
      (IsProjection.boolComp_right (recBool h d)
        (IsProjection.boolComp_left g hproj hx0 hx1)).approxDegree_le _
    rw [approxDegree_boolComp_recBool_comm_outer] at hstep1
    calc approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g
        ≤ C₁ * approxDegree (1 / 3)
            (boolComp (recBool h d) (boolComp (majority (2 * k + 1)) g)) :=
          hamp
      _ ≤ C₁ * approxDegree (1 / 3) (boolComp (recBool h r) (boolComp (recBool h d) g)) :=
          Nat.mul_le_mul_left _ hstep1
      _ ≤ C₁ * (C₂ * approxDegree (1 / 3) (recBool h r) *
            approxDegree (1 / 3) (boolComp (recBool h d) g)) :=
          Nat.mul_le_mul_left _ hrob
      _ ≤ C₁ * (C₂ * B * approxDegree (1 / 3) (boolComp (recBool h d) g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB))
      _ = C₁ * C₂ * B * approxDegree (1 / 3) (boolComp (recBool h d) g) := by ring

private theorem two_pow_five_clog_bound (s c : ℕ) :
    2 ^ (5 * Nat.clog 2 s + c) ≤ 2 ^ c * (2 * s + 1) ^ 5 := by
  rw [pow_add, pow_mul, mul_comm (2 ^ c)]
  have h := two_pow_clog_le s
  have h5 : (2 ^ Nat.clog 2 s) ^ 5 ≤ (2 * s + 1) ^ 5 := Nat.pow_le_pow_left h 5
  calc (2 ^ 5) ^ Nat.clog 2 s * 2 ^ c
      = (2 ^ Nat.clog 2 s) ^ 5 * 2 ^ c := by rw [← pow_mul, mul_comm 5, pow_mul]
    _ ≤ (2 * s + 1) ^ 5 * 2 ^ c := Nat.mul_le_mul_right _ h5

/-- **Theorem 1.2 (part 1 — `Maj_3^d` inner)**:
`adeg(f ∘ Maj_3^d) = Ω(adeg(f) · adeg(Maj_3^d) / (log n)^5)` for every `f : {0,1}^n → {0,1}`
(`n ≥ 1`) and every depth `d`. -/
theorem theorem_1_2_recMaj_inner :
    ∃ C : ℕ, 0 < C ∧ ∀ {n d : ℕ}, 1 ≤ n → ∀ (f : BooleanFunction n),
      approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool maj3 d) ≤
        C * (Nat.clog 2 (n + 1) + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp f (recBool maj3 d)) := by
  obtain ⟨C₁, hC₁, hamp⟩ := lemma_1_3_maj_amplification
  obtain ⟨C₂, hC₂, hrob⟩ := theorem_2_6_robust_comp
  refine ⟨C₁ * C₂ * 288 * 2 ^ 8 * 25 ^ 5, by positivity, fun {n d} hn f => ?_⟩
  set L := Nat.clog 2 (n + 1)
  set k := 2 * L + 4
  obtain ⟨r, hr, hproj⟩ := theorem_2_11_goldreich_maj (2 * k + 1)
  have hB : approxDegree (1 / 3) (recBool maj3 r) ≤ 288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 8) :=
    (corollary_3_4_recMaj_adeg_ub r).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
  have hstep := recBool_inner_comp_step f maj3 maj3_surj hproj hB
    (hamp hn (by omega) f (recBool maj3 d)) (hrob (boolComp f (recBool maj3 d)) (recBool maj3 r))
  have hpow : 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 8) ≤ 2 ^ 8 * (25 * (L + 1)) ^ 5 := by
    refine (two_pow_five_clog_bound (2 * k + 3) 8).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_left (by omega) 5
  calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool maj3 d)
      ≤ C₁ * C₂ * (288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 8)) *
          approxDegree (1 / 3) (boolComp f (recBool maj3 d)) := hstep
    _ ≤ C₁ * C₂ * (288 * (2 ^ 8 * (25 * (L + 1)) ^ 5)) *
          approxDegree (1 / 3) (boolComp f (recBool maj3 d)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
    _ = C₁ * C₂ * 288 * 2 ^ 8 * 25 ^ 5 * (L + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp f (recBool maj3 d)) := by rw [mul_pow]; ring

/-- **Theorem 1.2 (part 2 — `Maj_3^d` outer)**:
`adeg(Maj_3^d ∘ g) = Ω(adeg(Maj_3^d) · adeg(g) / (log(3^d))^5)` for every depth `d` and every
`g : {0,1}^m → {0,1}`. -/
theorem theorem_1_2_recMaj_outer :
    ∃ C : ℕ, 0 < C ∧ ∀ {d m : ℕ} (g : BooleanFunction m),
      approxDegree (1 / 3) (recBool maj3 d) * approxDegree (1 / 3) g ≤
        C * (Nat.clog 2 (3 ^ d + 1) + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp (recBool maj3 d) g) := by
  obtain ⟨C₁, hC₁, hamp⟩ := lemma_1_3_maj_amplification
  obtain ⟨C₂, hC₂, hrob⟩ := theorem_2_6_robust_comp
  refine ⟨C₁ * C₂ * 288 * 2 ^ 8 * 25 ^ 5, by positivity, fun {d m} g => ?_⟩
  have hn : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  set L := Nat.clog 2 (3 ^ d + 1)
  set k := 2 * L + 4
  obtain ⟨r, hr, hproj⟩ := theorem_2_11_goldreich_maj (2 * k + 1)
  have hB : approxDegree (1 / 3) (recBool maj3 r) ≤ 288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 8) :=
    (corollary_3_4_recMaj_adeg_ub r).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
  have hstep := recBool_outer_comp_step maj3 g hproj hB
    (hamp hn (by omega) (recBool maj3 d) g) (hrob (recBool maj3 r) (boolComp (recBool maj3 d) g))
  have hpow : 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 8) ≤ 2 ^ 8 * (25 * (L + 1)) ^ 5 := by
    refine (two_pow_five_clog_bound (2 * k + 3) 8).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_left (by omega) 5
  calc approxDegree (1 / 3) (recBool maj3 d) * approxDegree (1 / 3) g
      ≤ C₁ * C₂ * (288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 8)) *
          approxDegree (1 / 3) (boolComp (recBool maj3 d) g) := hstep
    _ ≤ C₁ * C₂ * (288 * (2 ^ 8 * (25 * (L + 1)) ^ 5)) *
          approxDegree (1 / 3) (boolComp (recBool maj3 d) g) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
    _ = C₁ * C₂ * 288 * 2 ^ 8 * 25 ^ 5 * (L + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp (recBool maj3 d) g) := by rw [mul_pow]; ring

/-- **Theorem 1.2 (part 3 — `(AND_2 ∘ OR_2)^d` inner)**:
`adeg(f ∘ (AND_2 ∘ OR_2)^d) = Ω(adeg(f) · adeg((AND_2 ∘ OR_2)^d) / (log n)^5)` for every
`f : {0,1}^n → {0,1}` (`n ≥ 1`) and every depth `d`. -/
theorem theorem_1_2_andOr_inner :
    ∃ C : ℕ, 0 < C ∧ ∀ {n d : ℕ}, 1 ≤ n → ∀ (f : BooleanFunction n),
      approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool andOr2 d) ≤
        C * (Nat.clog 2 (n + 1) + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp f (recBool andOr2 d)) := by
  obtain ⟨C₁, hC₁, hamp⟩ := lemma_1_3_maj_amplification
  obtain ⟨C₂, hC₂, hrob⟩ := theorem_2_6_robust_comp
  refine ⟨C₁ * C₂ * 288 * 2 ^ 27 * 25 ^ 5, by positivity, fun {n d} hn f => ?_⟩
  set L := Nat.clog 2 (n + 1)
  set k := 2 * L + 4
  obtain ⟨r, hr, hproj⟩ := theorem_2_12_valiant_maj (2 * k + 1)
  have hB : approxDegree (1 / 3) (recBool andOr2 r) ≤
      288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 27) :=
    (corollary_3_6_andOr_adeg_ub r).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
  have hstep := recBool_inner_comp_step f andOr2 andOr2_surj hproj hB
    (hamp hn (by omega) f (recBool andOr2 d))
    (hrob (boolComp f (recBool andOr2 d)) (recBool andOr2 r))
  have hpow : 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 27) ≤ 2 ^ 27 * (25 * (L + 1)) ^ 5 := by
    refine (two_pow_five_clog_bound (2 * k + 3) 27).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_left (by omega) 5
  calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool andOr2 d)
      ≤ C₁ * C₂ * (288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 27)) *
          approxDegree (1 / 3) (boolComp f (recBool andOr2 d)) := hstep
    _ ≤ C₁ * C₂ * (288 * (2 ^ 27 * (25 * (L + 1)) ^ 5)) *
          approxDegree (1 / 3) (boolComp f (recBool andOr2 d)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
    _ = C₁ * C₂ * 288 * 2 ^ 27 * 25 ^ 5 * (L + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp f (recBool andOr2 d)) := by rw [mul_pow]; ring

/-- **Theorem 1.2 (part 4 — `(AND_2 ∘ OR_2)^d` outer)**:
`adeg((AND_2 ∘ OR_2)^d ∘ g) = Ω(adeg((AND_2 ∘ OR_2)^d) · adeg(g) / (log(4^d))^5)` for every
depth `d` and every `g : {0,1}^m → {0,1}`. -/
theorem theorem_1_2_andOr_outer :
    ∃ C : ℕ, 0 < C ∧ ∀ {d m : ℕ} (g : BooleanFunction m),
      approxDegree (1 / 3) (recBool andOr2 d) * approxDegree (1 / 3) g ≤
        C * (Nat.clog 2 (4 ^ d + 1) + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp (recBool andOr2 d) g) := by
  obtain ⟨C₁, hC₁, hamp⟩ := lemma_1_3_maj_amplification
  obtain ⟨C₂, hC₂, hrob⟩ := theorem_2_6_robust_comp
  refine ⟨C₁ * C₂ * 288 * 2 ^ 27 * 25 ^ 5, by positivity, fun {d m} g => ?_⟩
  have hn : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by decide)
  set L := Nat.clog 2 (4 ^ d + 1)
  set k := 2 * L + 4
  obtain ⟨r, hr, hproj⟩ := theorem_2_12_valiant_maj (2 * k + 1)
  have hB : approxDegree (1 / 3) (recBool andOr2 r) ≤
      288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 27) :=
    (corollary_3_6_andOr_adeg_ub r).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
  have hstep := recBool_outer_comp_step andOr2 g hproj hB
    (hamp hn (by omega) (recBool andOr2 d) g)
    (hrob (recBool andOr2 r) (boolComp (recBool andOr2 d) g))
  have hpow : 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 27) ≤ 2 ^ 27 * (25 * (L + 1)) ^ 5 := by
    refine (two_pow_five_clog_bound (2 * k + 3) 27).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_left (by omega) 5
  calc approxDegree (1 / 3) (recBool andOr2 d) * approxDegree (1 / 3) g
      ≤ C₁ * C₂ * (288 * 2 ^ (5 * Nat.clog 2 (2 * k + 3) + 27)) *
          approxDegree (1 / 3) (boolComp (recBool andOr2 d) g) := hstep
    _ ≤ C₁ * C₂ * (288 * (2 ^ 27 * (25 * (L + 1)) ^ 5)) *
          approxDegree (1 / 3) (boolComp (recBool andOr2 d) g) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
    _ = C₁ * C₂ * 288 * 2 ^ 27 * 25 ^ 5 * (L + 1) ^ 5 *
          approxDegree (1 / 3) (boolComp (recBool andOr2 d) g) := by rw [mul_pow]; ring

/-! ### Recursive parity and majority simulation by general `h` -/

private theorem recBool_parity_or_not {t : ℕ} (h : BooleanFunction t)
    (hh : h = parity t ∨ h = fun x => !parity t x) (d : ℕ) :
    recBool h d = parity (t ^ d) ∨ recBool h d = fun x => !parity (t ^ d) x := by
  induction d with
  | zero =>
    left; funext x
    rw [recBool_zero]
    have h1 (y : BitString 1) : y 0 = parity 1 y := by
      rw [parity, parityOn_eq_sum, Fin.sum_univ_one]
    exact h1 x
  | succ d ih =>
    have hcomp_par (a b : Bool) (f : BooleanFunction (t ^ d)) (g : BooleanFunction t)
        (hf : ∀ z, f z = xor (parity (t ^ d) z) a) (hg : ∀ y, g y = xor (parity t y) b) :
        ∀ x : BitString (t ^ (d + 1)),
          boolComp f g x =
            xor (parity (t ^ (d + 1)) x) (xor a (b && decide (Odd (t ^ d)))) := by
      intro x
      change f (fun i => g (splitBlock (x : BitString (t ^ d * t)) i)) = _
      simp only [hf, hg]
      have hpar_sum : parity (t ^ d) (fun i => xor (parity t (splitBlock x i)) b) =
          xor (parity (t ^ (d + 1)) x) (b && decide (Odd (t ^ d))) := by
        rw [parity, parityOn_eq_sum]
        have hxor_eq (i : Fin (t ^ d)) : xor (parity t (splitBlock x i)) b =
            parity t (splitBlock x i) + b := (Bool.add_eq_xor _ _).symm
        simp_rw [hxor_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        have hblk_sum (y : BitString (t ^ d * t)) :
            ∑ i : Fin (t ^ d), parity t (splitBlock y i) = parity (t ^ d * t) y := by
          simp_rw [parity, parityOn_eq_sum]
          rw [← Fintype.sum_prod_type (f := fun p : Fin (t ^ d) × Fin t => splitBlock y p.1 p.2)]
          exact Fintype.sum_equiv (finProdFinEquiv (m := t ^ d) (n := t)) _ _ (fun _ => rfl)
        rw [hblk_sum x, Bool.add_eq_xor]
        congr 1
        rw [nsmul_eq_mul]
        have hnat : ((t ^ d : ℕ) : Bool) = decide (Odd (t ^ d)) := by
          have hmod (k : ℕ) : (k : Bool) = decide (Odd k) := by
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [Nat.cast_succ, ihk, Bool.add_eq_xor, Bool.one_eq_true]
              by_cases ho : Odd k
              · have he : ¬Odd (k + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
                simp [ho, he]
              · have ho' : Odd (k + 1) := by rw [Nat.odd_iff] at ho ⊢; omega
                simp [ho, ho']
          exact hmod (t ^ d)
        rw [hnat, Bool.mul_eq_and, Bool.and_comm]
      rw [hpar_sum]
      cases parity (t ^ (d + 1)) x <;> cases a <;> cases (b && decide (Odd (t ^ d))) <;> rfl
    rw [recBool_succ]
    rcases ih with hf | hf <;> rcases hh with hg | hg
    · have h1 := hcomp_par false false (recBool h d) h
        (fun z => by rw [hf]; simp) (fun y => by rw [hg]; simp)
      left; funext x; simpa using h1 x
    · have h1 := hcomp_par false true (recBool h d) h
        (fun z => by rw [hf]; simp) (fun y => by rw [hg]; exact (Bool.xor_true _).symm)
      by_cases ho : Odd (t ^ d)
      · right; funext x; simpa [ho] using h1 x
      · left; funext x; simpa [ho] using h1 x
    · have h1 := hcomp_par true false (recBool h d) h
        (fun z => by rw [hf]; exact (Bool.xor_true _).symm) (fun y => by rw [hg]; simp)
      right; funext x; simpa using h1 x
    · have h1 := hcomp_par true true (recBool h d) h
        (fun z => by rw [hf]; exact (Bool.xor_true _).symm)
        (fun y => by rw [hg]; exact (Bool.xor_true _).symm)
      by_cases ho : Odd (t ^ d)
      · left; funext x; simpa [ho] using h1 x
      · right; funext x; simpa [ho] using h1 x

private theorem majority_projection_of_non_trivial {t : ℕ} (ht : 2 ≤ t) {h : BooleanFunction t}
    (hdep : DependsOnAll h) (hnp : h ≠ parity t) (hnnp : h ≠ fun x => !parity t x)
    (hnor : h ≠ threshold t 1) (hnand : h ≠ threshold t t) (n : ℕ) :
    ∃ r ≤ 6 * (5 * Nat.clog 2 (n + 2) + 27), IsProjection (majority n) (recBool h r) := by
  obtain ⟨⟨k₁, _, hk1_hi, hand⟩, ⟨k₂, _, hk2_hi, hor⟩⟩ :=
    lemma_4_1_simulate_and_or ht hdep hnp hnnp hnor hnand
  have hsurj : (∃ x₀, h x₀ = false) ∧ (∃ x₁, h x₁ = true) := by
    obtain ⟨x, hx⟩ := hdep ⟨0, by omega⟩
    cases h1 : h x <;> cases h2 : h (Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩))
    · exact absurd (h1.trans h2.symm) hx.symm
    · exact ⟨⟨x, h1⟩, ⟨Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩), h2⟩⟩
    · exact ⟨⟨Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩), h2⟩, ⟨x, h1⟩⟩
    · exact absurd (h1.trans h2.symm) hx.symm
  have hsurj_k2 := exists_recBool_eq hsurj.1 hsurj.2 k₂
  have hsurj_k12 := exists_recBool_eq hsurj.1 hsurj.2 (k₁ + k₂)
  have handOr : IsProjection andOr2 (recBool h (k₁ + k₂)) := by
    refine (IsProjection.boolComp_right and2 hor.toProjection).trans ?_
    refine (IsProjection.boolComp_left (recBool h k₂) hand.toProjection
      hsurj_k2.1 hsurj_k2.2).trans ?_
    exact isProjection_comp_to_recBool_add h k₁ k₂
  obtain ⟨d, hd, hmaj⟩ := theorem_2_12_valiant_maj n
  refine ⟨(k₁ + k₂) * d, ?_, hmaj.trans (handOr.recBool_pow d hsurj_k12.1 hsurj_k12.2)⟩
  have hk12 : k₁ + k₂ ≤ 6 := by omega
  calc (k₁ + k₂) * d ≤ 6 * d := Nat.mul_le_mul_right d hk12
    _ ≤ 6 * (5 * Nat.clog 2 (n + 2) + 27) := Nat.mul_le_mul_left 6 hd

/-! ### Theorem 1.1: Composition for general recursive functions -/

/-- **Theorem 1.1 (part 2 — inner recursive function `g = h^d`)**:
for any base function `h : {0,1}^t → {0,1}` (`t ≥ 2`) depending on all `t` variables other than
`AND_t` and `OR_t`, any outer function `f : {0,1}^n → {0,1}` (`n ≥ 1`), and any depth `d`,
`adeg(f ∘ h^d) = Ω(adeg(f) · adeg(h^d) / t^{30 ⌈log₂(4⌈log₂(n+1)⌉ + 11)⌉ + 162})`.
For constant arity `t`, the denominator is `polylog(n)`. -/
theorem theorem_1_1_inner :
    ∃ C : ℕ, 0 < C ∧ ∀ {n t d : ℕ}, 1 ≤ n → 2 ≤ t →
      ∀ (f : BooleanFunction n) (h : BooleanFunction t),
        DependsOnAll h → h ≠ threshold t 1 → h ≠ threshold t t →
        approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d) ≤
          C * t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (n + 1) + 11) + 162) *
            approxDegree (1 / 3) (boolComp f (recBool h d)) := by
  obtain ⟨C₁, hC₁, hamp⟩ := lemma_1_3_maj_amplification
  obtain ⟨C₂, hC₂, hrob⟩ := theorem_2_6_robust_comp
  obtain ⟨C₅₇, hC₅₇, hsd_in⟩ := corollary_5_7_sign_degree_inner
  refine ⟨max (C₁ * C₂) C₅₇, by positivity, fun {n t d} hn ht f h hdep hnor hnand => ?_⟩
  by_cases hpar : h = parity t ∨ h = fun x => !parity t x
  · have hsd : approxDegree (1 / 3) (recBool h d) ≤ signDegree (recBool h d) := by
      rcases recBool_parity_or_not h hpar d with heq | heq
      · rw [heq, signDegree_parity]; exact approxDegree_le_card
      · rw [heq, approxDegree_not]
        have hsd_not : signDegree (fun x => !parity (t ^ d) x) = signDegree (parity (t ^ d)) := by
          have key (q : BooleanFunction (t ^ d)) :
              signDegree (fun x => !q x) ≤ signDegree q := by
            obtain ⟨p, hp, hpos⟩ := exists_mem_lowDegree_signDegree q
            refine signDegree_le_of_mem_lowDegree (Submodule.neg_mem _ hp) fun x => ?_
            have hx := hpos x
            cases hqx : q x <;> simp [hqx] at hx ⊢ <;> linarith
          exact le_antisymm (key _) (by simpa using key (fun x => !parity (t ^ d) x))
        rw [hsd_not, signDegree_parity]
        exact approxDegree_le_card
    have h1 : approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d) ≤
        C₅₇ * approxDegree (1 / 3) (boolComp f (recBool h d)) :=
      (Nat.mul_le_mul_left _ hsd).trans (hsd_in f (recBool h d))
    have hpow1 : 1 ≤ t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (n + 1) + 11) + 162) :=
      Nat.one_le_pow _ t (by omega)
    calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d)
        ≤ C₅₇ * approxDegree (1 / 3) (boolComp f (recBool h d)) := h1
      _ ≤ max (C₁ * C₂) C₅₇ * approxDegree (1 / 3) (boolComp f (recBool h d)) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
      _ ≤ max (C₁ * C₂) C₅₇ * t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (n + 1) + 11) + 162) *
            approxDegree (1 / 3) (boolComp f (recBool h d)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hpow1)
  · push Not at hpar
    set L := Nat.clog 2 (n + 1)
    set k := 2 * L + 4
    obtain ⟨r, hr, hproj⟩ := majority_projection_of_non_trivial ht hdep hpar.1 hpar.2 hnor hnand
      (2 * k + 1)
    have hsurj : (∃ x₀, h x₀ = false) ∧ (∃ x₁, h x₁ = true) := by
      obtain ⟨x, hx⟩ := hdep ⟨0, by omega⟩
      cases h1 : h x <;> cases h2 : h (Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩))
      · exact absurd (h1.trans h2.symm) hx.symm
      · exact ⟨⟨x, h1⟩, ⟨Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩), h2⟩⟩
      · exact ⟨⟨Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩), h2⟩, ⟨x, h1⟩⟩
      · exact absurd (h1.trans h2.symm) hx.symm
    have hr_bound : r ≤ 30 * Nat.clog 2 (4 * L + 11) + 162 := by
      have : 2 * k + 1 + 2 = 4 * L + 11 := by omega
      rw [this] at hr; omega
    have hB : approxDegree (1 / 3) (recBool h r) ≤
        t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) :=
      approxDegree_le_card.trans (Nat.pow_le_pow_right (by omega) hr_bound)
    have hstep := recBool_inner_comp_step f h hsurj hproj hB
      (hamp hn (by omega) f (recBool h d)) (hrob (boolComp f (recBool h d)) (recBool h r))
    calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d)
        ≤ C₁ * C₂ * t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) *
            approxDegree (1 / 3) (boolComp f (recBool h d)) := hstep
      _ ≤ max (C₁ * C₂) C₅₇ * t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) *
            approxDegree (1 / 3) (boolComp f (recBool h d)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- Constant-arity `polylog(n)` corollary of Theorem 1.1 (part 2): for any fixed arity `t ≥ 2`,
the overhead factor is bounded by `C_t · (log₂(n + 1) + 1)^{30 ⌈log₂ t⌉}`. -/
theorem theorem_1_1_inner_polylog {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n d : ℕ}, 1 ≤ n →
      ∀ (f : BooleanFunction n) (h : BooleanFunction t),
        DependsOnAll h → h ≠ threshold t 1 → h ≠ threshold t t →
        approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d) ≤
          C * (Nat.clog 2 (n + 1) + 1) ^ (30 * Nat.clog 2 t) *
            approxDegree (1 / 3) (boolComp f (recBool h d)) := by
  obtain ⟨C₀, hC₀, hmain⟩ := theorem_1_1_inner
  set p := Nat.clog 2 t
  have ht_le : t ≤ 2 ^ p := Nat.le_pow_clog (by decide : 1 < 2) t
  refine ⟨C₀ * t ^ 162 * 23 ^ (30 * p), by positivity, fun {n d} hn f h hdep hnor hnand => ?_⟩
  set L := Nat.clog 2 (n + 1)
  have hclog : 2 ^ Nat.clog 2 (4 * L + 11) ≤ 23 * (L + 1) :=
    (two_pow_clog_le (4 * L + 11)).trans (by omega)
  have hpow : t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) ≤
      t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p) := by
    rw [pow_add, mul_comm (t ^ (30 * Nat.clog 2 (4 * L + 11)))]
    have h1 : t ^ (30 * Nat.clog 2 (4 * L + 11)) ≤ (2 ^ p) ^ (30 * Nat.clog 2 (4 * L + 11)) :=
      Nat.pow_le_pow_left ht_le _
    have h2 : (2 ^ p) ^ (30 * Nat.clog 2 (4 * L + 11)) =
        (2 ^ Nat.clog 2 (4 * L + 11)) ^ (30 * p) := by
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    have h3 : (2 ^ Nat.clog 2 (4 * L + 11)) ^ (30 * p) ≤ (23 * (L + 1)) ^ (30 * p) :=
      Nat.pow_le_pow_left hclog _
    rw [mul_pow] at h3
    calc t ^ 162 * t ^ (30 * Nat.clog 2 (4 * L + 11))
        ≤ t ^ 162 * (23 ^ (30 * p) * (L + 1) ^ (30 * p)) :=
          Nat.mul_le_mul_left _ (h1.trans (h2 ▸ h3))
      _ = t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p) := by ring
  calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool h d)
      ≤ C₀ * t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) *
          approxDegree (1 / 3) (boolComp f (recBool h d)) :=
        hmain hn ht f h hdep hnor hnand
    _ ≤ C₀ * (t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p)) *
          approxDegree (1 / 3) (boolComp f (recBool h d)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = C₀ * t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p) *
          approxDegree (1 / 3) (boolComp f (recBool h d)) := by ring

/-- **Theorem 1.1 (part 1 — outer recursive function `f = h^d` for `h ∉ {AND_t, OR_t}`)**:
for any base function `h : {0,1}^t → {0,1}` (`t ≥ 2`) depending on all `t` variables other than
`AND_t` and `OR_t`, any depth `d`, and any inner function `g : {0,1}^m → {0,1}`,
`adeg(h^d ∘ g) = Ω(adeg(h^d) · adeg(g) / t^{30 ⌈log₂(4⌈log₂(t^d+1)⌉ + 11)⌉ + 162})`.
(For constant arity `t`, the loss factor is `polylog(t^d)`; the remaining `h ∈ {AND_t, OR_t}`
case is proved via Theorem 2.10 in `SymmetricComposition`.) -/
theorem theorem_1_1_outer_non_and_or :
    ∃ C : ℕ, 0 < C ∧ ∀ {t d m : ℕ}, 2 ≤ t →
      ∀ (h : BooleanFunction t) (g : BooleanFunction m),
        DependsOnAll h → h ≠ threshold t 1 → h ≠ threshold t t →
        approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g ≤
          C * t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (t ^ d + 1) + 11) + 162) *
            approxDegree (1 / 3) (boolComp (recBool h d) g) := by
  obtain ⟨C₁, hC₁, hamp⟩ := lemma_1_3_maj_amplification
  obtain ⟨C₂, hC₂, hrob⟩ := theorem_2_6_robust_comp
  obtain ⟨C₅₂, hC₅₂, h52⟩ := theorem_5_2_full_sign_degree_comp_adeg (α := 1) one_pos
  refine ⟨max (C₁ * C₂) C₅₂, by positivity, fun {t d m} ht h g hdep hnor hnand => ?_⟩
  have htd : 1 ≤ t ^ d := Nat.one_le_pow d t (by omega)
  by_cases hpar : h = parity t ∨ h = fun x => !parity t x
  · have hsd : (1 : ℝ) * ((t ^ d : ℕ) : ℝ) ≤ (signDegree (recBool h d) : ℝ) := by
      rw [one_mul]
      rcases recBool_parity_or_not h hpar d with heq | heq
      · rw [heq, signDegree_parity]
      · have hsd_not : signDegree (fun x => !parity (t ^ d) x) = signDegree (parity (t ^ d)) := by
          have key (q : BooleanFunction (t ^ d)) :
              signDegree (fun x => !q x) ≤ signDegree q := by
            obtain ⟨p, hp, hpos⟩ := exists_mem_lowDegree_signDegree q
            refine signDegree_le_of_mem_lowDegree (Submodule.neg_mem _ hp) fun x => ?_
            have hx := hpos x
            cases hqx : q x <;> simp [hqx] at hx ⊢ <;> linarith
          exact le_antisymm (key _) (by simpa using key (fun x => !parity (t ^ d) x))
        rw [heq, hsd_not, signDegree_parity]
    have h1 := h52 htd (recBool h d) g hsd
    have hmono_eps : approxDegree ⟨(1 - (1 / 4 : ℝ) ^ (t ^ d)) / 2, by
        have : (1 / 4 : ℝ) ^ (t ^ d) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith⟩ (boolComp (recBool h d) g) ≤
        approxDegree (1 / 3) (boolComp (recBool h d) g) := by
      refine approxDegree_antitone ?_
      change ((1 / 3 : ℝ≥0) : ℝ) ≤ (1 - (1 / 4 : ℝ) ^ (t ^ d)) / 2
      have hpow : (1 / 4 : ℝ) ^ (t ^ d) ≤ 1 / 4 := by
        calc (1 / 4 : ℝ) ^ (t ^ d) ≤ (1 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) htd
          _ = 1 / 4 := pow_one _
      push_cast; linarith
    have hpow1 : 1 ≤ t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (t ^ d + 1) + 11) + 162) :=
      Nat.one_le_pow _ t (by omega)
    calc approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g
        ≤ C₅₂ * approxDegree (1 / 3) (boolComp (recBool h d) g) :=
          h1.trans (Nat.mul_le_mul_left _ hmono_eps)
      _ ≤ max (C₁ * C₂) C₅₂ * approxDegree (1 / 3) (boolComp (recBool h d) g) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
      _ ≤ max (C₁ * C₂) C₅₂ * t ^ (30 * Nat.clog 2 (4 * Nat.clog 2 (t ^ d + 1) + 11) + 162) *
            approxDegree (1 / 3) (boolComp (recBool h d) g) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hpow1)
  · push Not at hpar
    set L := Nat.clog 2 (t ^ d + 1)
    set k := 2 * L + 4
    obtain ⟨r, hr, hproj⟩ := majority_projection_of_non_trivial ht hdep hpar.1 hpar.2 hnor hnand
      (2 * k + 1)
    have hr_bound : r ≤ 30 * Nat.clog 2 (4 * L + 11) + 162 := by
      have : 2 * k + 1 + 2 = 4 * L + 11 := by omega
      rw [this] at hr; omega
    have hB : approxDegree (1 / 3) (recBool h r) ≤
        t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) :=
      approxDegree_le_card.trans (Nat.pow_le_pow_right (by omega) hr_bound)
    have hstep := recBool_outer_comp_step h g hproj hB
      (hamp htd (by omega) (recBool h d) g) (hrob (recBool h r) (boolComp (recBool h d) g))
    calc approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g
        ≤ C₁ * C₂ * t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) *
            approxDegree (1 / 3) (boolComp (recBool h d) g) := hstep
      _ ≤ max (C₁ * C₂) C₅₂ * t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) *
            approxDegree (1 / 3) (boolComp (recBool h d) g) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- Constant-arity `polylog(t^d)` corollary of Theorem 1.1 (part 1, `h ∉ {AND_t, OR_t}`). -/
theorem theorem_1_1_outer_non_and_or_polylog {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ {d m : ℕ} (h : BooleanFunction t) (g : BooleanFunction m),
      DependsOnAll h → h ≠ threshold t 1 → h ≠ threshold t t →
      approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g ≤
        C * (Nat.clog 2 (t ^ d + 1) + 1) ^ (30 * Nat.clog 2 t) *
          approxDegree (1 / 3) (boolComp (recBool h d) g) := by
  obtain ⟨C₀, hC₀, hmain⟩ := theorem_1_1_outer_non_and_or
  set p := Nat.clog 2 t
  have ht_le : t ≤ 2 ^ p := Nat.le_pow_clog (by decide : 1 < 2) t
  refine ⟨C₀ * t ^ 162 * 23 ^ (30 * p), by positivity, fun {d m} h g hdep hnor hnand => ?_⟩
  set L := Nat.clog 2 (t ^ d + 1)
  have hclog : 2 ^ Nat.clog 2 (4 * L + 11) ≤ 23 * (L + 1) :=
    (two_pow_clog_le (4 * L + 11)).trans (by omega)
  have hpow : t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) ≤
      t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p) := by
    rw [pow_add, mul_comm (t ^ (30 * Nat.clog 2 (4 * L + 11)))]
    have h1 : t ^ (30 * Nat.clog 2 (4 * L + 11)) ≤ (2 ^ p) ^ (30 * Nat.clog 2 (4 * L + 11)) :=
      Nat.pow_le_pow_left ht_le _
    have h2 : (2 ^ p) ^ (30 * Nat.clog 2 (4 * L + 11)) =
        (2 ^ Nat.clog 2 (4 * L + 11)) ^ (30 * p) := by
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    have h3 : (2 ^ Nat.clog 2 (4 * L + 11)) ^ (30 * p) ≤ (23 * (L + 1)) ^ (30 * p) :=
      Nat.pow_le_pow_left hclog _
    rw [mul_pow] at h3
    calc t ^ 162 * t ^ (30 * Nat.clog 2 (4 * L + 11))
        ≤ t ^ 162 * (23 ^ (30 * p) * (L + 1) ^ (30 * p)) :=
          Nat.mul_le_mul_left _ (h1.trans (h2 ▸ h3))
      _ = t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p) := by ring
  calc approxDegree (1 / 3) (recBool h d) * approxDegree (1 / 3) g
      ≤ C₀ * t ^ (30 * Nat.clog 2 (4 * L + 11) + 162) *
          approxDegree (1 / 3) (boolComp (recBool h d) g) :=
        hmain ht h g hdep hnor hnand
    _ ≤ C₀ * (t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p)) *
          approxDegree (1 / 3) (boolComp (recBool h d) g) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = C₀ * t ^ 162 * 23 ^ (30 * p) * (L + 1) ^ (30 * p) *
          approxDegree (1 / 3) (boolComp (recBool h d) g) := by ring

end Papers.arxiv_2407_08385
