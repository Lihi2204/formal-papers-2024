module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21811.WeylOperators

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset

/-!
# Bernoulli Hoeffding Bounds and Nearly Linear Subset Extraction (Appendix A)

This module proves elementary product-Bernoulli Hoeffding tail bounds and formalizes Appendix A
(`thm:refined-Theorem4.5`, `main.tex:828-1001`) of arXiv:2410.21811: extracting a large subset
`S ⊆ 𝔽₂^{2n}` of heavy Weyl operators with high additive linearity.

## Main definitions

* `Papers.arxiv_2410_21811.bernoulliSubsetWeight`: independent Bernoulli product probability
  measure on subsets `S ⊆ X` with marginal inclusion probabilities `p : α → ℝ`.
* `Papers.arxiv_2410_21811.additiveLinearity`: additive linearity fraction
  `L(S) = |{(s, s') ∈ S × S : s + s' ∈ S}| / |S|²` (`main.tex:887`).

## Main results

* `Papers.arxiv_2410_21811.bernoulliSubset_hoeffding_upper` and
  `Papers.arxiv_2410_21811.bernoulliSubset_hoeffding_lower`: upper and lower Hoeffding tail
  bounds for sums of independent Bernoulli random variables.
* `Papers.arxiv_2410_21811.exists_nearly_linear_subset_explicit` and
  `Papers.arxiv_2410_21811.exists_nearly_linear_subset` (`thm:refined-Theorem4.5`,
  `main.tex:828-840`): probabilistic extraction of a large nearly linear subset `S ⊆ 𝔽₂^{2n}`.
-/

public section

noncomputable section

open scoped Finset BigOperators

namespace Papers.arxiv_2410_21811

section BernoulliHoeffding

/-- **Hoeffding's lemma** for a single Bernoulli random variable of mean `p ∈ [0, 1]`:
`p exp(t(1 - p)) + (1 - p) exp(-t p) ≤ exp(t² / 8)` for all `t ∈ ℝ`. -/
theorem hoeffding_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, sub_zero, mul_zero, Real.exp_zero, zero_add, one_mul]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  have h1mp : 0 < 1 - p := by linarith
  have hden_pos : ∀ u : ℝ, 0 < 1 - p + p * Real.exp u := fun u ↦ by positivity
  let h : ℝ → ℝ := fun u ↦ Real.log (1 - p + p * Real.exp u) - p * u - u ^ 2 / 8
  let g : ℝ → ℝ := fun u ↦ p * Real.exp u / (1 - p + p * Real.exp u) - p - u / 4
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (g u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp u) u :=
      ((Real.hasDerivAt_exp u).const_mul p).const_add (1 - p)
    have h2 : HasDerivAt (fun x ↦ Real.log (1 - p + p * Real.exp x))
        (p * Real.exp u / (1 - p + p * Real.exp u)) u := h1.log (hden_pos u).ne'
    have h3 : HasDerivAt (fun x ↦ p * x) p u := by simpa using (hasDerivAt_id u).const_mul p
    have h4 : HasDerivAt (fun x ↦ x ^ 2 / 8) (u / 4) u := by
      convert ((hasDerivAt_pow 2 u).div_const 8) using 1; ring
    exact (h2.sub h3).sub h4
  have hg_deriv : ∀ u : ℝ, HasDerivAt g
      ((p * Real.exp u / (1 - p + p * Real.exp u)) *
        (1 - p * Real.exp u / (1 - p + p * Real.exp u)) - 1 / 4) u := fun u ↦ by
    have hnum : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hden : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp u) u :=
      hnum.const_add (1 - p)
    have hq := hnum.div hden (hden_pos u).ne'
    have hlin : HasDerivAt (fun x ↦ x / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const 4
    convert (hq.sub (hasDerivAt_const u p)).sub hlin using 1
    have hd : 1 - p + p * Real.exp u ≠ 0 := (hden_pos u).ne'
    field_simp [hd]; ring
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun u ↦ (hg_deriv u).differentiableAt) fun u ↦ ?_
    rw [(hg_deriv u).deriv]
    set q : ℝ := p * Real.exp u / (1 - p + p * Real.exp u)
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h]
  have hht : h t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [(hh_deriv u).deriv, ← hg0]
            exact hg_anti (le_of_lt (by simpa using hu))
      have := hanti (le_refl (0 : ℝ)) ht ht
      linarith
    · have hmono : MonotoneOn h (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [(hh_deriv u).deriv, ← hg0]
            exact hg_anti (le_of_lt (by simpa using hu))
      have := hmono ht (le_refl (0 : ℝ)) ht
      linarith
  have hlog : Real.log (1 - p + p * Real.exp t) ≤ p * t + t ^ 2 / 8 := by
    dsimp only [h] at hht; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hden_pos t), Real.exp_add] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-p * t))
  have hR : Real.exp (p * t) * Real.exp (t ^ 2 / 8) * Real.exp (-p * t) = Real.exp (t ^ 2 / 8) := by
    rw [mul_right_comm, ← Real.exp_add, show p * t + -p * t = 0 by ring, Real.exp_zero, one_mul]
  have hL : (1 - p + p * Real.exp t) * Real.exp (-p * t) =
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) := by
    rw [add_mul, mul_assoc, ← Real.exp_add]
    have e1 : t + -p * t = t * (1 - p) := by ring
    have e2 : -p * t = -t * p := by ring
    rw [e1, e2]; ring
  linarith

/-- Product-Bernoulli probability weight of a subset `S ⊆ X` under independent marginal inclusion
probabilities `p : α → ℝ`. -/
@[expose] def bernoulliSubsetWeight {α : Type*} [DecidableEq α] (X : Finset α) (p : α → ℝ)
    (S : Finset α) : ℝ :=
  (∏ x ∈ S, p x) * (∏ x ∈ X \ S, (1 - p x))

theorem bernoulliSubsetWeight_nonneg {α : Type*} [DecidableEq α] {X : Finset α} {p : α → ℝ}
    (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1) {S : Finset α} (hS : S ⊆ X) :
    0 ≤ bernoulliSubsetWeight X p S := by
  refine mul_nonneg (Finset.prod_nonneg fun x hx ↦ hp0 x (hS hx)) ?_
  exact Finset.prod_nonneg fun x hx ↦ sub_nonneg.mpr (hp1 x (Finset.mem_sdiff.mp hx).1)

/-- Product expectation identity under independent Bernoulli sampling over `X.powerset`. -/
theorem sum_bernoulliSubsetWeight_mul_prod {α : Type*} [DecidableEq α] (X : Finset α)
    (p f g : α → ℝ) :
    (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        ((∏ x ∈ S, f x) * (∏ x ∈ X \ S, g x))) =
      ∏ x ∈ X, (p x * f x + (1 - p x) * g x) := by
  induction X using Finset.induction_on with
  | empty => simp [bernoulliSubsetWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.prod_insert ha, ← ih]
      have h1 : (∑ S ∈ s.powerset, bernoulliSubsetWeight (insert a s) p S *
          ((∏ x ∈ S, f x) * (∏ x ∈ insert a s \ S, g x))) =
          ((1 - p a) * g a) * ∑ S ∈ s.powerset, bernoulliSubsetWeight s p S *
            ((∏ x ∈ S, f x) * (∏ x ∈ s \ S, g x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
        have hsdiff : insert a s \ S = insert a (s \ S) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxS⟩
          · rintro (rfl | ⟨hx, hxS⟩)
            · exact ⟨Or.inl rfl, haS⟩
            · exact ⟨Or.inr hx, hxS⟩
        have hans : a ∉ s \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        simp only [bernoulliSubsetWeight, hsdiff, Finset.prod_insert hans]
        ring
      have h2 : (∑ S ∈ s.powerset.image (insert a), bernoulliSubsetWeight (insert a s) p S *
          ((∏ x ∈ S, f x) * (∏ x ∈ insert a s \ S, g x))) =
          (p a * f a) * ∑ S ∈ s.powerset, bernoulliSubsetWeight s p S *
            ((∏ x ∈ S, f x) * (∏ x ∈ s \ S, g x)) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          have hsdiff : insert a s \ insert a S = s \ S := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hne⟩
              · exact absurd (Or.inl rfl) hne
              · exact ⟨hx, fun h ↦ hne (Or.inr h)⟩
            · rintro ⟨hx, hne⟩
              refine ⟨Or.inr hx, fun h ↦ ?_⟩
              rcases h with rfl | h'
              · exact ha hx
              · exact hne h'
          simp only [bernoulliSubsetWeight, hsdiff, Finset.prod_insert haS]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha1, ha2]
          · have hmem := Finset.ext_iff.mp heq x
            simpa [Finset.mem_insert, hxa] using hmem
      rw [h1, h2]; ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

theorem sum_bernoulliSubsetWeight_eq_one {α : Type*} [DecidableEq α] (X : Finset α) (p : α → ℝ) :
    (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S) = 1 := by
  have h := sum_bernoulliSubsetWeight_mul_prod X p (fun _ ↦ 1) (fun _ ↦ 1)
  simpa using h

/-- Marginal inclusion probability of a subset `A ⊆ X`: `Pr[A ⊆ S] = ∏_{x ∈ A} p x`. -/
theorem bernoulliSubset_prob_subset {α : Type*} [DecidableEq α] {X A : Finset α}
    (hAX : A ⊆ X) (p : α → ℝ) :
    (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * (if A ⊆ S then (1 : ℝ) else 0)) =
      ∏ x ∈ A, p x := by
  have h := sum_bernoulliSubsetWeight_mul_prod X p (fun _ ↦ 1) (fun x ↦ if x ∈ A then 0 else 1)
  have hL : ∀ S ∈ X.powerset, ((∏ _x ∈ S, (1 : ℝ)) *
      (∏ x ∈ X \ S, if x ∈ A then (0 : ℝ) else 1)) = if A ⊆ S then 1 else 0 := fun S _ ↦ by
    rw [Finset.prod_const_one, one_mul]
    by_cases hAS : A ⊆ S
    · simp only [hAS, ↓reduceIte]
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hxA : x ∉ A := fun h ↦ hxS (hAS h)
      simp [hxA]
    · simp only [hAS, ↓reduceIte]
      rw [Finset.not_subset] at hAS
      obtain ⟨x, hxA, hxS⟩ := hAS
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hAX hxA, hxS⟩) (by simp [hxA])
  have hR : (∏ x ∈ X, (p x * 1 + (1 - p x) * if x ∈ A then (0 : ℝ) else 1)) =
      ∏ x ∈ A, p x := by
    have hpt : ∀ x ∈ X, (p x * 1 + (1 - p x) * if x ∈ A then (0 : ℝ) else 1) =
        if x ∈ A then p x else 1 := fun x _ ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    rw [Finset.prod_congr rfl hpt, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hAX]
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [hL S hS]] at h
  rw [h, hR]

/-- Expected cardinality of a Bernoulli random subset: `E[|S|] = ∑_{x ∈ X} p x`. -/
theorem bernoulliSubset_expect_card {α : Type*} [DecidableEq α] (X : Finset α) (p : α → ℝ) :
    (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * (S.card : ℝ)) = ∑ x ∈ X, p x := by
  have hcard : ∀ S ∈ X.powerset, (S.card : ℝ) = ∑ x ∈ X, if x ∈ S then (1 : ℝ) else 0 :=
    fun S hS ↦ by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
      simp
  calc ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * (S.card : ℝ)
      = ∑ S ∈ X.powerset, ∑ x ∈ X,
          bernoulliSubsetWeight X p S * (if ({x} : Finset α) ⊆ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [hcard S hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by simp [Finset.singleton_subset_iff]
    _ = ∑ x ∈ X, ∑ S ∈ X.powerset,
          bernoulliSubsetWeight X p S * (if ({x} : Finset α) ⊆ S then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ X, p x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [bernoulliSubset_prob_subset (Finset.singleton_subset_iff.mpr hx) p,
          Finset.prod_singleton]

private theorem bernoulliSubset_mgf_le {α : Type*} [DecidableEq α] {X : Finset α} {p : α → ℝ}
    (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1) (t : ℝ) :
    (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x))) ≤
      Real.exp ((X.card : ℝ) * t ^ 2 / 8) := by
  have hprod : ∀ S ∈ X.powerset, Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) =
      (∏ x ∈ S, Real.exp (t * (1 - p x))) * (∏ x ∈ X \ S, Real.exp (-t * p x)) := fun S hS ↦ by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hSX := Finset.mem_powerset.mp hS
    have hsplit : (∑ x ∈ X, p x) = (∑ x ∈ S, p x) + ∑ x ∈ X \ S, p x :=
      (Finset.sum_sdiff hSX).symm.trans (add_comm _ _)
    rw [hsplit]
    have h1 : (∑ x ∈ S, t * (1 - p x)) = t * (S.card : ℝ) - t * ∑ x ∈ S, p x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    have h2 : (∑ x ∈ X \ S, -t * p x) = -t * ∑ x ∈ X \ S, p x := by
      rw [← Finset.mul_sum]
    rw [h1, h2]; ring
  calc ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x))
      = ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
          ((∏ x ∈ S, Real.exp (t * (1 - p x))) * (∏ x ∈ X \ S, Real.exp (-t * p x))) :=
        Finset.sum_congr rfl fun S hS ↦ by rw [hprod S hS]
    _ = ∏ x ∈ X, (p x * Real.exp (t * (1 - p x)) + (1 - p x) * Real.exp (-t * p x)) :=
        sum_bernoulliSubsetWeight_mul_prod X p _ _
    _ ≤ ∏ _x ∈ X, Real.exp (t ^ 2 / 8) := by
        refine Finset.prod_le_prod₀ (fun x hx ↦ ?_) (fun x hx ↦
          hoeffding_bernoulli_mgf (hp0 x hx) (hp1 x hx) t)
        have h1 : 0 ≤ 1 - p x := sub_nonneg.mpr (hp1 x hx)
        exact add_nonneg (mul_nonneg (hp0 x hx) (Real.exp_nonneg _))
          (mul_nonneg h1 (Real.exp_nonneg _))
    _ = Real.exp ((X.card : ℝ) * t ^ 2 / 8) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
        congr 1; ring

/-- **Upper Hoeffding tail bound** for independent Bernoulli subsets `S ⊆ X`:
`Pr[|S| ≥ μ + δ] ≤ exp(-2 δ² / |X|)`. -/
theorem bernoulliSubset_hoeffding_upper {α : Type*} [DecidableEq α] {X : Finset α}
    (hX : X.Nonempty) {p : α → ℝ} (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≥ (∑ x ∈ X, p x) + δ),
        bernoulliSubsetWeight X p S) ≤
      Real.exp (-2 * δ ^ 2 / (X.card : ℝ)) := by
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  let t : ℝ := 4 * δ / (X.card : ℝ)
  have ht : 0 ≤ t := by positivity
  have hmarkov : Real.exp (t * δ) *
      (∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≥ (∑ x ∈ X, p x) + δ),
        bernoulliSubsetWeight X p S) ≤
      ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≥ (∑ x ∈ X, p x) + δ),
          Real.exp (t * δ) * bernoulliSubsetWeight X p S
        ≤ ∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≥ (∑ x ∈ X, p x) + δ),
            bernoulliSubsetWeight X p S * Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rcases Finset.mem_filter.mp hS with ⟨hSp, hge⟩
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp hSp))
          exact mul_le_mul_of_nonneg_left (by linarith) ht
      _ ≤ ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
            Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ ↦ ?_
          exact mul_nonneg (bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp hS))
            (Real.exp_nonneg _)
  have hcomb := hmarkov.trans (bernoulliSubset_mgf_le hp0 hp1 t)
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (-(t * δ)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  have hexp_eq : -(t * δ) + (X.card : ℝ) * t ^ 2 / 8 = -2 * δ ^ 2 / (X.card : ℝ) := by
    simp only [t]; field_simp [hXpos.ne']; ring
  rwa [hexp_eq] at hmul

/-- **Lower Hoeffding tail bound** for independent Bernoulli subsets `S ⊆ X`:
`Pr[|S| ≤ μ - δ] ≤ exp(-2 δ² / |X|)`. -/
theorem bernoulliSubset_hoeffding_lower {α : Type*} [DecidableEq α] {X : Finset α}
    (hX : X.Nonempty) {p : α → ℝ} (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≤ (∑ x ∈ X, p x) - δ),
        bernoulliSubsetWeight X p S) ≤
      Real.exp (-2 * δ ^ 2 / (X.card : ℝ)) := by
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  let t : ℝ := -(4 * δ / (X.card : ℝ))
  have ht_le : t ≤ 0 := by
    have : 0 ≤ 4 * δ / (X.card : ℝ) := by positivity
    linarith
  have hmarkov : Real.exp ((-t) * δ) *
      (∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≤ (∑ x ∈ X, p x) - δ),
        bernoulliSubsetWeight X p S) ≤
      ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≤ (∑ x ∈ X, p x) - δ),
          Real.exp ((-t) * δ) * bernoulliSubsetWeight X p S
        ≤ ∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≤ (∑ x ∈ X, p x) - δ),
            bernoulliSubsetWeight X p S * Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rcases Finset.mem_filter.mp hS with ⟨hSp, hle⟩
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp hSp))
          have h1 : δ ≤ (∑ x ∈ X, p x) - (S.card : ℝ) := by linarith
          have h2 : 0 ≤ -t := by linarith
          have h3 := mul_le_mul_of_nonneg_left h1 h2
          linarith
      _ ≤ ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
            Real.exp (t * ((S.card : ℝ) - ∑ x ∈ X, p x)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ ↦ ?_
          exact mul_nonneg (bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp hS))
            (Real.exp_nonneg _)
  have hcomb := hmarkov.trans (bernoulliSubset_mgf_le hp0 hp1 t)
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (-((-t) * δ)))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  have hexp_eq : -((-t) * δ) + (X.card : ℝ) * t ^ 2 / 8 = -2 * δ ^ 2 / (X.card : ℝ) := by
    simp only [t]; field_simp [hXpos.ne']; ring
  rwa [hexp_eq] at hmul

end BernoulliHoeffding

section RefinedAlmostLinearSubset

/-- Additive linearity fraction `L(S) = Pr_{s, s' ∈ S}[s + s' ∈ S]` (`main.tex:887`). -/
@[expose] def additiveLinearity {n : ℕ} (S : Finset (PhaseSpace n)) : ℝ :=
  (((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card : ℝ) / (S.card : ℝ) ^ 2

theorem additiveLinearity_mul_sq_card {n : ℕ} {S : Finset (PhaseSpace n)} (hS : S.Nonempty) :
    additiveLinearity S * (S.card : ℝ) ^ 2 =
      (((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card : ℝ) := by
  unfold additiveLinearity
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  exact div_mul_cancel₀ _ (sq_pos_of_pos hSpos).ne'

theorem additiveLinearity_nonneg {n : ℕ} (S : Finset (PhaseSpace n)) :
    0 ≤ additiveLinearity S := by
  unfold additiveLinearity; positivity

theorem additiveLinearity_le_one {n : ℕ} (S : Finset (PhaseSpace n)) :
    additiveLinearity S ≤ 1 := by
  unfold additiveLinearity
  by_cases hS : S.card = 0
  · simp [hS]
  · have hpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    have hle : ((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card ≤ (S ×ˢ S).card :=
      Finset.card_filter_le _ _
    have hprod : ((S ×ˢ S).card : ℝ) = (S.card : ℝ) ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, sq]
    exact (show (((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card : ℝ) ≤ (S ×ˢ S).card by
      exact_mod_cast hle).trans_eq hprod

private theorem bernoulliSubset_expect_triple {n : ℕ} {X : Finset (PhaseSpace n)}
    {p : PhaseSpace n → ℝ} (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1)
    {x y : PhaseSpace n} (hx : x ∈ X) (hy : y ∈ X) (hxy : x + y ∈ X) :
    p x * p y * p (x + y) ≤
      ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) := by
  let A : Finset (PhaseSpace n) := {x, y, x + y}
  have hAX : A ⊆ X := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hiff : ∀ S : Finset (PhaseSpace n), (x ∈ S ∧ y ∈ S ∧ x + y ∈ S) ↔ A ⊆ S := fun S ↦ by
    simp [A, Finset.insert_subset_iff]
  have heq : (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
      (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0)) = ∏ z ∈ A, p z := by
    rw [← bernoulliSubset_prob_subset hAX p]
    refine Finset.sum_congr rfl fun S _ ↦ by simp only [hiff S]
  rw [heq]
  have hpx0 := hp0 x hx; have hpx1 := hp1 x hx
  have hpy0 := hp0 y hy; have hpy1 := hp1 y hy
  have hpxy0 := hp0 (x + y) hxy; have hpxy1 := hp1 (x + y) hxy
  by_cases h1 : x = y
  · subst h1
    have h0 : x + x = 0 := phaseSpace_add_self x
    rw [h0] at hpxy0 hpxy1
    by_cases hx0 : x = 0
    · subst hx0
      have hA : A = {0} := by ext z; simp [A]
      rw [hA, Finset.prod_singleton, h0]
      nlinarith [mul_nonneg hpx0 hpx0]
    · have hA : A = {x, 0} := by ext z; simp [A, h0]
      rw [hA, Finset.prod_pair hx0, h0]
      nlinarith [mul_nonneg hpx0 hpxy0]
  · by_cases hx0 : x = 0
    · subst hx0
      have hA : A = {0, y} := by ext z; simp [A]
      rw [hA, Finset.prod_pair h1, zero_add]
      nlinarith [mul_nonneg hpx0 hpy0]
    · by_cases hy0 : y = 0
      · subst hy0
        have hA : A = {x, 0} := by
          ext z; simp only [A, Finset.mem_insert, Finset.mem_singleton, add_zero]; tauto
        rw [hA, Finset.prod_pair hx0, add_zero]
        nlinarith [mul_nonneg hpx0 hpy0]
      · have h2 : x ≠ x + y := fun h ↦ hy0 (by
          have h' := congrArg (x + ·) h
          rw [← add_assoc, phaseSpace_add_self, zero_add] at h'
          exact h'.symm)
        have h3 : y ≠ x + y := fun h ↦ hx0 (by
          have h' := congrArg (· + y) h
          rw [add_assoc, phaseSpace_add_self, add_zero] at h'
          exact h'.symm)
        have hx_not : x ∉ ({y, x + y} : Finset (PhaseSpace n)) := by
          simp [h1, h2]
        have hA : (∏ z ∈ A, p z) = p x * p y * p (x + y) := by
          simp only [A, Finset.prod_insert hx_not, Finset.prod_pair h3, mul_assoc]
        rw [hA]

private theorem heavy_set_triple_mass_ge {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hE : weylExpect ψ ≥ γ)
    {X : Finset (PhaseSpace n)} (hX_def : X = Finset.univ.filter fun x ↦
      (2 : ℝ) ^ n * charDist ψ x ≥ γ / 4) :
    (γ / 4) * ((2 : ℝ) ^ n) ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ X, if x + y ∈ X then
        ((2 : ℝ) ^ n * charDist ψ x) * ((2 : ℝ) ^ n * charDist ψ y) *
          ((2 : ℝ) ^ n * charDist ψ (x + y)) else 0 := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let p : PhaseSpace n → ℝ := fun x ↦ (2 : ℝ) ^ n * charDist ψ x
  have hnot_lt : ∀ x, x ∉ X → p x < γ / 4 := fun x hx ↦ by
    have : ¬ (p x ≥ γ / 4) := by simpa [hX_def, p] using hx
    exact lt_of_not_ge this
  have hfull : (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y)) ≥ γ := by
    rw [← weylExpect_eq_double_sum_charDist]; exact hE
  have hres1 : (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (if x ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0)) ≤
      γ / 4 := by
    calc (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
          (if x ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0))
        ≤ ∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
            (γ / 4) * (charDist ψ y * charDist ψ (x + y)) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hx : x ∉ X
          · rw [ite_eq_left hx]
            have hnn : 0 ≤ charDist ψ y * charDist ψ (x + y) :=
              mul_nonneg (charDist_nonneg ψ y) (charDist_nonneg ψ (x + y))
            have hmul := mul_le_mul_of_nonneg_right (hnot_lt x hx).le hnn
            simp only [p] at hmul; linarith
          · rw [ite_eq_right hx]
            exact mul_nonneg (by positivity)
              (mul_nonneg (charDist_nonneg ψ y) (charDist_nonneg ψ (x + y)))
      _ = (γ / 4) * ∑ y : PhaseSpace n, charDist ψ y *
            ∑ x : PhaseSpace n, charDist ψ (x + y) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = γ / 4 := by
          have hshift : ∀ y : PhaseSpace n, (∑ x : PhaseSpace n, charDist ψ (x + y)) = 1 :=
            fun y ↦ (Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl).trans
              (sum_charDist_eq_one hψ)
          simp_rw [hshift, mul_one]
          rw [sum_charDist_eq_one hψ, mul_one]
  have hres2 : (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (if y ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0)) ≤
      γ / 4 := by
    calc (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
          (if y ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0))
        ≤ ∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
            (γ / 4) * (charDist ψ x * charDist ψ (x + y)) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : y ∉ X
          · rw [ite_eq_left hy]
            have hnn : 0 ≤ charDist ψ x * charDist ψ (x + y) :=
              mul_nonneg (charDist_nonneg ψ x) (charDist_nonneg ψ (x + y))
            have hmul := mul_le_mul_of_nonneg_right (hnot_lt y hy).le hnn
            simp only [p] at hmul; linarith
          · rw [ite_eq_right hy]
            exact mul_nonneg (by positivity)
              (mul_nonneg (charDist_nonneg ψ x) (charDist_nonneg ψ (x + y)))
      _ = (γ / 4) * ∑ x : PhaseSpace n, charDist ψ x *
            ∑ y : PhaseSpace n, charDist ψ (x + y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = γ / 4 := by
          have hshift : ∀ x : PhaseSpace n, (∑ y : PhaseSpace n, charDist ψ (x + y)) = 1 :=
            fun x ↦ (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).trans
              (sum_charDist_eq_one hψ)
          simp_rw [hshift, mul_one]
          rw [sum_charDist_eq_one hψ, mul_one]
  have hres3 : (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (if x + y ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y)
      else 0)) ≤ γ / 4 := by
    calc (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
          (if x + y ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y)
          else 0))
        ≤ ∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
            (γ / 4) * (charDist ψ x * charDist ψ y) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hxy : x + y ∉ X
          · rw [ite_eq_left hxy]
            have hnn : 0 ≤ charDist ψ x * charDist ψ y :=
              mul_nonneg (charDist_nonneg ψ x) (charDist_nonneg ψ y)
            have hmul := mul_le_mul_of_nonneg_right (hnot_lt (x + y) hxy).le hnn
            simp only [p] at hmul; linarith
          · rw [ite_eq_right hxy]
            exact mul_nonneg (by positivity)
              (mul_nonneg (charDist_nonneg ψ x) (charDist_nonneg ψ y))
      _ = (γ / 4) * (∑ x : PhaseSpace n, charDist ψ x) * (∑ y : PhaseSpace n, charDist ψ y) := by
            rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
      _ = γ / 4 := by rw [sum_charDist_eq_one hψ]; ring
  have hpt : ∀ x y : PhaseSpace n,
      (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) ≤
        (if x ∈ X ∧ y ∈ X ∧ x + y ∈ X then
          (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0) +
        (if x ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0) +
        (if y ∉ X then (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0) +
        (if x + y ∉ X then
          (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0) := fun x y ↦ by
    have hnn : 0 ≤ (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) :=
      mul_nonneg (mul_nonneg (mul_nonneg h2n_pos.le (charDist_nonneg ψ x))
        (charDist_nonneg ψ y)) (charDist_nonneg ψ (x + y))
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> by_cases hxy : x + y ∈ X <;>
      simp [hx, hy, hxy] <;> linarith
  have hsum_pt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt x y
  simp only [Finset.sum_add_distrib] at hsum_pt
  have hgood1 : γ / 4 ≤ ∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (if x ∈ X ∧ y ∈ X ∧ x + y ∈ X then
        (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0) := by linarith
  have hrestr : (∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (if x ∈ X ∧ y ∈ X ∧ x + y ∈ X then
        (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0)) =
      ∑ x ∈ X, ∑ y ∈ X, if x + y ∈ X then
        (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ X)]
      · refine Finset.sum_congr rfl fun y hy ↦ by simp [hx, hy]
      · intro y _ hy; simp [hy]
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
  rw [hrestr] at hgood1
  have hmul := mul_le_mul_of_nonneg_right hgood1 (sq_nonneg ((2 : ℝ) ^ n))
  rw [Finset.sum_mul] at hmul
  refine hmul.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x + y ∈ X <;> simp only [hxy, ↓reduceIte, zero_mul]; ring

private theorem expect_additiveLinearity_ge {n : ℕ} {X : Finset (PhaseSpace n)}
    {p : PhaseSpace n → ℝ} (hp0 : ∀ x ∈ X, 0 ≤ p x) (hp1 : ∀ x ∈ X, p x ≤ 1)
    {γ : ℝ} (hγ0 : 0 < γ)
    (hX_upper : (X.card : ℝ) ≤ (4 / γ) * (2 : ℝ) ^ n)
    (hμ_le : (∑ x ∈ X, p x) ≤ (2 : ℝ) ^ n)
    (hP_badA : (∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≥
        (∑ x ∈ X, p x) + (1 / 100 : ℝ) * (∑ x ∈ X, p x)),
      bernoulliSubsetWeight X p S) ≤ (γ / 1000) ^ 3)
    (htriple_sum : (γ / 4) * ((2 : ℝ) ^ n) ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ X, ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0)) :
    γ / 5 ≤ ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * additiveLinearity S := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let lam : ℝ := 1 / 100
  let μ : ℝ := ∑ x ∈ X, p x
  let badA : Finset (Finset (PhaseSpace n)) :=
    X.powerset.filter fun S ↦ (S.card : ℝ) ≥ μ + lam * μ
  have hcoeff_pos : 0 < ((1 + lam) * (2 : ℝ) ^ n) ^ 2 := by positivity
  have hlam0 : (0 : ℝ) ≤ lam := by norm_num [lam]
  have hpt_L : ∀ S ∈ X.powerset,
      (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
        (∑ x ∈ X, ∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) -
      (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 * (if S ∈ badA then (1 : ℝ) else 0) ≤
      additiveLinearity S := fun S hS ↦ by
    by_cases hbad : S ∈ badA
    · simp only [hbad, ↓reduceIte, mul_one]
      have htri_le : (∑ x ∈ X, ∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) ≤
          (X.card : ℝ) ^ 2 := by
        calc ∑ x ∈ X, ∑ y ∈ X, (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0)
            ≤ ∑ _x ∈ X, ∑ _y ∈ X, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (X.card : ℝ) ^ 2 := by simp [sq]
      have hle0 : (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
          (∑ x ∈ X, ∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) -
          (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 ≤ 0 := by
        have := mul_le_mul_of_nonneg_left htri_le (inv_nonneg.mpr hcoeff_pos.le)
        linarith
      exact hle0.trans (additiveLinearity_nonneg S)
    · simp only [hbad, ↓reduceIte, mul_zero, sub_zero]
      have hlt : (S.card : ℝ) < μ + lam * μ := lt_of_not_ge (fun hge ↦ hbad
        (Finset.mem_filter.mpr ⟨hS, hge⟩))
      have hScard_le : (S.card : ℝ) ≤ (1 + lam) * (2 : ℝ) ^ n := by
        have hmul : (1 + lam) * μ ≤ (1 + lam) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hμ_le (by linarith)
        linarith
      have hcount : (∑ x ∈ X, ∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) =
          (((S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ S).card : ℝ) := by
        have hSX := Finset.mem_powerset.mp hS
        rw [← Finset.sum_subset hSX]
        · have hinner : ∀ x ∈ S, (∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) =
              ∑ y ∈ S, if x + y ∈ S then (1 : ℝ) else 0 := fun x hx ↦ by
            rw [← Finset.sum_subset hSX]
            · exact Finset.sum_congr rfl fun y hy ↦ by simp [hx, hy]
            · intro y _ hy; simp [hy]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', Finset.sum_boole]
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
      rw [hcount, additiveLinearity, div_eq_inv_mul]
      by_cases hS0 : S.card = 0
      · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
        simp [hSempty]
      · have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
        have hsq : (S.card : ℝ) ^ 2 ≤ ((1 + lam) * (2 : ℝ) ^ n) ^ 2 :=
          sq_le_sq' (by
            have h1 : (0 : ℝ) ≤ (1 + lam) * (2 : ℝ) ^ n := by positivity
            have h2 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
            linarith) hScard_le
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hSpos hsq) (Nat.cast_nonneg _)
  have hsum_L := Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hpt_L S hS)
    (bernoulliSubsetWeight_nonneg hp0 hp1 (Finset.mem_powerset.mp hS))
  have hLHS_rew : (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
      ((((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
        (∑ x ∈ X, ∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) -
      (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 *
        (if S ∈ badA then (1 : ℝ) else 0))) =
      (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
        (∑ x ∈ X, ∑ y ∈ X, ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
          (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0)) -
      (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 *
        (∑ S ∈ badA, bernoulliSubsetWeight X p S) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · have h1 : (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
          ((((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
            (∑ x ∈ X, ∑ y ∈ X, if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0))) =
          (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
            ∑ S ∈ X.powerset, ∑ x ∈ X, ∑ y ∈ X, bernoulliSubsetWeight X p S *
              (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
      rw [h1]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    · have h2 : (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
          ((((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 *
            (if S ∈ badA then (1 : ℝ) else 0))) =
          (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 *
            ∑ S ∈ X.powerset, if S ∈ badA then bernoulliSubsetWeight X p S else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
      rw [h2]; congr 1
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rw [hLHS_rew] at hsum_L
  have hterm1 : (γ / 4) / (1 + lam) ^ 2 ≤ (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ *
      (∑ x ∈ X, ∑ y ∈ X, ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0)) := by
    have hmul := mul_le_mul_of_nonneg_left htriple_sum (inv_nonneg.mpr hcoeff_pos.le)
    have heq : (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * ((γ / 4) * ((2 : ℝ) ^ n) ^ 2) =
        (γ / 4) / (1 + lam) ^ 2 := by
      have hlam_pos : (0 : ℝ) < 1 + lam := by norm_num [lam]
      field_simp [h2n_pos.ne', hlam_pos.ne']
    linarith
  have hterm2 : (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 *
      (∑ S ∈ badA, bernoulliSubsetWeight X p S) ≤ (γ / 40) / (1 + lam) ^ 2 := by
    have hXsq : (X.card : ℝ) ^ 2 ≤ ((4 / γ) * (2 : ℝ) ^ n) ^ 2 :=
      sq_le_sq' (by
        have h1 : (0 : ℝ) ≤ (4 / γ) * (2 : ℝ) ^ n := by positivity
        have h2 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        linarith) hX_upper
    have h1 : (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * (X.card : ℝ) ^ 2 *
        (∑ S ∈ badA, bernoulliSubsetWeight X p S) ≤
        (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * ((4 / γ) * (2 : ℝ) ^ n) ^ 2 * (γ / 1000) ^ 3 := by
      have hP_nn : 0 ≤ ∑ S ∈ badA, bernoulliSubsetWeight X p S :=
        Finset.sum_nonneg fun S hS ↦ bernoulliSubsetWeight_nonneg hp0 hp1
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hXsq (inv_nonneg.mpr hcoeff_pos.le))
        hP_badA hP_nn (by positivity)
    have h2 : (((1 + lam) * (2 : ℝ) ^ n) ^ 2)⁻¹ * ((4 / γ) * (2 : ℝ) ^ n) ^ 2 *
        (γ / 1000) ^ 3 = (16 / 1000000000) * γ / (1 + lam) ^ 2 := by
      have hlam_pos : (0 : ℝ) < 1 + lam := by norm_num [lam]
      field_simp [h2n_pos.ne', hγ0.ne', hlam_pos.ne']; ring
    have h3 : (16 / 1000000000 : ℝ) * γ / (1 + lam) ^ 2 ≤ (γ / 40) / (1 + lam) ^ 2 := by
      have hlam_pos : (0 : ℝ) < (1 + lam) ^ 2 := by norm_num [lam]
      exact div_le_div_of_nonneg_right (by linarith) hlam_pos.le
    linarith
  have hnum_check : γ / 5 ≤ (γ / 4) / (1 + lam) ^ 2 - (γ / 40) / (1 + lam) ^ 2 := by
    have heq : (γ / 4) / (1 + lam) ^ 2 - (γ / 40) / (1 + lam) ^ 2 =
        (9 / 40 / (1 + lam) ^ 2) * γ := by ring
    have h1 : γ / 5 = (1 / 5 : ℝ) * γ := by ring
    rw [heq, h1]
    exact mul_le_mul_of_nonneg_right (by norm_num [lam]) hγ0.le
  linarith

/-- Explicit-constant form of **Theorem 25 (`thm:refined-Theorem4.5`, `main.tex:828-840`)** with
concrete constants `C'' = 120000` and `C''' = 1000`. -/
theorem exists_nearly_linear_subset_explicit {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hE : weylExpect ψ ≥ γ)
    (hn : (2 : ℝ) ^ n ≥ 120000 * Real.log (1000 / γ) / γ ^ 3) :
    ∃ S : Finset (PhaseSpace n),
      (S.card : ℝ) ≥ (γ / 2) * (2 : ℝ) ^ n ∧
      (∀ x ∈ S, (2 : ℝ) ^ n * charDist ψ x ≥ γ / 4) ∧
      additiveLinearity S ≥ γ / 6 := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let p : PhaseSpace n → ℝ := fun x ↦ (2 : ℝ) ^ n * charDist ψ x
  have hp0 : ∀ x : PhaseSpace n, 0 ≤ p x := fun x ↦ mul_nonneg h2n_pos.le (charDist_nonneg ψ x)
  have hp1 : ∀ x : PhaseSpace n, p x ≤ 1 := fun x ↦ by
    have h := charDist_le_inv_two_pow hψ x
    have hmul := mul_le_mul_of_nonneg_left h h2n_pos.le
    rwa [mul_inv_cancel₀ h2n_pos.ne'] at hmul
  let X : Finset (PhaseSpace n) := Finset.univ.filter fun x ↦ p x ≥ γ / 4
  have hX_upper : (X.card : ℝ) ≤ (4 / γ) * (2 : ℝ) ^ n := by
    have h1 : (γ / 4) * (X.card : ℝ) ≤ ∑ x ∈ X, p x := by
      calc (γ / 4) * (X.card : ℝ)
          = ∑ _x ∈ X, (γ / 4) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ X, p x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
    have h2 : (∑ x ∈ X, p x) ≤ (2 : ℝ) ^ n := by
      calc ∑ x ∈ X, p x
          ≤ ∑ x : PhaseSpace n, p x := Finset.sum_le_univ_sum_of_nonneg fun x ↦ hp0 x
        _ = (2 : ℝ) ^ n * ∑ x : PhaseSpace n, charDist ψ x := by simp only [p, ← Finset.mul_sum]
        _ = (2 : ℝ) ^ n := by rw [sum_charDist_eq_one hψ, mul_one]
    have hle : (γ / 4) * (X.card : ℝ) ≤ (2 : ℝ) ^ n := h1.trans h2
    have h4γ : (4 / γ) * ((γ / 4) * (X.card : ℝ)) = (X.card : ℝ) := by
      field_simp [hγ0.ne']
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 / γ)
    linarith
  let μ : ℝ := ∑ x ∈ X, p x
  have hμ_le : μ ≤ (2 : ℝ) ^ n := by
    calc μ ≤ ∑ x : PhaseSpace n, p x := Finset.sum_le_univ_sum_of_nonneg fun x ↦ hp0 x
      _ = (2 : ℝ) ^ n * ∑ x : PhaseSpace n, charDist ψ x := by simp only [p, ← Finset.mul_sum]
      _ = (2 : ℝ) ^ n := by rw [sum_charDist_eq_one hψ, mul_one]
  have hμ_ge : (3 / 4) * γ * (2 : ℝ) ^ n ≤ μ := by
    have hchar : γ ≤ ∑ x : PhaseSpace n, charDist ψ x * p x :=
      hE.trans (weylExpect_le_charExpect hψ)
    have hsplit : (∑ x : PhaseSpace n, charDist ψ x * p x) =
        (∑ x ∈ X, charDist ψ x * p x) + ∑ x ∈ Xᶜ, charDist ψ x * p x :=
      (Finset.sum_add_sum_compl X _).symm
    have h1 : (∑ x ∈ X, charDist ψ x * p x) ≤ ∑ x ∈ X, charDist ψ x :=
      Finset.sum_le_sum fun x _ ↦ by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (hp1 x) (charDist_nonneg ψ x)
    have h2 : (∑ x ∈ Xᶜ, charDist ψ x * p x) ≤ (γ / 4) * ∑ x ∈ Xᶜ, charDist ψ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hnot : ¬ (p x ≥ γ / 4) := by simpa [X] using hx
      rw [mul_comm (charDist ψ x) (p x)]
      exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hnot)) (charDist_nonneg ψ x)
    have h3 : (∑ x ∈ Xᶜ, charDist ψ x) ≤ 1 := by
      rw [← sum_charDist_eq_one hψ]
      exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ charDist_nonneg ψ x
    have hsumX : (3 / 4) * γ ≤ ∑ x ∈ X, charDist ψ x := by nlinarith
    have hμ_eq : μ = (2 : ℝ) ^ n * ∑ x ∈ X, charDist ψ x := by simp only [μ, p, ← Finset.mul_sum]
    rw [hμ_eq]
    nlinarith
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ ↦ hp0 x
  have hX_ne : X.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ = 0 := by simp [μ, h]
    nlinarith [mul_pos hγ0 h2n_pos]
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX_ne.card_pos
  have hlog_pos : 0 < Real.log (1000 / γ) :=
    Real.log_pos (by rw [one_lt_div hγ0]; linarith)
  have hγ3_2n : 120000 * Real.log (1000 / γ) ≤ γ ^ 3 * (2 : ℝ) ^ n := by
    have hγ3 : 0 < γ ^ 3 := pow_pos hγ0 3
    have := mul_le_mul_of_nonneg_left hn hγ3.le
    have hcancel : γ ^ 3 * (120000 * Real.log (1000 / γ) / γ ^ 3) =
        120000 * Real.log (1000 / γ) := by field_simp [hγ3.ne']
    linarith
  let lam : ℝ := 1 / 100
  let badA : Finset (Finset (PhaseSpace n)) :=
    X.powerset.filter fun S ↦ (S.card : ℝ) ≥ μ + lam * μ
  have hP_badA : (∑ S ∈ badA, bernoulliSubsetWeight X p S) ≤ (γ / 1000) ^ 3 := by
    have hhoeff := bernoulliSubset_hoeffding_upper hX_ne (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
      (mul_nonneg (show (0 : ℝ) ≤ lam by norm_num [lam]) hμ0)
    have hexp_le : -2 * (lam * μ) ^ 2 / (X.card : ℝ) ≤ -3 * Real.log (1000 / γ) := by
      have hnum : (9 / 16) * lam ^ 2 * γ ^ 2 * ((2 : ℝ) ^ n) ^ 2 ≤ (lam * μ) ^ 2 := by
        have hsq : ((3 / 4) * γ * (2 : ℝ) ^ n) ^ 2 ≤ μ ^ 2 :=
          sq_le_sq' (by nlinarith) hμ_ge
        have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
        nlinarith
      have hfrac : (9 / 32) * lam ^ 2 * γ ^ 3 * (2 : ℝ) ^ n ≤ 2 * (lam * μ) ^ 2 / (X.card : ℝ) := by
        rw [le_div_iff₀ hXpos]
        have h1 : (9 / 32) * lam ^ 2 * γ ^ 3 * (2 : ℝ) ^ n * (X.card : ℝ) ≤
            (9 / 32) * lam ^ 2 * γ ^ 3 * (2 : ℝ) ^ n * ((4 / γ) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hX_upper (by positivity)
        have h2 : (9 / 32) * lam ^ 2 * γ ^ 3 * (2 : ℝ) ^ n * ((4 / γ) * (2 : ℝ) ^ n) =
            2 * ((9 / 16) * lam ^ 2 * γ ^ 2 * ((2 : ℝ) ^ n) ^ 2) := by
          field_simp [hγ0.ne']; ring
        linarith
      have h3 : 3 * Real.log (1000 / γ) ≤ (9 / 32) * lam ^ 2 * γ ^ 3 * (2 : ℝ) ^ n := by
        have hlam : (9 / 32) * lam ^ 2 = 9 / 320000 := by norm_num [lam]
        have hmul : (9 / 320000) * (120000 * Real.log (1000 / γ)) ≤
            (9 / 320000) * (γ ^ 3 * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hγ3_2n (by norm_num)
        nlinarith
      have hneg : -2 * (lam * μ) ^ 2 / (X.card : ℝ) = -(2 * (lam * μ) ^ 2 / (X.card : ℝ)) := by ring
      linarith
    have hpow : Real.exp (-3 * Real.log (1000 / γ)) = (γ / 1000) ^ 3 := by
      have hlog_inv : -Real.log (1000 / γ) = Real.log (γ / 1000) := by
        rw [← Real.log_inv, inv_div]
      calc Real.exp (-3 * Real.log (1000 / γ))
          = Real.exp ((3 : ℕ) * Real.log (γ / 1000)) := by congr 1; push_cast; linarith
        _ = (Real.exp (Real.log (γ / 1000))) ^ 3 := Real.exp_nat_mul _ 3
        _ = (γ / 1000) ^ 3 := by rw [Real.exp_log (by positivity)]
    exact hhoeff.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq hpow)
  let badB : Finset (Finset (PhaseSpace n)) :=
    X.powerset.filter fun S ↦ ¬ ((S.card : ℝ) ≥ (γ / 2) * (2 : ℝ) ^ n)
  have hP_badB : (∑ S ∈ badB, bernoulliSubsetWeight X p S) ≤ γ / 1000 := by
    have hsub : badB ⊆ X.powerset.filter (fun S ↦ (S.card : ℝ) ≤ μ - (γ / 4) * (2 : ℝ) ^ n) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hlt⟩
      refine Finset.mem_filter.mpr ⟨hSp, ?_⟩
      have hlt' : (S.card : ℝ) < (γ / 2) * (2 : ℝ) ^ n := lt_of_not_ge hlt
      linarith
    have hle1 : (∑ S ∈ badB, bernoulliSubsetWeight X p S) ≤
        ∑ S ∈ X.powerset.filter (fun S ↦ (S.card : ℝ) ≤ μ - (γ / 4) * (2 : ℝ) ^ n),
          bernoulliSubsetWeight X p S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦
        bernoulliSubsetWeight_nonneg (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    have hhoeff := bernoulliSubset_hoeffding_lower hX_ne (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
      (by positivity : 0 ≤ (γ / 4) * (2 : ℝ) ^ n)
    have hexp_le : -2 * ((γ / 4) * (2 : ℝ) ^ n) ^ 2 / (X.card : ℝ) ≤ -Real.log (1000 / γ) := by
      have hfrac : (1 / 32) * γ ^ 3 * (2 : ℝ) ^ n ≤
          2 * ((γ / 4) * (2 : ℝ) ^ n) ^ 2 / (X.card : ℝ) := by
        rw [le_div_iff₀ hXpos]
        have h1 : (1 / 32) * γ ^ 3 * (2 : ℝ) ^ n * (X.card : ℝ) ≤
            (1 / 32) * γ ^ 3 * (2 : ℝ) ^ n * ((4 / γ) * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hX_upper (by positivity)
        have h2 : (1 / 32) * γ ^ 3 * (2 : ℝ) ^ n * ((4 / γ) * (2 : ℝ) ^ n) =
            2 * ((γ / 4) * (2 : ℝ) ^ n) ^ 2 := by field_simp [hγ0.ne']; ring
        linarith
      have hneg : -2 * ((γ / 4) * (2 : ℝ) ^ n) ^ 2 / (X.card : ℝ) =
          -(2 * ((γ / 4) * (2 : ℝ) ^ n) ^ 2 / (X.card : ℝ)) := by ring
      linarith
    have hval : Real.exp (-Real.log (1000 / γ)) = γ / 1000 := by
      rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
    exact (hle1.trans hhoeff).trans ((Real.exp_le_exp.mpr hexp_le).trans_eq hval)
  have htriple_sum : (γ / 4) * ((2 : ℝ) ^ n) ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ X, ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S *
        (if x ∈ S ∧ y ∈ S ∧ x + y ∈ S then (1 : ℝ) else 0) := by
    have hgood := heavy_set_triple_mass_ge (X := X) hψ hγ0 hE rfl
    refine hgood.trans (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_)
    by_cases hxy : x + y ∈ X
    · rw [ite_eq_left hxy]
      exact bernoulliSubset_expect_triple (fun z _ ↦ hp0 z) (fun z _ ↦ hp1 z) hx hy hxy
    · rw [ite_eq_right hxy]
      exact Finset.sum_nonneg fun S hS ↦ mul_nonneg
        (bernoulliSubsetWeight_nonneg (fun z _ ↦ hp0 z) (fun z _ ↦ hp1 z)
          (Finset.mem_powerset.mp hS)) (by split_ifs <;> norm_num)
  have hEL_ge : γ / 5 ≤ ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * additiveLinearity S :=
    expect_additiveLinearity_ge (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x) hγ0 hX_upper hμ_le
      hP_badA htriple_sum
  -- Reverse Markov: `Pr[L(S) ≥ γ / 6] ≥ γ / 30 > γ / 1000 ≥ Pr[S ∈ badB]`.
  let goodL : Finset (Finset (PhaseSpace n)) :=
    X.powerset.filter fun S ↦ additiveLinearity S ≥ γ / 6
  have hP_goodL : γ / 30 ≤ ∑ S ∈ goodL, bernoulliSubsetWeight X p S := by
    have h1 : (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * additiveLinearity S) ≤
        (γ / 6) * (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S) +
          ∑ S ∈ goodL, bernoulliSubsetWeight X p S := by
      have hsplit : (∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * additiveLinearity S) =
          (∑ S ∈ goodL, bernoulliSubsetWeight X p S * additiveLinearity S) +
          ∑ S ∈ X.powerset.filter (fun S ↦ ¬ (additiveLinearity S ≥ γ / 6)),
            bernoulliSubsetWeight X p S * additiveLinearity S :=
        (Finset.sum_filter_add_sum_filter_not X.powerset _ _).symm
      rw [hsplit, sum_bernoulliSubsetWeight_eq_one, mul_one]
      have ha : (∑ S ∈ goodL, bernoulliSubsetWeight X p S * additiveLinearity S) ≤
          ∑ S ∈ goodL, bernoulliSubsetWeight X p S :=
        Finset.sum_le_sum fun S hS ↦ by
          simpa [mul_one] using mul_le_mul_of_nonneg_left (additiveLinearity_le_one S)
            (bernoulliSubsetWeight_nonneg (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
      have hb : (∑ S ∈ X.powerset.filter (fun S ↦ ¬ (additiveLinearity S ≥ γ / 6)),
            bernoulliSubsetWeight X p S * additiveLinearity S) ≤ γ / 6 := by
        calc ∑ S ∈ X.powerset.filter (fun S ↦ ¬ (additiveLinearity S ≥ γ / 6)),
              bernoulliSubsetWeight X p S * additiveLinearity S
            ≤ ∑ S ∈ X.powerset.filter (fun S ↦ ¬ (additiveLinearity S ≥ γ / 6)),
                bernoulliSubsetWeight X p S * (γ / 6) :=
              Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
                (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hS).2))
                (bernoulliSubsetWeight_nonneg (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
                  (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
          _ ≤ ∑ S ∈ X.powerset, bernoulliSubsetWeight X p S * (γ / 6) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ ↦
                mul_nonneg (bernoulliSubsetWeight_nonneg (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
                  (Finset.mem_powerset.mp hS)) (by positivity)
          _ = γ / 6 := by rw [← Finset.sum_mul, sum_bernoulliSubsetWeight_eq_one, one_mul]
      linarith
    rw [sum_bernoulliSubsetWeight_eq_one, mul_one] at h1
    linarith
  have hex_good : ∃ S ∈ goodL, S ∉ badB := by
    by_contra hall
    push Not at hall
    have hsub : goodL ⊆ badB := fun S hS ↦ hall S hS
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦
      bernoulliSubsetWeight_nonneg (fun x _ ↦ hp0 x) (fun x _ ↦ hp1 x)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    linarith
  obtain ⟨S, hS_goodL, hS_not_badB⟩ := hex_good
  rcases Finset.mem_filter.mp hS_goodL with ⟨hS_pow, hL⟩
  have hS_sub : S ⊆ X := Finset.mem_powerset.mp hS_pow
  have hS_card : (S.card : ℝ) ≥ (γ / 2) * (2 : ℝ) ^ n := by
    by_contra hlt
    exact hS_not_badB (Finset.mem_filter.mpr ⟨hS_pow, hlt⟩)
  exact ⟨S, hS_card, fun x hx ↦ (Finset.mem_filter.mp (hS_sub hx)).2, hL⟩

/-- **Theorem 25 (`thm:refined-Theorem4.5`, `main.tex:828-840`)**:
there exist universal constants `C'', C''' > 0` such that whenever `‖ψ‖ = 1`, `γ ∈ (0, 1]`,
`E_{x ~ q_ψ}[2^n p_ψ(x)] ≥ γ`, and `2^n ≥ C'' ln(C''' / γ) / γ^3`, there exists a subset
`S ⊆ 𝔽₂^{2n}` with `|S| ≥ (γ / 2) 2^n`, `2^n p_ψ(x) ≥ γ / 4` for all `x ∈ S`, and
`Pr_{s, s' ∈ S}[s + s' ∈ S] ≥ γ / 6`. -/
theorem exists_nearly_linear_subset :
    ∃ C'' C''' : ℝ, 0 < C'' ∧ 0 < C''' ∧
      ∀ (n : ℕ) (ψ : QubitState n) (γ : ℝ),
        ‖ψ‖ = 1 → 0 < γ → γ ≤ 1 → weylExpect ψ ≥ γ →
        (2 : ℝ) ^ n ≥ C'' * Real.log (C''' / γ) / γ ^ 3 →
        ∃ S : Finset (PhaseSpace n),
          (S.card : ℝ) ≥ (γ / 2) * (2 : ℝ) ^ n ∧
          (∀ x ∈ S, (2 : ℝ) ^ n * charDist ψ x ≥ γ / 4) ∧
          additiveLinearity S ≥ γ / 6 :=
  ⟨120000, 1000, by norm_num, by norm_num, fun _ _ _ hψ hγ0 hγ1 hE hn ↦
    exists_nearly_linear_subset_explicit hψ hγ0 hγ1 hE hn⟩

end RefinedAlmostLinearSubset

end Papers.arxiv_2410_21811
