module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.DensityIncrementSteps

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Relaxed Column Dichotomy, Density-Product Bound, and Imbalance Bridge

This module provides the relaxed quantitative bridge between Steps 1 and 2 of Proposition 11 in
Luka Milićević's paper *Good bounds for sets lacking skew corners* (`arXiv:2404.07180v1`) under
standard Lean axioms:

1. **`alpha_mul_delta_le_of_isSkewCornerFree`**: from skew-corner-freeness and the smallness
   hypothesis `9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ #(B.dilate μ₀).carrier`, proves `α * δ ≤ 9 / 20`,
   `11 / 16 ≤ Real.log 2`, and `1 ≤ Real.log (2 * α⁻¹) * Real.log (2 * δ⁻¹)`.
2. **`step1_column_dichotomy_tight`**: strengthens the `X₂` branch of `step1_column_dichotomy`
   from `#X / 2` to `(8 / 9 : ℝ) * #X ≤ #X₂`.
3. **`step2_imbalance_relaxed`**: relaxes the Bohr-size hypothesis of `step2_imbalance` from
   `9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2` to `(64 / 9 : ℝ) * α⁻¹ ^ 2 * δ⁻¹ ^ 2`, absorbing the `(8 / 9)`
   column-regularization density loss across `X₂ ⊆ X`.

## Main declarations

* `Papers.arxiv_2404_07180.alpha_mul_delta_le_of_isSkewCornerFree`
* `Papers.arxiv_2404_07180.step1_column_dichotomy_tight`
* `Papers.arxiv_2404_07180.step2_imbalance_relaxed`

## Source correspondence

* Section 3, Step 1–2 (`main.tex` lines 475–576): quantitative bounds feeding Proposition 11.

## Formalization Notes

None in this file.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Skew-Corner-Free Product Bound and Tight Column Dichotomy -/

section Bridge

private lemma sqSub {v q ε : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hε0 : 0 ≤ ε) (hge : v - ε ≤ q) :
    v ^ 2 - 2 * ε ≤ q ^ 2 := by
  rcases le_or_gt ε v with h | _
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) hge 2, sq_nonneg ε]
  · nlinarith [sq_nonneg q, mul_le_mul_of_nonneg_left hv1 hv0]

private lemma sqAvg {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) :
    (finAvg S f) ^ 2 ≤ finAvg S (fun x ↦ (f x) ^ 2) := by
  have hc := sq_abs_finAvg_mul_le S (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, finAvg_const hS] at hc; exact (sq_abs _).symm.le.trans hc

private lemma piZero {α : Type*} (Z : Fin 0 → Finset α) (g : (Fin 0 → α) → ℝ) :
    finAvg (Fintype.piFinset Z) g = g Fin.elim0 := by
  classical
  rw [finAvg_def, show Fintype.piFinset Z = {Fin.elim0} by
    ext z; simp only [Fintype.mem_piFinset, mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim z Fin.elim0, fun _ i ↦ Fin.elim0 i⟩,
    sum_singleton, card_singleton, Nat.cast_one, inv_one, one_mul]

private lemma absAvgLe {α : Type*} (S : Finset α) (f : α → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, |f x| ≤ M) : |finAvg S f| ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hM
  · exact (abs_finAvg_le_finAvg_abs S f).trans ((finAvg_le_finAvg hf).trans_eq (finAvg_const hS M))

private lemma memLeAvg {α : Type*} {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {c : ℝ}
    (hc : c ≤ finAvg S f) : ∃ x ∈ S, c ≤ f x := by
  rw [finAvg_def, le_inv_mul_iff₀ (Nat.cast_pos.mpr hS.card_pos), ← nsmul_eq_mul,
    ← sum_const] at hc
  exact exists_le_of_sum_le hS hc

/-- Skew-corner-free density-product upper bound: if `A ⊆ X ×ˢ B.carrier` is skew-corner-free,
`24 * d * μ₀ ≤ 1 / 1000`, and `9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ #(B.dilate μ₀).carrier`, then
`α * δ ≤ 9 / 20` and `1 ≤ Real.log (2 * α⁻¹) * Real.log (2 * δ⁻¹)`. -/
theorem alpha_mul_delta_le_of_isSkewCornerFree {N : ℕ} [NeZero N] (B : BohrSet N)
    (hB_reg : B.IsRegular) {d : ℕ} (hrank : B.rank ≤ d)
    {X : Finset (ZMod N)} (hX_sub : X ⊆ B.carrier) (hX_ne : X.Nonempty)
    {A : Finset (ZMod N × ZMod N)} (hA_sub : A ⊆ X ×ˢ B.carrier) (hA_ne : A.Nonempty)
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N)))
    {μ₀ : ℝ} (hμ₀_nn : 0 ≤ μ₀) (hμ₀_small : 24 * (d : ℝ) * μ₀ ≤ 1 / 1000)
    (hBμ₀_card : 9 * (((#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ)))⁻¹) ^ 2 *
      (((#X : ℝ) / (#B.carrier : ℝ))⁻¹) ^ 2 ≤ (#(B.dilate μ₀).carrier : ℝ)) :
    let δ := (#X : ℝ) / (#B.carrier : ℝ); let α := (#A : ℝ) / ((#X : ℝ) * (#B.carrier : ℝ))
    α * δ ≤ 9 / 20 ∧ 11 / 16 ≤ Real.log 2 ∧ 1 ≤ Real.log (2 * α⁻¹) * Real.log (2 * δ⁻¹) := by
  classical
  intro δ α; have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
  have hδ0 : 0 < δ := div_pos hX_pos hB_pos
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) (mul_pos hX_pos hB_pos)
  have hδ1 : δ ≤ 1 := (div_le_one hB_pos).mpr (Nat.cast_le.mpr (card_le_card hX_sub))
  have hα1 : α ≤ 1 := (div_le_one (mul_pos hX_pos hB_pos)).mpr (by
    have hc := card_le_card hA_sub; rw [card_product] at hc; exact_mod_cast hc)
  let S := (B.dilate μ₀).carrier; have hS_ne : S.Nonempty := (B.dilate μ₀).carrier_nonempty
  have h24_B : 24 * μ₀ * (B.rank : ℝ) ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity)).trans
      ((by ring : 24 * μ₀ * (d : ℝ) = 24 * (d : ℝ) * μ₀).trans_le hμ₀_small)
  let Xstar := B.carrier.filter fun x ↦ ∃ y, (x, y) ∈ A
  have hXstar_ne : Xstar.Nonempty := let ⟨⟨x₀, y₀⟩, hp⟩ := hA_ne
    ⟨x₀, mem_filter.mpr ⟨hX_sub (mem_product.mp (hA_sub hp)).1, y₀, hp⟩⟩
  let δstar := finAvg B.carrier (setInd Xstar)
  have hδstar_eq : δstar = (#Xstar : ℝ) / (#B.carrier : ℝ) :=
    finAvg_setInd_of_subset (filter_subset _ _)
  have hδstar0 : 0 < δstar := hδstar_eq ▸ div_pos (Nat.cast_pos.mpr hXstar_ne.card_pos) hB_pos
  have hδstar1 : δstar ≤ 1 :=
    hδstar_eq ▸ (div_le_one hB_pos).mpr (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  have hvd_supp : ∀ x ∈ B.carrier,
      setInd Xstar x * vertDensity B.carrier A x = vertDensity B.carrier A x := fun x hx ↦ by
    by_cases hxs : x ∈ Xstar
    · rw [setInd_of_mem hxs, one_mul]
    · rw [setInd_of_notMem hxs, zero_mul, eq_comm, vertDensity_def, finAvg_def, sum_eq_zero,
        mul_zero]; exact fun y _ ↦ setInd_of_notMem fun hm ↦ hxs (mem_filter.mpr ⟨hx, y, hm⟩)
  have hvd_avg : finAvg B.carrier (vertDensity B.carrier A) = α * δ := by
    rw [show α * δ = (#A : ℝ) / ((#B.carrier : ℝ) ^ 2) by dsimp only [α, δ]; field_simp, finAvg_def]
    simp_rw [vertDensity_def, finAvg_def, ← mul_sum]; rw [← sum_product', sum_setInd_eq_card_inter,
      inter_eq_left.mpr (hA_sub.trans (product_subset_product_left hX_sub))]; field_simp
  let J := finAvg B.carrier (fun x ↦ setInd Xstar x *
    finAvg B.carrier (fun y ↦ (finAvg S (fun s ↦ setInd A (x, y + s))) ^ 2))
  have hJ_lb : (α * δ) ^ 2 - 2 / 1000 ≤ δstar * J := by
    have hcs := sq_abs_finAvg_mul_le B.carrier (setInd Xstar) (vertDensity B.carrier A)
    rw [(finAvg_congr rfl hvd_supp).trans hvd_avg, sq_abs] at hcs; simp_rw [setInd_sq] at hcs
    have hpt_x : ∀ x ∈ B.carrier,
        (vertDensity B.carrier A x) ^ 2 - (2 / 1000 : ℝ) * setInd Xstar x ≤
        setInd Xstar x * finAvg B.carrier (fun y ↦
          (finAvg S (fun s ↦ setInd A (x, y + s))) ^ 2) := fun x hx ↦ by
      by_cases hxs : x ∈ Xstar
      · rw [setInd_of_mem hxs, mul_one, one_mul]
        have hpx : vertDensity B.carrier A x - 1 / 1000 ≤
            finAvg B.carrier (fun y ↦ finAvg S (fun s ↦ setInd A (x, y + s))) := by
          rw [finAvg_comm B.carrier S]
          refine (finAvg_const hS_ne _).symm.trans_le (finAvg_le_finAvg fun s hs ↦ ?_)
          have hsh := (abs_le.mp (BohrSet.abs_finAvg_shift_sub_le B hB_reg hμ₀_nn hs
            (fun y ↦ setInd A (x, y)) (fun _ ↦ abs_setInd_le_one _ _))).1
          rw [← vertDensity_def] at hsh; linarith [h24_B]
        linarith [(sqSub (vertDensity_nonneg B.carrier A x) (vertDensity_le_one B.carrier A x)
          (by norm_num) hpx).trans (sqAvg B.carrier_nonempty _)]
      · have hvd0 : vertDensity B.carrier A x = 0 := by
          have := hvd_supp x hx; rwa [setInd_of_notMem hxs, zero_mul, eq_comm] at this
        rw [setInd_of_notMem hxs, hvd0]; norm_num
    have havg := finAvg_le_finAvg hpt_x; rw [finAvg_sub, finAvg_const_mul] at havg
    have hmul := mul_le_mul_of_nonneg_left havg hδstar0.le
    nlinarith [mul_le_of_le_one_left hδstar0.le hδstar1]
  have hJ_ub : J ≤ (1 / 9 : ℝ) * (α * δ) ^ 2 + δstar - δstar ^ 2 + 3 / 1000 := by
    have hJ_exp : J = finAvg B.carrier (fun x ↦ finAvg B.carrier (fun y ↦ finAvg S (fun s ↦
        finAvg S (fun t ↦ setInd Xstar x * (setInd A (x, y + s) * setInd A (x, y + t)))))) := by
      refine finAvg_congr rfl fun x _ ↦ ?_; rw [← finAvg_const_mul]
      refine finAvg_congr rfl fun y _ ↦ ?_; rw [sq]; simp_rw [finAvg_const_mul, finAvg_mul_const]
    have hpt_sc : ∀ x y s t : ZMod N,
        setInd Xstar x * (setInd A (x, y + s) * setInd A (x, y + t)) ≤ (if s = t then 1 else 0) +
          (setInd Xstar x - setInd Xstar x * setInd Xstar (x + t - s)) := fun x y s t ↦ by
      by_cases hxs : x ∈ Xstar
      · rw [setInd_of_mem hxs, one_mul, one_mul]
        by_cases hxt : x + t - s ∈ Xstar
        · rw [setInd_of_mem hxt, sub_self, add_zero]
          by_cases h1 : (x, y + s) ∈ A
          · by_cases h2 : (x, y + t) ∈ A
            · obtain ⟨y', hy'⟩ := (mem_filter.mp hxt).2
              have ha0 := isSkewCornerFree_iff.mp hA_free x (y + s) y' (t - s) h1
                ((Prod.ext rfl (by abel_nf) : (x, (y + s) + (t - s)) = (x, y + t)).symm ▸ h2)
                ((Prod.ext (by abel_nf) rfl : (x + (t - s), y') = (x + t - s, y')).symm ▸ hy')
              rw [setInd_of_mem h1, setInd_of_mem h2, mul_one]; simp [(sub_eq_zero.mp ha0).symm]
            · rw [setInd_of_notMem h2, mul_zero]; split_ifs <;> norm_num
          · rw [setInd_of_notMem h1, zero_mul]; split_ifs <;> norm_num
        · rw [setInd_of_notMem hxt, sub_zero]
          have : 0 ≤ (if s = t then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith [(mul_le_of_le_one_left (setInd_nonneg _ _)
            (setInd_le_one A (x, y + t))).trans (setInd_le_one A (x, y + s))]
      · rw [setInd_of_notMem hxs]; simp only [zero_mul, sub_zero, add_zero]; split_ifs <;> norm_num
    have hdiag : finAvg S (fun s ↦ finAvg S (fun t ↦ if s = t then (1 : ℝ) else 0)) ≤
        (1 / 9 : ℝ) * (α * δ) ^ 2 :=
      ((finAvg_le_finAvg fun s hs ↦ by rw [finAvg_def, sum_ite_eq]; simp [hs]).trans_eq
        (finAvg_const hS_ne (#S : ℝ)⁻¹)).trans (by
          dsimp only [S, α, δ]
          exact (inv_anti₀ (by positivity) hBμ₀_card).trans_eq (by field_simp))
    have hoff : δstar ^ 2 - 3 / 1000 ≤ finAvg B.carrier (fun x ↦
        finAvg S (fun s ↦ finAvg S (fun t ↦ setInd Xstar x * setInd Xstar (x + t - s)))) := by
      rw [finAvg_comm B.carrier S, finAvg_congr rfl fun _ _ ↦ finAvg_comm B.carrier S _]
      have hstep1 := finAvg_le_finAvg (S := S) fun s _ ↦ finAvg_le_finAvg (S := S) fun t ht ↦ by
        have hsh := (abs_le.mp (BohrSet.abs_finAvg_shift_sub_le B hB_reg hμ₀_nn ht
          (fun u ↦ setInd Xstar (u - t) * setInd Xstar (u - s)) (fun u ↦ by
            rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _)
              (abs_setInd_le_one _ _)).trans (abs_setInd_le_one _ _)))).1
        simp_rw [add_sub_cancel_right] at hsh
        exact (by linarith [h24_B] : finAvg B.carrier (fun u ↦
          setInd Xstar (u - t) * setInd Xstar (u - s)) - 1 / 1000 ≤
          finAvg B.carrier (fun x ↦ setInd Xstar x * setInd Xstar (x + t - s)))
      simp_rw [finAvg_sub, finAvg_const hS_ne] at hstep1
      have hsq_eq : finAvg S (fun s ↦ finAvg S (fun t ↦
          finAvg B.carrier (fun u ↦ setInd Xstar (u - t) * setInd Xstar (u - s)))) =
          finAvg B.carrier (fun u ↦ (finAvg S (fun s ↦ setInd Xstar (u - s))) ^ 2) := by
        rw [finAvg_congr rfl fun _ _ ↦ finAvg_comm S B.carrier _, finAvg_comm S B.carrier]
        refine finAvg_congr rfl fun u _ ↦ ?_
        rw [sq]; simp_rw [finAvg_mul_const]; exact finAvg_const_mul S _ _
      rw [hsq_eq] at hstep1
      have hqu : δstar - 1 / 1000 ≤
          finAvg B.carrier (fun u ↦ finAvg S (fun s ↦ setInd Xstar (u - s))) := by
        rw [finAvg_comm B.carrier S]
        refine (finAvg_const hS_ne _).symm.trans_le (finAvg_le_finAvg fun s hs ↦ ?_)
        have hsh := (abs_le.mp (BohrSet.abs_finAvg_shift_sub_le B hB_reg hμ₀_nn
          ((B.dilate μ₀).neg_mem_carrier_iff.mpr hs) (setInd Xstar)
          (fun _ ↦ abs_setInd_le_one _ _))).1
        simp_rw [← sub_eq_add_neg] at hsh; dsimp only [δstar]; linarith [h24_B]
      have hsq_lb := (sqSub hδstar0.le hδstar1 (by norm_num) hqu).trans
        (sqAvg B.carrier_nonempty _)
      linarith
    rw [hJ_exp]
    have hle := finAvg_le_finAvg (S := B.carrier) fun x _ ↦ finAvg_le_finAvg (S := B.carrier)
      fun y _ ↦ finAvg_le_finAvg (S := S) fun s _ ↦ finAvg_le_finAvg (S := S) fun t _ ↦
      hpt_sc x y s t
    simp_rw [finAvg_const B.carrier_nonempty, finAvg_add, finAvg_sub, finAvg_const hS_ne] at hle
    rw [finAvg_const B.carrier_nonempty _] at hle; dsimp only [δstar] at hdiag hoff ⊢; linarith
  have hαδ_le : α * δ ≤ 9 / 20 := by
    have hm := mul_le_mul_of_nonneg_left hJ_ub hδstar0.le
    have hc : δstar ^ 2 * (1 - δstar) ≤ 4 / 27 := by nlinarith [sq_nonneg (δstar - 2 / 3), hδstar0]
    have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ (1 / 9 : ℝ) * (α * δ) ^ 2) hδstar1
    have h3 := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 3 / 1000) hδstar1
    rw [show δstar * ((1 / 9 : ℝ) * (α * δ) ^ 2 + δstar - δstar ^ 2 + 3 / 1000) =
      δstar * ((1 / 9 : ℝ) * (α * δ) ^ 2) + δstar ^ 2 * (1 - δstar) +
        δstar * (3 / 1000 : ℝ) by ring] at hm
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num)
      (by simpa [sq] using (by nlinarith : (α * δ) ^ 2 ≤ (9 / 20 : ℝ) ^ 2))
  have hlog2 := log_two_ge_eleven_sixteenths; refine ⟨hαδ_le, hlog2, ?_⟩
  let u := Real.log (2 * α⁻¹); let v := Real.log (2 * δ⁻¹)
  have hu : 11 / 16 ≤ u :=
    hlog2.trans (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hα0).mpr (by linarith)))
  have hv : 11 / 16 ≤ v :=
    hlog2.trans (Real.log_le_log zero_lt_two ((le_mul_inv_iff₀ hδ0).mpr (by linarith)))
  have hexp_sum : Real.exp (13 / 6) ≤ (2 * α⁻¹) * (2 * δ⁻¹) := by
    have hexp1 : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
    have h6 : (Real.exp (13 / 6)) ^ 6 < (80 / 9 : ℝ) ^ 6 := by
      rw [← Real.exp_nat_mul, show (6 : ℕ) * (13 / 6 : ℝ) = (13 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by decide)).trans (by norm_num)
    have huv_prod : 80 / 9 ≤ (2 * α⁻¹) * (2 * δ⁻¹) := by
      rw [show (2 * α⁻¹) * (2 * δ⁻¹) = 4 / (α * δ) by field_simp; ring,
        le_div_iff₀ (mul_pos hα0 hδ0)]; linarith
    exact (lt_of_pow_lt_pow_left₀ 6 (by norm_num) h6).le.trans huv_prod
  have huv_sum : 13 / 6 ≤ u + v := by
    have hlog := (Real.le_log_iff_exp_le (by positivity)).mpr hexp_sum
    rwa [Real.log_mul (by positivity) (by positivity)] at hlog
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

/-- Tighter Step-1 column dichotomy guaranteeing `(8 / 9 : ℝ) * #X ≤ #X₂` in the regular-column
branch. -/
theorem step1_column_dichotomy_tight {N : ℕ} {X B : Finset (ZMod N)} (hX : X.Nonempty)
    (hB : B.Nonempty) {A : Finset (ZMod N × ZMod N)} (hA : A ⊆ X ×ˢ B) {α : ℝ} (hα : 0 < α)
    (hdens : (#A : ℝ) = α * ((#X : ℝ) * (#B : ℝ))) :
    (∃ X₁ ⊆ X, ((2 : ℝ) ^ (-13 : ℤ)) ^ 2 * α * (#X : ℝ) ≤ (#X₁ : ℝ) ∧
        (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α * ((#X₁ : ℝ) * (#B : ℝ)) ≤ (#(A ∩ (X₁ ×ˢ B)) : ℝ)) ∨
      (∃ X₂ ⊆ X, (8 / 9 : ℝ) * (#X : ℝ) ≤ (#X₂ : ℝ) ∧
        ∀ x ∈ X₂, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B A x ∧
          vertDensity B A x < (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α) := by
  classical
  let c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ)
  let X₁ := X.filter fun x ↦ (1 + c₁ ^ 2) * α ≤ vertDensity B A x
  have hsum_vd : ∀ S : Finset (ZMod N),
      (∑ x ∈ S, vertDensity B A x) * (#B : ℝ) = (#(A ∩ (S ×ˢ B)) : ℝ) := fun S ↦ by
    simp_rw [vertDensity_def, finAvg_def, ← mul_sum]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB.card_pos.ne'), one_mul,
      ← sum_product', sum_setInd_eq_card_inter]
  by_cases hheavy : c₁ ^ 2 * α * (#X : ℝ) ≤ (#X₁ : ℝ)
  · left; refine ⟨X₁, filter_subset _ _, hheavy, ?_⟩
    have hge : (1 + c₁ ^ 2) * α * (#X₁ : ℝ) ≤ ∑ x ∈ X₁, vertDensity B A x :=
      ((by rw [sum_const, nsmul_eq_mul, mul_comm] : (1 + c₁ ^ 2) * α * (#X₁ : ℝ) =
        ∑ _x ∈ X₁, (1 + c₁ ^ 2) * α)).trans_le (sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2)
    have hmul := mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg #B)
    rw [hsum_vd X₁] at hmul; linarith
  · right; push Not at hheavy
    let X₂ := X.filter fun x ↦
      (1 - c₁) * α ≤ vertDensity B A x ∧ vertDensity B A x < (1 + c₁ ^ 2) * α
    refine ⟨X₂, filter_subset _ _, ?_, fun _ hx ↦ (mem_filter.mp hx).2⟩
    have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
    have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX.card_pos
    have htot : ∑ x ∈ X, vertDensity B A x = α * (#X : ℝ) := by
      have hm := hsum_vd X; rw [inter_eq_left.mpr hA, hdens] at hm
      exact mul_right_cancel₀ hB_pos.ne' (by linarith)
    have hsum := sum_le_sum (s := X) fun x hx ↦ by
      change vertDensity B A x - (1 - c₁) * α ≤ setInd X₁ x + ((c₁ + c₁ ^ 2) * α) * setInd X₂ x
      have hc1 : 0 ≤ (1 - c₁) * α := mul_nonneg (by dsimp [c₁]; norm_num) hα.le
      have hc2 : 0 ≤ (c₁ + c₁ ^ 2) * α := mul_nonneg (by dsimp [c₁]; norm_num) hα.le
      by_cases h1 : (1 + c₁ ^ 2) * α ≤ vertDensity B A x
      · rw [setInd_of_mem (mem_filter.mpr ⟨hx, h1⟩)]
        linarith [vertDensity_le_one B A x, mul_nonneg hc2 (setInd_nonneg X₂ x)]
      · rw [setInd_of_notMem (S := X₁) fun hf ↦ h1 (mem_filter.mp hf).2, zero_add]
        by_cases h2 : (1 - c₁) * α ≤ vertDensity B A x
        · rw [setInd_of_mem (mem_filter.mpr ⟨hx, h2, lt_of_not_ge h1⟩), mul_one]; linarith
        · linarith [mul_nonneg hc2 (setInd_nonneg X₂ x)]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, htot, sum_add_distrib, ← mul_sum,
      sum_setInd_eq_card_inter, inter_eq_left.mpr (filter_subset _ _),
      sum_setInd_eq_card_inter, inter_eq_left.mpr (filter_subset _ _)] at hsum
    have hlb : (c₁ - c₁ ^ 2) * (α * (#X : ℝ)) < ((c₁ + c₁ ^ 2) * α) * (#X₂ : ℝ) := by
      linarith only [hsum, hheavy,
        show α * (#X : ℝ) - (#X : ℝ) * ((1 - c₁) * α) = c₁ * (α * (#X : ℝ)) by ring,
        show (c₁ - c₁ ^ 2) * (α * (#X : ℝ)) = c₁ * (α * (#X : ℝ)) - c₁ ^ 2 * α * (#X : ℝ) by ring]
    have hlt_x2 : ((c₁ + c₁ ^ 2) * α) * ((8 / 9 : ℝ) * (#X : ℝ)) <
        ((c₁ + c₁ ^ 2) * α) * (#X₂ : ℝ) :=
      (by ring : ((c₁ + c₁ ^ 2) * α) * ((8 / 9 : ℝ) * (#X : ℝ)) =
        ((8 / 9) * (c₁ + c₁ ^ 2)) * (α * (#X : ℝ))) ▸
        (mul_lt_mul_of_pos_right (by dsimp [c₁]; norm_num : (8 / 9 : ℝ) * (c₁ + c₁ ^ 2) <
          c₁ - c₁ ^ 2) (mul_pos hα hX_pos)).trans hlb
    exact (lt_of_mul_lt_mul_left hlt_x2 (mul_pos (by dsimp [c₁]; norm_num) hα).le).le

/-- Relaxed Step-2 imbalance bound requiring only
`(64 / 9 : ℝ) * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ).carrier : ℝ)` in place of
`9 * α⁻¹ ^ 2 * δ⁻¹ ^ 2`. -/
theorem step2_imbalance_relaxed {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {lam μ α δ : ℝ} (hlam0 : 0 < lam) (hμ0 : 0 < μ) (hα0 : 0 < α) (hδ0 : 0 < δ)
    (hreg_lam : (B.dilate lam).IsRegular) {X : Finset (ZMod N)} (hX : X ⊆ (B.dilate lam).carrier)
    (hdens : (#X : ℝ) = δ * (#(B.dilate lam).carrier : ℝ))
    {A : Finset (ZMod N × ZMod N)} (hA : A ⊆ X ×ˢ B.carrier)
    (hA_free : IsSkewCornerFree (A : Set (ZMod N × ZMod N)))
    (hcol : ∀ x ∈ X, (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ vertDensity B.carrier A x ∧
      vertDensity B.carrier A x ≤ (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α)
    (hno_inc : ∀ z : ZMod N,
      finAvg (B.dilate μ).carrier (fun a ↦ setInd X (z + a)) ≤ (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ)
    (hμ_c₂ : μ ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 * lam / (200 * (d : ℝ)))
    (hμ_αδ : μ ≤ α ^ 2 * δ ^ 2 / (2000 * (d : ℝ)))
    (hBμ_card : (64 / 9 : ℝ) * α⁻¹ ^ 2 * δ⁻¹ ^ 2 ≤ (#(B.dilate μ).carrier : ℝ))
    {r : ℕ} (hr_even : Even r) (hr_ge : Real.log (2 * δ⁻¹) / Real.log 2 ≤ (r : ℝ)) (hr_pos : 2 ≤ r)
    (hμ_r : μ ≤ (1 / (100 * (r : ℝ) ^ 2 * (d : ℝ))) * ((α ^ 2 * δ) / 8) ^ r) :
    ∃ x₀ ∈ (B.dilate lam).carrier,
      let δ_μ := finAvg (B.dilate μ).carrier (fun a ↦ setInd X (x₀ + a))
      (α ^ 2 * δ) / 8 ≤ δ_μ ∧ δ_μ ≤ (1 + (2 : ℝ) ^ (-14 : ℤ)) * δ ∧
        ((α ^ 2 * δ) / 16) ^ r ≤ vsNorm B.carrier (B.dilate μ).carrier r
          (fun p ↦ balancedFn B.carrier A (x₀ + p.1, p.2)) ^ (2 * r) := by
  classical
  let B_lam := B.dilate lam; let B_μ := B.dilate μ
  let vd := vertDensity B.carrier A; let bf := balancedFn B.carrier A
  obtain ⟨hE₁, hE₂, hE₃⟩ := starting_bounds B hB_reg hd hrank hlam0 hμ0 hα0 hδ0 hreg_lam
    hX hdens hA hcol hno_inc hμ_c₂ hμ_αδ
  have hX_fiber : ∀ u ∈ X, ∃ y' : ZMod N, (u, y') ∈ A := fun u hu ↦ by
    have hvd_pos : 0 < vd u :=
      (by positivity : 0 < (1 - (2 : ℝ) ^ (-13 : ℤ)) * α).trans_le (hcol u hu).1
    by_contra hnone; push Not at hnone
    linarith [show vd u = 0 by dsimp only [vd]; rw [vertDensity_def, finAvg_def,
      sum_eq_zero (fun y' _ ↦ setInd_of_notMem (hnone y')), mul_zero]]
  let avg5 := fun (H : ZMod N → ZMod N → ZMod N → ZMod N → ZMod N → ℝ) ↦
    finAvg B_lam.carrier (fun x ↦ finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦
      finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ H x y a s t)))))
  let E_A : ℝ := avg5 fun x y a s t ↦
    setInd X (x + s - t) * setInd A (x + a, y + s) * setInd A (x + a, y + a + t)
  have hE_A_ub : E_A ≤ (9 / 64 : ℝ) * α ^ 2 * δ ^ 2 := by
    have hinv_le : (#B_μ.carrier : ℝ)⁻¹ ≤ (9 / 64 : ℝ) * α ^ 2 * δ ^ 2 :=
      (inv_anti₀ (by positivity) hBμ_card).trans_eq (by field_simp [hα0.ne', hδ0.ne'])
    dsimp [E_A, avg5]
    refine (finAvg_le_finAvg fun x _ ↦ (finAvg_le_finAvg fun y _ ↦ (finAvg_le_finAvg fun a _ ↦
      ?_).trans_eq (finAvg_const B_μ.carrier_nonempty _)).trans_eq
      (finAvg_const B.carrier_nonempty _)).trans_eq (finAvg_const B_lam.carrier_nonempty _)
    rw [finAvg_comm B_μ.carrier B_μ.carrier]
    have hs_avg : ∀ t, finAvg B_μ.carrier (fun s ↦ if s = a + t then (1 : ℝ) else 0) ≤
        (#B_μ.carrier : ℝ)⁻¹ := fun t ↦ by
      rw [finAvg_def]
      exact (mul_le_mul_of_nonneg_left (by rw [sum_ite_eq']; split_ifs <;> norm_num)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)
    refine (finAvg_le_finAvg fun t _ ↦ (finAvg_le_finAvg fun s _ ↦ ?_).trans
      ((hs_avg t).trans hinv_le)).trans_eq (finAvg_const B_μ.carrier_nonempty _)
    by_cases hx : x + s - t ∈ X
    · by_cases h1 : (x + a, y + s) ∈ A
      · by_cases h2 : (x + a, y + a + t) ∈ A
        · obtain ⟨y', hy'⟩ := hX_fiber (x + s - t) hx
          have ha0 := isSkewCornerFree_iff.mp hA_free (x + a) (y + a + t) y' (s - t - a) h2
            ((Prod.ext rfl (by abel_nf) :
              (x + a, (y + a + t) + (s - t - a)) = (x + a, y + s)).symm ▸ h1)
            ((Prod.ext (by abel_nf) rfl : ((x + a) + (s - t - a), y') = (x + s - t, y')).symm ▸ hy')
          rw [setInd_of_mem hx, setInd_of_mem h1, setInd_of_mem h2, mul_one, mul_one]
          simp [eq_of_sub_eq_zero (show s - (a + t) = 0 by rw [← ha0]; abel)]
        · rw [setInd_of_notMem h2, mul_zero]; split_ifs <;> norm_num
      · rw [setInd_of_notMem h1, mul_zero, zero_mul]; split_ifs <;> norm_num
    · rw [setInd_of_notMem hx, zero_mul, zero_mul]; split_ifs <;> norm_num
  let S := B_lam.carrier ×ˢ (B_μ.carrier ×ˢ B_μ.carrier)
  let χ : ZMod N × (ZMod N × ZMod N) → ℝ := fun q ↦ setInd X (q.1 + q.2.1 - q.2.2)
  let F : ZMod N × (ZMod N × ZMod N) → ℝ := fun q ↦ finAvg B.carrier (fun y ↦
    finAvg B_μ.carrier (fun a ↦ bf (q.1 + a, y + q.2.1) * bf (q.1 + a, y + a + q.2.2)))
  have hEbal_ge : (1 / 2 : ℝ) * α ^ 2 * δ ^ 2 ≤ |finAvg S (fun q ↦ χ q * F q)| := by
    have hEbal_eq : finAvg S (fun q ↦ χ q * F q) = E_A -
        (avg5 fun x y a s t ↦ setInd X (x + s - t) * setInd A (x + a, y + s) * vd (x + a)) -
        (avg5 fun x y a s t ↦ setInd X (x + s - t) * setInd A (x + a, y + a + t) * vd (x + a)) +
        finAvg B_lam.carrier (fun x ↦ finAvg B_μ.carrier (fun a ↦ finAvg B_μ.carrier (fun s ↦
          finAvg B_μ.carrier (fun t ↦ setInd X (x + s - t) * (vd (x + a)) ^ 2)))) := by
      dsimp only [S, E_A, avg5]; rw [finAvg_product]; simp_rw [finAvg_product]; dsimp only [χ, F]
      simp_rw [← finAvg_const_mul]
      have hcomm : ∀ H : ZMod N → ZMod N → ZMod N → ZMod N → ℝ,
          finAvg B_μ.carrier (fun s ↦ finAvg B_μ.carrier (fun t ↦ finAvg B.carrier (fun y ↦
            finAvg B_μ.carrier (fun a ↦ H y a s t)))) =
          finAvg B.carrier (fun y ↦ finAvg B_μ.carrier (fun a ↦ finAvg B_μ.carrier (fun s ↦
            finAvg B_μ.carrier (fun t ↦ H y a s t)))) := fun H ↦ by
        rw [finAvg_congr rfl fun _ _ ↦ finAvg_comm B_μ.carrier B.carrier _,
          finAvg_comm B_μ.carrier B.carrier]
        exact finAvg_congr rfl fun _ _ ↦ (finAvg_congr rfl fun _ _ ↦
          finAvg_comm B_μ.carrier B_μ.carrier _).trans (finAvg_comm B_μ.carrier B_μ.carrier _)
      simp_rw [hcomm, show ∀ x y a s t : ZMod N,
          setInd X (x + s - t) * (bf (x + a, y + s) * bf (x + a, y + a + t)) =
          (setInd X (x + s - t) * setInd A (x + a, y + s) * setInd A (x + a, y + a + t) -
            setInd X (x + s - t) * setInd A (x + a, y + s) * vd (x + a) -
            setInd X (x + s - t) * setInd A (x + a, y + a + t) * vd (x + a)) +
            setInd X (x + s - t) * (vd (x + a)) ^ 2
        from fun _ _ _ _ _ ↦ by dsimp only [bf, vd]; simp only [balancedFn_mk]; ring,
        finAvg_add, finAvg_sub]
      exact congrArg _ (finAvg_congr rfl fun _ _ ↦ finAvg_const B.carrier_nonempty _)
    dsimp only [avg5, B_lam, B_μ, vd] at hEbal_eq
    have h101 : -(101 / 192 : ℝ) * α ^ 2 * δ ^ 2 ≤ -(1 / 2 : ℝ) * α ^ 2 * δ ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hα0) (sq_pos_of_pos hδ0)]
    exact (by linarith only [hEbal_eq, hE_A_ub, hE₁, hE₂, hE₃, h101] :
      (1 / 2 : ℝ) * α ^ 2 * δ ^ 2 ≤ -finAvg S (fun q ↦ χ q * F q)).trans (neg_le_abs _)
  have hr1 : 1 ≤ r := by omega
  have hholder := abs_finAvg_mul_pow_le_of_zero_or_one (S := S) (χ := χ) hr1
    (fun q _ ↦ setInd_zero_or_one X (q.1 + q.2.1 - q.2.2)) F
  have hχ_ub : finAvg S χ ≤ 2 * δ := by
    have hρ : 0 ≤ μ / lam := (div_pos hμ0 hlam0).le
    have hdil : ((B.dilate lam).dilate (μ / lam)).carrier = (B.dilate μ).carrier := by
      rw [B.dilate_dilate hlam0.le hρ, div_mul_cancel₀ _ hlam0.ne']
    have hch := chVar_diff (B.dilate lam) hreg_lam hρ hdil.symm.subset hdil.symm.subset
      (fun x _ _ ↦ setInd X x) (fun x _ _ ↦ abs_setInd_le_one X x)
    have hbase : finAvg (B.dilate lam).carrier (fun x ↦ finAvg (B.dilate μ).carrier
        (fun _ ↦ finAvg (B.dilate μ).carrier (fun _ ↦ setInd X x))) = δ := by
      simp_rw [finAvg_const (B.dilate μ).carrier_nonempty]
      rw [finAvg_setInd_of_subset hX, hdens,
        mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (B.dilate lam).card_carrier_pos).ne']
    rw [hbase, abs_sub_comm] at hch
    have hrank_lam : ((B.dilate lam).rank : ℝ) ≤ d := by
      rw [BohrSet.rank_dilate]; exact Nat.cast_le.mpr hrank
    have hId : finAvg S χ - δ ≤ 100 * (μ / lam) * (d : ℝ) := by
      rw [show finAvg S χ = finAvg (B.dilate lam).carrier (fun x ↦ finAvg (B.dilate μ).carrier
        (fun s ↦ finAvg (B.dilate μ).carrier (fun t ↦ setInd X (x + s - t)))) by
        dsimp only [S, χ, B_lam, B_μ]; rw [finAvg_product]; simp_rw [finAvg_product]]
      exact (abs_le.mp (hch.trans (mul_le_mul_of_nonneg_left hrank_lam (by positivity)))).2
    have hδ_le_one : δ ≤ 1 := by
      have hpos : (0 : ℝ) < #B_lam.carrier := Nat.cast_pos.mpr B_lam.card_carrier_pos
      have hcard : (#X : ℝ) ≤ (#B_lam.carrier : ℝ) := Nat.cast_le.mpr (card_le_card hX); nlinarith
    have hm := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : (0 : ℝ) < 200 * d)).mp hμ_c₂) (inv_nonneg.mpr hlam0.le)
    have h200 : 200 * ((μ / lam) * (d : ℝ)) ≤ (2 : ℝ) ^ (-14 : ℤ) * δ ^ 2 :=
      ((by ring : 200 * ((μ / lam) * (d : ℝ)) = μ * (200 * (d : ℝ)) * lam⁻¹).trans_le hm).trans_eq
        (mul_inv_cancel_right₀ hlam0.ne' _)
    nlinarith [hId, h200, (by norm_num : (2 : ℝ) ^ (-14 : ℤ) ≤ 1),
      show (0 : ℝ) ≤ (μ / lam) * d by positivity, mul_le_of_le_one_right hδ0.le hδ_le_one]
  have hFr_lb : ((α ^ 2 * δ) / 8) ^ r ≤ finAvg S (fun q ↦ |F q| ^ r) := by
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos one_lt_two)).mp hr_ge)
    rw [Real.exp_log (by positivity : 0 < 2 * δ⁻¹), mul_comm (r : ℝ), Real.exp_mul,
      Real.exp_log zero_lt_two, Real.rpow_natCast] at hexp
    have h1_le_2rδ : 1 ≤ (2 : ℝ) ^ r * (2 * δ) := by
      have hm := mul_le_mul_of_nonneg_right hexp hδ0.le
      rw [mul_assoc, inv_mul_cancel₀ hδ0.ne', mul_one] at hm; linarith
    let m : ℕ := r - 1
    have hpow_alg : (2 * δ) ^ m * ((α ^ 2 * δ) / 8) ^ r * ((2 : ℝ) ^ r * (2 * δ)) =
        ((1 / 2 : ℝ) * α ^ 2 * δ ^ 2) ^ r := by
      rw [show r = m + 1 by omega]
      calc (2 * δ) ^ m * ((α ^ 2 * δ) / 8) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * (2 * δ))
          = ((2 * δ) ^ m * (2 * δ)) * (((α ^ 2 * δ) / 8) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) := by ring
        _ = (2 * δ) ^ (m + 1) * (((α ^ 2 * δ) / 8) * 2) ^ (m + 1) := by rw [← pow_succ, ← mul_pow]
        _ = ((1 / 2 : ℝ) * α ^ 2 * δ ^ 2) ^ (m + 1) := by rw [← mul_pow]; congr 1; ring
    exact le_of_mul_le_mul_left ((le_mul_of_one_le_right (by positivity) h1_le_2rδ).trans
      ((hpow_alg.trans_le (pow_le_pow_left₀ (by positivity) hEbal_ge r)).trans
        (hholder.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _) hχ_ub m)
          (finAvg_nonneg fun _ _ ↦ by positivity))))) (by positivity)
  have hFr_x : ((α ^ 2 * δ) / 8) ^ r ≤ finAvg B_lam.carrier (fun x ↦
      finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun p ↦ |F (x, p)| ^ r)) := by
    dsimp only [S] at hFr_lb
    rwa [finAvg_product B_lam.carrier (B_μ.carrier ×ˢ B_μ.carrier)] at hFr_lb
  obtain ⟨x₀, hx₀_mem, hx₀_ge⟩ := memLeAvg B_lam.carrier_nonempty hFr_x
  refine ⟨x₀, hx₀_mem, ?_⟩; intro δ_μ
  have hδ_μ_lb : (α ^ 2 * δ) / 8 ≤ δ_μ := by
    obtain ⟨_, _, hp₀_ge⟩ := memLeAvg (B_μ.carrier_nonempty.product B_μ.carrier_nonempty) hx₀_ge
    refine (le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (abs_nonneg _) hp₀_ge).trans ?_
    dsimp [F, bf, δ_μ]; refine (abs_finAvg_le_finAvg_abs B.carrier _).trans
      ((finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq (finAvg_const B.carrier_nonempty _))
    refine (abs_finAvg_le_finAvg_abs B_μ.carrier _).trans (finAvg_le_finAvg fun _ _ ↦ ?_)
    rw [abs_mul]; exact (mul_le_mul (abs_balancedFn_le_setInd hA _) (abs_balancedFn_le_one _ _ _)
      (abs_nonneg _) (setInd_nonneg _ _)).trans_eq (mul_one _)
  let B_pi := Fintype.piFinset fun _ : Fin r ↦ B.carrier
  let Bμ_pi := Fintype.piFinset fun _ : Fin r ↦ B_μ.carrier
  let P₀ : (Fin r → ZMod N) × (Fin r → ZMod N) → ℝ := fun ya ↦
    finAvg B_μ.carrier (fun s ↦ ∏ i : Fin r, bf (x₀ + ya.2 i, ya.1 i + s))
  let P₁ : (Fin r → ZMod N) × (Fin r → ZMod N) → ℝ := fun ya ↦
    finAvg B_μ.carrier (fun t ↦ ∏ i : Fin r, bf (x₀ + ya.2 i, ya.1 i + ya.2 i + t))
  have hx₀_unfac : finAvg (B_μ.carrier ×ˢ B_μ.carrier) (fun p ↦ |F (x₀, p)| ^ r) =
      finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ P₀ ya * P₁ ya) := by
    simp_rw [hr_even.pow_abs]
    have hFr_prod : ∀ p : ZMod N × ZMod N, (F (x₀, p)) ^ r = finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦
        (∏ i : Fin r, bf (x₀ + ya.2 i, ya.1 i + p.1)) *
          (∏ i : Fin r, bf (x₀ + ya.2 i, ya.1 i + ya.2 i + p.2))) := fun p ↦ by
      rw [finAvg_product B_pi Bμ_pi]; dsimp only [F, B_pi, Bμ_pi]
      have hy : ∀ y : Fin r → ZMod N, finAvg (Fintype.piFinset fun _ : Fin r ↦ B_μ.carrier)
          (fun a ↦ (∏ i : Fin r, bf (x₀ + a i, y i + p.1)) *
            (∏ i : Fin r, bf (x₀ + a i, y i + a i + p.2))) =
          ∏ i : Fin r, finAvg B_μ.carrier (fun b ↦ bf (x₀ + b, y i + p.1) *
            bf (x₀ + b, y i + b + p.2)) := fun y ↦ by
        simp_rw [← prod_mul_distrib]; exact finAvg_piFinset_prod (fun _ : Fin r ↦ B_μ.carrier)
          (fun i b ↦ bf (x₀ + b, y i + p.1) * bf (x₀ + b, y i + b + p.2))
      simp_rw [hy]
      rw [finAvg_piFinset_prod (fun _ : Fin r ↦ B.carrier) (fun _ b ↦ finAvg B_μ.carrier
        (fun a ↦ bf (x₀ + a, b + p.1) * bf (x₀ + a, b + a + p.2))), prod_const, card_univ,
        Fintype.card_fin]
    simp_rw [hFr_prod]; rw [finAvg_comm (B_μ.carrier ×ˢ B_μ.carrier) (B_pi ×ˢ Bμ_pi)]
    refine finAvg_congr rfl fun ya _ ↦ ?_; rw [finAvg_product]
    simp_rw [finAvg_const_mul B_μ.carrier]; exact finAvg_mul_const B_μ.carrier _ (P₁ ya)
  have hcs_vs : (((α ^ 2 * δ) / 8) ^ r) ^ 2 ≤
      finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2) *
        finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₁ ya) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) ((hx₀_ge.trans_eq hx₀_unfac).trans (le_abs_self _)) 2).trans
      (sq_abs_finAvg_mul_le (B_pi ×ˢ Bμ_pi) P₀ P₁)
  have hV₀_eq : finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2) = vsNorm B.carrier B_μ.carrier r
      (fun p ↦ balancedFn B.carrier A (x₀ + p.1, p.2)) ^ (2 * r) := by
    rw [vsNorm_pow_two_mul B.carrier B_μ.carrier hr1, vsInner_eq_finAvg_mul, finAvg_product]
    exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ sq _
  have hV_diff : |finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2) -
      finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₁ ya) ^ 2)| ≤ 50 * μ * (r : ℝ) ^ 2 * (d : ℝ) := by
    let ν_m : Fin r → Fin r → ℤ := fun i j ↦ if i = j then 1 else 0
    let G : (Fin r → ZMod N) → (Fin r → ZMod N) → (Fin 0 → ZMod N) → ℝ := fun y a _ ↦
      (finAvg B_μ.carrier (fun t ↦ ∏ i : Fin r, balancedFn B.carrier A (x₀ + a i, y i + t))) ^ 2
    have hcv := chVar_general (k := r) (ℓ := r) (m := 0) (d := d)
      (fun _ ↦ B) (fun _ ↦ hB_reg) (fun _ ↦ hrank) hμ0.le
      (fun _ ↦ B_μ.carrier) (fun _ _ ↦ Subset.rfl) Fin.elim0 ν_m G fun _ _ _ ↦ by
        dsimp [G]; rw [abs_pow]
        refine (pow_le_pow_left₀ (abs_nonneg _)
          (absAvgLe B_μ.carrier _ zero_le_one fun _ _ ↦ ?_) 2).trans_eq (one_pow 2)
        rw [abs_prod]
        exact (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun _ _ ↦ abs_balancedFn_le_one _ _ _).trans_eq prod_const_one
    simp_rw [piZero] at hcv
    have hG_sh : ∀ y a : Fin r → ZMod N,
        G (fun i ↦ y i + ∑ j : Fin r, ν_m i j • a j) a Fin.elim0 = (P₁ (y, a)) ^ 2 := fun y a ↦ by
      dsimp only [G, P₁, ν_m]; congr 2; ext t
      exact prod_congr rfl fun i _ ↦ by
        rw [show (∑ j : Fin r, (if i = j then (1 : ℤ) else 0) • a j) = a i by simp [ite_smul]]
    simp_rw [hG_sh] at hcv; rw [finAvg_product B_pi Bμ_pi, finAvg_product B_pi Bμ_pi]
    have hsup : ((Finset.univ.sup fun p : Fin r × Fin r ↦ (ν_m p.1 p.2).natAbs : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Finset.sup_le fun _ _ ↦ by dsimp [ν_m]; split_ifs <;> decide
    exact (hcv.trans (mul_le_mul_of_nonneg_left hsup (by positivity))).trans_eq (by ring)
  refine ⟨hδ_μ_lb, hno_inc x₀, ?_⟩; rw [← hV₀_eq]
  let L : ℝ := ((α ^ 2 * δ) / 8) ^ r; let E : ℝ := 50 * μ * (r : ℝ) ^ 2 * (d : ℝ)
  let V₀ := finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₀ ya) ^ 2)
  let V₁ := finAvg (B_pi ×ˢ Bμ_pi) (fun ya ↦ (P₁ ya) ^ 2)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hE_le : E ≤ L / 2 := by
    have h100_pos : (0 : ℝ) < 100 * (r : ℝ) ^ 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      positivity
    have hm := mul_le_mul_of_nonneg_left hμ_r h100_pos.le
    rw [show (100 * (r : ℝ) ^ 2 * (d : ℝ)) * ((1 / (100 * (r : ℝ) ^ 2 * (d : ℝ))) * L) = L by
      field_simp [h100_pos.ne']] at hm
    linarith [show 2 * E = (100 * (r : ℝ) ^ 2 * (d : ℝ)) * μ by dsimp [E]; ring]
  have hV₁_le : V₁ ≤ V₀ + E := by
    have ha := (abs_le.mp hV_diff).1; change -E ≤ V₀ - V₁ at ha; linarith only [ha]
  have hV₀_ge : L - E ≤ V₀ := by
    by_contra hlt; push Not at hlt
    have hprod_lt : V₀ * V₁ < L ^ 2 :=
      ((mul_le_mul_of_nonneg_right hlt.le (finAvg_nonneg fun _ _ ↦ sq_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith only [hV₁_le, hlt])
          (by linarith only [hL_pos, hE_le]))).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ E by dsimp [E]; positivity])
          hL_pos.le).trans_eq (sq L).symm)
    change L ^ 2 ≤ V₀ * V₁ at hcs_vs; linarith only [hprod_lt, hcs_vs]
  have h16_le : ((α ^ 2 * δ) / 16) ^ r ≤ L / 2 :=
    ((by dsimp [L]; rw [← mul_pow]; congr 1; ring :
      ((α ^ 2 * δ) / 16) ^ r = (1 / 2 : ℝ) ^ r * L).trans_le
      (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hr1).trans_eq
        (pow_one _)) hL_pos.le)).trans_eq (by ring)
  linarith only [h16_le, hE_le, hV₀_ge]

end Bridge

end Papers.arxiv_2404_07180
