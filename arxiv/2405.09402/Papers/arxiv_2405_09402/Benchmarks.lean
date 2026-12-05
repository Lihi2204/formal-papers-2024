module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira, "A Generalization of
   Varnavides's Theorem", arXiv:2405.09402, https://arxiv.org/abs/2405.09402. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09402.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.FinCases

/-!
# Concrete Sidon and 3-AP Benchmarks

This file formalizes the concrete benchmark examples from Section 1 of Asaf Shapira's paper
*A Generalization of Varnavides's Theorem* (`arXiv:2405.09402`), proved in Lean with standard
axioms:
- `sidonEq`: the 4-variable Sidon equation `x₀ + x₁ - x₂ - x₃ = 0` is invariant and sparse
  (`turanThreshold sidonEq ε ≤ ε ^ (-3)` for `0 < ε < 1 / 5`).
- `threeAPEq`: the 3-term arithmetic progression equation `x₀ + x₁ - 2 * x₂ = 0` is invariant,
  satisfies Behrend's super-polynomial threshold bound `(1 / ε) ^ (c * log₂ (1 / ε)) ≤ R_E(ε)`,
  and is therefore not sparse.

## Main declarations

* `Papers.arxiv_2405_09402.sidonEq`, `Papers.arxiv_2405_09402.isInvariantEq_sidonEq`,
  `Papers.arxiv_2405_09402.turanThreshold_sidonEq_le`,
  `Papers.arxiv_2405_09402.isSparse_sidonEq`.
* `Papers.arxiv_2405_09402.threeAPEq`, `Papers.arxiv_2405_09402.isInvariantEq_threeAPEq`,
  `Papers.arxiv_2405_09402.behrend_turanThreshold_threeAPEq_ge`,
  `Papers.arxiv_2405_09402.not_isSparse_threeAPEq`.

## Source correspondence

* Section 1 benchmarks (Sidon equation and 3-term arithmetic progressions via Behrend) of
  Asaf Shapira, *A Generalization of Varnavides's Theorem*, `arXiv:2405.09402`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_09402

open scoped ENNReal Finset

/-- Sidon's 4-variable equation `x₀ + x₁ - x₂ - x₃ = 0`. -/
def sidonEq : Fin 4 → ℤ := ![1, 1, -1, -1]

/-- `sidonEq` is a homogeneous invariant linear equation. -/
theorem isInvariantEq_sidonEq : IsInvariantEq sidonEq := by
  refine ⟨fun i ↦ ?_, by decide⟩
  fin_cases i <;> decide

/-- Explicit polynomial Turán threshold bound for Sidon's equation: for `0 < ε < 1 / 5`,
`turanThreshold sidonEq ε ≤ ε ^ (-3)`. -/
theorem turanThreshold_sidonEq_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 5) :
    turanThreshold sidonEq ε ≤ ENNReal.ofReal (ε ^ (-3 : ℝ)) := by
  let R : ℕ := ⌊ε ^ (-3 : ℝ)⌋₊
  have hinv_gt_5 : (5 : ℝ) < ε⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hε0]; linarith
  have hε3_eq : ε ^ (-3 : ℝ) = (ε⁻¹) ^ 3 := by
    rw [← Real.rpow_natCast _ 3, Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; norm_num
  have hR_ge : 125 ≤ R := Nat.le_floor (by rw [hε3_eq]; nlinarith [sq_nonneg (ε⁻¹ - 5)])
  have hR1 : 1 ≤ R := by omega
  have hR_le : (R : ℝ) ≤ ε ^ (-3 : ℝ) := Nat.floor_le (by positivity)
  have hT : IsTuranThreshold sidonEq ε R := by
    refine ⟨hR1, fun n hn S hS hcard ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hR1.trans hn)
    have hn_gt : ε ^ (-3 : ℝ) - 1 < (n : ℝ) :=
      (Nat.sub_one_lt_floor (ε ^ (-3 : ℝ))).trans_le (Nat.cast_le.mpr hn)
    have hn_mul_eps2 : (24 / 5 : ℝ) < ε ^ 2 * (n : ℝ) := by
      have hsq : (25 : ℝ) < (ε⁻¹) ^ 2 := by nlinarith [hinv_gt_5]
      have h2 : (24 / 5 : ℝ) * (ε⁻¹) ^ 2 < (n : ℝ) := by nlinarith [hinv_gt_5, hsq, hε3_eq]
      have hmul := mul_lt_mul_of_pos_left h2 (pow_pos hε0 2)
      rwa [show ε ^ 2 * ((24 / 5 : ℝ) * (ε⁻¹) ^ 2) = 24 / 5 by field_simp [hε0.ne']] at hmul
    have hεn_gt_24 : 24 < ε * (n : ℝ) := by
      have h2 : 5 * (ε ^ 2 * (n : ℝ)) < ε * (n : ℝ) := by
        have : 0 < ε * (n : ℝ) := mul_pos hε0 hn_pos; nlinarith [hε]
      linarith [hn_mul_eps2]
    have hcard_S_ge : 24 < #S := by exact_mod_cast hεn_gt_24.trans_le hcard
    let ordPairs : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p ↦ p.1 < p.2
    have hord_card : #S * (#S - 1) ≤ 2 * #ordPairs := by
      let swapPairs : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p ↦ p.2 < p.1
      let diagPairs : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p ↦ p.1 = p.2
      have hswap_eq : #swapPairs = #ordPairs :=
        Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            simp only [swapPairs, ordPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
          (fun p hp ↦ ⟨(p.2, p.1), by
            simp only [swapPairs, ordPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
      have hdiag_le : #diagPairs ≤ #S := by
        refine (Finset.card_le_card (t := S.image fun x ↦ (x, x)) fun ⟨u, v⟩ hp ↦ ?_).trans
          Finset.card_image_le
        simp only [diagPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
        exact ⟨u, hp.1.1, Prod.ext rfl hp.2⟩
      have hcover : S ×ˢ S ⊆ (ordPairs ∪ swapPairs) ∪ diagPairs := fun ⟨u, v⟩ huv ↦ by
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨huv, hlt⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huv, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huv, hgt⟩))
      have hprod_le : #S * #S ≤ #ordPairs + #ordPairs + #S := by
        calc
          #S * #S = #(S ×ˢ S) := (Finset.card_product S S).symm
          _ ≤ #((ordPairs ∪ swapPairs) ∪ diagPairs) := Finset.card_le_card hcover
          _ ≤ #ordPairs + #swapPairs + #diagPairs :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          _ ≤ #ordPairs + #ordPairs + #S := by rw [hswap_eq]; omega
      have hmul_sub : #S * (#S - 1) + #S = #S * #S := by
        cases hSc : #S with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hord_gt_2n : #(Finset.Icc 1 (2 * n)) < #ordPairs := by
      rw [Nat.card_Icc, add_tsub_cancel_right]
      suffices hreal : (4 : ℝ) * (n : ℝ) < (2 * #ordPairs : ℝ) by
        have hlt2 : 2 * (2 * n) < 2 * #ordPairs := by
          exact_mod_cast (by linarith : (2 * (2 * n) : ℝ) < (2 * #ordPairs : ℝ))
        omega
      have h2 : (#S : ℝ) * ((#S : ℝ) - 1) ≤ (2 * #ordPairs : ℝ) := by
        have hcast : ((#S * (#S - 1) : ℕ) : ℝ) ≤ ((2 * #ordPairs : ℕ) : ℝ) := by
          exact_mod_cast hord_card
        simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #S)] using hcast
      have hsub_ge : (23 / 24 : ℝ) * (ε * (n : ℝ)) ≤ (#S : ℝ) - 1 := by linarith
      have hprod_ge : (23 / 24 : ℝ) * (ε ^ 2 * (n : ℝ) ^ 2) ≤ (#S : ℝ) * ((#S : ℝ) - 1) := by
        have := mul_le_mul hcard hsub_ge (by positivity) (by positivity)
        linarith [show (ε * (n : ℝ)) * ((23 / 24 : ℝ) * (ε * (n : ℝ))) =
          (23 / 24 : ℝ) * (ε ^ 2 * (n : ℝ) ^ 2) by ring]
      have h4n_lt : (4 : ℝ) * (n : ℝ) < (23 / 24 : ℝ) * (ε ^ 2 * (n : ℝ) ^ 2) := by
        have hmul := mul_lt_mul_of_pos_right
          (by linarith [hn_mul_eps2] : (4 : ℝ) < (23 / 24 : ℝ) * (ε ^ 2 * (n : ℝ))) hn_pos
        linarith [show (23 / 24 : ℝ) * (ε ^ 2 * (n : ℝ)) * (n : ℝ) =
          (23 / 24 : ℝ) * (ε ^ 2 * (n : ℝ) ^ 2) by ring]
      linarith
    have hmaps_sum : ∀ p ∈ ordPairs, p.1 + p.2 ∈ Finset.Icc 1 (2 * n) := fun p hp ↦ by
      simp only [ordPairs, Finset.mem_filter, Finset.mem_product] at hp
      have hu := Finset.mem_Icc.mp (hS hp.1.1)
      have hv := Finset.mem_Icc.mp (hS hp.1.2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne, hsum_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hord_gt_2n hmaps_sum
    simp only [ordPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    let x : Fin 4 → ℕ := ![p₁.1, p₁.2, p₂.1, p₂.2]
    refine ⟨x, fun i ↦ by fin_cases i <;> simp [x, hp₁.1.1, hp₁.1.2, hp₂.1.1, hp₂.1.2], ?_, ?_⟩
    · have hu_ne_w : p₁.1 ≠ p₂.1 := fun heq ↦ hp_ne (Prod.ext heq (by omega))
      have hv_ne_z : p₁.2 ≠ p₂.2 := fun heq ↦ hp_ne (Prod.ext (by omega) heq)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
      all_goals omega
    · simp only [isSolution_iff, sidonEq, x, Fin.sum_univ_four]
      norm_num
      omega
  exact (iInf₂_le R hT).trans <|
    (ENNReal.ofReal_natCast R).symm.trans_le (ENNReal.ofReal_le_ofReal hR_le)

/-- Sidon's equation `x₀ + x₁ - x₂ - x₃ = 0` is sparse. -/
theorem isSparse_sidonEq : IsSparse sidonEq :=
  ⟨3, 1 / 5, by norm_num, fun _ hε0 hε ↦ turanThreshold_sidonEq_le hε0 hε⟩

/-- The 3-term arithmetic progression equation `x₀ + x₁ - 2 * x₂ = 0`. -/
def threeAPEq : Fin 3 → ℤ := ![1, 1, -2]

/-- `threeAPEq` is a homogeneous invariant linear equation. -/
theorem isInvariantEq_threeAPEq : IsInvariantEq threeAPEq := by
  refine ⟨fun i ↦ ?_, by decide⟩
  fin_cases i <;> decide

/-- If `T ⊆ range N` is `ThreeAPFree`, then its `+ 1` translate inside `Icc 1 N` has the same
cardinality and contains no solution in distinct integers to `threeAPEq`. -/
private lemma exists_subset_Icc_not_hasDistinctSolution_threeAPEq (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ #S = rothNumberNat N ∧
      ¬ HasDistinctSolution threeAPEq S := by
  obtain ⟨T, hT_sub, hT_card, hT_free⟩ := rothNumberNat_spec N
  let shift : ℕ ↪ ℕ := ⟨fun t ↦ t + 1, fun _ _ h ↦ Nat.add_right_cancel h⟩
  refine ⟨T.map shift, ?_, by rw [Finset.card_map, hT_card], ?_⟩
  · intro s hs
    rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
    have ht_lt : t < N := Finset.mem_range.mp (hT_sub ht)
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Nat.succ_le_of_lt ht_lt⟩
  · rintro ⟨x, hxS, hinj, hsol⟩
    rcases Finset.mem_map.mp (hxS 0) with ⟨t₀, ht₀, hx0⟩
    rcases Finset.mem_map.mp (hxS 1) with ⟨t₁, ht₁, hx1⟩
    rcases Finset.mem_map.mp (hxS 2) with ⟨t₂, ht₂, hx2⟩
    have hx0' : x 0 = t₀ + 1 := hx0.symm
    have hx1' : x 1 = t₁ + 1 := hx1.symm
    have hx2' : x 2 = t₂ + 1 := hx2.symm
    have hsum_nat : t₀ + t₁ = t₂ + t₂ := by
      simp only [isSolution_iff, threeAPEq, Fin.sum_univ_three] at hsol
      norm_num at hsol
      omega
    have ht0_eq_t2 : t₀ = t₂ := hT_free ht₀ ht₂ ht₁ hsum_nat
    exact absurd (hinj (by omega : x 0 = x 2)) (by decide)

/-- Behrend's super-polynomial lower bound on the Turán threshold of `threeAPEq`: there exist
`c > 0` and `ε₀ > 0` such that `(1 / ε) ^ (c * log₂ (1 / ε)) ≤ turanThreshold threeAPEq ε` for all
`0 < ε < ε₀`. -/
theorem behrend_turanThreshold_threeAPEq_ge :
    ∃ c : ℝ, c > 0 ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ENNReal.ofReal ((1 / ε) ^ (c * Real.logb 2 (1 / ε))) ≤ turanThreshold threeAPEq ε := by
  let L2 : ℝ := Real.log 2
  have hL2_pos : 0 < L2 := Real.log_pos one_lt_two
  let c : ℝ := L2 / 32
  refine ⟨c, by positivity, Real.exp (-16), Real.exp_pos _, fun ε hε0 hε ↦ ?_⟩
  let u : ℝ := Real.log (1 / ε)
  have hu_gt_16 : 16 < u := by
    have hinv_gt : Real.exp 16 < 1 / ε := by
      rw [lt_one_div (Real.exp_pos 16) hε0, one_div, ← Real.exp_neg]; exact hε
    simpa [u] using Real.log_lt_log (Real.exp_pos 16) hinv_gt
  let X : ℝ := (1 / ε) ^ (c * Real.logb 2 (1 / ε))
  have hX_eq_exp : X = Real.exp (u ^ 2 / 32) := by
    dsimp [X, c, L2, u, Real.logb]
    rw [Real.rpow_def_of_pos (one_div_pos.mpr hε0)]; congr 1; field_simp [hL2_pos.ne']
  let N : ℕ := ⌊X⌋₊
  have hX_gt_8 : 8 < X := by
    rw [hX_eq_exp]
    exact (by linarith [Real.add_one_le_exp 8] : (8 : ℝ) < Real.exp 8).trans
      (Real.exp_lt_exp.mpr (by nlinarith [hu_gt_16]))
  have hN_ge_8 : 8 ≤ N := Nat.le_floor hX_gt_8.le
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_lt_thresh : ((N + 1 : ℕ) : ℝ≥0∞) ≤ turanThreshold threeAPEq ε := by
    refine le_iInf₂ fun R hR ↦ ?_
    suffices hRN : N + 1 ≤ R by exact_mod_cast hRN
    by_contra! hlt
    obtain ⟨S, hS_sub, hS_card, hS_avoid⟩ :=
      exists_subset_Icc_not_hasDistinctSolution_threeAPEq N
    have hlogN_le : Real.log (N : ℝ) ≤ u ^ 2 / 32 := by
      have := Real.log_le_log hN_pos (Nat.floor_le (by linarith) : (N : ℝ) ≤ X)
      rwa [hX_eq_exp, Real.log_exp] at this
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ u / 4 :=
      (Real.sqrt_le_sqrt hlogN_le).trans <| Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hexp_ge_eps : ε ≤ Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) := by
      have hexp_neg_u : Real.exp (-u) = ε := by
        dsimp [u]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
      rw [← hexp_neg_u]; exact Real.exp_le_exp.mpr (by linarith)
    have hS_dense : ε * (N : ℝ) ≤ (#S : ℝ) := by
      rw [hS_card]
      exact ((mul_le_mul_of_nonneg_right hexp_ge_eps hN_pos.le).trans_eq (mul_comm _ _)).trans
        Behrend.roth_lower_bound
    exact hS_avoid (hR.2 N (Nat.lt_succ_iff.mp hlt) S hS_sub hS_dense)
  refine (?_ : ENNReal.ofReal X ≤ ((N + 1 : ℕ) : ℝ≥0∞)).trans hN_lt_thresh
  rw [← ENNReal.ofReal_natCast (N + 1)]
  exact ENNReal.ofReal_le_ofReal (by simpa [Nat.cast_add] using (Nat.lt_floor_add_one X).le)

/-- The 3-term arithmetic progression equation `x₀ + x₁ - 2 * x₂ = 0` is not sparse. -/
theorem not_isSparse_threeAPEq : ¬ IsSparse threeAPEq := by
  obtain ⟨c, hc_pos, ε₁, hε₁, hbeh⟩ := behrend_turanThreshold_threeAPEq_ge
  rintro ⟨C, ε₂, hε₂, hsparse⟩
  let M : ℝ := max (C + 1) 1
  let B : ℝ := (2 : ℝ) ^ (M / c)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  let ε : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (1 / (2 * B))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₁) (half_pos hε₂)) (by positivity)
  have hε_lt_1 : ε < ε₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
  have hε_lt_2 : ε < ε₂ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₂)
  have hinv_gt_B : B < 1 / ε := by
    linarith [(le_one_div (by positivity) hε_pos).mpr (min_le_right _ _ : ε ≤ 1 / (2 * B))]
  have hdiv_gt_one : 1 < 1 / ε :=
    (Real.one_le_rpow one_le_two (by positivity) : 1 ≤ B).trans_lt hinv_gt_B
  have hexp_gt : C < c * Real.logb 2 (1 / ε) := by
    have hlog_gt : M / c < Real.logb 2 (1 / ε) := by
      simpa [B, Real.logb_rpow zero_lt_two one_lt_two.ne'] using
        Real.logb_lt_logb one_lt_two hB_pos hinv_gt_B
    exact (by dsimp [M]; linarith [le_max_left (C + 1) 1] : C < M).trans
      ((div_lt_iff₀' hc_pos).mp hlog_gt)
  have hrpow_gt : ε ^ (-C) < (1 / ε) ^ (c * Real.logb 2 (1 / ε)) := by
    have hlhs : ε ^ (-C) = (1 / ε) ^ C := by
      rw [one_div, Real.inv_rpow hε_pos.le, Real.rpow_neg hε_pos.le]
    rw [hlhs]
    exact Real.rpow_lt_rpow_of_exponent_lt hdiv_gt_one hexp_gt
  have hle_real : (1 / ε) ^ (c * Real.logb 2 (1 / ε)) ≤ ε ^ (-C) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hbeh ε hε_pos hε_lt_1).trans (hsparse ε hε_pos hε_lt_2))
  linarith

end Papers.arxiv_2405_09402
