module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Carathéodory Bound (Theorem 3) and Support-Indicator Lemma (Lemma 8)

This module proves:

* **Theorem 3 (`caratheodory`, `main.tex:632-639`)** — Eisenbrand–Shmonin sparsity bound for the
  lexicographically minimal optimal solution of Equation `(1)`: if Equation `(1)` is bounded and
  feasible and `‖A‖_∞ ≤ Δ` with `1 ≤ Δ`, then the unique lexicographically minimal optimal solution
  `x*` satisfies `2 ^ ‖x*‖₀ ≤ (‖x*‖₀ * Δ + 1) ^ m` and consequently
  `‖x*‖₀ ≤ Γ = 2(m + 1)(log₂(m + 1) + log₂ Δ + 2)`.
* **Lemma 8 (`lem:2`, `main.tex:814-822`)** — the support-indicator vector `x' ∈ {0, 1}^n` of the
  lexicographically minimal optimal solution `x*` is itself the lexicographically minimal optimal
  solution for right-hand side `b' = A x'`.

## Main definitions

* `Papers.arxiv_2409_03681.supportIndicator`: binary indicator vector `x' ∈ {0, 1}^n` of
  `supp(x)`.

## Main results

* `Papers.arxiv_2409_03681.two_pow_l0Norm_le_of_isLexMinOptimal`: pigeonhole bound
  `2 ^ ‖x*‖₀ ≤ (‖x*‖₀ * Δ + 1) ^ m`.
* `Papers.arxiv_2409_03681.le_gammaReal_of_two_pow_le`: elementary algebraic implication from
  `2 ^ k ≤ (k * Δ + 1) ^ m` to `(k : ℝ) ≤ gammaReal m Δ`.
* `Papers.arxiv_2409_03681.caratheodory_lexMinOptimal`: Theorem 3 (`caratheodory`).
* `Papers.arxiv_2409_03681.supportIndicator_isLexMinOptimal`: Lemma 8 (`lem:2`).
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix

/-- Pigeonhole bound for any lexicographically minimal optimal solution:
`2 ^ ‖x*‖₀ ≤ (‖x*‖₀ * Δ + 1) ^ m`. -/
theorem two_pow_l0Norm_le_of_isLexMinOptimal {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {x : Fin n → ℕ}
    (hA : InfNormLe A Δ) (hx : IsLexMinOptimal A b c x) :
    2 ^ l0Norm x ≤ (l0Norm x * Δ + 1) ^ m := by
  classical
  set S : Finset (Fin n) := support x
  set k : ℕ := S.card
  change 2 ^ k ≤ (k * Δ + 1) ^ m
  let negSum : Fin m → ℤ := fun r ↦ ∑ j ∈ S, min (A r j) 0
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun r ↦ Finset.Icc (negSum r) (negSum r + ((k * Δ : ℕ) : ℤ))
  let f : Finset (Fin n) → (Fin m → ℤ) :=
    fun T r ↦ ∑ j ∈ T, A r j
  have hmaps : Set.MapsTo f (S.powerset : Set (Finset (Fin n))) (box : Set (Fin m → ℤ)) := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    rw [Finset.mem_Icc]
    have hlow : negSum r ≤ f T r := by
      calc negSum r
          = ∑ j ∈ S, min (A r j) 0 := rfl
        _ = ∑ j ∈ T, min (A r j) 0 + ∑ j ∈ S \ T, min (A r j) 0 :=
            (Finset.sum_sdiff hTS).symm.trans (add_comm _ _)
        _ ≤ ∑ j ∈ T, A r j + 0 := by
            refine add_le_add ?_ ?_
            · exact Finset.sum_le_sum fun j _ ↦ min_le_left _ _
            · exact Finset.sum_nonpos fun j _ ↦ min_le_right _ _
        _ = f T r := add_zero _
    have hhigh : f T r ≤ negSum r + ((k * Δ : ℕ) : ℤ) := by
      have hdiff : f T r - negSum r ≤ ((k * Δ : ℕ) : ℤ) := by
        calc f T r - negSum r
            = (∑ j ∈ T, A r j) - (∑ j ∈ T, min (A r j) 0 + ∑ j ∈ S \ T, min (A r j) 0) := by
                rw [show negSum r = ∑ j ∈ T, min (A r j) 0 + ∑ j ∈ S \ T, min (A r j) 0 from
                  (Finset.sum_sdiff hTS).symm.trans (add_comm _ _)]
          _ = ∑ j ∈ T, (A r j - min (A r j) 0) + ∑ j ∈ S \ T, (-min (A r j) 0) := by
                rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
          _ ≤ ∑ j ∈ T, |A r j| + ∑ j ∈ S \ T, |A r j| := by
                refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
                · rcases le_total (A r j) 0 with hle | hge
                  · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
                  · rw [min_eq_right hge, sub_zero, abs_of_nonneg hge]
                · rcases le_total (A r j) 0 with hle | hge
                  · rw [min_eq_left hle, abs_of_nonpos hle]
                  · rw [min_eq_right hge, neg_zero]; exact abs_nonneg _
          _ = ∑ j ∈ S, |A r j| := by
                rw [add_comm, Finset.sum_sdiff hTS]
          _ ≤ ∑ _j ∈ S, (Δ : ℤ) := Finset.sum_le_sum fun j _ ↦ hA r j
          _ = ((k * Δ : ℕ) : ℤ) := by simp [k]
      linarith
    exact ⟨hlow, hhigh⟩
  have hcard_box : box.card = (k * Δ + 1) ^ m := by
    rw [Fintype.card_piFinset]
    have hrow : ∀ r : Fin m, (Finset.Icc (negSum r) (negSum r + ((k * Δ : ℕ) : ℤ))).card =
        k * Δ + 1 := by
      intro r
      rw [Int.card_Icc]
      omega
    simp_rw [hrow]
    simp
  by_contra hgt
  push Not at hgt
  have hlt : box.card < S.powerset.card := by
    rw [hcard_box, Finset.card_powerset]
    exact hgt
  obtain ⟨T₁, hT₁, T₂, hT₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hT₁S : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
  have hT₂S : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
  let d : Fin n → ℤ := fun j ↦ (if j ∈ T₁ then (1 : ℤ) else 0) - (if j ∈ T₂ then 1 else 0)
  have hAd : A *ᵥ d = 0 := by
    ext r
    have hr := congrFun heq r
    simp only [mulVec, dotProduct, d, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    have h1 : ∑ j : Fin n, A r j * (if j ∈ T₁ then (1 : ℤ) else 0) = f T₁ r := by
      simp [f, mul_ite, Finset.sum_ite_mem]
    have h2 : ∑ j : Fin n, A r j * (if j ∈ T₂ then (1 : ℤ) else 0) = f T₂ r := by
      simp [f, mul_ite, Finset.sum_ite_mem]
    rw [h1, h2, hr, sub_self]
  have hd_ne : ∃ j : Fin n, d j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    have hj := hall j
    simp only [d] at hj
    by_cases h1 : j ∈ T₁ <;> by_cases h2 : j ∈ T₂ <;> simp [h1, h2] at hj ⊢
  have hplus_nonneg : ∀ j : Fin n, 0 ≤ (x j : ℤ) + d j := by
    intro j
    by_cases hjS : j ∈ S
    · have hxpos : 1 ≤ x j := Nat.pos_of_ne_zero (mem_support_iff.mp hjS)
      simp only [d]
      by_cases h1 : j ∈ T₁ <;> by_cases h2 : j ∈ T₂ <;> simp [h1, h2] <;> omega
    · have h1 : j ∉ T₁ := fun h ↦ hjS (hT₁S h)
      have h2 : j ∉ T₂ := fun h ↦ hjS (hT₂S h)
      simp [d, h1, h2]
  have hminus_nonneg : ∀ j : Fin n, 0 ≤ (x j : ℤ) - d j := by
    intro j
    by_cases hjS : j ∈ S
    · have hxpos : 1 ≤ x j := Nat.pos_of_ne_zero (mem_support_iff.mp hjS)
      simp only [d]
      by_cases h1 : j ∈ T₁ <;> by_cases h2 : j ∈ T₂ <;> simp [h1, h2] <;> omega
    · have h1 : j ∉ T₁ := fun h ↦ hjS (hT₁S h)
      have h2 : j ∉ T₂ := fun h ↦ hjS (hT₂S h)
      simp [d, h1, h2]
  let xPlus : Fin n → ℕ := fun j ↦ ((x j : ℤ) + d j).toNat
  let xMinus : Fin n → ℕ := fun j ↦ ((x j : ℤ) - d j).toNat
  have hxPlus_vec : toIntVec xPlus = toIntVec x + d := by
    ext j
    simp [toIntVec_apply, xPlus, Int.toNat_of_nonneg (hplus_nonneg j)]
  have hxMinus_vec : toIntVec xMinus = toIntVec x - d := by
    ext j
    simp [toIntVec_apply, xMinus, Int.toNat_of_nonneg (hminus_nonneg j)]
  have hfeasPlus : IsFeasible A b xPlus := by
    rw [isFeasible_iff, hxPlus_vec, mulVec_add, hx.1.1, hAd, add_zero]
  have hfeasMinus : IsFeasible A b xMinus := by
    rw [isFeasible_iff, hxMinus_vec, mulVec_sub, hx.1.1, hAd, sub_zero]
  have hvalPlus : objVal c xPlus = objVal c x + c ⬝ᵥ d := by
    simp [objVal_eq_dotProduct, hxPlus_vec, dotProduct_add]
  have hvalMinus : objVal c xMinus = objVal c x - c ⬝ᵥ d := by
    simp [objVal_eq_dotProduct, hxMinus_vec, dotProduct_sub]
  have hcd : c ⬝ᵥ d = 0 := by
    have h1 := hx.1.2 xPlus hfeasPlus
    have h2 := hx.1.2 xMinus hfeasMinus
    linarith
  have hoptPlus : IsOptimal A b c xPlus :=
    ⟨hfeasPlus, fun y hy ↦ by rw [hvalPlus, hcd, add_zero]; exact hx.1.2 y hy⟩
  have hoptMinus : IsOptimal A b c xMinus :=
    ⟨hfeasMinus, fun y hy ↦ by rw [hvalMinus, hcd, sub_zero]; exact hx.1.2 y hy⟩
  let nz : Finset (Fin n) := Finset.univ.filter fun j ↦ d j ≠ 0
  have hnz : nz.Nonempty := by
    rcases hd_ne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i₀ := nz.min' hnz
  have hi₀_ne : d i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nz hnz)).2
  have hi₀_eq : ∀ j : Fin n, j < i₀ → d j = 0 := by
    intro j hj
    by_contra hdj
    have hmem : j ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
    exact not_lt_of_ge (Finset.min'_le nz j hmem) hj
  have hcase : d i₀ = -1 ∨ d i₀ = 1 := by
    simp only [d] at hi₀_ne ⊢
    by_cases h1 : i₀ ∈ T₁ <;> by_cases h2 : i₀ ∈ T₂ <;> simp [h1, h2] at hi₀_ne ⊢
  rcases hcase with hneg | hpos
  · have hlt : lexLT xPlus x := by
      refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
      · have hdj := hi₀_eq j hj
        have := congrFun hxPlus_vec j
        simp only [toIntVec_apply, Pi.add_apply, hdj, add_zero] at this
        exact Int.ofNat.inj this
      · have := congrFun hxPlus_vec i₀
        simp only [toIntVec_apply, Pi.add_apply, hneg] at this
        omega
    have hle := hx.2 xPlus hoptPlus
    rcases hle with heq | hgt'
    · exact lexLT_irrefl x (heq ▸ hlt)
    · exact lexLT_asymm hlt hgt'
  · have hlt : lexLT xMinus x := by
      refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
      · have hdj := hi₀_eq j hj
        have := congrFun hxMinus_vec j
        simp only [toIntVec_apply, Pi.sub_apply, hdj, sub_zero] at this
        exact Int.ofNat.inj this
      · have := congrFun hxMinus_vec i₀
        simp only [toIntVec_apply, Pi.sub_apply, hpos] at this
        omega
    have hle := hx.2 xMinus hoptMinus
    rcases hle with heq | hgt'
    · exact lexLT_irrefl x (heq ▸ hlt)
    · exact lexLT_asymm hlt hgt'

private lemma lt_two_rpow_self {u : ℝ} (hu : 0 < u) : u < (2 : ℝ) ^ u := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hprod : (1 : ℝ) < Real.log 2 * Real.exp 1 := by nlinarith
  have hstep : u * Real.log 2 ≤ Real.exp (u * Real.log 2 - 1) := by
    linarith [Real.add_one_le_exp (u * Real.log 2 - 1)]
  have htwo : (2 : ℝ) ^ u = Real.exp (u * Real.log 2 - 1) * Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    ring_nf
  calc u = u * 1 := (mul_one u).symm
    _ < u * (Real.log 2 * Real.exp 1) := mul_lt_mul_of_pos_left hprod hu
    _ = (u * Real.log 2) * Real.exp 1 := by ring
    _ ≤ Real.exp (u * Real.log 2 - 1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hstep (Real.exp_pos 1).le
    _ = (2 : ℝ) ^ u := htwo.symm

/-- Elementary algebraic implication from the pigeonhole inequality `2 ^ k ≤ (k * Δ + 1) ^ m`
to `(k : ℝ) ≤ gammaReal m Δ`. -/
theorem le_gammaReal_of_two_pow_le {m k Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hpow : 2 ^ k ≤ (k * Δ + 1) ^ m) :
    (k : ℝ) ≤ gammaReal m Δ := by
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero] at hpow
    have hk0 : k = 0 := by
      by_contra hne
      have hge : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hne)
      omega
    subst hk0
    rw [gammaReal_eq]
    have hlogΔ : 0 ≤ Real.logb 2 (Δ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hΔ)
    simp only [Nat.cast_zero, zero_add, Real.logb_one]
    linarith
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hΔ_r : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    by_contra hgt
    push Not at hgt
    set L : ℝ := Real.logb 2 ((m : ℝ) + 1) + Real.logb 2 (Δ : ℝ) + 2
    have hlogm : 0 ≤ Real.logb 2 ((m : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hlogΔ : 0 ≤ Real.logb 2 (Δ : ℝ) :=
      Real.logb_nonneg (by norm_num) hΔ_r
    have hL2 : 2 ≤ L := by linarith
    have hk_gt_2mL : 2 * (m : ℝ) * L < (k : ℝ) := by
      rw [gammaReal_eq] at hgt
      nlinarith
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hk_gt_2mL
      nlinarith
    set u : ℝ := (k : ℝ) / (2 * (m : ℝ))
    have hu_gt_L : L < u := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      linarith
    have hu_pos : 0 < u := lt_trans (by linarith) hu_gt_L
    have h2L : (2 : ℝ) ^ L = 4 * ((m : ℝ) + 1) * (Δ : ℝ) := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hΔ0 : (0 : ℝ) < (Δ : ℝ) := by linarith
      dsimp only [L]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hm1,
        Real.rpow_logb (by norm_num) (by norm_num) hΔ0]
      norm_num
      ring
    have h2u_gt_4 : 4 * ((m : ℝ) + 1) * (Δ : ℝ) < (2 : ℝ) ^ u := by
      rw [← h2L]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hu_gt_L
    have h2u_gt_u : u < (2 : ℝ) ^ u := lt_two_rpow_self hu_pos
    have hmul : (k : ℝ) * (Δ : ℝ) + 1 < (2 : ℝ) ^ (u + u) := by
      have hstep1 : 4 * ((m : ℝ) + 1) * (Δ : ℝ) * u < (2 : ℝ) ^ u * (2 : ℝ) ^ u :=
        mul_lt_mul'' h2u_gt_4 h2u_gt_u (by positivity) (by positivity)
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hstep1
      have hstep2 : 4 * ((m : ℝ) + 1) * (Δ : ℝ) * u =
          2 * (((m : ℝ) + 1) / (m : ℝ)) * (k : ℝ) * (Δ : ℝ) := by
        dsimp only [u]
        field_simp
        ring
      have hfrac : (1 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := by
        rw [one_lt_div hm_r]
        linarith
      have hkΔ_ge1 : (1 : ℝ) ≤ (k : ℝ) * (Δ : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        nlinarith
      nlinarith
    have hbase_pos : (0 : ℝ) ≤ (k : ℝ) * (Δ : ℝ) + 1 := by positivity
    have hpow_lt : ((k : ℝ) * (Δ : ℝ) + 1) ^ m < ((2 : ℝ) ^ (u + u)) ^ m :=
      pow_lt_pow_left₀ hmul hbase_pos hm
    have hrhs_eq : ((2 : ℝ) ^ (u + u)) ^ m = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (u + u) * (m : ℝ) = (k : ℝ) := by
        dsimp only [u]
        field_simp
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hrhs_eq] at hpow_lt
    have hpow_r : ((2 : ℝ) ^ k) ≤ ((k : ℝ) * (Δ : ℝ) + 1) ^ m := by
      exact_mod_cast hpow
    linarith

/-- **Theorem 3 (`caratheodory`, `main.tex:632-639`, cf. Eisenbrand–Shmonin 2006 Corollary 5)**:
If Equation `(1)` is bounded and feasible and `‖A‖_∞ ≤ Δ` with `1 ≤ Δ`, then the unique
lexicographically minimal optimal solution `x* ∈ ℤ_{≥ 0}^n` satisfies `‖x*‖₀ ≤ Γ`. -/
theorem caratheodory_lexMinOptimal {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} (hΔ : 1 ≤ Δ) (hA : InfNormLe A Δ)
    (hfeas : ∃ x, IsFeasible A b x) (hbdd : IsBounded A b c) :
    ∃! x : Fin n → ℕ, IsLexMinOptimal A b c x ∧ (l0Norm x : ℝ) ≤ gammaReal m Δ := by
  obtain ⟨x, hx, huniq⟩ := exists_unique_isLexMinOptimal hfeas hbdd
  refine ⟨x, ⟨hx, le_gammaReal_of_two_pow_le hΔ (two_pow_l0Norm_le_of_isLexMinOptimal hA hx)⟩,
    fun y hy ↦ huniq y hy.1⟩

/-- Binary indicator vector `x' ∈ {0, 1}^n` of the support of `x ∈ ℤ_{≥ 0}^n`. -/
@[expose] def supportIndicator {n : ℕ} (x : Fin n → ℕ) : Fin n → ℕ :=
  fun j ↦ if x j = 0 then 0 else 1

/-- Coordinate evaluation of `supportIndicator`. -/
theorem supportIndicator_apply {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    supportIndicator x j = if x j = 0 then 0 else 1 := rfl

theorem supportIndicator_mem_zero_one {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    supportIndicator x j = 0 ∨ supportIndicator x j = 1 := by
  unfold supportIndicator
  split_ifs <;> simp

theorem support_supportIndicator {n : ℕ} (x : Fin n → ℕ) :
    support (supportIndicator x) = support x := by
  ext j
  simp [mem_support_iff, supportIndicator]

theorem l0Norm_supportIndicator {n : ℕ} (x : Fin n → ℕ) :
    l0Norm (supportIndicator x) = l0Norm x := by
  simp [l0Norm_eq_card_support, support_supportIndicator]

theorem l1Norm_supportIndicator {n : ℕ} (x : Fin n → ℕ) :
    l1Norm (supportIndicator x) = l0Norm x := by
  rw [l1Norm_eq_sum, l0Norm_eq_card_support]
  calc ∑ j : Fin n, supportIndicator x j
      = ∑ j : Fin n, if j ∈ support x then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [supportIndicator_apply]
          simp only [mem_support_iff]
          split_ifs <;> simp_all
    _ = ∑ j ∈ support x, 1 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (support x).card := by simp

theorem supportIndicator_le {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    supportIndicator x j ≤ x j := by
  unfold supportIndicator
  split_ifs with h
  · exact Nat.zero_le _
  · exact Nat.pos_of_ne_zero h

/-- **Lemma 8 (`lem:2`, `main.tex:814-822`)**: If `x*` is the lexicographically minimal optimal
solution to Equation `(1)`, then its binary support indicator `x' ∈ {0, 1}^n` is the
lexicographically minimal optimal solution for right-hand side `b' = A x'` and satisfies
`supp(x') = supp(x*)`. -/
theorem supportIndicator_isLexMinOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c x) :
    let x' := supportIndicator x
    let b' := A *ᵥ toIntVec x'
    (∀ j, x' j = 0 ∨ x' j = 1) ∧
    IsBounded A b' c ∧
    IsLexMinOptimal A b' c x' ∧
    support x' = support x := by
  intro x' b'
  let rem : Fin n → ℕ := fun j ↦ x j - x' j
  have hsplit : x' + rem = x := by
    ext j
    simp only [Pi.add_apply, rem]
    exact Nat.add_sub_of_le (supportIndicator_le x j)
  have hfeas' : IsFeasible A b' x' := rfl
  have hlift_feas : ∀ y : Fin n → ℕ, IsFeasible A b' y → IsFeasible A b (y + rem) := by
    intro y hy
    have hAx : A *ᵥ toIntVec x' + A *ᵥ toIntVec rem = b := by
      rw [← mulVec_add, ← toIntVec_add, hsplit, hx.1.1]
    rw [isFeasible_iff, toIntVec_add, mulVec_add, hy]
    exact hAx
  have hopt' : IsOptimal A b' c x' := by
    refine ⟨hfeas', fun y hy ↦ ?_⟩
    have hle := hx.1.2 (y + rem) (hlift_feas y hy)
    rw [← hsplit, objVal_add, objVal_add] at hle
    linarith
  have hbdd' : IsBounded A b' c := ⟨objVal c x', fun y hy ↦ hopt'.2 y hy⟩
  have hlex' : IsLexMinOptimal A b' c x' := by
    refine ⟨hopt', fun y hy ↦ ?_⟩
    have hy_opt_orig : IsOptimal A b c (y + rem) := by
      refine ⟨hlift_feas y hy.1, fun w hw ↦ ?_⟩
      have hcost : objVal c y = objVal c x' :=
        le_antisymm (hy.2 x' hfeas') (hopt'.2 y hy.1)
      have heq : objVal c (y + rem) = objVal c x := by
        rw [objVal_add, hcost, ← objVal_add, hsplit]
      rw [heq]
      exact hx.1.2 w hw
    have hle_orig : lexLE (x' + rem) (y + rem) := by
      rw [hsplit]
      exact hx.2 (y + rem) hy_opt_orig
    exact (lexLE_add_right x' y rem).mp hle_orig
  exact ⟨supportIndicator_mem_zero_one x, hbdd', hlex', support_supportIndicator x⟩

end Papers.arxiv_2409_03681
