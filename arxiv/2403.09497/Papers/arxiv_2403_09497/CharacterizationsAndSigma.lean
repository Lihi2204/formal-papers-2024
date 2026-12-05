module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittoria Bonanzinga, Shalom Eliahou, "On
   the Gotzmann threshold of monomials", arXiv:2403.09497, https://arxiv.org/abs/2403.09497,
   DOI: https://doi.org/10.1007/s10801-025-01475-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09497.Defs

/-!
# Characterizations of Gotzmann Monomials, `σ_n`, and the Polynomial `f(t)`

This module formalizes Sections 1.1 (threshold basics), 2.1–2.3, and 3.1–3.4 of
V. Bonanzinga and S. Eliahou, *"On the Gotzmann threshold of monomials"* (`arXiv:2403.09497`),
on top of `Papers.arxiv_2403_09497.Defs` and `PaperLib.RingTheory.BorelIdeal`.

## Main results

* Threshold basics: `isGotzmann_iff_threshold_eq_zero`, `threshold_snoc`.
* Section 2 (maxgen, lex intervals, and Gotzmann characterizations): `degree_maxgenExp`,
  `example_maxgen_S32`, `lexPred_mul_pow`, `lexCost_self_eq`, `lexCost_lexPred_eq`,
  `example_mu5_step`, `thm_VB`, `cor_equiv_gotzmann`.
* Section 3.1 (the map `σ_n` = `prefixSum`): `example_sigma2`, `example_sigma5`, `example_sigma4`,
  `sigma_add`, `sigma_snoc`, `sigma_iterate_apply`, `mg_add_last`, `mg_add_last_pow`.
* Section 3.2 (truncating `mg_n`): `mg_eq_prod`, `exists_monotone_idx`,
  `finsuppInit_mg_snoc_zero`, `mg_snoc_zero_last`, `wTarget_eq_sigma_iterate`, `wTarget_eq_mg`,
  `wTarget_succ`.
* Section 3.3 (the polynomial `f(t)`): `fFun_formula`, `binomShiftPoly`, `fPoly`, `fPoly_eval`,
  `fPoly_natDegree_le`, `fPoly_natDegree_le_of_x1_not_dvd`, `example_mg3_x2_x3`,
  `example_fFun_x2`, `example_mg4_x2_x3_x4`, `example_fFun_x2_x3_x4`.
* Section 3.4 (multiplying by `x_n`): `prop_mu_sigma`.

## Source correspondence

* `main.tex`:
  * Threshold basics (`lines 121, 128`): `isGotzmann_iff_threshold_eq_zero`, `threshold_snoc`.
  * Section 2.1 (`lines 172–178`): `degree_maxgenExp`, `example_maxgen_S32`.
  * Section 2.2 (`lines 199–231`): `lexPred_mul_pow` (`\eqref{eq pred}`), `lexCost_self_eq`,
    `lexCost_lexPred_eq`, `example_mu5_step`.
  * Section 2.3 (`lines 261–274`): `thm_VB`, `cor_equiv_gotzmann`.
  * Section 3.1 (`lines 312–393`): `example_sigma2`, `example_sigma5`, `example_sigma4`,
    `sigma_add`, `sigma_snoc`,
    `sigma_iterate_apply` (`\eqref{sigma^t}`), `mg_add_last`,
    `mg_add_last_pow`.
  * Section 3.2 (`lines 399–438`): `mg_eq_prod`, `finsuppInit_mg_snoc_zero`, `mg_snoc_zero_last`
    (`\eqref{exponent of xn}`),
    `wTarget_eq_sigma_iterate`, `wTarget_eq_mg`, `wTarget_succ`.
  * Section 3.3 (`lines 468–489`): `fFun_formula`, `fPoly_eval`,
    `fPoly_natDegree_le`, `fPoly_natDegree_le_of_x1_not_dvd`, `example_mg3_x2_x3`,
    `example_fFun_x2`, `example_mg4_x2_x3_x4`, `example_fFun_x2_x3_x4`.
  * Section 3.4 (`lines 495–551`): `prop_mu_sigma`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_09497

open Finset MvPolynomial PaperLib.MvPolynomial

private lemma degree_eq_sum_univ_cs {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

/-! ### 1. Threshold basics -/

/-- A monomial `u` is a Gotzmann monomial over `K` if and only if its Gotzmann threshold is `0`. -/
theorem isGotzmann_iff_threshold_eq_zero (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔ gotzmannThreshold u = 0 :=
  isGotzmannMonomial_iff_gotzmannThreshold_eq_zero K u

/-- Decomposing a monomial as `u₀ x_{N+1}^t` (`finsuppSnoc u₀ t`) gives
`gotzmannThreshold (finsuppSnoc u₀ t) = gotzmannThreshold (finsuppSnoc u₀ 0) - t`. -/
theorem threshold_snoc {N : ℕ} (u₀ : Fin N →₀ ℕ) (t : ℕ) :
    gotzmannThreshold (finsuppSnoc u₀ t) = gotzmannThreshold (finsuppSnoc u₀ 0) - t := by
  rw [finsuppSnoc_eq_add_single, gotzmannThreshold_add_single_last]

/-! ### 2. Background: `maxgenExp`, `lexPred`, `lexCost`, and Gotzmann characterizations -/

/-- The total degree of `maxgenExp B` equals the cardinality `#B`. -/
theorem degree_maxgenExp {n : ℕ} (B : Finset (Fin (n + 1) →₀ ℕ)) :
    (maxgenExp B).degree = #B :=
  PaperLib.MvPolynomial.degree_maxgenExp B

private lemma lastVarIdx_le_of_gt_eq_zero {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hne : u ≠ 0)
    (k : Fin (n + 1)) (hk : ∀ j : Fin (n + 1), k < j → u j = 0) : lastVarIdx u ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos := apply_lastVarIdx_pos hne
  rw [hk _ hlt] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- For degree-`2` monomials in `3` variables `S_{3,2}`,
`maxgenExp (monomialExpFinset 2 2) = x_1 x_2^2 x_3^3`. -/
theorem example_maxgen_S32 :
    maxgenExp (monomialExpFinset 2 2) =
      Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 2 + Finsupp.single 2 3 := by
  have h0 : maxgenExp (monomialExpFinset 2 2) 0 = 1 := by
    rw [maxgenExp_apply]
    have hS : {v ∈ monomialExpFinset 2 2 | lastVarIdx v = 0} =
        {Finsupp.single (0 : Fin 3) 2} := by
      ext v
      simp only [mem_filter, mem_monomialExpFinset, mem_singleton]
      constructor
      · rintro ⟨hdeg, hlv⟩
        ext i
        have hs := degree_eq_sum_univ_cs v
        rw [hdeg, Fin.sum_univ_three] at hs
        have hv1 : v 1 = 0 := apply_eq_zero_of_lastVarIdx_lt (by rw [hlv]; decide)
        have hv2 : v 2 = 0 := apply_eq_zero_of_lastVarIdx_lt (by rw [hlv]; decide)
        fin_cases i <;> simp <;> omega
      · rintro rfl
        exact ⟨Finsupp.degree_single _ _, lastVarIdx_single 0 (by decide)⟩
    rw [hS, card_singleton]
  have h1 : maxgenExp (monomialExpFinset 2 2) 1 = 2 := by
    rw [maxgenExp_apply]
    have hS : {v ∈ monomialExpFinset 2 2 | lastVarIdx v = 1} =
        {Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1, Finsupp.single (1 : Fin 3) 2} := by
      ext v
      simp only [mem_filter, mem_monomialExpFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hdeg, hlv⟩
        have hs := degree_eq_sum_univ_cs v
        rw [hdeg, Fin.sum_univ_three] at hs
        have hne : v ≠ 0 := fun h0' ↦ by simp [h0'] at hdeg
        have hv1_pos : 0 < v 1 := hlv ▸ apply_lastVarIdx_pos hne
        have hv2 : v 2 = 0 := apply_eq_zero_of_lastVarIdx_lt (by rw [hlv]; decide)
        have hv0_cases : v 0 = 0 ∨ v 0 = 1 := by omega
        rcases hv0_cases with h0' | h0'
        · right; ext i; fin_cases i <;> simp <;> omega
        · left; ext i; fin_cases i <;> simp <;> omega
      · rintro (rfl | rfl)
        · refine ⟨by simp [map_add], le_antisymm
            (lastVarIdx_le_of_gt_eq_zero (by simp) 1 fun j hj ↦ by
              fin_cases j <;> first | exact absurd hj (by decide) | simp)
            (le_lastVarIdx_of_apply_pos (by simp))⟩
        · exact ⟨Finsupp.degree_single _ _, lastVarIdx_single 1 (by decide)⟩
    rw [hS, card_pair]
    intro heq
    have h0' := DFunLike.congr_fun heq 0
    simp at h0'
  have h2 : maxgenExp (monomialExpFinset 2 2) 2 = 3 := by
    rw [maxgenExp_apply]
    have hS : {v ∈ monomialExpFinset 2 2 | lastVarIdx v = 2} =
        {Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1,
          Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1,
          Finsupp.single (2 : Fin 3) 2} := by
      ext v
      simp only [mem_filter, mem_monomialExpFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hdeg, hlv⟩
        have hs := degree_eq_sum_univ_cs v
        rw [hdeg, Fin.sum_univ_three] at hs
        have hne : v ≠ 0 := fun h0' ↦ by simp [h0'] at hdeg
        have hv2_pos : 0 < v 2 := hlv ▸ apply_lastVarIdx_pos hne
        have hv2_cases : v 2 = 1 ∨ v 2 = 2 := by omega
        rcases hv2_cases with h2' | h2'
        · have hv0_cases : v 0 = 0 ∨ v 0 = 1 := by omega
          rcases hv0_cases with h0' | h0'
          · right; left; ext i; fin_cases i <;> simp <;> omega
          · left; ext i; fin_cases i <;> simp <;> omega
        · right; right; ext i; fin_cases i <;> simp <;> omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨by simp [map_add], le_antisymm (Fin.le_last _)
            (le_lastVarIdx_of_apply_pos (by simp))⟩
        · exact ⟨by simp [map_add], le_antisymm (Fin.le_last _)
            (le_lastVarIdx_of_apply_pos (by simp))⟩
        · exact ⟨Finsupp.degree_single _ _, lastVarIdx_single 2 (by decide)⟩
    rw [hS, card_insert_of_notMem, card_pair]
    · intro heq; have h1' := DFunLike.congr_fun heq 1; simp at h1'
    · simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h0' := DFunLike.congr_fun heq 0; simp at h0'
      · have h0' := DFunLike.congr_fun heq 0; simp at h0'
  ext j
  fin_cases j <;> simp [h0, h1, h2]

/-- Formula for the lexicographic predecessor `lexPred (u₀ x_m^a)` when `m ≥ 2`, `a ≥ 1`, and
`u₀` involves only variables `< m`. -/
theorem lexPred_mul_pow {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {m : Fin (n + 1)} (hm : 0 < m.val)
    (hu₀ : ∀ j : Fin (n + 1), m ≤ j → u₀ j = 0) {a : ℕ} (ha : 1 ≤ a) :
    lexPred (u₀ + Finsupp.single m a) =
      u₀ + Finsupp.single ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ 1 +
        Finsupp.single (Fin.last n) (a - 1) := by
  have hne : u₀ + Finsupp.single m a ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 m
    simp at h
    omega
  have hlv : lastVarIdx (u₀ + Finsupp.single m a) = m :=
    le_antisymm
      (lastVarIdx_le_of_gt_eq_zero hne m fun j hj ↦ by
        rw [Finsupp.add_apply, hu₀ j hj.le, Finsupp.single_eq_of_ne hj.ne.symm]; rfl)
      (le_lastVarIdx_of_apply_pos (by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega))
  have hpos : 0 < (lastVarIdx (u₀ + Finsupp.single m a)).val := by rwa [hlv]
  rw [lexPred_eq hpos]
  dsimp only
  rw [hlv]
  have hm_val : (u₀ + Finsupp.single m a) m = a := by
    rw [Finsupp.add_apply, hu₀ m le_rfl, Finsupp.single_eq_same, zero_add]
  rw [hm_val]
  ext i
  rcases eq_or_ne i m with rfl | him
  · simp [hu₀ m le_rfl]
  · simp

/-- The path cost from `u` to itself is `0` (representing the unit monomial `1`). -/
theorem lexCost_self_eq {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : lexCost u u = 0 :=
  lexCost_self u

/-- The path cost of a single elementary predecessor step `u → lexPred u` is `x_{lastVarIdx u}`. -/
theorem lexCost_lexPred_eq {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hu : u ≠ Finsupp.single 0 u.degree) :
    lexCost u (lexPred u) = Finsupp.single (lastVarIdx u) 1 :=
  lexCost_lexPred hu

/-- In `S_5`, the upward path from `u = x_2^2 x_4 x_5` to `v = x_2^2 x_3 x_4` has cost
`μ_5(u, v) = x_4 x_5^2`. -/
theorem example_mu5_step :
    lexCost
        (Finsupp.single (1 : Fin 5) 2 + Finsupp.single 3 1 + Finsupp.single 4 1)
        (Finsupp.single (1 : Fin 5) 2 + Finsupp.single 2 1 + Finsupp.single 3 1) =
      Finsupp.single (3 : Fin 5) 1 + Finsupp.single 4 2 := by
  let u : Fin 5 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 1 + Finsupp.single 4 1
  let u₁ : Fin 5 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 3 2
  let u₂ : Fin 5 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1 + Finsupp.single 4 1
  let v : Fin 5 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1 + Finsupp.single 3 1
  have hu_pred : lexPred u = u₁ := by
    have h := lexPred_mul_pow (n := 4) (u₀ := Finsupp.single 1 2 + Finsupp.single 3 1)
      (m := 4) (by decide) (fun j hj ↦ by fin_cases j <;> simp_all) (a := 1) le_rfl
    convert h using 1
    ext i; fin_cases i <;> simp [u₁]
  have hu₁_pred : lexPred u₁ = u₂ := by
    have h := lexPred_mul_pow (n := 4) (u₀ := Finsupp.single 1 2)
      (m := 3) (by decide) (fun j hj ↦ by fin_cases j <;> simp_all) (a := 2) (by decide)
    convert h using 1
    ext i; fin_cases i <;> simp [u₂]
  have hu₂_pred : lexPred u₂ = v := by
    have h := lexPred_mul_pow (n := 4) (u₀ := Finsupp.single 1 2 + Finsupp.single 2 1)
      (m := 4) (by decide) (fun j hj ↦ by fin_cases j <;> simp_all) (a := 1) le_rfl
    convert h using 1
    ext i; fin_cases i <;> simp [v]
  have hu_ne : u ≠ Finsupp.single 0 u.degree := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 4; simp [u] at h
  have hu₁_ne : u₁ ≠ Finsupp.single 0 u₁.degree := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 3; simp [u₁] at h
  have hu₂_ne : u₂ ≠ Finsupp.single 0 u₂.degree := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 4; simp [u₂] at h
  have hdeg_u₁ : u.degree = u₁.degree := by simp [u, u₁, map_add]
  have hdeg_u₂ : u₁.degree = u₂.degree := by simp [u₁, u₂, map_add]
  have hdeg_v : u₂.degree = v.degree := by simp [u₂, v, map_add]
  have hlex_uu₁ : toLex u ≤ toLex u₁ := hu_pred ▸ (lt_lexPred hu_ne).le
  have hlex_u₁u₂ : toLex u₁ ≤ toLex u₂ := hu₁_pred ▸ (lt_lexPred hu₁_ne).le
  have hlex_u₂v : toLex u₂ ≤ toLex v := hu₂_pred ▸ (lt_lexPred hu₂_ne).le
  have hc1 : lexCost u u₁ = Finsupp.single (lastVarIdx u) 1 := by
    rw [← hu_pred, lexCost_lexPred hu_ne]
  have hc2 : lexCost u₁ u₂ = Finsupp.single (lastVarIdx u₁) 1 := by
    rw [← hu₁_pred, lexCost_lexPred hu₁_ne]
  have hc3 : lexCost u₂ v = Finsupp.single (lastVarIdx u₂) 1 := by
    rw [← hu₂_pred, lexCost_lexPred hu₂_ne]
  change lexCost u v = Finsupp.single (3 : Fin 5) 1 + Finsupp.single 4 2
  rw [lexCost_add_of_le hdeg_u₁ (hdeg_u₂.trans hdeg_v) hlex_uu₁ (hlex_u₁u₂.trans hlex_u₂v),
    lexCost_add_of_le hdeg_u₂ hdeg_v hlex_u₁u₂ hlex_u₂v, hc1, hc2, hc3]
  have hlv_u : lastVarIdx u = 4 :=
    le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos (by simp [u]))
  have hlv_u₁ : lastVarIdx u₁ = 3 :=
    le_antisymm
      (lastVarIdx_le_of_gt_eq_zero (by simp [u₁]) 3 fun j hj ↦ by
        fin_cases j <;> first | exact absurd hj (by decide) | simp [u₁])
      (le_lastVarIdx_of_apply_pos (by simp [u₁]))
  have hlv_u₂ : lastVarIdx u₂ = 4 :=
    le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos (by simp [u₂]))
  rw [hlv_u, hlv_u₁, hlv_u₂]
  ext i; fin_cases i <;> simp

/-- A monomial `u` is Gotzmann over `K` if and only if `mgMonomial u = mcMonomial u`. -/
theorem thm_VB (K : Type*) [Field K] {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔ mgMonomial u = mcMonomial u :=
  isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial K u

/-- Flexible characterization of Gotzmann monomials: `u` is Gotzmann over `K` if and only if
there exists `v ≥_lex u` of the same degree with `mgMonomial u = lexCost u v`. -/
theorem cor_equiv_gotzmann (K : Type*) [Field K] {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    IsGotzmannMonomial K u ↔
      ∃ v : Fin (n + 1) →₀ ℕ,
        v.degree = u.degree ∧ toLex u ≤ toLex v ∧ mgMonomial u = lexCost u v := by
  rw [thm_VB]
  constructor
  · intro h
    refine ⟨tildeMonomial u, degree_tildeMonomial u, toLex_le_tildeMonomial u, ?_⟩
    exact h.trans (mcMonomial_def u)
  · rintro ⟨v, hdeg, huv, hcost⟩
    have hcard : #(lexInterval u v) = #(gapsFinset u) := by
      rw [← degree_lexCost, ← hcost, degree_mgMonomial]
    have hv : v = tildeMonomial u := eq_tildeMonomial_of_card_lexInterval hdeg huv hcard
    rw [hcost, hv, mcMonomial_def]

/-! ### 3.1. The map `σ_n` (`prefixSum`) -/

/-- Example: `σ_2(x_2) = x_2`. -/
theorem example_sigma2 : prefixSum (Finsupp.single (1 : Fin 2) 1) = Finsupp.single 1 1 := by
  ext i
  rw [prefixSum_single]
  fin_cases i <;> simp

/-- Example: `σ_5(x_2) = x_2 x_3 x_4 x_5`. -/
theorem example_sigma5 :
    prefixSum (Finsupp.single (1 : Fin 5) 1) =
      Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1 := by
  ext i
  rw [prefixSum_single]
  fin_cases i <;> simp

/-- Example: `σ_4(x_2^2 x_3^5) = x_2^2 x_3^7 x_4^7`. -/
theorem example_sigma4 :
    prefixSum (Finsupp.single (1 : Fin 4) 2 + Finsupp.single 2 5) =
      Finsupp.single 1 2 + Finsupp.single 2 7 + Finsupp.single 3 7 := by
  rw [prefixSum_add]
  ext i
  rw [Finsupp.add_apply, prefixSum_single, prefixSum_single]
  fin_cases i <;> simp

/-- `prefixSum` is additive (a monoid endomorphism of exponent tuples). -/
theorem sigma_add {N : ℕ} (u v : Fin N →₀ ℕ) :
    prefixSum (u + v) = prefixSum u + prefixSum v :=
  prefixSum_add u v

/-- Recursive formula for `prefixSum` on `finsuppSnoc u₀ t`. -/
theorem sigma_snoc {N : ℕ} (u₀ : Fin N →₀ ℕ) (t : ℕ) :
    prefixSum (finsuppSnoc u₀ t) = finsuppSnoc (prefixSum u₀) (t + u₀.degree) :=
  prefixSum_finsuppSnoc u₀ t

private lemma hockey_stick_add (s m : ℕ) :
    ∑ r ∈ Finset.range m, Nat.choose (s + r) s = Nat.choose (s + m) (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ', add_comm (Nat.choose _ s)]

/-- Explicit binomial formula for the `t`-th iterate `prefixSum^[t]` (`t ≥ 1`). -/
theorem sigma_iterate_apply {N : ℕ} (u : Fin N →₀ ℕ) {t : ℕ} (ht : 1 ≤ t) (i : Fin N) :
    (prefixSum^[t] u) i =
      ∑ j ∈ Finset.Iic i, u j * Nat.choose (t - 1 + (i.val - j.val)) (t - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction s generalizing i with
  | zero =>
    simp [prefixSum_apply]
  | succ s ih =>
    rw [show s + 1 + 1 = (s + 1) + 1 from rfl, Function.iterate_succ_apply', prefixSum_apply]
    simp_rw [ih, add_tsub_cancel_right]
    have hsplit : ∀ k : Fin N, k ∈ Finset.Iic i →
        ∑ j ∈ Finset.Iic k, u j * Nat.choose (s + (k.val - j.val)) s =
          ∑ j ∈ Finset.Iic i,
            if j ≤ k then u j * Nat.choose (s + (k.val - j.val)) s else 0 := fun k hk ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun j _ ↦ by simp
      ext j
      simp only [mem_Iic, mem_filter]
      exact ⟨fun hjk ↦ ⟨le_trans hjk (mem_Iic.mp hk), hjk⟩, fun h ↦ h.2⟩
    rw [sum_congr rfl hsplit, sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := mem_Iic.mp hj
    have hfilter : ∑ k ∈ Finset.Iic i,
          (if j ≤ k then u j * Nat.choose (s + (k.val - j.val)) s else 0) =
        u j * ∑ k ∈ Finset.Icc j i, Nat.choose (s + (k.val - j.val)) s := by
      rw [mul_sum, ← sum_filter]
      refine sum_congr ?_ fun k _ ↦ rfl
      ext k
      simp [mem_Iic, mem_Icc, and_comm]
    rw [hfilter]
    congr 1
    have hbij : ∑ k ∈ Finset.Icc j i, Nat.choose (s + (k.val - j.val)) s =
        ∑ r ∈ Finset.range (i.val - j.val + 1), Nat.choose (s + r) s := by
      refine sum_bij (fun k _ ↦ k.val - j.val)
        (fun k hk ↦ mem_range.mpr (by
          have h1 : j.val ≤ k.val := (mem_Icc.mp hk).1
          have h2 : k.val ≤ i.val := (mem_Icc.mp hk).2
          omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
          have h1 : j.val ≤ k₁.val := (mem_Icc.mp hk₁).1
          have h2 : j.val ≤ k₂.val := (mem_Icc.mp hk₂).1
          omega))
        (fun r hr ↦ ⟨⟨j.val + r, by
          have hr' := mem_range.mp hr
          have hi_lt := i.isLt
          omega⟩, mem_Icc.mpr ⟨Fin.le_def.mpr (by simp), Fin.le_def.mpr (by
            have hr' := mem_range.mp hr
            have hji' : j.val ≤ i.val := hji
            simp; omega)⟩, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, hockey_stick_add]
    congr 1
    omega

/-- Multiplying by `x_n` applies `prefixSum` to `mgMonomial u`. -/
theorem mg_add_last {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    mgMonomial (u + Finsupp.single (Fin.last n) 1) = prefixSum (mgMonomial u) :=
  mgMonomial_add_single_last u

/-- Multiplying by `x_n^t` iterates `prefixSum` `t` times on `mgMonomial u`. -/
theorem mg_add_last_pow {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    mgMonomial (u + Finsupp.single (Fin.last n) t) = prefixSum^[t] (mgMonomial u) :=
  mgMonomial_add_single_last_iterate u t

/-! ### 3.2. Comparing maxgen monomials in `S_n` and `S_{n-1}` -/

/-- Closed-form gap formula for `mgMonomial u` from a weakly increasing index decomposition. -/
theorem mg_eq_prod {n d : ℕ} {u : Fin (n + 1) →₀ ℕ}
    (idx : Fin d → Fin (n + 1)) (hidx : Monotone idx)
    (hu : u = ∑ i : Fin d, Finsupp.single (idx i) 1) :
    mgMonomial u =
      ∑ k : Fin (d - 1),
        (#(borelExpFinset
            (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
          ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
            Finsupp.single j
              (((d - (k.val + 1)) + (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                (d - (k.val + 1) - 1)) :=
  mgMonomial_eq_prod idx hidx hu

private def sortedExpList {N : ℕ} (u : Fin N →₀ ℕ) : List (Fin N) :=
  (List.finRange N).flatMap fun j ↦ List.replicate (u j) j

private lemma sortedExpList_length_aux {N : ℕ} (u : Fin N →₀ ℕ) (l : List (Fin N)) :
    (l.flatMap fun j ↦ List.replicate (u j) j).length = (l.map u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.length_replicate, ih]

private lemma sortedExpList_length {N : ℕ} (u : Fin N →₀ ℕ) :
    (sortedExpList u).length = u.degree := by
  rw [sortedExpList, sortedExpList_length_aux, ← Fin.sum_univ_def, ← degree_eq_sum_univ_cs]

private lemma sortedExpList_pairwise_aux {N : ℕ} (u : Fin N →₀ ℕ) {l : List (Fin N)}
    (hl : l.Pairwise (· ≤ ·)) :
    (l.flatMap fun j ↦ List.replicate (u j) j).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hl.2, fun x hx y hy ↦ ?_⟩
    rw [List.mem_replicate] at hx
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hyb⟩
    rw [List.mem_replicate] at hyb
    rw [hx.2, hyb.2]
    exact hl.1 b hb

private lemma sortedExpList_count_aux {N : ℕ} (u : Fin N →₀ ℕ) {l : List (Fin N)}
    (hl : l.Nodup) {a : Fin N} (ha : a ∈ l) :
    (l.flatMap fun j ↦ List.replicate (u j) j).count a = u a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append]
    rcases eq_or_ne a b with rfl | hab
    · have hzero : (l.flatMap fun j ↦ List.replicate (u j) j).count a = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨c, hc, hca⟩
        rw [List.mem_replicate] at hca
        exact hl.1 (hca.2 ▸ hc)
      rw [hzero, add_zero, List.count_replicate]
      simp
    · have hzero : (List.replicate (u b) b).count a = 0 := by
        rw [List.count_eq_zero, List.mem_replicate]
        rintro ⟨_, heq⟩
        exact hab heq
      rw [hzero, zero_add]
      exact ih hl.2 ((List.mem_cons.mp ha).resolve_left hab)

private lemma list_count_eq_sum_fin {α : Type*} [DecidableEq α] (L : List α) (a : α) :
    L.count a = ∑ i : Fin L.length, if L[i.val] = a then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.count_cons]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ← ih]
    rcases eq_or_ne x a with rfl | hne
    · simp [Nat.add_comm]
    · simp [hne]

/-- Every exponent tuple `u : Fin N →₀ ℕ` admits a weakly increasing index decomposition
`idx : Fin u.degree → Fin N` with `u = ∑ i, Finsupp.single (idx i) 1`. -/
theorem exists_monotone_idx {N : ℕ} (u : Fin N →₀ ℕ) :
    ∃ idx : Fin u.degree → Fin N,
      Monotone idx ∧ u = ∑ i : Fin u.degree, Finsupp.single (idx i) 1 := by
  classical
  have hlen : (sortedExpList u).length = u.degree := sortedExpList_length u
  let idx : Fin u.degree → Fin N :=
    fun i ↦ (sortedExpList u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
  refine ⟨idx, ?_, ?_⟩
  · have hpair : (sortedExpList u).Pairwise (· ≤ ·) :=
      sortedExpList_pairwise_aux u ((List.pairwise_lt_finRange N).imp fun h ↦ h.le)
    rw [List.pairwise_iff_getElem] at hpair
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hpair i.val j.val (Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        (Nat.lt_of_lt_of_eq j.isLt hlen.symm) hlt
  · ext a
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    have hcount : (sortedExpList u).count a = u a :=
      sortedExpList_count_aux u (List.nodup_finRange N) (List.mem_finRange a)
    rw [← hcount, list_count_eq_sum_fin]
    refine (Finset.sum_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩)
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen⟩, mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm

private lemma finsuppInit_sum {ι : Type*} {N : ℕ} (s : Finset ι) (g : ι → Fin (N + 1) →₀ ℕ) :
    finsuppInit (∑ i ∈ s, g i) = ∑ i ∈ s, finsuppInit (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [finsuppInit_apply]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    ext i; simp [finsuppInit_apply]

private lemma finsuppInit_smul {N : ℕ} (c : ℕ) (u : Fin (N + 1) →₀ ℕ) :
    finsuppInit (c • u) = c • finsuppInit u := by
  ext i; simp [finsuppInit_apply]

private lemma finsuppSnoc_zero_sum {ι : Type*} {N : ℕ} (s : Finset ι) (g : ι → Fin N →₀ ℕ) :
    finsuppSnoc (∑ i ∈ s, g i) 0 = ∑ i ∈ s, finsuppSnoc (g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih, ← finsuppSnoc_add, add_zero]

private lemma finsuppSnoc_single_zero {N : ℕ} (a : Fin N) (c : ℕ) :
    finsuppSnoc (Finsupp.single a c) 0 = Finsupp.single a.castSucc c := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.castSucc_lt_last a |>.ne']
  · rw [finsuppSnoc_castSucc]
    simp [Finsupp.single_apply, Fin.castSucc_inj]

private lemma card_borelExpFinset_snoc_zero {n : ℕ} (w : Fin (n + 1) →₀ ℕ) :
    #(borelExpFinset (finsuppSnoc w 0)) = #(borelExpFinset w) := by
  have himg : borelExpFinset (finsuppSnoc w 0) =
      (borelExpFinset w).image (fun v ↦ finsuppSnoc v 0) := by
    ext z
    simp only [mem_borelExpFinset, mem_image]
    constructor
    · rintro ⟨hz_deg, hz_ps⟩
      have hdeg_w : (finsuppSnoc w 0).degree = w.degree := by
        rw [degree_snoc, zero_add]
      have hz_last : z (Fin.last (n + 1)) = 0 := by
        have hps_cast := hz_ps (Fin.last n).castSucc
        have hps_w : prefixSum w (Fin.last n) = w.degree := by
          rw [show Fin.last n = ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ from rfl,
            prefixSum_last (Nat.succ_pos n)]
        rw [prefixSum_finsuppSnoc, finsuppSnoc_castSucc, hps_w] at hps_cast
        have hps_all : prefixSum z (Fin.last (n + 1)) =
            prefixSum z (Fin.last n).castSucc + z (Fin.last (n + 1)) := by
          simp only [prefixSum_apply]
          have hIic : Iic (Fin.last (n + 1)) =
              insert (Fin.last (n + 1)) (Iic (Fin.last n).castSucc) := by
            ext j
            simp only [mem_Iic, mem_insert]
            refine Fin.lastCases ?_ (fun a ↦ ?_) j
            · simp
            · simp [Fin.castSucc_lt_last a |>.ne, Fin.le_last a, Fin.le_last]
          rw [hIic, sum_insert (by simp), add_comm]
        have hps_last : prefixSum z (Fin.last (n + 1)) = z.degree := by
          rw [show Fin.last (n + 1) =
              ⟨(n + 2) - 1, Nat.sub_lt (Nat.succ_pos (n + 1)) Nat.one_pos⟩ from rfl]
          exact prefixSum_last (Nat.succ_pos (n + 1)) z
        omega
      refine ⟨finsuppInit z, ⟨?_, fun j ↦ ?_⟩, ?_⟩
      · have hdz := congrArg Finsupp.degree (finsuppSnoc_init_last z)
        rw [hz_last, degree_snoc, zero_add] at hdz
        omega
      · have hj := hz_ps j.castSucc
        rw [prefixSum_finsuppSnoc, finsuppSnoc_castSucc] at hj
        have hinit : prefixSum z j.castSucc = prefixSum (finsuppInit z) j := by
          have h := DFunLike.congr_fun (finsuppInit_prefixSum z) j
          rwa [finsuppInit_apply] at h
        rwa [← hinit]
      · rw [← hz_last, finsuppSnoc_init_last]
    · rintro ⟨v, ⟨hv_deg, hv_ps⟩, rfl⟩
      refine ⟨by rw [degree_snoc, degree_snoc, hv_deg], fun i ↦ ?_⟩
      rw [prefixSum_finsuppSnoc, prefixSum_finsuppSnoc]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hv_deg]
      · simp only [finsuppSnoc_castSucc]
        exact hv_ps j
  rw [himg, card_image_of_injective _ (finsuppSnoc_injective 0)]

private lemma card_borelExpFinset_castSucc_sum {n m : ℕ} (g : Fin m → Fin (n + 1)) :
    #(borelExpFinset (∑ r : Fin m, Finsupp.single (g r).castSucc 1)) =
      #(borelExpFinset (∑ r : Fin m, Finsupp.single (g r) 1)) := by
  have hsum : (∑ r : Fin m, Finsupp.single (g r).castSucc 1) =
      finsuppSnoc (∑ r : Fin m, Finsupp.single (g r) 1) 0 := by
    rw [finsuppSnoc_zero_sum]
    exact sum_congr rfl fun r _ ↦ (finsuppSnoc_single_zero _ 1).symm
  rw [hsum, card_borelExpFinset_snoc_zero]

/-- Truncating `mgMonomial (finsuppSnoc u₀ 0)` to the first `n + 1` variables yields
`mgMonomial u₀`. -/
theorem finsuppInit_mg_snoc_zero {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    finsuppInit (mgMonomial (finsuppSnoc u₀ 0)) = mgMonomial u₀ := by
  obtain ⟨idx, hidx, hu₀⟩ := exists_monotone_idx u₀
  let idx' : Fin u₀.degree → Fin (n + 2) := fun i ↦ (idx i).castSucc
  have hidx' : Monotone idx' := fun i j hij ↦ Fin.castSucc_le_castSucc_iff.mpr (hidx hij)
  have husnoc : finsuppSnoc u₀ 0 = ∑ i : Fin u₀.degree, Finsupp.single (idx' i) 1 := by
    conv_lhs => rw [hu₀]
    rw [finsuppSnoc_zero_sum]
    refine sum_congr rfl fun i _ ↦ finsuppSnoc_single_zero (idx i) 1
  rw [mg_eq_prod idx' hidx' husnoc, mg_eq_prod idx hidx hu₀, finsuppInit_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [finsuppInit_smul,
    card_borelExpFinset_castSucc_sum (fun r : Fin (k.val + 1) ↦ idx ⟨r.val, by omega⟩)]
  congr 1
  set a := idx ⟨k.val + 1, by omega⟩
  have hIoi : Finset.Ioi (a.castSucc) =
      insert (Fin.last (n + 1)) ((Finset.Ioi a).image Fin.castSucc) := by
    ext j
    simp only [mem_Ioi, mem_insert, mem_image]
    refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Fin.castSucc_lt_last a]
    · simp [(Fin.castSucc_lt_last b).ne, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
  rw [finsuppInit_sum, hIoi, sum_insert (by simp),
    sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  have hlast0 : finsuppInit
      (Finsupp.single (Fin.last (n + 1))
        (((u₀.degree - (k.val + 1)) + ((Fin.last (n + 1)).val - (a.castSucc).val) - 2).choose
          (u₀.degree - (k.val + 1) - 1))) = 0 := by
    ext i; simp [finsuppInit_apply, (Fin.castSucc_lt_last i).ne]
  rw [hlast0, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  have hidx_val : (idx' ⟨k.val + 1, by omega⟩).val = a.val := rfl
  ext i
  rw [finsuppInit_apply, hidx_val]
  simp [Finsupp.single_apply, Fin.castSucc_inj]

/-- Formula for the exponent of the last variable `x_{n+2}` in `mgMonomial (finsuppSnoc u₀ 0)`. -/
theorem mg_snoc_zero_last {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ}
    (idx : Fin u₀.degree → Fin (n + 1)) (hidx : Monotone idx)
    (hu₀ : u₀ = ∑ i : Fin u₀.degree, Finsupp.single (idx i) 1) :
    (mgMonomial (finsuppSnoc u₀ 0)) (Fin.last (n + 1)) =
      ∑ k : Fin (u₀.degree - 1),
        Nat.choose
            ((u₀.degree - (k.val + 2)) + (n - (idx ⟨k.val + 1, by omega⟩).val))
            (u₀.degree - (k.val + 2)) *
          (#(borelExpFinset
              (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) := by
  let idx' : Fin u₀.degree → Fin (n + 2) := fun i ↦ (idx i).castSucc
  have hidx' : Monotone idx' := fun i j hij ↦ Fin.castSucc_le_castSucc_iff.mpr (hidx hij)
  have husnoc : finsuppSnoc u₀ 0 = ∑ i : Fin u₀.degree, Finsupp.single (idx' i) 1 := by
    conv_lhs => rw [hu₀]
    rw [finsuppSnoc_zero_sum]
    refine sum_congr rfl fun i _ ↦ finsuppSnoc_single_zero (idx i) 1
  rw [mg_eq_prod idx' hidx' husnoc, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum, Finset.sum_apply]
  set a := idx ⟨k.val + 1, by omega⟩
  have hmem : Fin.last (n + 1) ∈ Finset.Ioi (a.castSucc) :=
    mem_Ioi.mpr (Fin.castSucc_lt_last a)
  rw [sum_eq_single (Fin.last (n + 1))
      (fun j _ hj ↦ Finsupp.single_eq_of_ne hj.symm)
      (fun hnot ↦ False.elim (hnot hmem)),
    Finsupp.single_eq_same,
    card_borelExpFinset_castSucc_sum (fun r : Fin (k.val + 1) ↦ idx ⟨r.val, by omega⟩), mul_comm]
  congr 1
  have ha_le : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
  have hk_lt : k.val + 1 < u₀.degree := by omega
  have hval_last : (Fin.last (n + 1)).val = n + 1 := rfl
  have hval_cast : (a.castSucc).val = a.val := rfl
  rw [hval_last, hval_cast]
  congr 1; omega

private lemma finsuppInit_prefixSum_iterate {N : ℕ} (u : Fin (N + 1) →₀ ℕ) (t : ℕ) :
    finsuppInit (prefixSum^[t] u) = prefixSum^[t] (finsuppInit u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finsuppInit_prefixSum, ih]

/-- The `(n + 1)`-target `wTarget u₀ t` equals `prefixSum^[t] (mgMonomial u₀)`. -/
theorem wTarget_eq_sigma_iterate {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    wTarget u₀ t = prefixSum^[t] (mgMonomial u₀) := by
  rw [wTarget_def, target_eq_iterate, finsuppInit_prefixSum_iterate, target_def,
    finsuppInit_mg_snoc_zero]

/-- The `(n + 1)`-target `wTarget u₀ t` equals `mgMonomial (u₀ x_{n+1}^t)` in `S_{n+1}`. -/
theorem wTarget_eq_mg {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    wTarget u₀ t = mgMonomial (u₀ + Finsupp.single (Fin.last n) t) := by
  rw [wTarget_eq_sigma_iterate, mg_add_last_pow]

/-- One-step recurrence `wTarget u₀ (t + 1) = prefixSum (wTarget u₀ t)`. -/
theorem wTarget_succ {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    wTarget u₀ (t + 1) = prefixSum (wTarget u₀ t) := by
  rw [wTarget_eq_sigma_iterate, wTarget_eq_sigma_iterate, Function.iterate_succ_apply']

/-! ### 3.3. The polynomial `f(t)` -/

/-- Decomposition `\mg(u₀ x_{n+2}^t) = \mg(u₀ x_{n+1}^t) x_{n+2}^{f(t)}`. -/
theorem target_eq_snoc_mg_fFun {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    target u₀ t =
      finsuppSnoc (mgMonomial (u₀ + Finsupp.single (Fin.last n) t)) (fFun u₀ t) := by
  rw [target_eq_snoc_wTarget_fFun, wTarget_eq_mg]

/-- Explicit binomial formula for `fFun u₀ t = \deg_{x_{n+2}}(\mg(u₀ x_{n+2}^t))`. -/
theorem fFun_formula {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ}
    (idx : Fin u₀.degree → Fin (n + 1)) (hidx : Monotone idx)
    (hu₀ : u₀ = ∑ i : Fin u₀.degree, Finsupp.single (idx i) 1) (t : ℕ) :
    fFun u₀ t =
      ∑ k : Fin (u₀.degree - 1),
        Nat.choose
            (t + (u₀.degree - (k.val + 2)) + (n - (idx ⟨k.val + 1, by omega⟩).val))
            (n - (idx ⟨k.val + 1, by omega⟩).val) *
          (#(borelExpFinset
              (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) := by
  let idx_t : Fin (u₀.degree + t) → Fin (n + 2) := fun i ↦
    if h : i.val < u₀.degree then (idx ⟨i.val, h⟩).castSucc else Fin.last (n + 1)
  have hidx_t : Monotone idx_t := fun i j hij ↦ by
    dsimp only [idx_t]
    split_ifs with hi hj hj
    · exact Fin.castSucc_le_castSucc_iff.mpr (hidx (Fin.le_def.mpr hij))
    · exact Fin.le_last _
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · exact le_rfl
  have hut : finsuppSnoc u₀ t = ∑ i : Fin (u₀.degree + t), Finsupp.single (idx_t i) 1 := by
    rw [Fin.sum_univ_add, finsuppSnoc_eq_add_single]
    congr 1
    · conv_lhs => rw [hu₀]
      rw [finsuppSnoc_zero_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [finsuppSnoc_single_zero]
      dsimp only [idx_t]
      simp [i.isLt]
    · have hsum_last :
          (∑ i : Fin t, Finsupp.single (idx_t (Fin.natAdd u₀.degree i)) 1) =
            ∑ _i : Fin t, Finsupp.single (Fin.last (n + 1)) 1 := by
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [idx_t]
        rw [dite_eq_right_iff.mpr fun h ↦ by simp at h]
      rw [hsum_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ext j
      simp
  rw [fFun_def, target_def, mg_eq_prod idx_t hidx_t hut, Finsupp.coe_finsetSum, Finset.sum_apply]
  rcases Nat.eq_zero_or_pos u₀.degree with h0 | hpos
  · have hrhs0 : (∑ k : Fin (u₀.degree - 1),
        Nat.choose (t + (u₀.degree - (k.val + 2)) + (n - (idx ⟨k.val + 1, by omega⟩).val))
            (n - (idx ⟨k.val + 1, by omega⟩).val) *
          (#(borelExpFinset
              (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1)) = 0 := by
      have : u₀.degree - 1 = 0 := by omega
      simp [this]
    rw [hrhs0]
    refine sum_eq_zero fun k _ ↦ ?_
    have hk_ge : ¬ (k.val + 1 < u₀.degree) := by omega
    have hidx_last : idx_t ⟨k.val + 1, by omega⟩ = Fin.last (n + 1) := by
      dsimp only [idx_t]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hk_ge
    have hIoi : Finset.Ioi (idx_t ⟨k.val + 1, by omega⟩) = ∅ := by
      rw [hidx_last]
      ext j
      simp [Fin.le_last j]
    simp [hIoi]
  · have hsplit_fin : u₀.degree + t - 1 = (u₀.degree - 1) + t := by omega
    let F : Fin (u₀.degree + t - 1) → ℕ := fun k ↦
      ((#(borelExpFinset
          (∑ r : Fin (k.val + 1), Finsupp.single (idx_t ⟨r.val, by omega⟩) 1)) - 1) •
        ∑ j ∈ Finset.Ioi (idx_t ⟨k.val + 1, by omega⟩),
          Finsupp.single j
            (((u₀.degree + t - (k.val + 1)) +
              (j.val - (idx_t ⟨k.val + 1, by omega⟩).val) - 2).choose
              (u₀.degree + t - (k.val + 1) - 1))) (Fin.last (n + 1))
    have hF_eq : (∑ k : Fin (u₀.degree + t - 1), F k) =
        ∑ k : Fin ((u₀.degree - 1) + t), F (Fin.cast hsplit_fin.symm k) :=
      (Fintype.sum_equiv (finCongr hsplit_fin.symm) _ F fun _ ↦ rfl).symm
    change (∑ k : Fin (u₀.degree + t - 1), F k) = _
    rw [hF_eq, Fin.sum_univ_add]
    have htail0 : (∑ j : Fin t, F (Fin.cast hsplit_fin.symm (Fin.natAdd (u₀.degree - 1) j))) = 0 :=
      sum_eq_zero fun j _ ↦ by
        dsimp only [F]
        have hge : ¬ ((u₀.degree - 1 + j.val) + 1 < u₀.degree) := by omega
        have hidx_last : idx_t ⟨(Fin.cast hsplit_fin.symm (Fin.natAdd (u₀.degree - 1) j)).val + 1,
            by omega⟩ = Fin.last (n + 1) := by
          dsimp only [idx_t]
          exact dite_eq_right_iff.mpr fun h ↦ absurd h hge
        have hIoi : Finset.Ioi (Fin.last (n + 1)) = ∅ := by ext x; simp [Fin.le_last x]
        rw [hidx_last, hIoi, sum_empty]
        simp
    rw [htail0, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]
    rw [Finsupp.smul_apply, smul_eq_mul]
    have hk_lt : k.val + 1 < u₀.degree := by omega
    have hk_val : (Fin.cast hsplit_fin.symm (Fin.castAdd t k)).val = k.val := rfl
    have hidx_cast :
        idx_t ⟨(Fin.cast hsplit_fin.symm (Fin.castAdd t k)).val + 1, by omega⟩ =
          (idx ⟨k.val + 1, hk_lt⟩).castSucc := by
      dsimp only [idx_t]
      split_ifs with h
      · rfl
      · exact absurd hk_lt h
    have hborel_eq :
        (∑ r : Fin ((Fin.cast hsplit_fin.symm (Fin.castAdd t k)).val + 1),
          Finsupp.single (idx_t ⟨r.val, by omega⟩) 1) =
        finsuppSnoc
          (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1) 0 := by
      rw [finsuppSnoc_zero_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [finsuppSnoc_single_zero]
      dsimp only [idx_t]
      have hr_lt : r.val < u₀.degree := by
        have hr_le : r.val < k.val + 1 := Nat.lt_of_lt_of_eq r.isLt (by rw [hk_val])
        omega
      split_ifs
      rfl
    rw [hborel_eq, card_borelExpFinset_snoc_zero, hidx_cast]
    set a := idx ⟨k.val + 1, hk_lt⟩
    have hmem : Fin.last (n + 1) ∈ Finset.Ioi (a.castSucc) :=
      mem_Ioi.mpr (Fin.castSucc_lt_last a)
    rw [Finsupp.coe_finsetSum, Finset.sum_apply,
      sum_eq_single (Fin.last (n + 1))
        (fun j _ hj ↦ Finsupp.single_eq_of_ne hj.symm)
        (fun hnot ↦ False.elim (hnot hmem)),
      Finsupp.single_eq_same, mul_comm]
    congr 1
    have ha_le : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
    have hval_last : (Fin.last (n + 1)).val = n + 1 := rfl
    have hval_cast : (a.castSucc).val = a.val := rfl
    have hsub1 : (u₀.degree + t - ((Fin.cast hsplit_fin.symm (Fin.castAdd t k)).val + 1)) +
        (n + 1 - a.val) - 2 = t + (u₀.degree - (k.val + 2)) + (n - a.val) := by
      rw [hk_val]
      omega
    have hsub2 : u₀.degree + t - ((Fin.cast hsplit_fin.symm (Fin.castAdd t k)).val + 1) - 1 =
        t + (u₀.degree - (k.val + 2)) := by
      rw [hk_val]
      omega
    rw [hval_last, hval_cast, hsub1, hsub2]
    have hle : t + (u₀.degree - (k.val + 2)) ≤ t + (u₀.degree - (k.val + 2)) + (n - a.val) :=
      Nat.le_add_right _ _
    rw [← Nat.choose_symm hle]
    congr 1
    omega

/-- Falling-factorial polynomial in `ℚ[X]` evaluating at `t : ℕ` to `Nat.choose (t + a) m`. -/
noncomputable def binomShiftPoly (a m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C ((a : ℚ) - (j : ℚ)))

/-- Definitional expansion of `binomShiftPoly`. -/
theorem binomShiftPoly_def (a m : ℕ) :
    binomShiftPoly a m =
      Polynomial.C ((m.factorial : ℚ)⁻¹) *
        ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C ((a : ℚ) - (j : ℚ))) := by
  rw [binomShiftPoly]

private lemma prod_range_sub_cast_eq_descFactorial (N m : ℕ) :
    ∏ j ∈ Finset.range m, ((N : ℚ) - (j : ℚ)) = (Nat.descFactorial N m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hm : m ≤ N
    · have hsub : ((N - m : ℕ) : ℚ) = (N : ℚ) - (m : ℚ) := by
        rw [Nat.cast_sub hm]
      push_cast
      rw [hsub, mul_comm]
    · have hlt : N < m := not_le.mp hm
      rw [Nat.descFactorial_of_lt hlt]
      simp

/-- Evaluating `binomShiftPoly a m` at `t : ℕ` gives `(Nat.choose (t + a) m : ℚ)`. -/
@[simp]
theorem binomShiftPoly_eval (a m t : ℕ) :
    (binomShiftPoly a m).eval (t : ℚ) = (Nat.choose (t + a) m : ℚ) := by
  rw [binomShiftPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ j ∈ Finset.range m, Polynomial.eval (t : ℚ)
        (Polynomial.X + Polynomial.C ((a : ℚ) - (j : ℚ)))) =
      ∏ j ∈ Finset.range m, (((t + a : ℕ) : ℚ) - (j : ℚ)) := by
    refine prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]
    ring
  rw [hprod, prod_range_sub_cast_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  push_cast
  field_simp [hfac]

/-- The polynomial `binomShiftPoly a m` has degree `m`. -/
theorem binomShiftPoly_natDegree (a m : ℕ) : (binomShiftPoly a m).natDegree = m := by
  rw [binomShiftPoly_def]
  have hfac_ne : (m.factorial : ℚ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')
  have hmonic : ∀ j ∈ Finset.range m,
      (Polynomial.X + Polynomial.C ((a : ℚ) - (j : ℚ))).Monic :=
    fun j _ ↦ Polynomial.monic_X_add_C _
  rw [Polynomial.natDegree_C_mul hfac_ne, Polynomial.natDegree_prod_of_monic _ _ hmonic]
  simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- The rational polynomial `fPoly u₀ ∈ ℚ[X]` interpolating `t ↦ (fFun u₀ t : ℚ)`. -/
noncomputable def fPoly {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : Polynomial ℚ :=
  let idx := Classical.choose (exists_monotone_idx u₀)
  ∑ k : Fin (u₀.degree - 1),
    Polynomial.C
        ((#(borelExpFinset
            (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1 : ℕ) : ℚ) *
      binomShiftPoly
        ((u₀.degree - (k.val + 2)) + (n - (idx ⟨k.val + 1, by omega⟩).val))
        (n - (idx ⟨k.val + 1, by omega⟩).val)

/-- Definitional expansion of `fPoly`. -/
theorem fPoly_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    fPoly u₀ =
      let idx := Classical.choose (exists_monotone_idx u₀)
      ∑ k : Fin (u₀.degree - 1),
        Polynomial.C
            ((#(borelExpFinset
                (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1 : ℕ) :
              ℚ) *
          binomShiftPoly
            ((u₀.degree - (k.val + 2)) + (n - (idx ⟨k.val + 1, by omega⟩).val))
            (n - (idx ⟨k.val + 1, by omega⟩).val) := by
  rw [fPoly]

/-- For every `t : ℕ`, `(fFun u₀ t : ℚ) = (fPoly u₀).eval (t : ℚ)`. -/
theorem fPoly_eval {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    (fFun u₀ t : ℚ) = (fPoly u₀).eval (t : ℚ) := by
  have hspec := Classical.choose_spec (exists_monotone_idx u₀)
  set idx := Classical.choose (exists_monotone_idx u₀)
  rw [fFun_formula idx hspec.1 hspec.2 t, fPoly_def]
  dsimp only
  rw [← Polynomial.coe_evalRingHom, map_sum]
  push_cast
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    binomShiftPoly_eval]
  rw [mul_comm, add_assoc]

/-- The degree of `fPoly u₀` is at most `n` (i.e., `n_paper - 2`). -/
theorem fPoly_natDegree_le {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) : (fPoly u₀).natDegree ≤ n := by
  rw [fPoly_def]
  dsimp only
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [binomShiftPoly_natDegree]
  exact Nat.sub_le _ _

/-- If `n ≥ 1` (`n_paper ≥ 3`) and `x_1` does not divide `u₀` (`u₀ 0 = 0`), then
`(fPoly u₀).natDegree ≤ n - 1` (i.e., `n_paper - 3`). -/
theorem fPoly_natDegree_le_of_x1_not_dvd {n : ℕ} (hn : 1 ≤ n) {u₀ : Fin (n + 1) →₀ ℕ}
    (hu₀ : u₀ 0 = 0) :
    (fPoly u₀).natDegree ≤ n - 1 := by
  have hspec := Classical.choose_spec (exists_monotone_idx u₀)
  set idx := Classical.choose (exists_monotone_idx u₀)
  have hidx_pos : ∀ i : Fin u₀.degree, 1 ≤ (idx i).val := fun i ↦ by
    by_contra hlt
    rw [not_le, Nat.lt_one_iff] at hlt
    have hi0 : idx i = 0 := Fin.ext hlt
    have hmem : 1 ≤ u₀ 0 := by
      have h0 : u₀ 0 = (∑ j : Fin u₀.degree, Finsupp.single (idx j) 1) 0 :=
        congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) hspec.2
      rw [Finsupp.coe_finsetSum, Finset.sum_apply] at h0
      have hle := single_le_sum (fun j _ ↦ Nat.zero_le (Finsupp.single (idx j) 1 0)) (mem_univ i)
      rw [hi0, Finsupp.single_eq_same] at hle
      omega
    omega
  rw [fPoly_def]
  dsimp only
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [binomShiftPoly_natDegree]
  change n - (idx ⟨k.val + 1, by omega⟩).val ≤ n - 1
  have h1 := hidx_pos ⟨k.val + 1, by omega⟩
  have h2 := (idx ⟨k.val + 1, by omega⟩).isLt
  omega

private lemma card_borelExpFinset_single_one (m : ℕ) :
    #(borelExpFinset (Finsupp.single (1 : Fin 3) m)) = m + 1 := by
  have himg : borelExpFinset (Finsupp.single (1 : Fin 3) m) =
      (monomialExpFinset 1 m).image (fun w ↦ finsuppSnoc w 0) := by
    ext v
    simp only [mem_borelExpFinset, mem_image, mem_monomialExpFinset]
    constructor
    · rintro ⟨hv_deg, hv_ps⟩
      have hv_sum : v 0 + v 1 + v 2 = m := by
        have hs := degree_eq_sum_univ_cs v
        rw [hv_deg, Finsupp.degree_single, Fin.sum_univ_three] at hs
        exact hs.symm
      have h1 := hv_ps 1
      have hIic1 : Iic (1 : Fin 3) = {0, 1} := by decide
      rw [prefixSum_single, prefixSum_apply, hIic1, sum_pair (by decide)] at h1
      simp only [Fin.reduceLE, ↓reduceIte] at h1
      have hv2 : v 2 = 0 := by omega
      refine ⟨finsuppInit v, ?_, ?_⟩
      · have hs := degree_eq_sum_univ_cs (finsuppInit v)
        rw [Fin.sum_univ_two, finsuppInit_apply, finsuppInit_apply] at hs
        have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
        have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
        rw [hc0, hc1] at hs
        omega
      · rw [show (2 : Fin 3) = Fin.last 2 from rfl] at hv2
        rw [← hv2, finsuppSnoc_init_last]
    · rintro ⟨w, hw_deg, rfl⟩
      refine ⟨by rw [degree_snoc, zero_add, hw_deg, Finsupp.degree_single], fun i ↦ ?_⟩
      rw [prefixSum_single, prefixSum_finsuppSnoc]
      fin_cases i <;> dsimp only
      · simp
      · have hle : (1 : Fin 3) ≤ ⟨1, by decide⟩ := by decide
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          show (⟨1, by decide⟩ : Fin 3) = (1 : Fin 2).castSucc from rfl,
          finsuppSnoc_castSucc, prefixSum_apply]
        have hIic1 : Iic (1 : Fin 2) = univ := by decide
        rw [hIic1, ← degree_eq_sum_univ_cs, hw_deg]
      · have hle : (1 : Fin 3) ≤ ⟨2, by decide⟩ := by decide
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          show (⟨2, by decide⟩ : Fin 3) = Fin.last 2 from rfl, finsuppSnoc_last, hw_deg]
        exact Nat.le_add_left _ _
  rw [himg, card_image_of_injective _ (finsuppSnoc_injective 0), card_monomialExpFinset]
  rw [show 1 + m = m + 1 from add_comm 1 m, Nat.choose_succ_self_right]

private lemma sum_range_add_one_eq_choose (b : ℕ) :
    ∑ k ∈ Finset.range b, (k + 1) = (b + 1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, show b + 1 + 1 = (b + 1) + 1 from rfl,
      Nat.choose_succ_succ (b + 1) 1, Nat.choose_one_right, add_comm]

private lemma prefixSum_iterate_single_last {N : ℕ} (c s : ℕ) :
    prefixSum^[s] (Finsupp.single (Fin.last N) c) = Finsupp.single (Fin.last N) c := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [prefixSum_single]
    rcases eq_or_ne i (Fin.last N) with rfl | hne
    · simp
    · have hnot : ¬ Fin.last N ≤ i := not_le.mpr (Fin.lt_last_iff_ne_last.mpr hne)
      simp [hnot, hne]

/-- Example: in `S_3`, `mg_3(x_2^b x_3^t) = x_3^{\binom{b}{2}}` for all `b, t : ℕ`. -/
theorem example_mg3_x2_x3 (b t : ℕ) :
    mgMonomial (finsuppSnoc (Finsupp.single (1 : Fin 2) b) t) =
      Finsupp.single 2 (Nat.choose b 2) := by
  have hbase : mgMonomial (Finsupp.single (1 : Fin 3) b) = Finsupp.single 2 (Nat.choose b 2) := by
    let idx : Fin b → Fin 3 := fun _ ↦ 1
    have hidx : Monotone idx := fun _ _ _ ↦ le_rfl
    have hu : Finsupp.single (1 : Fin 3) b = ∑ i : Fin b, Finsupp.single (idx i) 1 := by
      simp [idx]
    rw [mg_eq_prod idx hidx hu]
    have hIoi : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have hterms : ∀ k : Fin (b - 1),
        (#(borelExpFinset (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
          ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
            Finsupp.single j
              (((b - (k.val + 1)) + (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                (b - (k.val + 1) - 1)) =
        Finsupp.single (2 : Fin 3) (k.val + 1) := fun k ↦ by
      dsimp only [idx]
      rw [hIoi, sum_singleton]
      have hsum : (∑ _r : Fin (k.val + 1), Finsupp.single (1 : Fin 3) 1) =
          Finsupp.single (1 : Fin 3) (k.val + 1) := by simp
      rw [hsum, card_borelExpFinset_single_one]
      have hch : (((b - (k.val + 1)) + ((2 : Fin 3).val - (1 : Fin 3).val) - 2).choose
          (b - (k.val + 1) - 1)) = 1 := by
        have hk_lt : k.val + 1 < b := by omega
        have hv2 : (2 : Fin 3).val = 2 := rfl
        have hv1 : (1 : Fin 3).val = 1 := rfl
        rw [show (b - (k.val + 1)) + ((2 : Fin 3).val - (1 : Fin 3).val) - 2 =
          b - (k.val + 1) - 1 by omega, Nat.choose_self]
      rw [hch]
      ext j
      simp
    rw [sum_congr rfl fun k _ ↦ hterms k]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [Fin.sum_univ_eq_sum_range (fun k ↦ Finsupp.single (2 : Fin 3) (k + 1)) (b - 1)]
      ext j
      rw [Finsupp.coe_finsetSum, Finset.sum_apply]
      rcases eq_or_ne j 2 with rfl | hj
      · simp only [Finsupp.single_eq_same]
        rw [sum_range_add_one_eq_choose]
        congr 1
        omega
      · simp [hj.symm]
  have hsnoc : finsuppSnoc (Finsupp.single (1 : Fin 2) b) t =
      Finsupp.single (1 : Fin 3) b + Finsupp.single (Fin.last 2) t := by
    rw [finsuppSnoc_eq_add_single, finsuppSnoc_single_zero]
    rfl
  rw [hsnoc, mg_add_last_pow, hbase]
  exact prefixSum_iterate_single_last (Nat.choose b 2) t

/-- For `n = 3`, `fFun (single 1 b) t = Nat.choose b 2` independently of `t`. -/
theorem example_fFun_x2 (b t : ℕ) :
    fFun (Finsupp.single (1 : Fin 2) b) t = Nat.choose b 2 := by
  rw [fFun_def, target_def, example_mg3_x2_x3]
  simp

private lemma card_borelExpFinset_single_one_two (b m : ℕ) :
    #(borelExpFinset (Finsupp.single (1 : Fin 3) b + Finsupp.single 2 m)) =
      (m + 1) * (b + 1) + (m + 1).choose 2 := by
  let S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range (m + 1)).biUnion fun j ↦
      (monomialExpFinset 1 (b + m - j)).image (fun w ↦ finsuppSnoc w j)
  have hS_eq : borelExpFinset (Finsupp.single (1 : Fin 3) b + Finsupp.single 2 m) = S := by
    ext v
    simp only [S, mem_borelExpFinset, mem_biUnion, mem_range, mem_image, mem_monomialExpFinset]
    constructor
    · rintro ⟨hv_deg, hv_ps⟩
      have hv_sum : v 0 + v 1 + v 2 = b + m := by
        have hs := degree_eq_sum_univ_cs v
        rw [hv_deg, map_add, Finsupp.degree_single, Finsupp.degree_single,
          Fin.sum_univ_three] at hs
        exact hs.symm
      have h1 := hv_ps 1
      have hIic1 : Iic (1 : Fin 3) = {0, 1} := by decide
      rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single,
        prefixSum_apply, hIic1, sum_pair (by decide)] at h1
      simp only [Fin.reduceLE, ↓reduceIte, not_le.mpr (by decide : (1 : Fin 3) < 2),
        add_zero] at h1
      have hv2_le : v 2 ≤ m := by omega
      refine ⟨v 2, Nat.lt_succ_of_le hv2_le, finsuppInit v, ?_, finsuppSnoc_init_last v⟩
      have hs := degree_eq_sum_univ_cs (finsuppInit v)
      rw [Fin.sum_univ_two, finsuppInit_apply, finsuppInit_apply] at hs
      have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
      rw [hc0, hc1] at hs
      omega
    · rintro ⟨j, hj_lt, w, hw_deg, rfl⟩
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj_lt
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [degree_snoc, hw_deg, map_add, Finsupp.degree_single, Finsupp.degree_single]
        omega
      · rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single,
          prefixSum_finsuppSnoc]
        fin_cases i <;> dsimp only
        · simp
        · have h1 : (1 : Fin 3) ≤ ⟨1, by decide⟩ := by decide
          have h2 : ¬ (2 : Fin 3) ≤ ⟨1, by decide⟩ := by decide
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero,
            show (⟨1, by decide⟩ : Fin 3) = (1 : Fin 2).castSucc from rfl,
            finsuppSnoc_castSucc, prefixSum_apply]
          have hIic1 : Iic (1 : Fin 2) = univ := by decide
          rw [hIic1, ← degree_eq_sum_univ_cs, hw_deg]
          omega
        · have h1 : (1 : Fin 3) ≤ ⟨2, by decide⟩ := by decide
          have h2 : (2 : Fin 3) ≤ ⟨2, by decide⟩ := by decide
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            show (⟨2, by decide⟩ : Fin 3) = Fin.last 2 from rfl, finsuppSnoc_last, hw_deg]
          omega
  rw [hS_eq, card_biUnion]
  · have hterm : ∀ j ∈ Finset.range (m + 1),
        #((monomialExpFinset 1 (b + m - j)).image (fun w ↦ finsuppSnoc w j)) = b + m - j + 1 :=
      fun j _ ↦ by
        rw [card_image_of_injective _ (finsuppSnoc_injective j), card_monomialExpFinset,
          add_comm 1 (b + m - j), Nat.choose_succ_self_right]
    rw [sum_congr rfl hterm]
    have hrev : (∑ j ∈ Finset.range (m + 1), (b + m - j + 1)) =
        ∑ r ∈ Finset.range (m + 1), (b + 1 + r) := by
      refine sum_bij (fun j _ ↦ m - j)
        (fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := mem_range.mp hj₁; have := mem_range.mp hj₂; omega)
        (fun r hr ↦ ⟨m - r, mem_range.mpr (by have := mem_range.mp hr; omega),
          by have := mem_range.mp hr; omega⟩)
        (fun j hj ↦ by have := mem_range.mp hj; omega)
    rw [hrev, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm (m + 1) (b + 1)]
    congr 1
    rw [sum_range_succ', add_zero, sum_range_add_one_eq_choose]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨w₁, _, rfl⟩
    rcases mem_image.mp hv₂ with ⟨w₂, _, heq⟩
    have hlast := DFunLike.congr_fun heq (Fin.last 2)
    rw [finsuppSnoc_last, finsuppSnoc_last] at hlast
    exact hne hlast.symm

/-- Example: `mg_4(x_2^b x_3^c x_4^t) = x_3^{\binom{b}{2}} x_4^{f(t)}`. -/
theorem example_mg4_x2_x3_x4 (b c t : ℕ) :
    mgMonomial (finsuppSnoc (Finsupp.single (1 : Fin 3) b + Finsupp.single 2 c) t) =
      Finsupp.single 2 (Nat.choose b 2) +
        Finsupp.single 3 (fFun (Finsupp.single (1 : Fin 3) b + Finsupp.single 2 c) t) := by
  have h1 : mgMonomial (Finsupp.single (1 : Fin 3) b + Finsupp.single (Fin.last 2) c) =
      Finsupp.single 2 (Nat.choose b 2) := by
    rw [mg_add_last_pow]
    have h0 : Finsupp.single (1 : Fin 3) b = finsuppSnoc (Finsupp.single (1 : Fin 2) b) 0 := by
      rw [finsuppSnoc_single_zero]; rfl
    rw [h0, example_mg3_x2_x3]
    exact prefixSum_iterate_single_last (Nat.choose b 2) c
  have h2 : wTarget (Finsupp.single (1 : Fin 3) b + Finsupp.single 2 c) t =
      Finsupp.single 2 (Nat.choose b 2) := by
    rw [wTarget_eq_sigma_iterate, show (2 : Fin 3) = Fin.last 2 from rfl, h1]
    exact prefixSum_iterate_single_last (Nat.choose b 2) t
  rw [← target_def, target_eq_snoc_wTarget_fFun, h2, finsuppSnoc_eq_add_single,
    finsuppSnoc_single_zero]
  rfl

private lemma choose_two_cast_rat (m : ℕ) :
    ((m.choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.descFactorial_eq_factorial_mul_choose m 2)
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at h
  push_cast at h
  by_cases hm : m = 0
  · subst hm; simp
  · have hsub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub (Nat.pos_of_ne_zero hm)
    rw [hsub] at h
    linarith

private lemma sum_weighted_desc_rat (b : ℕ) :
    (∑ k ∈ Finset.range b, ((b - k) * (k + 1) : ℕ) : ℚ) =
      ((b : ℚ) + 2) / 3 * ((b + 1).choose 2 : ℚ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hnat : ∑ k ∈ Finset.range (b + 1), (b + 1 - k) * (k + 1) =
        (∑ k ∈ Finset.range b, (b - k) * (k + 1)) + (b + 1).choose 2 + (b + 1) := by
      rw [sum_range_succ, show b + 1 - b = 1 by omega, one_mul]
      have hsplit : ∀ k ∈ Finset.range b,
          (b + 1 - k) * (k + 1) = (b - k) * (k + 1) + (k + 1) := fun k hk ↦ by
        have hk_lt : k < b := mem_range.mp hk
        rw [show b + 1 - k = (b - k) + 1 by omega, add_mul, one_mul]
      rw [sum_congr rfl hsplit, sum_add_distrib, sum_range_add_one_eq_choose]
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at ih hq ⊢
    rw [hq, ih]
    have h1 := choose_two_cast_rat (b + 1)
    have h2 := choose_two_cast_rat (b + 2)
    push_cast at h1 h2
    rw [h1, h2]
    ring

private lemma sum_choose_two_succ (c : ℕ) :
    ∑ m ∈ Finset.range c, (m + 1).choose 2 = (c + 1).choose 3 := by
  induction c with
  | zero => simp [Nat.choose_eq_zero_of_lt]
  | succ c ih =>
    rw [sum_range_succ, ih, show c + 1 + 1 = (c + 1) + 1 from rfl,
      Nat.choose_succ_succ (c + 1) 2, add_comm]

/-- Explicit closed-form polynomial for `f(t)` in `x_2^b x_3^c x_4^t`. -/
theorem example_fFun_x2_x3_x4 (b c t : ℕ) :
    (fFun (Finsupp.single (1 : Fin 3) b + Finsupp.single 2 c) t : ℚ) =
      (Nat.choose b 2 : ℚ) * t +
        (((b : ℚ) + 1) / 3 + c) * (Nat.choose b 2 : ℚ) +
        (b + 1) * (Nat.choose (c + 1) 2 : ℚ) + (Nat.choose (c + 1) 3 : ℚ) - c := by
  let u₀ : Fin 3 →₀ ℕ := Finsupp.single 1 b + Finsupp.single 2 c
  have hdeg : u₀.degree = b + c := by
    dsimp only [u₀]
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  let idx : Fin u₀.degree → Fin 3 := fun i ↦ if i.val < b then 1 else 2
  have hidx : Monotone idx := fun i j hij ↦ by
    dsimp only [idx]
    split_ifs with hi hj hj
    · exact le_rfl
    · decide
    · exact False.elim (hi (lt_of_le_of_lt hij hj))
    · exact le_rfl
  have hu₀ : u₀ = ∑ i : Fin u₀.degree, Finsupp.single (idx i) 1 := by
    rw [Fin.sum_univ_eq_sum_range
        (fun i ↦ Finsupp.single (if i < b then (1 : Fin 3) else 2) 1), hdeg, sum_range_add]
    dsimp only [u₀]
    congr 1
    · have h1 : ∀ i ∈ Finset.range b,
          Finsupp.single (if i < b then (1 : Fin 3) else 2) 1 = Finsupp.single (1 : Fin 3) 1 :=
        fun i hi ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mp hi) h]
      rw [sum_congr rfl h1, sum_const, card_range]
      ext j; simp
    · have h2 : ∀ i ∈ Finset.range c,
          Finsupp.single (if b + i < b then (1 : Fin 3) else 2) 1 =
            Finsupp.single (2 : Fin 3) 1 :=
        fun i _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [sum_congr rfl h2, sum_const, card_range]
      ext j; simp
  rw [fFun_formula idx hidx hu₀ t]
  have hnat_eq :
      (∑ k : Fin (u₀.degree - 1),
        Nat.choose (t + (u₀.degree - (k.val + 2)) + (2 - (idx ⟨k.val + 1, by omega⟩).val))
            (2 - (idx ⟨k.val + 1, by omega⟩).val) *
          (#(borelExpFinset
              (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1)) =
      (∑ k ∈ Finset.range (b - 1), (t + b + c - k - 1) * (k + 1)) +
        ∑ m ∈ Finset.range c, ((m + 1) * (b + 1) + (m + 1).choose 2 - 1) := by
    let term : ℕ → ℕ := fun k ↦
      if hk : k < u₀.degree - 1 then
        Nat.choose (t + (u₀.degree - (k + 2)) + (2 - (idx ⟨k + 1, by omega⟩).val))
            (2 - (idx ⟨k + 1, by omega⟩).val) *
          (#(borelExpFinset
              (∑ r : Fin (k + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1)
      else 0
    have hfin : (∑ k : Fin (u₀.degree - 1),
        Nat.choose (t + (u₀.degree - (k.val + 2)) + (2 - (idx ⟨k.val + 1, by omega⟩).val))
            (2 - (idx ⟨k.val + 1, by omega⟩).val) *
          (#(borelExpFinset
              (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1)) =
        ∑ k ∈ Finset.range (b + c - 1), term k := by
      have h1 : (∑ k : Fin (u₀.degree - 1),
          Nat.choose (t + (u₀.degree - (k.val + 2)) + (2 - (idx ⟨k.val + 1, by omega⟩).val))
              (2 - (idx ⟨k.val + 1, by omega⟩).val) *
            (#(borelExpFinset
                (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1)) =
          ∑ k : Fin (u₀.degree - 1), term k.val := by
        refine sum_congr rfl fun k _ ↦ ?_
        dsimp only [term]
        split_ifs with h
        · rfl
        · exact absurd k.isLt h
      rw [h1, Fin.sum_univ_eq_sum_range, hdeg]
    rw [hfin]
    have hsplit_idx : ∀ k ∈ Finset.range (b + c - 1),
        term k =
          if k < b - 1 then (t + b + c - k - 1) * (k + 1)
          else (k + 1 - b + 1) * (b + 1) + (k + 1 - b + 1).choose 2 - 1 := by
      intro k hk
      have hk_lt : k < u₀.degree - 1 := by rw [hdeg]; exact mem_range.mp hk
      have hterm_eq : term k =
          Nat.choose (t + (u₀.degree - (k + 2)) + (2 - (idx ⟨k + 1, by omega⟩).val))
              (2 - (idx ⟨k + 1, by omega⟩).val) *
            (#(borelExpFinset
                (∑ r : Fin (k + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) := by
        dsimp only [term]
        split_ifs
        rfl
      rw [hterm_eq]
      dsimp only [idx]
      split_ifs with hkb hkb'
      · have hsum_one :
            (∑ r : Fin (k + 1),
              Finsupp.single (if r.val < b then (1 : Fin 3) else 2) 1) =
            Finsupp.single (1 : Fin 3) (k + 1) := by
          have hr_lt : ∀ r : Fin (k + 1), r.val < b := fun r ↦ by omega
          simp [hr_lt]
        rw [hsum_one, card_borelExpFinset_single_one]
        simp only [Fin.val_one, Nat.reduceSub, Nat.choose_one_right, add_tsub_cancel_right]
        congr 1
        omega
      · exfalso; omega
      · exfalso; omega
      · have hb_le : b ≤ k + 1 := by omega
        have hsum_two :
            (∑ r : Fin (k + 1),
              Finsupp.single (if r.val < b then (1 : Fin 3) else 2) 1) =
            Finsupp.single (1 : Fin 3) b + Finsupp.single (2 : Fin 3) (k + 1 - b) := by
          have hk_split : k + 1 = b + (k + 1 - b) := by omega
          rw [Fin.sum_univ_eq_sum_range
              (fun r ↦ Finsupp.single (if r < b then (1 : Fin 3) else 2) 1),
            hk_split, sum_range_add]
          congr 1
          · have hr1 : ∀ r ∈ Finset.range b,
                Finsupp.single (if r < b then (1 : Fin 3) else 2) 1 =
                  Finsupp.single (1 : Fin 3) 1 :=
              fun r hr ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mp hr) h]
            rw [sum_congr rfl hr1, sum_const, card_range]
            ext j; simp
          · have hr2 : ∀ r ∈ Finset.range (k + 1 - b),
                Finsupp.single (if b + r < b then (1 : Fin 3) else 2) 1 =
                  Finsupp.single (2 : Fin 3) 1 :=
              fun r _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ by omega]
            rw [sum_congr rfl hr2, sum_const, card_range]
            ext j; simp
        rw [hsum_two, card_borelExpFinset_single_one_two]
        simp
    rw [sum_congr rfl hsplit_idx]
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · have hleft0 : (∑ k ∈ Finset.range (0 - 1), (t + 0 + c - k - 1) * (k + 1)) = 0 := by
        simp
      rw [hleft0, zero_add]
      rcases Nat.eq_zero_or_pos c with rfl | hc_pos
      · simp
      · have hsplit_c : Finset.range c = insert 0 ((Finset.range (c - 1)).image (· + 1)) := by
          ext m
          simp only [mem_range, mem_insert, mem_image]
          constructor
          · intro hm
            rcases Nat.eq_zero_or_pos m with rfl | hm'
            · exact Or.inl rfl
            · exact Or.inr ⟨m - 1, by omega, by omega⟩
          · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
        conv_rhs => rw [hsplit_c, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ by omega)]
        have h0_term : (0 + 1) * (0 + 1) + (0 + 1).choose 2 - 1 = 0 := by decide
        rw [h0_term]
        simp only [zero_add]
        refine sum_congr rfl fun k _ ↦ ?_
        have hnot : ¬ k < 0 - 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        simp only [Nat.sub_zero]
    · have hc_eq : b + c - 1 = (b - 1) + c := by omega
      rw [hc_eq, sum_range_add]
      congr 1
      · refine sum_congr rfl fun k hk ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mp hk) h
      · refine sum_congr rfl fun m _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        have hsub : b - 1 + m + 1 - b = m := by omega
        rw [hsub]
  rw [hnat_eq]
  have hcast1 : (∑ k ∈ Finset.range (b - 1), ((t + b + c - k - 1) * (k + 1) : ℕ) : ℚ) =
      (Nat.choose b 2 : ℚ) * t + (((b : ℚ) + 1) / 3 + c) * (Nat.choose b 2 : ℚ) := by
    cases b with
    | zero => simp
    | succ b' =>
      have hnat : ∑ k ∈ Finset.range (b' + 1 - 1), (t + (b' + 1) + c - k - 1) * (k + 1) =
          (t + c) * (b' + 1).choose 2 + ∑ k ∈ Finset.range b', (b' - k) * (k + 1) := by
        rw [Nat.succ_sub_one]
        have hterm : ∀ k ∈ Finset.range b',
            (t + (b' + 1) + c - k - 1) * (k + 1) = (t + c) * (k + 1) + (b' - k) * (k + 1) :=
          fun k hk ↦ by
            have hk' := mem_range.mp hk
            rw [show t + (b' + 1) + c - k - 1 = (t + c) + (b' - k) by omega, add_mul]
        rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_range_add_one_eq_choose]
      have hnat_q := congrArg (Nat.cast (R := ℚ)) hnat
      have hsw := sum_weighted_desc_rat b'
      push_cast at hnat_q hsw ⊢
      rw [hnat_q, hsw]
      ring
  have hcast2 :
      (∑ m ∈ Finset.range c, (((m + 1) * (b + 1) + (m + 1).choose 2 - 1 : ℕ) : ℚ)) =
        (b + 1) * (Nat.choose (c + 1) 2 : ℚ) + (Nat.choose (c + 1) 3 : ℚ) - c := by
    have hge : ∀ m ∈ Finset.range c, 1 ≤ (m + 1) * (b + 1) + (m + 1).choose 2 := fun m _ ↦ by
      have : 1 ≤ (m + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos b)
      omega
    have hcast_term : ∀ m ∈ Finset.range c,
        (((m + 1) * (b + 1) + (m + 1).choose 2 - 1 : ℕ) : ℚ) =
          ((m : ℚ) + 1) * ((b : ℚ) + 1) + ((m + 1).choose 2 : ℚ) - 1 := fun m hm ↦ by
      rw [Nat.cast_sub (hge m hm)]
      push_cast
      rfl
    rw [sum_congr rfl hcast_term]
    have hsum1 : (∑ m ∈ Finset.range c, ((m : ℚ) + 1)) = ((c + 1).choose 2 : ℚ) := by
      have h := congrArg (Nat.cast (R := ℚ)) (sum_range_add_one_eq_choose c)
      push_cast at h
      exact h
    have hsum2 : (∑ m ∈ Finset.range c, ((m + 1).choose 2 : ℚ)) = ((c + 1).choose 3 : ℚ) := by
      have h := congrArg (Nat.cast (R := ℚ)) (sum_choose_two_succ c)
      push_cast at h
      exact h
    simp only [sub_eq_add_neg]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hsum1, hsum2, sum_const, card_range,
      nsmul_eq_mul]
    ring
  rw [Nat.cast_add]
  push_cast at hcast1 hcast2 ⊢
  rw [hcast1, hcast2]
  ring

/-! ### 3.4. Multiplying by `x_n` -/

/-- Multiplying both endpoints of an upward lexicographic interval `[u, v)` by `x_{n+1}` applies
`prefixSum` to the path cost `lexCost u v`. -/
theorem prop_mu_sigma {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u < toLex v) :
    lexCost (u + Finsupp.single (Fin.last n) 1) (v + Finsupp.single (Fin.last n) 1) =
      prefixSum (lexCost u v) :=
  lexCost_add_single_last hdeg huv.le

end Papers.arxiv_2403_09497
