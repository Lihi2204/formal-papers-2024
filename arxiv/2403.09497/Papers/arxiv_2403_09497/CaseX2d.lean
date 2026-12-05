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

public import Papers.arxiv_2403_09497.ThresholdMethod

/-!
# Recalled Thresholds (`n = 2, 3, 4`), `x_1^a`-Invariance, `τ_5(x_2^d)`, and Conjecture Base Cases

This module formalizes Section 1's recalled threshold formulas (`τ_2`, `τ_3`, `τ_4`, and
`x_1^a`-invariance) and Section 5 (application to `u_0 = x_2^d`, the closed form for `τ_5(x_2^d)`,
and base cases `n = 3, 4, 5` of the polynomial conjecture) from V. Bonanzinga and S. Eliahou,
*"On the Gotzmann threshold of monomials"* (`arXiv:2403.09497`).

## Main results

* Section 1 (`τ_2, τ_3, τ_4` and `x_1^a`-invariance):
  * Two variables and `x_2`: `isGotzmannMonomial_two_vars`, `gotzmannThreshold_two_vars`,
    `isGotzmannMonomial_single_one_one`, `gotzmannThreshold_single_one_one`.
  * General `x_1^a`-invariance: `mgMonomial_add_single_zero`, `mcMonomial_add_single_zero`,
    `isGotzmannMonomial_add_single_zero_iff`, `gotzmannThreshold_add_single_zero`.
  * Three and four variables: `gotzmannThreshold_three_vars`,
    `gotzmannThreshold_three_vars_single_one`, `gotzmannThreshold_four_vars`,
    `gotzmannThreshold_four_vars_single_one`, `gotzmannThreshold_four_vars_single_one_nat`.
* Section 5 (the case `u_0 = x_2^d`):
  * Lovász sum and `mg_n(x_2^d)`: `lovasz_sum`, `mgMonomial_single_one`.
  * Exact `z_4(t)`, `z_5(t)`, `h(t)`, `k(t)`, and `τ_5(x_2^d)`: `tau_five_x2d_fFun`,
    `tau_five_x2d_z4`, `tau_five_x2d_zMin`, `tau_five_x2d_hFun_kFun`, `tau_five_single_one`,
    `tau_five_single_one_all`.
  * Polynomial conjecture base cases `n = 3, 4, 5`: `tau3Poly`, `tau4Poly`, `tau5Poly`,
    `conjecture_case_three`, `conjecture_case_four`, `conjecture_case_five`,
    `gotzmannThresholdSingleSecondPolyConjecture_le_five`.

## Source correspondence

* `main.tex`:
  * Section 1 (`lines 134–145`): `isGotzmannMonomial_two_vars`, `gotzmannThreshold_two_vars`,
    `mgMonomial_add_single_zero`, `mcMonomial_add_single_zero`,
    `isGotzmannMonomial_add_single_zero_iff`, `gotzmannThreshold_add_single_zero`,
    `gotzmannThreshold_three_vars`, `gotzmannThreshold_four_vars` (`\eqref{eq tau4}`),
    `gotzmannThreshold_four_vars_single_one`.
  * Section 5 (`lines 1078–1091`): `lovasz_sum`, `mgMonomial_single_one`,
    `gotzmannThreshold_three_vars_single_one`, `gotzmannThreshold_four_vars_single_one`.
  * Section 5 (`lines 1094–1226`): `tau_five_x2d_fFun`, `tau_five_x2d_z4` (`\eqref{h4}`),
    `tau_five_x2d_zMin`, `tau_five_x2d_hFun_kFun`, `tau_five_single_one` (`\eqref{eq formula}`),
    `tau_five_single_one_all`.
  * Section 5.1 (`lines 1236–1260`): `tau3Poly`, `tau4Poly`, `tau5Poly`,
    `conjecture_case_three`, `conjecture_case_four`, `conjecture_case_five`,
    `gotzmannThresholdSingleSecondPolyConjecture_le_five`.

## Formalization Notes

* In `main.tex:1179,1182`, the paper prints
  `z_5(t) = x_2^{d+f_3} x_3^{\delta_4} x_4^{t-f_3-\delta_4}` (with `x_4` instead of `x_5`).
  Applying `\pred_5` to `x_2^{d+f_3} x_3^{\delta_4-1} x_4^{t-f_3-\delta_4+1}` yields
  `x_2^{d+f_3} x_3^{\delta_4} x_5^{t-f_3-\delta_4}` (consistent with `\mu_5(z_4(t), z_5(t))` on
  `line 1185` and `\delta_5 = \tau_5(x_2^d) - \tau_4(x_2^d)` on `line 1202` via
  `k(t) = t - f_3 - \delta_4`), which is formalized in `tau_five_x2d_zMin` and
  `tau_five_x2d_hFun_kFun`. (Line `1137` also omits the exponent `d` on `x_2^d x_5^t`.)
-/

public section

namespace Papers.arxiv_2403_09497

open Finset MvPolynomial PaperLib.MvPolynomial

private lemma degree_eq_sum_univ_cx {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma lastVarIdx_le_of_gt_eq_zero_cx {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hne : u ≠ 0)
    (k : Fin (n + 1)) (hk : ∀ j : Fin (n + 1), k < j → u j = 0) : lastVarIdx u ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos := apply_lastVarIdx_pos hne
  rw [hk _ hlt] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma toLex_le_single_zero_cx {n : ℕ} (v : Fin (n + 1) →₀ ℕ) :
    toLex v ≤ toLex (Finsupp.single (0 : Fin (n + 1)) v.degree) := by
  by_contra hlt
  rw [not_le, Finsupp.Lex.lt_iff] at hlt
  obtain ⟨i, hi_eq, hi_lt⟩ := hlt
  simp only [ofLex_toLex] at hi_eq hi_lt
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Finsupp.single_eq_same] at hi_lt
    have hle : v 0 ≤ v.degree := by
      rw [degree_eq_sum_univ_cx]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
    omega
  · have hv0 : v 0 = v.degree := by
      simpa using (hi_eq 0 (Fin.pos_iff_ne_zero.mpr hi0)).symm
    have hvi : 0 < v i := by rwa [Finsupp.single_eq_of_ne hi0] at hi_lt
    have hsum : v 0 + v i ≤ v.degree := by
      rw [degree_eq_sum_univ_cx]
      have hle := sum_le_sum_of_subset (f := fun j ↦ v j) (subset_univ ({0, i} : Finset _))
      rwa [sum_pair hi0.symm] at hle
    omega

private lemma ne_single_zero_of_toLex_lt_cx {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u < toLex v) :
    u ≠ Finsupp.single 0 u.degree := by
  intro hu
  exact huv.not_ge (hu ▸ hdeg ▸ toLex_le_single_zero_cx v)

private lemma lastVarIdx_val_pos_of_ne_single_zero_cx {n : ℕ} {u : Fin (n + 1) →₀ ℕ}
    (hu : u ≠ Finsupp.single 0 u.degree) : 0 < (lastVarIdx u).val := by
  by_contra hle
  rw [not_lt, Nat.le_zero] at hle
  have h0 : lastVarIdx u = 0 := Fin.ext hle
  have hsingle : u = Finsupp.single 0 (u 0) := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Finsupp.single_eq_of_ne hi]
      exact apply_eq_zero_of_lastVarIdx_lt (h0 ▸ Fin.pos_iff_ne_zero.mpr hi)
  have hd : u.degree = u 0 := by conv_lhs => rw [hsingle, Finsupp.degree_single]
  exact hu (hd ▸ hsingle)

private lemma ne_single_zero_and_lastVarIdx_cx {n : ℕ} {y : Fin (n + 1) →₀ ℕ}
    (m : Fin (n + 1)) (hm0 : 0 < m.val) (hpos : 0 < y m)
    (hgt : ∀ j : Fin (n + 1), m < j → y j = 0) :
    y ≠ Finsupp.single 0 y.degree ∧ lastVarIdx y = m := by
  have hm_ne0 : m ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr hm0)
  have hy_ne : y ≠ Finsupp.single 0 y.degree := fun h0 ↦ by
    have hm := DFunLike.congr_fun h0 m
    rw [Finsupp.single_eq_of_ne hm_ne0] at hm
    omega
  have hy_ne0 : y ≠ 0 := fun h0 ↦ by rw [h0] at hpos; simp at hpos
  exact ⟨hy_ne, le_antisymm (lastVarIdx_le_of_gt_eq_zero_cx hy_ne0 m hgt)
    (le_lastVarIdx_of_apply_pos hpos)⟩

private lemma finsuppSnoc_single_cx {N : ℕ} (a : Fin N) (c t : ℕ) :
    finsuppSnoc (Finsupp.single a c) t =
      Finsupp.single a.castSucc c + Finsupp.single (Fin.last N) t := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finsuppSnoc_last, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.castSucc_lt_last a).ne',
      Finsupp.single_eq_same, zero_add]
  · simp only [finsuppSnoc_castSucc, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, add_zero, Finsupp.single_apply,
      Fin.castSucc_inj]

private lemma finsuppSnoc_add_single_last_zero_cx {n : ℕ} (w₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    finsuppSnoc (w₀ + Finsupp.single (Fin.last n) t) 0 =
      finsuppSnoc w₀ 0 + Finsupp.single (Fin.last n).castSucc t := by
  rw [show (0 : ℕ) = 0 + 0 from rfl, finsuppSnoc_add, finsuppSnoc_single_cx,
    Finsupp.single_zero, add_zero]

private lemma snoc_shift_last_cx {n : ℕ} (w₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    toLex (finsuppSnoc w₀ t) ≤ toLex (finsuppSnoc (w₀ + Finsupp.single (Fin.last n) t) 0) ∧
      lexCost (finsuppSnoc w₀ t) (finsuppSnoc (w₀ + Finsupp.single (Fin.last n) t) 0) =
        Finsupp.single (Fin.last (n + 1)) t := by
  have h1 := lexPred_iterate_finsuppSnoc w₀ (le_refl t)
  have h2 := lexCost_finsuppSnoc_single_last w₀ (le_refl t)
  rw [Nat.sub_self] at h1 h2
  exact ⟨h1 ▸ toLex_le_lexPred_iterate _ t, h2⟩

private lemma choose_two_cast_rat_cx (m : ℕ) :
    ((m.choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.descFactorial_eq_factorial_mul_choose m 2)
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at h
  push_cast at h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.cast_sub hm] at h; push_cast at h; linarith

private lemma choose_three_cast_rat_cx (m : ℕ) :
    ((m.choose 3 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num
  · have h := congrArg (Nat.cast (R := ℚ)) (Nat.descFactorial_eq_factorial_mul_choose m 3)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
      show Nat.factorial 3 = 6 by decide] at h
    push_cast at h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith

private lemma partial_step_pred_cx {n : ℕ} (v : Fin (n + 1) →₀ ℕ) (m' m : Fin (n + 1))
    (hm' : m'.val + 1 = m.val) (hv : ∀ j : Fin (n + 1), m ≤ j → v j = 0)
    {k l : ℕ} (hl_pos : 1 ≤ l) (hlk : l ≤ k) :
    let start := v + Finsupp.single m k
    let y := v + Finsupp.single m' (l - 1) + Finsupp.single m (k - l + 1)
    let z := v + Finsupp.single m' l + Finsupp.single (Fin.last n) (k - l)
    y.degree = start.degree ∧ z.degree = start.degree ∧
      toLex start ≤ toLex y ∧ lexPred y = z ∧
      y ≠ Finsupp.single 0 y.degree ∧ lastVarIdx y = m ∧
      lexCost start y =
        Finsupp.single m (l - 1) +
          ∑ j ∈ Finset.Ioi m,
            Finsupp.single j
              (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val + 1) -
                Nat.choose ((k - l + 1) + (j.val - m.val) - 1) (j.val - m.val + 1)) ∧
      lexCost start z =
        Finsupp.single m l +
          ∑ j ∈ Finset.Ioi m,
            Finsupp.single j
              (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val + 1) -
                Nat.choose ((k - l + 1) + (j.val - m.val) - 1) (j.val - m.val + 1)) := by
  intro start y z
  have hm0 : 0 < m.val := by omega
  have hm'm : m' < m := Fin.lt_def.mpr (by omega)
  have hm'_eq : (⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ : Fin (n + 1)) = m' :=
    Fin.ext (by dsimp; omega)
  have hy_deg : y.degree = start.degree := by
    simp only [y, start, map_add, Finsupp.degree_single]; omega
  have hz_deg : z.degree = start.degree := by
    simp only [z, start, map_add, Finsupp.degree_single]; omega
  have hle_y : toLex start ≤ toLex y := by
    rcases eq_or_lt_of_le hl_pos with h1 | h2
    · have h0 : l - 1 = 0 := by omega
      have hk1 : k - l + 1 = k := by omega
      have heq : y = start := by simp only [y, start, h0, hk1, Finsupp.single_zero, add_zero]
      rw [heq]
    · refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨m', fun j hj ↦ ?_, ?_⟩)
      · simp only [ofLex_toLex, start, y, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hj.ne, Finsupp.single_eq_of_ne (lt_trans hj hm'm).ne, add_zero]
      · simp only [ofLex_toLex, start, y, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hm'm.ne]
        omega
  have hpred : lexPred y = z := by
    have hv' : ∀ j : Fin (n + 1), m ≤ j → (v + Finsupp.single m' (l - 1)) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply, hv j hj, Finsupp.single_eq_of_ne (lt_of_lt_of_le hm'm hj).ne',
        add_zero]
    have hp := lexPred_mul_pow (u₀ := v + Finsupp.single m' (l - 1)) hm0 hv'
      (a := k - l + 1) (by omega)
    rw [hm'_eq] at hp
    change lexPred y = _ at hp
    rw [hp]
    ext i
    simp only [z, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hy_pos : 0 < y m := by
    simp only [y, Finsupp.add_apply, hv m le_rfl, Finsupp.single_eq_of_ne hm'm.ne',
      Finsupp.single_eq_same]
    omega
  have hy_gt : ∀ j : Fin (n + 1), m < j → y j = 0 := fun j hj ↦ by
    simp only [y, Finsupp.add_apply, hv j hj.le,
      Finsupp.single_eq_of_ne (lt_trans hm'm hj).ne', Finsupp.single_eq_of_ne hj.ne', add_zero]
  obtain ⟨hy_ne, hlv_y⟩ := ne_single_zero_and_lastVarIdx_cx m hm0 hy_pos hy_gt
  have hcost_y : lexCost start y =
      Finsupp.single m (l - 1) +
        ∑ j ∈ Finset.Ioi m,
          Finsupp.single j
            (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val + 1) -
              Nat.choose ((k - l + 1) + (j.val - m.val) - 1) (j.val - m.val + 1)) := by
    have hp := prop_partial v hm0 hv (k := k) (l := l - 1) (by omega)
    rw [hm'_eq, show k - (l - 1) = k - l + 1 by omega] at hp
    exact hp
  have hcost_z : lexCost start z =
      Finsupp.single m l +
        ∑ j ∈ Finset.Ioi m,
          Finsupp.single j
            (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val + 1) -
              Nat.choose ((k - l + 1) + (j.val - m.val) - 1) (j.val - m.val + 1)) := by
    have hyz_lex : toLex y ≤ toLex z := hpred ▸ (lt_lexPred hy_ne).le
    rw [lexCost_add_of_le hy_deg.symm (hy_deg.trans hz_deg.symm) hle_y hyz_lex, hcost_y,
      ← hpred, lexCost_lexPred hy_ne, hlv_y, add_right_comm, ← Finsupp.single_add,
      show l - 1 + 1 = l by omega]
  exact ⟨hy_deg, hz_deg, hle_y, hpred, hy_ne, hlv_y, hcost_y, hcost_z⟩

/-! ### 1. Formulas in `S_2`, `S_3`, `S_4` and `x_1^a`-invariance -/

private lemma gapsFinset_two_vars_empty (u : Fin 2 →₀ ℕ) : gapsFinset u = ∅ := by
  ext v
  simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset, notMem_empty,
    iff_false]
  rintro ⟨⟨hv_deg, hv_lex⟩, hnot⟩
  have hv0 : u 0 ≤ v 0 := by
    rcases eq_or_lt_of_le hv_lex with heq | hlt
    · rw [ofLex.injective heq]
    · obtain ⟨i, hi_eq, hi_lt⟩ := Finsupp.Lex.lt_iff.mp hlt
      simp only [ofLex_toLex] at hi_eq hi_lt
      fin_cases i
      · exact hi_lt.le
      · have h0 := hi_eq 0 (by decide)
        have hdu := degree_eq_sum_univ_cx u
        have hdv := degree_eq_sum_univ_cx v
        rw [Fin.sum_univ_two] at hdu hdv
        omega
  refine hnot ⟨hv_deg, fun i ↦ ?_⟩
  fin_cases i <;> dsimp only
  · simpa [prefixSum_apply, show Iic (0 : Fin 2) = {0} from by decide] using hv0
  · simp [prefixSum_apply, show Iic (1 : Fin 2) = univ from by decide,
      ← degree_eq_sum_univ_cx, hv_deg]

/-- Every monomial in two variables `S_2` is a Gotzmann monomial over any field `K`. -/
theorem isGotzmannMonomial_two_vars (K : Type*) [Field K] (u : Fin 2 →₀ ℕ) :
    IsGotzmannMonomial K u := by
  rw [isGotzmannMonomial_iff_exists_lexCost]
  refine ⟨u, rfl, le_rfl, ?_⟩
  rw [mgMonomial_def, gapsFinset_two_vars_empty, maxgenExp_empty, lexCost_self]

/-- Every monomial in two variables `S_2` has Gotzmann threshold `0`. -/
theorem gotzmannThreshold_two_vars (u : Fin 2 →₀ ℕ) : gotzmannThreshold u = 0 :=
  (isGotzmannMonomial_iff_gotzmannThreshold_eq_zero ℚ u).mp (isGotzmannMonomial_two_vars ℚ u)

/-- The linear monomial `x_2` (`Finsupp.single 1 1`) is a Gotzmann monomial in every
polynomial ring with at least two variables. -/
theorem isGotzmannMonomial_single_one_one (K : Type*) [Field K] (n : ℕ) :
    IsGotzmannMonomial K (Finsupp.single (1 : Fin (n + 2)) 1) := by
  let u : Fin (n + 2) →₀ ℕ := Finsupp.single 1 1
  have h01_lt : (0 : Fin (n + 2)) < 1 := Nat.zero_lt_one
  have h01_ne : (0 : Fin (n + 2)) ≠ 1 := Fin.ne_of_lt h01_lt
  rw [isGotzmannMonomial_iff_exists_lexCost]
  refine ⟨u, rfl, le_rfl, ?_⟩
  have hgap : gapsFinset u = ∅ := by
    ext v
    simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset, notMem_empty,
      iff_false]
    rintro ⟨⟨hv_deg, hv_lex⟩, hnot⟩
    have hv_sum : 1 ≤ v 0 + v 1 := by
      by_contra hlt
      have hv0 : v 0 = 0 := by omega
      have hv1 : v 1 = 0 := by omega
      refine hv_lex.not_gt (Finsupp.Lex.lt_iff.mpr ⟨1, fun j hj ↦ ?_, ?_⟩)
      · have hj_val : j.val < (1 : Fin (n + 2)).val := hj
        rw [Fin.val_one] at hj_val
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj_val)
        subst hj0; simp [u, hv0, h01_ne]
      · simp [u, hv1]
    refine hnot ⟨hv_deg, fun i ↦ ?_⟩
    rw [show u = Finsupp.single (1 : Fin (n + 2)) 1 from rfl, prefixSum_single]
    split_ifs with h1i
    · have hsub : ({0, 1} : Finset (Fin (n + 2))) ⊆ Iic i := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact mem_Iic.mpr (Fin.zero_le i)
        · exact mem_Iic.mpr h1i
      have hle := sum_le_sum_of_subset (f := fun j ↦ v j) hsub
      rw [sum_pair h01_ne] at hle
      change 1 ≤ ∑ j ∈ Iic i, v j
      omega
    · exact Nat.zero_le _
  rw [mgMonomial_def, hgap, maxgenExp_empty, lexCost_self]

/-- The linear monomial `x_2` (`Finsupp.single 1 1`) has Gotzmann threshold `0` in `n + 2`
variables. -/
theorem gotzmannThreshold_single_one_one (n : ℕ) :
    gotzmannThreshold (Finsupp.single (1 : Fin (n + 2)) 1) = 0 :=
  (isGotzmannMonomial_iff_gotzmannThreshold_eq_zero ℚ _).mp
    (isGotzmannMonomial_single_one_one ℚ n)

private lemma add_single_zero_ge {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} {a : ℕ}
    (hlex : toLex (u + Finsupp.single 0 a) ≤ toLex v) : a ≤ v 0 := by
  rcases eq_or_lt_of_le hlex with heq | hlt
  · rw [← ofLex.injective heq, Finsupp.add_apply, Finsupp.single_eq_same]
    exact Nat.le_add_left _ _
  · obtain ⟨i, hi_eq, hi_lt⟩ := Finsupp.Lex.lt_iff.mp hlt
    simp only [ofLex_toLex] at hi_eq hi_lt
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi_lt; omega
    · rw [← hi_eq 0 (Fin.pos_iff_ne_zero.mpr hi0), Finsupp.add_apply, Finsupp.single_eq_same]
      exact Nat.le_add_left _ _

private lemma lexUpperSeg_add_single_zero {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    lexUpperSeg (u + Finsupp.single 0 a) =
      (lexUpperSeg u).image (fun w ↦ w + Finsupp.single 0 a) := by
  let s := Finsupp.single (0 : Fin (n + 1)) a
  ext v
  simp only [mem_lexUpperSeg, mem_image]
  constructor
  · rintro ⟨hv_deg, hv_lex⟩
    have ha : a ≤ v 0 := add_single_zero_ge hv_lex
    let w := v - s
    have hws : w + s = v := Finsupp.ext fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · simp [w, s]; omega
      · simp [w, s, hi]
    refine ⟨w, ⟨?_, ?_⟩, hws⟩
    · have hd := congrArg Finsupp.degree hws
      rw [map_add, Finsupp.degree_single] at hd hv_deg
      omega
    · rwa [← toLex_add_right_le_iff u w s, hws]
  · rintro ⟨w, ⟨hw_deg, hw_lex⟩, rfl⟩
    exact ⟨by simp [hw_deg], (toLex_add_right_le_iff u w s).mpr hw_lex⟩

private lemma mem_borelExpFinset_add_single_zero_iff {n : ℕ} (u w : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    w + Finsupp.single 0 a ∈ borelExpFinset (u + Finsupp.single 0 a) ↔ w ∈ borelExpFinset u := by
  simp only [mem_borelExpFinset, map_add, Finsupp.degree_single, Nat.add_right_cancel_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i; simp only [prefixSum_add, Finsupp.add_apply] at hi; omega
  · simp only [prefixSum_add, Finsupp.add_apply]; exact Nat.add_le_add_right (h i) _

private lemma gapsFinset_add_single_zero {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    gapsFinset (u + Finsupp.single 0 a) =
      (gapsFinset u).image (fun w ↦ w + Finsupp.single 0 a) := by
  ext v
  simp only [gapsFinset_def, mem_sdiff, mem_image, lexUpperSeg_add_single_zero]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hnot⟩
    exact ⟨w, ⟨hw, fun h ↦ hnot ((mem_borelExpFinset_add_single_zero_iff u w a).mpr h)⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hnot⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, fun h ↦ hnot ((mem_borelExpFinset_add_single_zero_iff u w a).mp h)⟩

private lemma lastVarIdx_add_single_zero_of_pos {n : ℕ} {w : Fin (n + 1) →₀ ℕ} (a : ℕ)
    (hw : 0 < (lastVarIdx w).val) :
    lastVarIdx (w + Finsupp.single 0 a) = lastVarIdx w := by
  have hw_ne0 : w ≠ 0 := fun h0 ↦ by rw [h0, lastVarIdx_zero] at hw; simp at hw
  have hpos := apply_lastVarIdx_pos hw_ne0
  have hws_ne0 : w + Finsupp.single 0 a ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 (lastVarIdx w)
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h; omega
  refine le_antisymm (lastVarIdx_le_of_gt_eq_zero_cx hws_ne0 (lastVarIdx w) fun j hj ↦ ?_)
    (le_lastVarIdx_of_apply_pos (by simp only [Finsupp.add_apply]; omega))
  have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hj)
  rw [Finsupp.add_apply, apply_eq_zero_of_lastVarIdx_lt hj, Finsupp.single_eq_of_ne hj0,
    add_zero]

private lemma lexPred_add_single_zero {n : ℕ} (w : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    lexPred (w + Finsupp.single 0 a) = lexPred w + Finsupp.single 0 a := by
  let s := Finsupp.single (0 : Fin (n + 1)) a
  by_cases hw : w = Finsupp.single 0 w.degree
  · have hws : w + s = Finsupp.single 0 (w + s).degree := by
      conv_lhs => rw [hw, show s = Finsupp.single 0 a from rfl, ← Finsupp.single_add]
      rw [map_add, Finsupp.degree_single, hw, Finsupp.degree_single]
    conv_lhs => rw [hws, lexPred_single_zero]
    conv_rhs => rw [hw, lexPred_single_zero, ← hw]
    exact hws.symm
  · have hw_pos : 0 < (lastVarIdx w).val := lastVarIdx_val_pos_of_ne_single_zero_cx hw
    have hlv : lastVarIdx (w + s) = lastVarIdx w := lastVarIdx_add_single_zero_of_pos a hw_pos
    have hws_pos : 0 < (lastVarIdx (w + s)).val := hlv.symm ▸ hw_pos
    rw [lexPred_eq hws_pos, lexPred_eq hw_pos]
    dsimp only
    have hm_eq : (⟨(lastVarIdx (w + s)).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx (w + s)).isLt⟩ : Fin (n + 1)) =
        ⟨(lastVarIdx w).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx w).isLt⟩ :=
      Fin.ext (by simp [hlv])
    have hm_ne0 : lastVarIdx w ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr hw_pos)
    have hval : (w + s) (lastVarIdx (w + s)) = w (lastVarIdx w) := by
      rw [hlv, Finsupp.add_apply]; simp [s, hm_ne0]
    rw [hm_eq, hval, hlv]
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, s]
    rcases eq_or_ne i (lastVarIdx w) with rfl | him
    · simp only [Finsupp.single_eq_of_ne hm_ne0, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.single_eq_of_ne him, Nat.sub_zero]; omega

private lemma lexPred_iterate_add_single_zero {n : ℕ} (k : ℕ) (w : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    lexPred^[k] (w + Finsupp.single 0 a) = lexPred^[k] w + Finsupp.single 0 a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lexPred_add_single_zero, Function.iterate_succ_apply']

private lemma lexInterval_add_single_zero {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    lexInterval (u + Finsupp.single 0 a) (v + Finsupp.single 0 a) =
      (lexInterval u v).image (fun w ↦ w + Finsupp.single 0 a) := by
  let s := Finsupp.single (0 : Fin (n + 1)) a
  ext z
  simp only [mem_lexInterval, mem_image]
  constructor
  · rintro ⟨hz_deg, hz1, hz2⟩
    have ha : a ≤ z 0 := add_single_zero_ge hz1
    let w := z - s
    have hws : w + s = z := Finsupp.ext fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · simp [w, s]; omega
      · simp [w, s, hi]
    refine ⟨w, ⟨?_, ?_, ?_⟩, hws⟩
    · have hd := congrArg Finsupp.degree hws
      rw [map_add, Finsupp.degree_single] at hd hz_deg
      omega
    · rwa [← toLex_add_right_le_iff u w s, hws]
    · rwa [← toLex_add_right_lt_iff w v s, hws]
  · rintro ⟨w, ⟨hw_deg, hw1, hw2⟩, rfl⟩
    exact ⟨by simp [hw_deg], (toLex_add_right_le_iff u w s).mpr hw1,
      (toLex_add_right_lt_iff w v s).mpr hw2⟩

/-- Multiplying a monomial by `x_1^a` does not change its maxgen monomial `mgMonomial`. -/
theorem mgMonomial_add_single_zero {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    mgMonomial (u + Finsupp.single 0 a) = mgMonomial u := by
  rw [mgMonomial_def, gapsFinset_add_single_zero, maxgenExp_def,
    sum_image (fun _ _ _ _ h ↦ add_right_cancel h), mgMonomial_def, maxgenExp_def]
  refine sum_congr rfl fun w hw ↦ ?_
  have hw_gap := mem_sdiff.mp (gapsFinset_def u ▸ hw)
  have hw_deg : w.degree = u.degree := (mem_lexUpperSeg.mp hw_gap.1).1
  have hw_ne : w ≠ Finsupp.single 0 w.degree := fun h0 ↦ by
    apply hw_gap.2
    rw [mem_borelExpFinset]
    refine ⟨hw_deg, fun i ↦ ?_⟩
    rw [h0, hw_deg, prefixSum_single, ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.zero_le i) h),
      prefixSum_apply, degree_eq_sum_univ_cx]
    exact sum_le_sum_of_subset (subset_univ (Iic i))
  rw [lastVarIdx_add_single_zero_of_pos a (lastVarIdx_val_pos_of_ne_single_zero_cx hw_ne)]

/-- Multiplying a monomial by `x_1^a` does not change its `mcMonomial`. -/
theorem mcMonomial_add_single_zero {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    mcMonomial (u + Finsupp.single 0 a) = mcMonomial u := by
  have hcard : #(gapsFinset (u + Finsupp.single 0 a)) = #(gapsFinset u) := by
    rw [gapsFinset_add_single_zero, card_image_of_injective _ (add_left_injective _)]
  have htilde : tildeMonomial (u + Finsupp.single 0 a) =
      tildeMonomial u + Finsupp.single 0 a := by
    rw [tildeMonomial_def, tildeMonomial_def, hcard, lexPred_iterate_add_single_zero]
  rw [mcMonomial_def, htilde, lexCost_def, lexInterval_add_single_zero, maxgenExp_def,
    sum_image (fun _ _ _ _ h ↦ add_right_cancel h), mcMonomial_def, lexCost_def, maxgenExp_def]
  refine sum_congr rfl fun w hw ↦ ?_
  obtain ⟨hw_deg, _, hw2⟩ := mem_lexInterval.mp hw
  have hw_ne := ne_single_zero_of_toLex_lt_cx
    ((degree_tildeMonomial u).trans hw_deg.symm) hw2
  rw [lastVarIdx_add_single_zero_of_pos a (lastVarIdx_val_pos_of_ne_single_zero_cx hw_ne)]

/-- Multiplying a monomial by `x_1^a` preserves the Gotzmann property over every field `K`. -/
theorem isGotzmannMonomial_add_single_zero_iff (K : Type*) [Field K] {n : ℕ}
    (u : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    IsGotzmannMonomial K (u + Finsupp.single 0 a) ↔ IsGotzmannMonomial K u := by
  rw [isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial,
    isGotzmannMonomial_iff_mgMonomial_eq_mcMonomial,
    mgMonomial_add_single_zero, mcMonomial_add_single_zero]

/-- Multiplying a monomial by `x_1^a` leaves its Gotzmann threshold invariant. -/
theorem gotzmannThreshold_add_single_zero {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (a : ℕ) :
    gotzmannThreshold (u + Finsupp.single 0 a) = gotzmannThreshold u := by
  symm
  refine gotzmannThreshold_eq_of_iff ℚ fun s ↦ ?_
  rw [add_right_comm, isGotzmannMonomial_add_single_zero_iff,
    isGotzmannMonomial_add_single_last_iff_le]

private lemma threshold_snoc_zero_of_wTarget_zero {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ}
    (hw0 : wTarget u₀ 0 = 0) :
    gotzmannThreshold (finsuppSnoc u₀ 0) = fFun u₀ 0 := by
  have hz_self : finsuppSnoc u₀ 0 ∈ zCand u₀ 0 := by
    refine mem_zCand.mpr ⟨rfl, le_rfl, ?_⟩
    rw [lexCost_self, hw0]; ext i; simp [finsuppInit_apply]
  have hz_min : zMin u₀ 0 = finsuppSnoc u₀ 0 :=
    (eq_zMin_of_mem_of_le hz_self fun w hw ↦ (mem_zCand.mp hw).2.1).symm
  have hz_ex : zExists u₀ 0 := zExists_def u₀ 0 |>.mpr ⟨finsuppSnoc u₀ 0, hz_self⟩
  have hh0 : hFun u₀ 0 = 0 := by rw [hFun_def, hz_min, lexCost_self]; simp
  have hk0 : kFun u₀ 0 = 0 := by rw [kFun_def, hz_min, finsuppSnoc_last]
  have hq := threshold_snoc_zero_eq_of_zExists hz_ex
  rw [hh0, hk0] at hq
  simp only [Nat.cast_zero, sub_zero] at hq
  exact Nat.cast_injective hq

/-- Gotzmann threshold in three variables: `τ_3(x_1^a x_2^b) = \binom{b}{2}`. -/
theorem gotzmannThreshold_three_vars (a b : ℕ) :
    gotzmannThreshold (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b) = Nat.choose b 2 := by
  rw [add_comm, gotzmannThreshold_add_single_zero]
  let u₀ : Fin 2 →₀ ℕ := Finsupp.single 1 b
  have hu : finsuppSnoc u₀ 0 = Finsupp.single (1 : Fin 3) b := by
    rw [finsuppSnoc_single_cx, Finsupp.single_zero, add_zero]; rfl
  have hw0 : wTarget u₀ 0 = 0 := by
    rw [wTarget_eq_sigma_iterate, Function.iterate_zero, id, mgMonomial_def,
      gapsFinset_two_vars_empty, maxgenExp_empty]
  rw [← hu, threshold_snoc_zero_of_wTarget_zero hw0, example_fFun_x2 b 0]

/-- In three variables, `τ_3(x_2^d) = \binom{d}{2}`. -/
theorem gotzmannThreshold_three_vars_single_one (d : ℕ) :
    gotzmannThreshold (Finsupp.single (1 : Fin 3) d) = Nat.choose d 2 := by
  simpa using gotzmannThreshold_three_vars 0 d

private lemma choose_two_sub_succ_rat (c f₂ : ℕ) (hf₂ : 1 ≤ f₂) :
    (((c + f₂).choose 2 - (c + 1).choose 2 : ℕ) : ℚ) =
      ((f₂ : ℚ) * ((f₂ : ℚ) - 1)) / 2 + (c : ℚ) * (f₂ : ℚ) - (c : ℚ) := by
  have hle : (c + 1).choose 2 ≤ (c + f₂).choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [Nat.cast_sub hle, choose_two_cast_rat_cx, choose_two_cast_rat_cx]
  push_cast; ring

/-- Gotzmann threshold in four variables (`\eqref{eq tau4}`): exact formula for
`τ_4(x_1^a x_2^b x_3^c)`. -/
theorem gotzmannThreshold_four_vars (a b c : ℕ) :
    (gotzmannThreshold (Finsupp.single (0 : Fin 4) a + Finsupp.single 1 b +
        Finsupp.single 2 c) : ℚ) =
      (Nat.choose (Nat.choose b 2) 2 : ℚ) + ((b : ℚ) + 4) / 3 * (Nat.choose b 2 : ℚ) +
        (b + 1) * (Nat.choose (c + 1) 2 : ℚ) + (Nat.choose (c + 1) 3 : ℚ) - c := by
  have hreorder : Finsupp.single (0 : Fin 4) a + Finsupp.single 1 b + Finsupp.single 2 c =
      (Finsupp.single (1 : Fin 4) b + Finsupp.single 2 c) + Finsupp.single 0 a := by abel
  rw [hreorder, gotzmannThreshold_add_single_zero]
  let u₀ : Fin 3 →₀ ℕ := Finsupp.single 1 b + Finsupp.single 2 c
  have hu_snoc : finsuppSnoc u₀ 0 = Finsupp.single (1 : Fin 4) b + Finsupp.single 2 c := by
    rw [show (0 : ℕ) = 0 + 0 from rfl, finsuppSnoc_add, finsuppSnoc_single_cx,
      finsuppSnoc_single_cx]
    simp
  have hwTarget_eq : ∀ t : ℕ, wTarget u₀ t = Finsupp.single (2 : Fin 3) (Nat.choose b 2) := by
    intro t
    rw [wTarget_def, target_def, example_mg4_x2_x3_x4 b c t]
    ext j; fin_cases j <;> simp [finsuppInit_apply]
  rcases Nat.eq_zero_or_pos (Nat.choose b 2) with hb0 | hb_pos
  · have hw0 : wTarget u₀ 0 = 0 := by rw [hwTarget_eq 0, hb0, Finsupp.single_zero]
    rw [← hu_snoc, threshold_snoc_zero_of_wTarget_zero hw0, example_fFun_x2_x3_x4 b c 0, hb0,
      Nat.choose_eq_zero_of_lt (by decide : 0 < 2)]
    simp only [Nat.cast_zero]; ring
  · set f₂ := Nat.choose b 2
    let u : Fin 4 →₀ ℕ := finsuppSnoc u₀ f₂
    let v₁ : Fin 4 →₀ ℕ := Finsupp.single 1 b + Finsupp.single 2 (c + f₂)
    let y : Fin 4 →₀ ℕ := Finsupp.single 1 (b + f₂ - 1) + Finsupp.single 2 (c + 1)
    let z : Fin 4 →₀ ℕ := Finsupp.single 1 (b + f₂) + Finsupp.single 3 c
    have hv₁_eq : finsuppSnoc (u₀ + Finsupp.single (Fin.last 2) f₂) 0 = v₁ := by
      rw [finsuppSnoc_add_single_last_zero_cx, hu_snoc]
      change Finsupp.single (1 : Fin 4) b + Finsupp.single 2 c + Finsupp.single 2 f₂ = v₁
      rw [add_assoc, ← Finsupp.single_add]
    obtain ⟨huv₁_lex, hcost_uv₁⟩ := snoc_shift_last_cx u₀ f₂
    rw [hv₁_eq] at huv₁_lex hcost_uv₁
    obtain ⟨hy_deg, hz_deg, hv₁y_lex, hpred_y, hy_ne, hlv_y, _, hv₁z_cost⟩ :=
      partial_step_pred_cx (Finsupp.single (1 : Fin 4) b) 1 2 rfl
        (fun j hj ↦ by fin_cases j <;> simp_all) (k := c + f₂) (l := f₂) hb_pos (by omega)
    have hy_eq : Finsupp.single (1 : Fin 4) b + Finsupp.single 1 (f₂ - 1) +
        Finsupp.single 2 (c + f₂ - f₂ + 1) = y := by
      rw [← Finsupp.single_add, show b + (f₂ - 1) = b + f₂ - 1 by omega,
        show c + f₂ - f₂ + 1 = c + 1 by omega]
    have hz_eq : Finsupp.single (1 : Fin 4) b + Finsupp.single 1 f₂ +
        Finsupp.single (Fin.last 3) (c + f₂ - f₂) = z := by
      rw [← Finsupp.single_add, Nat.add_sub_cancel]; rfl
    rw [hy_eq] at hy_deg hv₁y_lex hpred_y hy_ne hlv_y
    rw [hz_eq] at hz_deg hpred_y hv₁z_cost
    have hdeg_u : u.degree = b + c + f₂ := by
      simp [u, u₀, degree_snoc, map_add, Finsupp.degree_single]; omega
    have hdeg_v₁ : v₁.degree = b + c + f₂ := by
      simp [v₁, map_add, Finsupp.degree_single]; omega
    have hdeg_y : y.degree = b + c + f₂ := hy_deg.trans hdeg_v₁
    have hdeg_z : z.degree = b + c + f₂ := hz_deg.trans hdeg_v₁
    have hcost_uz : lexCost u z =
        Finsupp.single 2 f₂ +
          Finsupp.single 3 (f₂ + ((c + f₂).choose 2 - (c + 1).choose 2)) := by
      have hyz_lex : toLex y ≤ toLex z := hpred_y ▸ (lt_lexPred hy_ne).le
      rw [lexCost_add_of_le (hdeg_u.trans hdeg_v₁.symm) (hdeg_v₁.trans hdeg_z.symm) huv₁_lex
          (le_trans hv₁y_lex hyz_lex), hcost_uv₁, hv₁z_cost,
        show Finset.Ioi (2 : Fin 4) = {3} from by decide, sum_singleton,
        show (3 : Fin 4).val = 3 from rfl, show (2 : Fin 4).val = 2 from rfl]
      ext i; fin_cases i <;> simp
    have hw_pred : finsuppInit (lexCost u (lexPred y)) = wTarget u₀ f₂ := by
      rw [hpred_y, hcost_uz, hwTarget_eq f₂]
      ext i; fin_cases i <;> simp [finsuppInit_apply]
    have hzMin := eq_zMin_of_pred_step (hdeg_y.trans hdeg_u.symm)
      (le_trans huv₁_lex hv₁y_lex) (by rw [hlv_y]; decide) hy_ne hw_pred
    rw [hpred_y] at hzMin
    have hk : kFun u₀ f₂ = c := by rw [kFun_def, hzMin.2]; simp [z]
    have hh : hFun u₀ f₂ = f₂ + ((c + f₂).choose 2 - (c + 1).choose 2) := by
      rw [hFun_def, hzMin.2]; change lexCost u z 3 = _; rw [hcost_uz]; simp
    have hq := threshold_snoc_zero_eq_of_zExists hzMin.1
    rw [hu_snoc, hk, hh, example_fFun_x2_x3_x4 b c f₂] at hq
    have hcast_h : ((f₂ + ((c + f₂).choose 2 - (c + 1).choose 2) : ℕ) : ℚ) =
        (f₂ : ℚ) + ((f₂ : ℚ) * ((f₂ : ℚ) - 1)) / 2 + (c : ℚ) * (f₂ : ℚ) - (c : ℚ) := by
      rw [Nat.cast_add, choose_two_sub_succ_rat c f₂ hb_pos]; ring
    rw [hq, hcast_h]
    change _ = (Nat.choose f₂ 2 : ℚ) + ((b : ℚ) + 4) / 3 * (f₂ : ℚ) +
      (b + 1) * (Nat.choose (c + 1) 2 : ℚ) + (Nat.choose (c + 1) 3 : ℚ) - c
    rw [choose_two_cast_rat_cx f₂]; ring

/-- Gotzmann threshold of `x_2^d` in four variables (`ℚ`-valued formula). -/
theorem gotzmannThreshold_four_vars_single_one (d : ℕ) :
    (gotzmannThreshold (Finsupp.single (1 : Fin 4) d) : ℚ) =
      (Nat.choose (Nat.choose d 2) 2 : ℚ) + ((d : ℚ) + 4) / 3 * (Nat.choose d 2 : ℚ) := by
  have h := gotzmannThreshold_four_vars 0 d 0
  simp only [Finsupp.single_zero, zero_add, add_zero, Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
    Nat.choose_eq_zero_of_lt (by decide : 1 < 3), Nat.cast_zero, mul_zero, sub_zero] at h
  exact h

/-- Gotzmann threshold of `x_2^d` in four variables (`ℕ`-valued binomial formula). -/
theorem gotzmannThreshold_four_vars_single_one_nat (d : ℕ) :
    gotzmannThreshold (Finsupp.single (1 : Fin 4) d) =
      Nat.choose (Nat.choose d 2) 2 + Nat.choose (d + 1) 3 + Nat.choose d 2 := by
  have hq := gotzmannThreshold_four_vars_single_one d
  have h2 := choose_two_cast_rat_cx d
  have h3 := choose_three_cast_rat_cx (d + 1)
  push_cast at h3
  have hlin : ((d : ℚ) + 4) / 3 * (Nat.choose d 2 : ℚ) =
      (Nat.choose (d + 1) 3 : ℚ) + (Nat.choose d 2 : ℚ) := by
    rw [h3, h2]; ring
  rw [hlin, ← add_assoc] at hq
  exact Nat.cast_injective (by push_cast; exact hq)

/-! ### 2. Lovász sum and `mg_n(x_2^d)` -/

private lemma lovasz_sum_aux : ∀ m d : ℕ,
    ∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m - k - 1) m = Nat.choose (d + m) (m + 2) := by
  intro m
  induction m with
  | zero =>
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have ih' : ∑ k ∈ Finset.Ico 1 d, k = d.choose 2 := by simpa using ih
        rw [Finset.sum_Ico_succ_top hd]
        simp only [Nat.choose_zero_right, mul_one]
        rw [ih', Nat.choose_succ_succ d 1, Nat.choose_one_right, add_comm]
  | succ m ihm =>
    intro d
    induction d with
    | zero => simp [Nat.choose_eq_zero_of_lt]
    | succ d ihd =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp only [Finset.Ico_self, sum_empty]
        exact (Nat.choose_eq_zero_of_lt (by omega)).symm
      · have hsplit : ∑ k ∈ Finset.Ico 1 (d + 1),
            k * Nat.choose (d + 1 + (m + 1) - k - 1) (m + 1) =
            (∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m + 1 - k) (m + 1)) + d := by
          rw [Finset.sum_Ico_succ_top hd,
            show d + 1 + (m + 1) - d - 1 = m + 1 by omega, Nat.choose_self, mul_one]
          congr 1
          exact sum_congr rfl fun k _ ↦ by congr 2; omega
        have hpas : ∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m + 1 - k) (m + 1) =
            (∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m - k) (m + 1)) +
              ∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m - k) m := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          have hk_lt : k < d := (mem_Ico.mp hk).2
          rw [show d + m + 1 - k = (d + m - k) + 1 by omega, Nat.choose_succ_succ,
            Nat.succ_eq_add_one, add_comm ((d + m - k).choose m), mul_add]
        have h1 : (∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m - k) (m + 1)) =
            Nat.choose (d + m + 1) (m + 3) := by
          rw [show d + m + 1 = d + (m + 1) by omega, show m + 3 = m + 1 + 2 by omega, ← ihd]
          exact sum_congr rfl fun k hk ↦ by
            have hk_lt : k < d := (mem_Ico.mp hk).2; congr 2; omega
        have h2 : (∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + m - k) m) + d =
            Nat.choose (d + m + 1) (m + 2) := by
          have := ihm (d + 1)
          rw [Finset.sum_Ico_succ_top hd, show d + 1 + m - d - 1 = m by omega,
            Nat.choose_self, mul_one] at this
          rw [show d + m + 1 = d + 1 + m by omega, ← this]
          congr 1
          exact sum_congr rfl fun k hk ↦ by
            have hk_lt : k < d := (mem_Ico.mp hk).2; congr 2; omega
        rw [hsplit, hpas, add_assoc, h1, h2,
          show d + 1 + (m + 1) = (d + m + 1) + 1 by omega,
          Nat.choose_succ_succ (d + m + 1) (m + 2), add_comm (Nat.choose (d + m + 1) (m + 2))]

/-- Lovász binomial summation identity (`\sum_{k=1}^{d-1} k \binom{d+n-k-4}{n-3} =
\binom{d+n-3}{n-1}`). -/
theorem lovasz_sum {n d : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Ico 1 d, k * Nat.choose (d + n - k - 4) (n - 3) =
      Nat.choose (d + n - 3) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := lovasz_sum_aux m d
  simp only [Nat.add_sub_cancel]
  rw [show m + 3 - 1 = m + 2 by omega, show d + (m + 3) - 3 = d + m by omega, ← h]
  exact sum_congr rfl fun k hk ↦ by
    have hk_lt : k < d := (mem_Ico.mp hk).2; congr 2; omega

private lemma card_borelExpFinset_single_one_fin (M m : ℕ) :
    #(borelExpFinset (Finsupp.single (1 : Fin (M + 2)) m)) = m + 1 := by
  let imgFun : ℕ → Fin (M + 2) →₀ ℕ := fun a ↦ Finsupp.single 0 a + Finsupp.single 1 (m - a)
  have h01_lt : (0 : Fin (M + 2)) < 1 := Nat.zero_lt_one
  have h01_ne : (0 : Fin (M + 2)) ≠ 1 := Fin.ne_of_lt h01_lt
  have hIic1 : Iic (1 : Fin (M + 2)) = {0, 1} := by
    ext j
    simp only [mem_Iic, mem_insert, mem_singleton]
    have h1v : (1 : Fin (M + 2)).val = 1 := Fin.val_one (M + 1)
    constructor
    · intro hj
      have hjv : j.val ≤ 1 := h1v ▸ Fin.le_def.mp hj
      rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
      · exact Or.inl (Fin.ext hj0)
      · exact Or.inr (Fin.ext (by rw [h1v]; omega))
    · rintro (rfl | rfl)
      · exact Fin.zero_le 1
      · exact le_rfl
  have himg : borelExpFinset (Finsupp.single (1 : Fin (M + 2)) m) =
      (Finset.range (m + 1)).image imgFun := by
    ext v
    simp only [mem_borelExpFinset, mem_image, mem_range]
    constructor
    · rintro ⟨hv_deg, hv_ps⟩
      rw [Finsupp.degree_single] at hv_deg
      have h1 := hv_ps 1
      rw [prefixSum_single, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, prefixSum_apply, hIic1,
        sum_pair h01_ne] at h1
      have hv_sum : v 0 + (v 1 + ∑ k : Fin M, v k.succ.succ) = m := by
        have hs : (∑ j : Fin (M + 2), v j) = v 0 + (v 1 + ∑ k : Fin M, v k.succ.succ) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; rfl
        rw [← hs, ← degree_eq_sum_univ_cx, hv_deg]
      have hrest0 : ∑ k : Fin M, v k.succ.succ = 0 := by omega
      have hrest : ∀ k : Fin M, v k.succ.succ = 0 := fun k ↦
        sum_eq_zero_iff.mp hrest0 k (mem_univ k)
      refine ⟨v 0, by omega, ?_⟩
      ext j
      refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun l ↦ ?_) k) j
      · simp [imgFun, h01_ne]
      · change imgFun (v 0) 1 = v 1; simp [imgFun, h01_ne.symm]; omega
      · have hne0 : l.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have hne1 : l.succ.succ ≠ 1 := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_one] at hv
          simp [Fin.val_succ] at hv
        change imgFun (v 0) l.succ.succ = v l.succ.succ
        simp [imgFun, hne0, hne1, hrest l]
    · rintro ⟨a, ha, rfl⟩
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp ha
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [imgFun, map_add, Finsupp.degree_single]; omega
      · rw [prefixSum_single]
        split_ifs with h1i
        · have hsub : ({0, 1} : Finset (Fin (M + 2))) ⊆ Iic i := by
            intro j hj
            simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact mem_Iic.mpr (Fin.zero_le i)
            · exact mem_Iic.mpr h1i
          have hle := sum_le_sum_of_subset (f := fun j ↦ imgFun a j) hsub
          rw [sum_pair h01_ne] at hle
          have h01 : imgFun a 0 + imgFun a 1 = m := by
            simp only [imgFun, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne h01_ne.symm, Finsupp.single_eq_of_ne h01_ne, add_zero,
              zero_add]
            omega
          exact h01 ▸ hle
        · exact Nat.zero_le _
  have hinj : Function.Injective imgFun := fun a₁ a₂ heq ↦ by
    simpa [imgFun, h01_ne] using DFunLike.congr_fun heq 0
  rw [himg, card_image_of_injective _ hinj, card_range]

private lemma mgMonomial_zero_cx (n : ℕ) : mgMonomial (0 : Fin (n + 1) →₀ ℕ) = 0 := by
  have hgap : gapsFinset (0 : Fin (n + 1) →₀ ℕ) = ∅ := by
    ext v
    simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset, notMem_empty,
      iff_false]
    rintro ⟨⟨hv_deg, _⟩, hnot⟩
    rw [map_zero, Finsupp.degree_eq_zero_iff] at hv_deg
    subst hv_deg
    exact hnot ⟨rfl, le_rfl⟩
  rw [mgMonomial_def, hgap, maxgenExp_empty]

/-- Explicit maxgen monomial of `x_2^d` in `n + 3 ≥ 3` variables:
`mg_{n+3}(x_2^d) = \prod_{j=3}^{n+3} x_j^{\binom{d + j - 3}{j - 1}}`. -/
theorem mgMonomial_single_one (n d : ℕ) :
    mgMonomial (Finsupp.single (1 : Fin (n + 3)) d) =
      ∑ j ∈ Finset.Ioi (1 : Fin (n + 3)),
        Finsupp.single j (Nat.choose (d + j.val - 2) j.val) := by
  have h1_val : (1 : Fin (n + 3)).val = 1 := Fin.val_one (n + 2)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Finsupp.single_zero, mgMonomial_zero_cx]
    symm
    refine sum_eq_zero fun j hj ↦ ?_
    have hj_lt : (1 : Fin (n + 3)) < j := mem_Ioi.mp hj
    have hj_val : 1 < j.val := h1_val ▸ Fin.lt_def.mp hj_lt
    rw [Nat.choose_eq_zero_of_lt (by omega), Finsupp.single_zero]
  · let idx : Fin d → Fin (n + 3) := fun _ ↦ 1
    have hidx : Monotone idx := fun _ _ _ ↦ le_rfl
    have hu : Finsupp.single (1 : Fin (n + 3)) d = ∑ i : Fin d, Finsupp.single (idx i) 1 := by
      simp [idx]
    rw [mg_eq_prod idx hidx hu]
    have hterms : ∀ k : Fin (d - 1),
        (#(borelExpFinset
            (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
          ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
            Finsupp.single j
              (((d - (k.val + 1)) + (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                (d - (k.val + 1) - 1)) =
          ∑ j ∈ Finset.Ioi (1 : Fin (n + 3)),
            Finsupp.single j
              ((k.val + 1) * Nat.choose (d + j.val - (k.val + 1) - 3) (j.val - 2)) := by
      intro k
      dsimp only [idx]
      have hsum : (∑ _r : Fin (k.val + 1), Finsupp.single (1 : Fin (n + 3)) 1) =
          Finsupp.single (1 : Fin (n + 3)) (k.val + 1) := by simp
      rw [hsum, card_borelExpFinset_single_one_fin (n + 1) (k.val + 1),
        show k.val + 1 + 1 - 1 = k.val + 1 by omega, smul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_val : 1 < j.val := h1_val ▸ Fin.lt_def.mp (mem_Ioi.mp hj)
      have hk_lt : k.val + 1 < d := by omega
      rw [h1_val]
      have hle : d - (k.val + 1) - 1 ≤ d - (k.val + 1) + (j.val - 1) - 2 := by omega
      rw [← Nat.choose_symm hle, Finsupp.smul_single, smul_eq_mul]
      refine congrArg (Finsupp.single j) (congrArg ((k.val + 1) * ·) ?_)
      exact congr_arg₂ Nat.choose (by omega) (by omega)
    rw [sum_congr rfl fun k _ ↦ hterms k,
      Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j ∈ Finset.Ioi (1 : Fin (n + 3)),
        Finsupp.single j ((k + 1) * Nat.choose (d + j.val - (k + 1) - 3) (j.val - 2))),
      sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_val : 1 < j.val := h1_val ▸ Fin.lt_def.mp (mem_Ioi.mp hj)
    have hbij : ∑ k ∈ Finset.range (d - 1),
          Finsupp.single j ((k + 1) * Nat.choose (d + j.val - (k + 1) - 3) (j.val - 2)) =
        ∑ r ∈ Finset.Ico 1 d,
          Finsupp.single j (r * Nat.choose (d + (j.val + 1) - r - 4) ((j.val + 1) - 3)) := by
      refine sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ mem_Ico.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, mem_range.mpr (by have := mem_Ico.mp hr; omega),
          by have := mem_Ico.mp hr; omega⟩)
        (fun k _ ↦ congrArg (Finsupp.single j)
          (congrArg ((k + 1) * ·) (congr_arg₂ Nat.choose (by omega) (by omega))))
    have hpush : (∑ r ∈ Finset.Ico 1 d,
          Finsupp.single j (r * Nat.choose (d + (j.val + 1) - r - 4) ((j.val + 1) - 3))) =
        Finsupp.single j
          (∑ r ∈ Finset.Ico 1 d,
            r * Nat.choose (d + (j.val + 1) - r - 4) ((j.val + 1) - 3)) := by
      ext i
      rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; exact sum_congr rfl fun _ _ ↦ by simp
      · exact sum_eq_zero fun _ _ ↦ Finsupp.single_eq_of_ne (Ne.symm hji)
    rw [hbij, hpush, lovasz_sum (n := j.val + 1) (by omega)]
    exact congrArg (Finsupp.single j) (congr_arg₂ Nat.choose (by omega) (by omega))

/-! ### 3. The exact formula for `τ_5(x_2^d)` -/

private lemma tau_five_x2d_target (d t : ℕ) :
    target (Finsupp.single (1 : Fin 4) d) t =
      Finsupp.single 2 (d.choose 2) +
        Finsupp.single 3 (d.choose 2 * t + (d + 1).choose 3) +
        Finsupp.single 4
          (d.choose 2 * (t + 1).choose 2 + (d + 1).choose 3 * t + (d + 2).choose 4) := by
  let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 d
  have h0 : target u₀ 0 =
      Finsupp.single 2 (d.choose 2) + Finsupp.single 3 ((d + 1).choose 3) +
        Finsupp.single 4 ((d + 2).choose 4) := by
    have hsnoc : finsuppSnoc u₀ 0 = Finsupp.single (1 : Fin 5) d := by
      rw [finsuppSnoc_single_cx, Finsupp.single_zero, add_zero]; rfl
    rw [target_def, hsnoc, mgMonomial_single_one 2 d,
      show Finset.Ioi (1 : Fin 5) = {2, 3, 4} from by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h2 : (2 : Fin 5).val = 2 := rfl
    have h3 : (3 : Fin 5).val = 3 := rfl
    have h4 : (4 : Fin 5).val = 4 := rfl
    rw [h2, h3, h4]
    simp only [add_tsub_cancel_right]
    rw [show d + 3 - 2 = d + 1 by omega, show d + 4 - 2 = d + 2 by omega, add_assoc]
  induction t with
  | zero => rw [h0]; simp
  | succ t ih =>
    rw [target_eq_iterate, Function.iterate_succ_apply', ← target_eq_iterate, ih,
      prefixSum_add, prefixSum_add]
    ext i
    rw [Finsupp.add_apply, Finsupp.add_apply, prefixSum_single, prefixSum_single, prefixSum_single]
    have hch : (t + 1 + 1).choose 2 = (t + 1).choose 2 + (t + 1) := by
      rw [Nat.choose_succ_succ (t + 1) 1, Nat.choose_one_right, add_comm]
    fin_cases i <;> simp [hch] <;> ring

/-- Exact formulas for `fFun` and `wTarget` of `u_0 = x_2^d` in `S_5`. -/
theorem tau_five_x2d_fFun (d t : ℕ) :
    fFun (Finsupp.single (1 : Fin 4) d) t =
      d.choose 2 * (t + 1).choose 2 + (d + 1).choose 3 * t + (d + 2).choose 4 ∧
    wTarget (Finsupp.single (1 : Fin 4) d) t =
      Finsupp.single 2 (d.choose 2) +
        Finsupp.single 3 (d.choose 2 * t + (d + 1).choose 3) := by
  refine ⟨?_, ?_⟩
  · rw [fFun_def, tau_five_x2d_target]; simp
  · rw [wTarget_def, tau_five_x2d_target]
    ext i; fin_cases i <;> simp [finsuppInit_apply]

/-- First auxiliary minimal monomial `z_4(t) = x_2^{d+f_3} x_5^{t-f_3}` (`2 ≤ d`, `f_3 ≤ t`),
its path cost `\eqref{h4}`, and its minimality among monomials hitting
`\pi_3(\mu_5) = x_3^{f_3}`. -/
theorem tau_five_x2d_z4 {d t : ℕ} (hd : 2 ≤ d) (ht : d.choose 2 ≤ t) :
    let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 d
    let f₃ := d.choose 2
    let z₄ : Fin 5 →₀ ℕ := Finsupp.single 1 (d + f₃) + Finsupp.single 4 (t - f₃)
    z₄.degree = (finsuppSnoc u₀ t).degree ∧
      toLex (finsuppSnoc u₀ t) ≤ toLex z₄ ∧
      lexCost (finsuppSnoc u₀ t) z₄ =
        Finsupp.single 2 f₃ +
          Finsupp.single 3 ((t + 1).choose 2 - (t - f₃ + 1).choose 2) +
          Finsupp.single 4 ((t + 2).choose 3 - (t - f₃ + 2).choose 3) ∧
      ∀ w : Fin 5 →₀ ℕ,
        w.degree = (finsuppSnoc u₀ t).degree →
        toLex (finsuppSnoc u₀ t) ≤ toLex w →
        truncExp (by decide : 3 ≤ 5) (lexCost (finsuppSnoc u₀ t) w) = Finsupp.single 2 f₃ →
        toLex z₄ ≤ toLex w := by
  intro u₀ f₃ z₄
  have hf₃_pos : 1 ≤ f₃ := le_trans (by decide : 1 ≤ Nat.choose 2 2) (Nat.choose_le_choose 2 hd)
  let u := finsuppSnoc u₀ t
  let v₁ : Fin 5 →₀ ℕ := Finsupp.single 1 d + Finsupp.single 3 t
  let v₂ : Fin 5 →₀ ℕ := Finsupp.single 1 d + Finsupp.single 2 t
  let y₄ : Fin 5 →₀ ℕ := Finsupp.single 1 (d + f₃ - 1) + Finsupp.single 2 (t - f₃ + 1)
  have hv₁_eq : finsuppSnoc (u₀ + Finsupp.single (Fin.last 3) t) 0 = v₁ := by
    rw [finsuppSnoc_add_single_last_zero_cx, finsuppSnoc_single_cx, Finsupp.single_zero, add_zero]
    rfl
  obtain ⟨huv₁_lex, hcost_uv₁⟩ := snoc_shift_last_cx u₀ t
  rw [hv₁_eq] at huv₁_lex hcost_uv₁
  have hv₁v₂_cost : lexCost v₁ v₂ = Finsupp.single 3 t + Finsupp.single 4 (t.choose 2) := by
    have hp := prop_partial (Finsupp.single (1 : Fin 5) d) (m := 3) (by decide)
      (fun j hj ↦ by fin_cases j <;> simp_all) (k := t) (l := t) le_rfl
    have h2 : (⟨(3 : Fin 5).val - 1, by omega⟩ : Fin 5) = 2 := Fin.ext rfl
    rw [h2, Nat.sub_self, Finsupp.single_zero, add_zero] at hp
    change lexCost v₁ v₂ = _ at hp
    rw [hp, show Finset.Ioi (3 : Fin 5) = {4} from by decide, sum_singleton]
    simp
  have hv₁v₂_lex : toLex v₁ ≤ toLex v₂ := by
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · rw [show v₁ = v₂ by simp [v₁, v₂, ht0]]
    · refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨2, fun j hj ↦ ?_, ?_⟩)
      · have hj2 : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
        rcases hj2 with rfl | rfl <;> simp [v₁, v₂]
      · simp [v₁, v₂, ht_pos]
  obtain ⟨hy₄_deg, hz₄_deg, hv₂y₄_lex, hpred_y₄, hy₄_ne, hlv_y₄, hv₂y₄_raw, hv₂z₄_raw⟩ :=
    partial_step_pred_cx (Finsupp.single (1 : Fin 5) d) 1 2 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all) (k := t) (l := f₃) hf₃_pos ht
  have hy₄_eq : Finsupp.single (1 : Fin 5) d + Finsupp.single 1 (f₃ - 1) +
      Finsupp.single 2 (t - f₃ + 1) = y₄ := by
    rw [← Finsupp.single_add, show d + (f₃ - 1) = d + f₃ - 1 by omega]
  have hz₄_eq : Finsupp.single (1 : Fin 5) d + Finsupp.single 1 f₃ +
      Finsupp.single (Fin.last 4) (t - f₃) = z₄ := by
    rw [← Finsupp.single_add]; rfl
  rw [hy₄_eq] at hy₄_deg hv₂y₄_lex hpred_y₄ hy₄_ne hlv_y₄ hv₂y₄_raw
  rw [hz₄_eq] at hz₄_deg hpred_y₄ hv₂z₄_raw
  have hsum_simp :
      ∑ j ∈ Finset.Ioi (2 : Fin 5),
        Finsupp.single j
          (Nat.choose (t + (j.val - (2 : Fin 5).val) - 1) (j.val - (2 : Fin 5).val + 1) -
            Nat.choose ((t - f₃ + 1) + (j.val - (2 : Fin 5).val) - 1)
              (j.val - (2 : Fin 5).val + 1)) =
      Finsupp.single 3 (t.choose 2 - (t - f₃ + 1).choose 2) +
        Finsupp.single 4 ((t + 1).choose 3 - (t - f₃ + 2).choose 3) := by
    rw [show Finset.Ioi (2 : Fin 5) = {3, 4} from by decide, sum_insert (by decide),
      sum_singleton, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      show (2 : Fin 5).val = 2 from rfl]
    congr 2
  rw [hsum_simp] at hv₂y₄_raw hv₂z₄_raw
  have hdeg_u : u.degree = d + t := by simp [u, u₀, degree_snoc, Finsupp.degree_single, add_comm]
  have hdeg_v₁ : v₁.degree = d + t := by simp only [v₁, map_add, Finsupp.degree_single]
  have hdeg_v₂ : v₂.degree = d + t := by simp only [v₂, map_add, Finsupp.degree_single]
  have hdeg_y₄ : y₄.degree = d + t := hy₄_deg.trans hdeg_v₂
  have hdeg_z₄ : z₄.degree = d + t := hz₄_deg.trans hdeg_v₂
  have huy₄_lex : toLex u ≤ toLex y₄ := le_trans huv₁_lex (le_trans hv₁v₂_lex hv₂y₄_lex)
  have hy₄z₄_lex : toLex y₄ ≤ toLex z₄ := hpred_y₄ ▸ (lt_lexPred hy₄_ne).le
  have hpas2 : (t + 1).choose 2 = t.choose 2 + t := by
    rw [Nat.choose_succ_succ t 1, Nat.choose_one_right, add_comm]
  have hpas3 : (t + 2).choose 3 = (t + 1).choose 3 + (t + 1).choose 2 := by
    rw [Nat.choose_succ_succ (t + 1) 2, add_comm]
  have hch2_le : (t - f₃ + 1).choose 2 ≤ t.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hch3_le : (t - f₃ + 2).choose 3 ≤ (t + 1).choose 3 := Nat.choose_le_choose 3 (by omega)
  have hcost_uy₄ : lexCost u y₄ =
      Finsupp.single 2 (f₃ - 1) +
        Finsupp.single 3 ((t + 1).choose 2 - (t - f₃ + 1).choose 2) +
        Finsupp.single 4 ((t + 2).choose 3 - (t - f₃ + 2).choose 3) := by
    rw [lexCost_add_of_le (hdeg_u.trans hdeg_v₁.symm) (hdeg_v₁.trans hdeg_y₄.symm) huv₁_lex
        (le_trans hv₁v₂_lex hv₂y₄_lex),
      lexCost_add_of_le (hdeg_v₁.trans hdeg_v₂.symm) (hdeg_v₂.trans hdeg_y₄.symm) hv₁v₂_lex
        hv₂y₄_lex,
      hcost_uv₁, hv₁v₂_cost, hv₂y₄_raw]
    ext i; fin_cases i <;> simp <;> omega
  have hcost_uz₄ : lexCost u z₄ =
      Finsupp.single 2 f₃ +
        Finsupp.single 3 ((t + 1).choose 2 - (t - f₃ + 1).choose 2) +
        Finsupp.single 4 ((t + 2).choose 3 - (t - f₃ + 2).choose 3) := by
    rw [lexCost_add_of_le (hdeg_u.trans hdeg_y₄.symm) (hdeg_y₄.trans hdeg_z₄.symm) huy₄_lex
        hy₄z₄_lex,
      hcost_uy₄, ← hpred_y₄, lexCost_lexPred hy₄_ne, hlv_y₄]
    ext i; fin_cases i <;> simp; omega
  refine ⟨by rw [hdeg_z₄, hdeg_u], le_trans huy₄_lex hy₄z₄_lex, hcost_uz₄, ?_⟩
  intro w hw_deg huw_lex hw_trunc
  by_contra hlt
  rw [not_le, ← hpred_y₄] at hlt
  have hwy₄_lex : toLex w ≤ toLex y₄ := by
    by_contra hgt
    rw [not_le] at hgt
    exact hlt.not_ge (lexPred_le_of_lt (hw_deg.trans (hdeg_u.trans hdeg_y₄.symm)) hgt)
  have hsplit := lexCost_add_of_le hw_deg.symm (hw_deg.trans (hdeg_u.trans hdeg_y₄.symm))
    huw_lex hwy₄_lex
  have hw2 : (lexCost u w) 2 = f₃ := by
    have h2 := DFunLike.congr_fun hw_trunc 2
    rw [truncExp_apply] at h2
    simpa [Finsupp.single_eq_same] using h2
  have hy2 : (lexCost u y₄) 2 = f₃ - 1 := by rw [hcost_uy₄]; simp
  have hle2 : (lexCost u w) 2 ≤ (lexCost u y₄) 2 := by
    rw [hsplit, Finsupp.add_apply]; exact Nat.le_add_right _ _
  omega

private lemma choose_two_sub_add_choose_two_cx {t f₃ : ℕ} (hf₃ : f₃ ≤ t) :
    ((t + 1).choose 2 - (t - f₃ + 1).choose 2) + f₃.choose 2 = f₃ * t := by
  have hle : (t - f₃ + 1).choose 2 ≤ (t + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hq : (((t + 1).choose 2 - (t - f₃ + 1).choose 2 + f₃.choose 2 : ℕ) : ℚ) =
      ((f₃ * t : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub hle, choose_two_cast_rat_cx, choose_two_cast_rat_cx,
      choose_two_cast_rat_cx, show ((t - f₃ + 1 : ℕ) : ℚ) = (t : ℚ) - (f₃ : ℚ) + 1 by
        rw [Nat.cast_add, Nat.cast_sub hf₃]; simp]
    push_cast; ring
  exact Nat.cast_injective hq

private lemma tau_five_x2d_z5_path {d t : ℕ} (hd : 2 ≤ d)
    (ht : d.choose 2 + (d + 1).choose 3 + (d.choose 2).choose 2 ≤ t) :
    let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 d
    let f₃ := d.choose 2
    let δ₄ := (d + 1).choose 3 + f₃.choose 2
    let z₅ : Fin 5 →₀ ℕ :=
      Finsupp.single 1 (d + f₃) + Finsupp.single 2 δ₄ + Finsupp.single 4 (t - f₃ - δ₄)
    zExists u₀ t ∧
      zMin u₀ t = z₅ ∧
      lexCost (finsuppSnoc u₀ t) z₅ =
        Finsupp.single 2 f₃ + Finsupp.single 3 (f₃ * t + (d + 1).choose 3) +
          Finsupp.single 4
            ((t + 2).choose 3 - (t - f₃ + 2).choose 3 + (t - f₃ + 1).choose 2 -
              (t - f₃ - δ₄ + 1).choose 2) := by
  intro u₀ f₃ δ₄ z₅
  have hf₃_pos : 1 ≤ f₃ := le_trans (by decide : 1 ≤ Nat.choose 2 2) (Nat.choose_le_choose 2 hd)
  have hδ₄_pos : 1 ≤ δ₄ := le_trans (by decide : 1 ≤ Nat.choose 3 3)
    (le_trans (Nat.choose_le_choose 3 (by omega)) (Nat.le_add_right _ _))
  have ht_f₃ : f₃ ≤ t := by omega
  have hδ₄_le : δ₄ ≤ t - f₃ := by dsimp only [δ₄, f₃] at *; omega
  obtain ⟨hz₄_deg, huz₄_lex, hcost_uz₄, _⟩ := tau_five_x2d_z4 hd ht_f₃
  let u := finsuppSnoc u₀ t
  let z₄ : Fin 5 →₀ ℕ := Finsupp.single 1 (d + f₃) + Finsupp.single 4 (t - f₃)
  let w₁ : Fin 5 →₀ ℕ := Finsupp.single 1 (d + f₃) + Finsupp.single 3 (t - f₃)
  let y₅ : Fin 5 →₀ ℕ :=
    Finsupp.single 1 (d + f₃) + Finsupp.single 2 (δ₄ - 1) + Finsupp.single 3 (t - f₃ - δ₄ + 1)
  have hz₄_snoc : z₄ = finsuppSnoc (Finsupp.single (1 : Fin 4) (d + f₃)) (t - f₃) := by
    rw [finsuppSnoc_single_cx]; rfl
  have hw₁_eq : finsuppSnoc (Finsupp.single (1 : Fin 4) (d + f₃) +
      Finsupp.single (Fin.last 3) (t - f₃)) 0 = w₁ := by
    rw [finsuppSnoc_add_single_last_zero_cx, finsuppSnoc_single_cx, Finsupp.single_zero, add_zero]
    rfl
  obtain ⟨hz₄w₁_lex, hcost_z₄w₁⟩ :=
    snoc_shift_last_cx (Finsupp.single (1 : Fin 4) (d + f₃)) (t - f₃)
  rw [← hz₄_snoc, hw₁_eq] at hz₄w₁_lex hcost_z₄w₁
  obtain ⟨hy₅_deg, hz₅_deg, hw₁y₅_lex, hpred_y₅, hy₅_ne, hlv_y₅, _, hw₁z₅_raw⟩ :=
    partial_step_pred_cx (Finsupp.single (1 : Fin 5) (d + f₃)) 2 3 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all) (k := t - f₃) (l := δ₄) hδ₄_pos hδ₄_le
  change y₅.degree = w₁.degree at hy₅_deg
  change z₅.degree = w₁.degree at hz₅_deg
  change toLex w₁ ≤ toLex y₅ at hw₁y₅_lex
  change lexPred y₅ = z₅ at hpred_y₅
  change y₅ ≠ Finsupp.single 0 y₅.degree at hy₅_ne
  change lastVarIdx y₅ = 3 at hlv_y₅
  change lexCost w₁ z₅ = _ at hw₁z₅_raw
  have hw₁z₅_cost : lexCost w₁ z₅ =
      Finsupp.single 3 δ₄ +
        Finsupp.single 4 ((t - f₃).choose 2 - (t - f₃ - δ₄ + 1).choose 2) := by
    rw [hw₁z₅_raw, show Finset.Ioi (3 : Fin 5) = {4} from by decide, sum_singleton]
    rw [show (4 : Fin 5).val = 4 from rfl, show (3 : Fin 5).val = 3 from rfl]
    congr 2
  have hdeg_u : u.degree = d + t := by simp [u, u₀, degree_snoc, Finsupp.degree_single, add_comm]
  have hdeg_z₄ : z₄.degree = d + t := hz₄_deg.trans hdeg_u
  have hdeg_w₁ : w₁.degree = d + t := by
    simp only [w₁, map_add, Finsupp.degree_single]; omega
  have hdeg_y₅ : y₅.degree = d + t := hy₅_deg.trans hdeg_w₁
  have hdeg_z₅ : z₅.degree = d + t := hz₅_deg.trans hdeg_w₁
  have hz₄y₅_lex : toLex z₄ ≤ toLex y₅ := le_trans hz₄w₁_lex hw₁y₅_lex
  have hy₅z₅_lex : toLex y₅ ≤ toLex z₅ := hpred_y₅ ▸ (lt_lexPred hy₅_ne).le
  have hcost_uz₅_eq : lexCost u z₅ =
      Finsupp.single 2 f₃ + Finsupp.single 3 (f₃ * t + (d + 1).choose 3) +
        Finsupp.single 4
          ((t + 2).choose 3 - (t - f₃ + 2).choose 3 + (t - f₃ + 1).choose 2 -
            (t - f₃ - δ₄ + 1).choose 2) := by
    rw [lexCost_add_of_le (hdeg_u.trans hdeg_z₄.symm) (hdeg_z₄.trans hdeg_z₅.symm) huz₄_lex
        (le_trans hz₄y₅_lex hy₅z₅_lex),
      lexCost_add_of_le (hdeg_z₄.trans hdeg_w₁.symm) (hdeg_w₁.trans hdeg_z₅.symm) hz₄w₁_lex
        (le_trans hw₁y₅_lex hy₅z₅_lex),
      hcost_uz₄, hcost_z₄w₁, hw₁z₅_cost]
    have hcoord3 : ((t + 1).choose 2 - (t - f₃ + 1).choose 2) + δ₄ =
        f₃ * t + (d + 1).choose 3 := by
      have h := choose_two_sub_add_choose_two_cx ht_f₃
      change (t + 1).choose 2 - (t - f₃ + 1).choose 2 + ((d + 1).choose 3 + f₃.choose 2) = _
      omega
    have hpas : (t - f₃ + 1).choose 2 = (t - f₃).choose 2 + (t - f₃) := by
      rw [Nat.choose_succ_succ (t - f₃) 1, Nat.choose_one_right, add_comm]
    have hle1 : (t - f₃ - δ₄ + 1).choose 2 ≤ (t - f₃).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    have hle2 : (t - f₃ - δ₄ + 1).choose 2 ≤ (t - f₃ + 1).choose 2 :=
      le_trans hle1 (Nat.choose_le_choose 2 (by omega))
    have hle3 : (t - f₃ + 2).choose 3 ≤ (t + 2).choose 3 := Nat.choose_le_choose 3 (by omega)
    dsimp only [f₃, δ₄] at hcoord3 hpas hle1 hle2 hle3 ⊢
    ext i
    fin_cases i <;> simp only [Finsupp.add_apply, Finsupp.single_apply] <;> simp <;> omega
  have hw_pred : finsuppInit (lexCost u (lexPred y₅)) = wTarget u₀ t := by
    rw [hpred_y₅, hcost_uz₅_eq, (tau_five_x2d_fFun d t).2]
    dsimp only [f₃]
    ext i; fin_cases i <;> simp [finsuppInit_apply]
  have hres := eq_zMin_of_pred_step (hdeg_y₅.trans hdeg_u.symm)
    (le_trans huz₄_lex hz₄y₅_lex) (by rw [hlv_y₅]; decide) hy₅_ne hw_pred
  rw [hpred_y₅] at hres
  exact ⟨hres.1, hres.2, hcost_uz₅_eq⟩

/-- Minimal monomial `z_5(t) = x_2^{d+f_3} x_3^{\delta_4} x_5^{t-f_3-\delta_4}` for
`u_0 = x_2^d` (`2 ≤ d`, `f_3 + \delta_4 ≤ t`). -/
theorem tau_five_x2d_zMin {d t : ℕ} (hd : 2 ≤ d)
    (ht : d.choose 2 + (d + 1).choose 3 + (d.choose 2).choose 2 ≤ t) :
    let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 d
    let f₃ := d.choose 2
    let δ₄ := (d + 1).choose 3 + f₃.choose 2
    zExists u₀ t ∧
      zMin u₀ t =
        Finsupp.single 1 (d + f₃) + Finsupp.single 2 δ₄ + Finsupp.single 4 (t - f₃ - δ₄) :=
  let h := tau_five_x2d_z5_path hd ht
  ⟨h.1, h.2.1⟩

/-- Formulas for `hFun u_0 t` and `kFun u_0 t` of `u_0 = x_2^d` in `S_5`
(`2 ≤ d`, `f_3 + \delta_4 ≤ t`). -/
theorem tau_five_x2d_hFun_kFun {d t : ℕ} (hd : 2 ≤ d)
    (ht : d.choose 2 + (d + 1).choose 3 + (d.choose 2).choose 2 ≤ t) :
    let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 d
    let f₃ := d.choose 2
    let δ₄ := (d + 1).choose 3 + f₃.choose 2
    hFun u₀ t =
        (t + 2).choose 3 - (t - f₃ + 2).choose 3 + (t - f₃ + 1).choose 2 -
          (t - f₃ - δ₄ + 1).choose 2 ∧
      kFun u₀ t = t - f₃ - δ₄ := by
  intro u₀ f₃ δ₄
  obtain ⟨_, hzMin, hcost⟩ := tau_five_x2d_z5_path hd ht
  dsimp only [u₀, f₃, δ₄] at *
  refine ⟨?_, ?_⟩
  · rw [hFun_def, hzMin]; change lexCost (finsuppSnoc _ t) _ 4 = _; rw [hcost]; simp
  · rw [kFun_def, hzMin]; simp

private lemma choose_three_le_choose_choose_two (a : ℕ) :
    Nat.choose a 3 ≤ Nat.choose (Nat.choose a 2) 2 := by
  rcases Nat.lt_or_ge a 3 with ha | ha
  · rw [Nat.choose_eq_zero_of_lt ha]; exact Nat.zero_le _
  · have hq : (Nat.choose a 3 : ℚ) ≤ (Nat.choose (Nat.choose a 2) 2 : ℚ) := by
      rw [choose_three_cast_rat_cx a, choose_two_cast_rat_cx (a.choose 2),
        choose_two_cast_rat_cx a]
      have hdiff : ((a : ℚ) * ((a : ℚ) - 1) / 2) * ((a : ℚ) * ((a : ℚ) - 1) / 2 - 1) / 2 -
          (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) / 6 =
          (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * (3 * (a : ℚ) - 1) / 24 := by ring
      have ha_q : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have hpos : 0 ≤ (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2) * (3 * (a : ℚ) - 1) / 24 := by
        have h1 : (0 : ℚ) ≤ a := by linarith
        have h2 : (0 : ℚ) ≤ (a : ℚ) - 1 := by linarith
        have h3 : (0 : ℚ) ≤ (a : ℚ) - 2 := by linarith
        have h4 : (0 : ℚ) ≤ 3 * (a : ℚ) - 1 := by linarith
        positivity
      linarith
    exact Nat.cast_le.mp hq

private lemma choose_three_choose_two_le_tau5_main (d : ℕ) :
    Nat.choose (Nat.choose d 2) 3 ≤
      Nat.choose (Nat.choose (Nat.choose d 2) 2 + Nat.choose (d + 1) 3 + Nat.choose d 2) 2 :=
  le_trans (choose_three_le_choose_choose_two (d.choose 2)) (Nat.choose_le_choose 2 (by omega))

private lemma le_choose_four_add_three (d : ℕ) : d ≤ Nat.choose (d + 3) 4 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · decide
    · have h4 : (4 : ℕ).choose 3 ≤ (d + 3).choose 3 := Nat.choose_le_choose 3 (by omega)
      have hpas : (d + 1 + 3).choose 4 = (d + 3).choose 4 + (d + 3).choose 3 := by
        rw [show d + 1 + 3 = (d + 3) + 1 by omega, Nat.choose_succ_succ (d + 3) 3, add_comm]
      have h4_val : (4 : ℕ).choose 3 = 4 := by decide
      omega

private lemma choose_two_plus_three_plus_four_eq (d : ℕ) :
    d.choose 2 + (d + 1).choose 3 + (d + 2).choose 4 = (d + 3).choose 4 - d := by
  have h1 : d + d.choose 2 = (d + 1).choose 2 := by
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
  have h2 : (d + 1).choose 2 + (d + 1).choose 3 = (d + 2).choose 3 :=
    (Nat.choose_succ_succ (d + 1) 2).symm
  have h3 : (d + 2).choose 3 + (d + 2).choose 4 = (d + 3).choose 4 :=
    (Nat.choose_succ_succ (d + 2) 3).symm
  omega

/-- Gotzmann threshold of `x_2^d` in five variables (`2 ≤ d`, `\eqref{eq formula}`). -/
theorem tau_five_single_one {d : ℕ} (hd : 2 ≤ d) :
    gotzmannThreshold (Finsupp.single (1 : Fin 5) d) =
      Nat.choose (Nat.choose (Nat.choose d 2) 2 + Nat.choose (d + 1) 3 + Nat.choose d 2) 2 -
        Nat.choose (Nat.choose d 2) 3 + Nat.choose (d + 3) 4 - d := by
  let u₀ : Fin 4 →₀ ℕ := Finsupp.single 1 d
  let f₃ := d.choose 2
  let f₄ := (d + 1).choose 3
  let f₅ := (d + 2).choose 4
  let δ₄ := f₄ + f₃.choose 2
  let t := f₃ + δ₄
  have hu_snoc : finsuppSnoc u₀ 0 = Finsupp.single (1 : Fin 5) d := by
    rw [finsuppSnoc_single_cx, Finsupp.single_zero, add_zero]; rfl
  have ht_eq : d.choose 2 + (d + 1).choose 3 + (d.choose 2).choose 2 ≤ t := by
    dsimp only [t, δ₄, f₃, f₄]; omega
  obtain ⟨hz, _⟩ := tau_five_x2d_zMin hd ht_eq
  obtain ⟨hh, hk⟩ := tau_five_x2d_hFun_kFun hd ht_eq
  have hf := (tau_five_x2d_fFun d t).1
  have hk0 : kFun u₀ t = 0 := by dsimp only [u₀, t, δ₄, f₃, f₄] at hk ⊢; omega
  have hsub1 : t - f₃ = δ₄ := by dsimp only [t]; omega
  have hsub2 : t - f₃ - δ₄ = 0 := by dsimp only [t]; omega
  have hh' : hFun u₀ t = (f₃ + δ₄ + 2).choose 3 - (δ₄ + 2).choose 3 + (δ₄ + 1).choose 2 := by
    change hFun u₀ t = (t + 2).choose 3 - (t - f₃ + 2).choose 3 + (t - f₃ + 1).choose 2 -
      (t - f₃ - δ₄ + 1).choose 2 at hh
    rw [hh, hsub2, hsub1, show (0 + 1 : ℕ).choose 2 = 0 by decide, Nat.sub_zero]
  have hle3 : (δ₄ + 2).choose 3 ≤ (f₃ + δ₄ + 2).choose 3 := Nat.choose_le_choose 3 (by omega)
  have hq := threshold_snoc_zero_eq_of_zExists hz
  rw [hu_snoc, hk0, hh', hf, Nat.cast_zero, zero_sub, sub_neg_eq_add] at hq
  have hq_nat :
      (gotzmannThreshold (Finsupp.single (1 : Fin 5) d) : ℚ) =
        ((Nat.choose (f₃.choose 2 + f₄ + f₃) 2 - f₃.choose 3 + (d + 3).choose 4 - d : ℕ) : ℚ) := by
    have hg1 : f₃.choose 3 ≤ (f₃.choose 2 + f₄ + f₃).choose 2 :=
      choose_three_choose_two_le_tau5_main d
    have hg2 := le_choose_four_add_three d
    have hsum_ident := choose_two_plus_three_plus_four_eq d
    have hsum_eq :
        Nat.choose (f₃.choose 2 + f₄ + f₃) 2 - f₃.choose 3 + (d + 3).choose 4 - d =
          Nat.choose (f₃.choose 2 + f₄ + f₃) 2 - f₃.choose 3 + (f₃ + f₄ + f₅) := by
      rw [Nat.add_sub_assoc hg2, hsum_ident]
    rw [hsum_eq, Nat.cast_add, Nat.cast_sub hg1]
    have hq_cast : (gotzmannThreshold (Finsupp.single (1 : Fin 5) d) : ℚ) =
        ((f₃ * (t + 1).choose 2 + f₄ * t + f₅ : ℕ) : ℚ) -
          (((f₃ + δ₄ + 2).choose 3 - (δ₄ + 2).choose 3 + (δ₄ + 1).choose 2 : ℕ) : ℚ) +
          (t : ℚ) := hq
    rw [hq_cast, show (((f₃ + δ₄ + 2).choose 3 - (δ₄ + 2).choose 3 +
        (δ₄ + 1).choose 2 : ℕ) : ℚ) =
        ((f₃ + δ₄ + 2).choose 3 : ℚ) - ((δ₄ + 2).choose 3 : ℚ) + ((δ₄ + 1).choose 2 : ℚ) by
      rw [Nat.cast_add, Nat.cast_sub hle3]]
    dsimp only [t, δ₄]
    push_cast
    simp only [choose_two_cast_rat_cx, choose_three_cast_rat_cx]
    push_cast
    simp only [choose_two_cast_rat_cx]
    ring
  exact Nat.cast_injective hq_nat

/-- Gotzmann threshold of `x_2^d` in five variables for all `d : ℕ` (including `d = 0, 1`). -/
theorem tau_five_single_one_all (d : ℕ) :
    gotzmannThreshold (Finsupp.single (1 : Fin 5) d) =
      Nat.choose (Nat.choose (Nat.choose d 2) 2 + Nat.choose (d + 1) 3 + Nat.choose d 2) 2 -
        Nat.choose (Nat.choose d 2) 3 + Nat.choose (d + 3) 4 - d := by
  rcases d with _ | _ | d
  · simp only [Finsupp.single_zero, gotzmannThreshold_zero]; decide
  · rw [gotzmannThreshold_single_one_one 3]; decide
  · exact tau_five_single_one (by omega)

/-! ### 4. Base cases `n = 3, 4, 5` of `gotzmannThresholdSingleSecondPolyConjecture` -/

/-- Explicit rational polynomial `P_3(d) = \binom{d}{2}` giving `τ_3(x_2^d)`. -/
noncomputable def tau3Poly : Polynomial ℚ :=
  binomShiftPoly 0 2

/-- Definitional expansion of `tau3Poly`. -/
theorem tau3Poly_def : tau3Poly = binomShiftPoly 0 2 := by rw [tau3Poly]

/-- Explicit rational polynomial `P_4(d)` giving `τ_4(x_2^d)`. -/
noncomputable def tau4Poly : Polynomial ℚ :=
  (binomShiftPoly 0 2).comp tau3Poly + binomShiftPoly 1 3 + binomShiftPoly 0 2

/-- Definitional expansion of `tau4Poly`. -/
theorem tau4Poly_def :
    tau4Poly = (binomShiftPoly 0 2).comp tau3Poly + binomShiftPoly 1 3 + binomShiftPoly 0 2 := by
  rw [tau4Poly]

/-- Explicit rational polynomial `P_5(d)` giving `τ_5(x_2^d)`. -/
noncomputable def tau5Poly : Polynomial ℚ :=
  (binomShiftPoly 0 2).comp tau4Poly - (binomShiftPoly 0 3).comp tau3Poly +
    binomShiftPoly 3 4 - Polynomial.X

/-- Definitional expansion of `tau5Poly`. -/
theorem tau5Poly_def :
    tau5Poly =
      (binomShiftPoly 0 2).comp tau4Poly - (binomShiftPoly 0 3).comp tau3Poly +
        binomShiftPoly 3 4 - Polynomial.X := by
  rw [tau5Poly]

private lemma binomShiftPoly_leadingCoeff (a m : ℕ) :
    (binomShiftPoly a m).leadingCoeff = ((m.factorial : ℕ) : ℚ)⁻¹ := by
  rw [binomShiftPoly_def]
  have hmonic : (∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C ((a : ℚ) - (j : ℚ)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C _
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]

private lemma leadingCoeff_add_of_natDegree_lt_cx {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : q.natDegree < p.natDegree) : (p + q).leadingCoeff = p.leadingCoeff := by
  rw [← Polynomial.coeff_natDegree, ← Polynomial.coeff_natDegree,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h, Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_natDegree_lt h, add_zero]

private lemma tau3Poly_props :
    tau3Poly.natDegree = 2 ∧
      tau3Poly.leadingCoeff = (2 : ℚ)⁻¹ ∧
      ∀ d : ℕ, (gotzmannThreshold (Finsupp.single (1 : Fin 3) d) : ℚ) = tau3Poly.eval (d : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tau3Poly_def, binomShiftPoly_natDegree]
  · rw [tau3Poly_def, binomShiftPoly_leadingCoeff]; norm_num
  · intro d
    rw [tau3Poly_def, binomShiftPoly_eval, add_zero, gotzmannThreshold_three_vars_single_one]

private lemma tau4Poly_props :
    tau4Poly.natDegree = 4 ∧
      tau4Poly.leadingCoeff = (8 : ℚ)⁻¹ ∧
      ∀ d : ℕ, (gotzmannThreshold (Finsupp.single (1 : Fin 4) d) : ℚ) = tau4Poly.eval (d : ℚ) := by
  let P₁ := (binomShiftPoly 0 2).comp tau3Poly
  let Q₁ := binomShiftPoly 1 3 + binomShiftPoly 0 2
  have hP₁_deg : P₁.natDegree = 4 := by
    rw [show P₁ = (binomShiftPoly 0 2).comp tau3Poly from rfl, Polynomial.natDegree_comp,
      binomShiftPoly_natDegree, tau3Poly_props.1]
  have hP₁_lc : P₁.leadingCoeff = (8 : ℚ)⁻¹ := by
    rw [show P₁ = (binomShiftPoly 0 2).comp tau3Poly from rfl,
      Polynomial.leadingCoeff_comp (by rw [tau3Poly_props.1]; decide),
      binomShiftPoly_leadingCoeff, binomShiftPoly_natDegree, tau3Poly_props.2.1]
    norm_num
  have hQ₁_deg : Q₁.natDegree < P₁.natDegree := by
    have hle : Q₁.natDegree ≤ max (binomShiftPoly 1 3).natDegree (binomShiftPoly 0 2).natDegree :=
      Polynomial.natDegree_add_le _ _
    rw [binomShiftPoly_natDegree, binomShiftPoly_natDegree] at hle
    omega
  have htau4_eq : tau4Poly = P₁ + Q₁ := by rw [tau4Poly_def, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [htau4_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hQ₁_deg, hP₁_deg]
  · rw [htau4_eq, leadingCoeff_add_of_natDegree_lt_cx hQ₁_deg, hP₁_lc]
  · intro d
    rw [tau4Poly_def, gotzmannThreshold_four_vars_single_one_nat]
    simp only [Polynomial.eval_add, Polynomial.eval_comp, ← tau3Poly_props.2.2 d,
      gotzmannThreshold_three_vars_single_one, binomShiftPoly_eval, add_zero]
    push_cast; rfl

private lemma tau5Poly_props :
    tau5Poly.natDegree = 8 ∧
      tau5Poly.leadingCoeff = (128 : ℚ)⁻¹ ∧
      ∀ d : ℕ, (gotzmannThreshold (Finsupp.single (1 : Fin 5) d) : ℚ) = tau5Poly.eval (d : ℚ) := by
  let P₂ := (binomShiftPoly 0 2).comp tau4Poly
  let R := -((binomShiftPoly 0 3).comp tau3Poly) + binomShiftPoly 3 4 - Polynomial.X
  have hP₂_deg : P₂.natDegree = 8 := by
    rw [show P₂ = (binomShiftPoly 0 2).comp tau4Poly from rfl, Polynomial.natDegree_comp,
      binomShiftPoly_natDegree, tau4Poly_props.1]
  have hP₂_lc : P₂.leadingCoeff = (128 : ℚ)⁻¹ := by
    rw [show P₂ = (binomShiftPoly 0 2).comp tau4Poly from rfl,
      Polynomial.leadingCoeff_comp (by rw [tau4Poly_props.1]; decide),
      binomShiftPoly_leadingCoeff, binomShiftPoly_natDegree, tau4Poly_props.2.1]
    norm_num
  have hR_deg : R.natDegree < P₂.natDegree := by
    have h1 : ((binomShiftPoly 0 3).comp tau3Poly).natDegree = 6 := by
      rw [Polynomial.natDegree_comp, binomShiftPoly_natDegree, tau3Poly_props.1]
    have h2 : (binomShiftPoly 3 4).natDegree = 4 := binomShiftPoly_natDegree 3 4
    have h3 : (Polynomial.X : Polynomial ℚ).natDegree = 1 := Polynomial.natDegree_X
    have h4 : (-((binomShiftPoly 0 3).comp tau3Poly) + binomShiftPoly 3 4).natDegree ≤ 6 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_neg, h1, h2]; decide
    have h5 : R.natDegree ≤ 6 := (Polynomial.natDegree_sub_le _ _).trans (by rw [h3]; omega)
    omega
  have htau5_eq : tau5Poly = P₂ + R := by rw [tau5Poly_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [htau5_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hR_deg, hP₂_deg]
  · rw [htau5_eq, leadingCoeff_add_of_natDegree_lt_cx hR_deg, hP₂_lc]
  · intro d
    rw [tau_five_single_one_all d,
      Nat.cast_sub (Nat.le_add_left_of_le (le_choose_four_add_three d)), Nat.cast_add,
      Nat.cast_sub (choose_three_choose_two_le_tau5_main d), tau5Poly_def]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
      ← tau4Poly_props.2.2 d, ← tau3Poly_props.2.2 d, gotzmannThreshold_four_vars_single_one_nat,
      gotzmannThreshold_three_vars_single_one, binomShiftPoly_eval, add_zero]

/-- Base case `n = 3` (`m = 2`) of `MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`. -/
theorem conjecture_case_three :
    ∃ P : Polynomial ℚ,
      P.natDegree = 2 ^ (2 - 1) ∧
      P.leadingCoeff = ((2 ^ (2 ^ (2 - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
      ∀ d : ℕ,
        (gotzmannThreshold (Finsupp.single (1 : Fin (2 + 1)) d) : ℚ) = P.eval (d : ℚ) := by
  refine ⟨tau3Poly, ?_, ?_, tau3Poly_props.2.2⟩
  · rw [tau3Poly_props.1]; norm_num
  · rw [tau3Poly_props.2.1]; norm_num

/-- Base case `n = 4` (`m = 3`) of `MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`. -/
theorem conjecture_case_four :
    ∃ P : Polynomial ℚ,
      P.natDegree = 2 ^ (3 - 1) ∧
      P.leadingCoeff = ((2 ^ (2 ^ (3 - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
      ∀ d : ℕ,
        (gotzmannThreshold (Finsupp.single (1 : Fin (3 + 1)) d) : ℚ) = P.eval (d : ℚ) := by
  refine ⟨tau4Poly, ?_, ?_, tau4Poly_props.2.2⟩
  · rw [tau4Poly_props.1]; norm_num
  · rw [tau4Poly_props.2.1]; norm_num

/-- Base case `n = 5` (`m = 4`) of `MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`. -/
theorem conjecture_case_five :
    ∃ P : Polynomial ℚ,
      P.natDegree = 2 ^ (4 - 1) ∧
      P.leadingCoeff = ((2 ^ (2 ^ (4 - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
      ∀ d : ℕ,
        (gotzmannThreshold (Finsupp.single (1 : Fin (4 + 1)) d) : ℚ) = P.eval (d : ℚ) := by
  refine ⟨tau5Poly, ?_, ?_, tau5Poly_props.2.2⟩
  · rw [tau5Poly_props.1]; norm_num
  · rw [tau5Poly_props.2.1]; norm_num

/-- Consolidation of the verified base cases `n = 3, 4, 5` (`m = 2, 3, 4`) of
`MvPolynomial.gotzmannThresholdSingleSecondPolyConjecture`. -/
theorem gotzmannThresholdSingleSecondPolyConjecture_le_five :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
      ∃ P : Polynomial ℚ,
        P.natDegree = 2 ^ (m - 1) ∧
        P.leadingCoeff = ((2 ^ (2 ^ (m - 1) - 1) : ℕ) : ℚ)⁻¹ ∧
        ∀ d : ℕ,
          (gotzmannThreshold (Finsupp.single (1 : Fin (m + 1)) d) : ℚ) = P.eval (d : ℚ) := by
  intro m hm2 hm4
  have hm : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm with rfl | rfl | rfl
  · exact conjecture_case_three
  · exact conjecture_case_four
  · exact conjecture_case_five

end Papers.arxiv_2403_09497
