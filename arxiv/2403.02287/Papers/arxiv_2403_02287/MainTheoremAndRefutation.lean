module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Note on the
   Spectra of Steiner Distance Hypermatrices", arXiv:2403.02287,
   https://arxiv.org/abs/2403.02287, DOI: https://doi.org/10.37236/12850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02287.Defs
public import Papers.arxiv_2403_02287.ProofOne

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sound Cases, Case-2 Refutation of `\label{thm:mainthm}`, and Section 3 Notes

Formalizes the main theorem (`\label{thm:mainthm}`, `main.tex:39-43`), its Case-2 refutation on
the star tree `K_{1,350}` at order `k = 6`, standing-hypothesis non-vacuity, and the Section 3
conclusion remarks (`main.tex:202-226`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorems:

1. **Sound cases of `\label{thm:mainthm}` (`main.tex:39-43`)**:
   - `steinerHyperdet_tree_eq_zero_of_card_eq_one`: `n = 1` vanishing for `2 ≤ k`.
   - `steinerHyperdet_tree_eq_zero_of_odd`: `n > 2` and `Odd k` vanishing (Cooper–Tauscheck
     2024a).
   - `steinerHyperdet_tree_eq_zero_iff_of_card_eq_two`: `n = 2` iff criterion `k % 6 = 1`.
   - `steinerHyperdet_tree_eq_zero_of_conditions`: sufficiency of the three conditions of
     `\ref{thm:mainthm}` for all trees and `2 ≤ k`.
   - `steinerHyperdet_tree_eq_zero_iff_of_card_le_two`: full iff characterization for `n ≤ 2`.
2. **Case-2 refutation of `\label{thm:mainthm}` and `\cite{CoTa24b}` (`main.tex:39-43`)**:
   - `cooperCounterexampleVec`: explicit nonzero vector in `ℂ ^ 351` annihilating the contraction
     of `(starFin 350).steinerHypermatrix 6`.
   - `starFin_350_steinerHyperdet_six_eq_zero`: `(starFin 350).steinerHyperdet 6 = 0`.
   - `exists_even_order_tree_steinerHyperdet_eq_zero`, `not_coTa24b`: refute `\cite{CoTa24b}`
     (`n > 2`, even `k` non-vanishing).
   - `not_mainthm`: disproves the literal universal iff statement of `\label{thm:mainthm}`.
   - `standing_hypotheses_nonvacuous`: witnesses `pathGraph 4` at `k = 4`, `completeGraph (Fin 2)`
     at `k = 2` (`= -1 ≠ 0`) and `k = 7` (`= 0`), and `starFin 350` at `k = 6` (`= 0`).
3. **Section 3 conclusion notes (`main.tex:210-226`)**:
   - `conjectureOne_holds_of_card_le_three`, `conjectureOne_holds_of_odd`.
   - `conjectureTwo_holds_of_card_eq_one`, `conjectureTwo_holds_of_card_eq_two`,
     `conjectureTwo_holds_of_odd_of_two_lt_card`.
   - `questionTwo_base_card_le_two`.

## Main declarations

* `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_of_card_eq_one`,
  `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_of_odd`,
  `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_iff_of_card_eq_two`,
  `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_of_conditions`,
  `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_iff_of_card_le_two`.
* `Papers.arxiv_2403_02287.cooperCounterexampleVec`,
  `Papers.arxiv_2403_02287.cooperCounterexampleVec_ne_zero`,
  `Papers.arxiv_2403_02287.sum_cooperCounterexampleVec`,
  `Papers.arxiv_2403_02287.contract_starFin_350_six_cooperCounterexampleVec`,
  `Papers.arxiv_2403_02287.starFin_350_steinerHyperdet_six_eq_zero`,
  `Papers.arxiv_2403_02287.exists_even_order_tree_steinerHyperdet_eq_zero`,
  `Papers.arxiv_2403_02287.not_coTa24b`,
  `Papers.arxiv_2403_02287.not_mainthm`,
  `Papers.arxiv_2403_02287.standing_hypotheses_nonvacuous`.
* `Papers.arxiv_2403_02287.conjectureOne_holds_of_card_le_three`,
  `Papers.arxiv_2403_02287.conjectureOne_holds_of_odd`,
  `Papers.arxiv_2403_02287.conjectureTwo_holds_of_card_eq_one`,
  `Papers.arxiv_2403_02287.conjectureTwo_holds_of_card_eq_two`,
  `Papers.arxiv_2403_02287.conjectureTwo_holds_of_odd_of_two_lt_card`,
  `Papers.arxiv_2403_02287.questionTwo_base_card_le_two`.

## Source correspondence

* Sound components of `\label{thm:mainthm}` (`main.tex:39-43`):
  `steinerHyperdet_tree_eq_zero_of_card_eq_one`, `steinerHyperdet_tree_eq_zero_of_odd`,
  `steinerHyperdet_tree_eq_zero_iff_of_card_eq_two`,
  `steinerHyperdet_tree_eq_zero_of_conditions`, `steinerHyperdet_tree_eq_zero_iff_of_card_le_two`.
* Case-2 refutation of `\label{thm:mainthm}` (`main.tex:41-43`) and `\cite{CoTa24b}`
  (`main.tex:39`): `cooperCounterexampleVec`, `starFin_350_steinerHyperdet_six_eq_zero`,
  `exists_even_order_tree_steinerHyperdet_eq_zero`, `not_coTa24b`, `not_mainthm`,
  `standing_hypotheses_nonvacuous`.
* Conjecture 1 remarks (`main.tex:210`): `conjectureOne_holds_of_card_le_three`,
  `conjectureOne_holds_of_odd`.
* Conjecture 2 base cases (`main.tex:212-214`): `conjectureTwo_holds_of_card_eq_one`,
  `conjectureTwo_holds_of_card_eq_two`, `conjectureTwo_holds_of_odd_of_two_lt_card`.
* Question 2 base case (`main.tex:224-226`): `questionTwo_base_card_le_two`.

## Formalization Notes

See `README.md#formalization-notes` for the Case-2 refutation of `\label{thm:mainthm}`
(`main.tex:41-43`) and `\cite{CoTa24b}` (`main.tex:39`) proved here via `not_mainthm`,
`not_coTa24b`, and `exists_even_order_tree_steinerHyperdet_eq_zero`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_02287

/-! ### Section 1: Sound Cases of `\label{thm:mainthm}` (`main.tex:39-43`) -/

section SoundCases

/-- Single-vertex vanishing (`main.tex:39`): for `Fintype.card V = 1` and `2 ≤ k`,
`T.steinerHyperdet k = 0`. -/
theorem steinerHyperdet_tree_eq_zero_of_card_eq_one {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hcard : Fintype.card V = 1) {k : ℕ} (hk : 2 ≤ k) :
    T.steinerHyperdet k = 0 :=
  T.steinerHyperdet_of_card_eq_one hcard hk

/-- Cooper–Tauscheck (2024a) odd-order vanishing (`main.tex:39`): for any finite tree `T` with
`2 < Fintype.card V`, `2 ≤ k`, and `Odd k`, `T.steinerHyperdet k = 0`. -/
theorem steinerHyperdet_tree_eq_zero_of_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 < Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    T.steinerHyperdet k = 0 :=
  hT.steinerHyperdet_eq_zero_of_odd hcard hk hodd

/-- Two-vertex iff characterization (`main.tex:39-43`): for any two-vertex tree `T` and `2 ≤ k`,
`T.steinerHyperdet k = 0 ↔ k % 6 = 1`. -/
theorem steinerHyperdet_tree_eq_zero_iff_of_card_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : Fintype.card V = 2) {k : ℕ} (hk : 2 ≤ k) :
    T.steinerHyperdet k = 0 ↔ k % 6 = 1 := by
  obtain ⟨e⟩ := hT.nonempty_iso_of_card_le_three SimpleGraph.isTree_completeGraph_fin_two
    (by simpa using hcard) (by omega)
  rw [e.steinerHyperdet_eq k, steinerHyperdet_completeGraph_fin_two_eq_zero_iff hk]

/-- Sound `←` direction of `\label{thm:mainthm}` (`main.tex:41-43`): for any finite tree `T` and
`2 ≤ k`, if `|V| = 1`, `Odd k ∧ 2 < |V|`, or `k % 6 = 1 ∧ |V| = 2`, then
`T.steinerHyperdet k = 0`. -/
theorem steinerHyperdet_tree_eq_zero_of_conditions {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k)
    (hcond : Fintype.card V = 1 ∨ (Odd k ∧ 2 < Fintype.card V) ∨
      (k % 6 = 1 ∧ Fintype.card V = 2)) :
    T.steinerHyperdet k = 0 := by
  rcases hcond with h1 | ⟨hodd, hgt⟩ | ⟨hmod, h2⟩
  · exact steinerHyperdet_tree_eq_zero_of_card_eq_one T h1 hk
  · exact steinerHyperdet_tree_eq_zero_of_odd hT hgt hk hodd
  · exact (steinerHyperdet_tree_eq_zero_iff_of_card_eq_two hT h2 hk).mpr hmod

/-- Full iff characterization for `n ≤ 2` (`main.tex:39-43`): for any finite tree `T` with
`Fintype.card V ≤ 2` and `2 ≤ k`, `T.steinerHyperdet k = 0` iff `|V| = 1` or
`k % 6 = 1 ∧ |V| = 2`. -/
theorem steinerHyperdet_tree_eq_zero_iff_of_card_le_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hle : Fintype.card V ≤ 2) {k : ℕ} (hk : 2 ≤ k) :
    T.steinerHyperdet k = 0 ↔ Fintype.card V = 1 ∨ (k % 6 = 1 ∧ Fintype.card V = 2) := by
  have hpos : 0 < Fintype.card V := @Fintype.card_pos V _ hT.nonempty
  have hcases : Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases hcases with h1 | h2
  · simp [steinerHyperdet_tree_eq_zero_of_card_eq_one T h1 hk, h1]
  · rw [steinerHyperdet_tree_eq_zero_iff_of_card_eq_two hT h2 hk]
    simp [h2]

end SoundCases

/-! ### Section 2: Case-2 Refutation of `\label{thm:mainthm}` and `\cite{CoTa24b}` -/

section Counterexample

private noncomputable def ccZeta : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

private noncomputable def ccA : ℂ := -(ccZeta + ccZeta ^ 2)

private noncomputable def ccB : ℂ := -(ccZeta + ccZeta ^ 3)

private noncomputable def ccC : ℂ := (1 / 2 : ℂ)

private lemma ccZeta_isPrimitiveRoot : IsPrimitiveRoot ccZeta 5 := by
  simpa [ccZeta] using Complex.isPrimitiveRoot_exp 5 (by decide)

private lemma ccZeta_pow_five : ccZeta ^ 5 = 1 :=
  ccZeta_isPrimitiveRoot.pow_eq_one

private lemma ccZeta_geom_sum :
    1 + ccZeta + ccZeta ^ 2 + ccZeta ^ 3 + ccZeta ^ 4 = 0 := by
  have hne1 : ccZeta ≠ 1 := by
    simpa using ccZeta_isPrimitiveRoot.pow_ne_one_of_pos_of_lt (by decide : (1 : ℕ) ≠ 0)
      (by decide : 1 < 5)
  have hmul : (ccZeta - 1) * (1 + ccZeta + ccZeta ^ 2 + ccZeta ^ 3 + ccZeta ^ 4) = 0 := by
    calc (ccZeta - 1) * (1 + ccZeta + ccZeta ^ 2 + ccZeta ^ 3 + ccZeta ^ 4)
        = ccZeta ^ 5 - 1 := by ring
      _ = 0 := by rw [ccZeta_pow_five, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

private lemma one_sub_ccA_pow_five : (1 - ccA) ^ 5 = ccA ^ 5 := by
  have h1 : 1 - ccA = ccZeta ^ 2 * ccA := by
    have hsum := ccZeta_geom_sum
    dsimp only [ccA]
    linear_combination hsum
  rw [h1, mul_pow, ← pow_mul, show 2 * 5 = 5 * 2 from rfl, pow_mul, ccZeta_pow_five,
    one_pow, one_mul]

private lemma one_sub_ccB_pow_five : (1 - ccB) ^ 5 = ccB ^ 5 := by
  have h1 : 1 - ccB = ccZeta * ccB := by
    have hsum := ccZeta_geom_sum
    dsimp only [ccB]
    linear_combination hsum
  rw [h1, mul_pow, ccZeta_pow_five, one_mul]

private lemma one_sub_ccC_pow_five : (1 - ccC) ^ 5 = ccC ^ 5 := by
  dsimp only [ccC]
  norm_num

private lemma ccA_pow_five_add_ccB_pow_five : ccA ^ 5 + ccB ^ 5 = 11 := by
  have h5 := ccZeta_pow_five
  have hsum := ccZeta_geom_sum
  have hA5 : ccA ^ 5 = 3 - 5 * (ccZeta ^ 2 + ccZeta ^ 3) := by
    dsimp only [ccA]
    have hpow : (ccZeta + ccZeta ^ 2) ^ 5 =
        ccZeta ^ 5 * (1 + 5 * ccZeta + 10 * ccZeta ^ 2 + 10 * ccZeta ^ 3 +
          5 * ccZeta ^ 4 + ccZeta ^ 5) := by ring
    rw [neg_pow, show (-1 : ℂ) ^ 5 = -1 by norm_num, hpow, h5]
    linear_combination -5 * hsum
  have hB5 : ccB ^ 5 = 3 - 5 * (ccZeta + ccZeta ^ 4) := by
    dsimp only [ccB]
    have hpow : (ccZeta + ccZeta ^ 3) ^ 5 =
        ccZeta ^ 5 * (1 + 5 * ccZeta ^ 2 + 10 * ccZeta ^ 4 +
          10 * ccZeta * ccZeta ^ 5 + 5 * ccZeta ^ 3 * ccZeta ^ 5 + (ccZeta ^ 5) ^ 2) := by
      ring
    rw [neg_pow, show (-1 : ℂ) ^ 5 = -1 by norm_num, hpow, h5]
    linear_combination -5 * hsum
  rw [hA5, hB5]
  linear_combination -5 * hsum

private lemma cooper_leaf_power_sum :
    31 * (1 - ccA ^ 5) + 31 * (1 - ccB ^ 5) + 288 * (1 - ccC ^ 5) = 0 := by
  have hAB := ccA_pow_five_add_ccB_pow_five
  dsimp only [ccC]
  linear_combination -31 * hAB

/-- Cooper's nonzero vector in `ℂ ^ 351` annihilating the contraction of
`(starFin 350).steinerHypermatrix 6`: with `ζ = exp(2πi/5)`, `a = -(ζ + ζ²)`, `b = -(ζ + ζ³)`,
`c = 1/2`, it assigns `a` to `31` leaves, `b` to `31` leaves, `c` to `288` leaves, and
`1 - (31a + 31b + 288c)` to the center `0`. -/
noncomputable def cooperCounterexampleVec : Fin 351 → ℂ :=
  Fin.cases (1 - (31 * ccA + 31 * ccB + 288 * ccC)) fun v : Fin 350 ↦
    if (v : ℕ) < 31 then ccA else if (v : ℕ) < 62 then ccB else ccC

/-- Definitional unfolding of `cooperCounterexampleVec`. -/
theorem cooperCounterexampleVec_def :
    cooperCounterexampleVec =
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
      let a : ℂ := -(ζ + ζ ^ 2)
      let b : ℂ := -(ζ + ζ ^ 3)
      let c : ℂ := (1 / 2 : ℂ)
      Fin.cases (1 - (31 * a + 31 * b + 288 * c)) fun v : Fin 350 ↦
        if (v : ℕ) < 31 then a else if (v : ℕ) < 62 then b else c := by
  rfl

private lemma cooperCounterexampleVec_zero_eq :
    cooperCounterexampleVec 0 = 1 - (31 * ccA + 31 * ccB + 288 * ccC) := by
  rfl

private lemma cooperCounterexampleVec_succ_eq (v : Fin 350) :
    cooperCounterexampleVec v.succ =
      if (v : ℕ) < 31 then ccA else if (v : ℕ) < 62 then ccB else ccC := by
  rfl

private lemma sum_fin350_piecewise (f : ℂ → ℂ) :
    (∑ v : Fin 350,
      f (if (v : ℕ) < 31 then ccA else if (v : ℕ) < 62 then ccB else ccC)) =
      31 * f ccA + 31 * f ccB + 288 * f ccC := by
  let g : ℕ → ℂ := fun i ↦ f (if i < 31 then ccA else if i < 62 then ccB else ccC)
  change (∑ v : Fin 350, g v) = 31 * f ccA + 31 * f ccB + 288 * f ccC
  rw [Fin.sum_univ_eq_sum_range g 350]
  rw [show (350 : ℕ) = 62 + 288 from rfl, Finset.sum_range_add]
  rw [show (62 : ℕ) = 31 + 31 from rfl, Finset.sum_range_add]
  have h1 : (∑ i ∈ Finset.range 31, g i) = 31 * f ccA := by
    have hpt : ∀ i ∈ Finset.range 31, g i = f ccA := fun i hi ↦ by
      have hi31 : i < 31 := Finset.mem_range.mp hi
      simp [g, hi31]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have h2 : (∑ i ∈ Finset.range 31, g (31 + i)) = 31 * f ccB := by
    have hpt : ∀ i ∈ Finset.range 31, g (31 + i) = f ccB := fun i hi ↦ by
      have hi31 : i < 31 := Finset.mem_range.mp hi
      have hn31 : ¬ (31 + i < 31) := by omega
      have h62 : 31 + i < 62 := by omega
      simp [g, hn31, h62]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have h3 : (∑ i ∈ Finset.range 288, g (31 + 31 + i)) = 288 * f ccC := by
    have hpt : ∀ i ∈ Finset.range 288, g (31 + 31 + i) = f ccC := fun i _ ↦ by
      have hn31 : ¬ (31 + 31 + i < 31) := by omega
      have hn62 : ¬ (31 + 31 + i < 62) := by omega
      simp [g, hn31, hn62]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  rw [h1, h2, h3]

/-- `cooperCounterexampleVec` is nonzero (`cooperCounterexampleVec ⟨63, _⟩ = 1 / 2 ≠ 0`). -/
theorem cooperCounterexampleVec_ne_zero : cooperCounterexampleVec ≠ 0 := by
  intro h0
  have h63 := congrFun h0 ((⟨62, by decide⟩ : Fin 350).succ)
  rw [cooperCounterexampleVec_succ_eq] at h63
  simp only [Pi.zero_apply] at h63
  norm_num [ccC] at h63

/-- The coordinate sum of `cooperCounterexampleVec` equals `1`. -/
theorem sum_cooperCounterexampleVec :
    (∑ z : Fin 351, cooperCounterexampleVec z) = 1 := by
  rw [Fin.sum_univ_succ, cooperCounterexampleVec_zero_eq]
  simp_rw [cooperCounterexampleVec_succ_eq]
  rw [sum_fin350_piecewise (fun z ↦ z)]
  ring

private lemma one_sub_cooperCounterexampleVec_succ_pow_five (v : Fin 350) :
    (1 - cooperCounterexampleVec v.succ) ^ 5 = (cooperCounterexampleVec v.succ) ^ 5 := by
  rw [cooperCounterexampleVec_succ_eq]
  split_ifs
  · exact one_sub_ccA_pow_five
  · exact one_sub_ccB_pow_five
  · exact one_sub_ccC_pow_five

private lemma starFin_leaf_edge_inj {m : ℕ} :
    Function.Injective (fun v : Fin m ↦ s((0 : Fin (m + 1)), v.succ)) := by
  intro v₁ v₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, hv⟩ | ⟨h0, _⟩
  · exact Fin.succ_inj.mp hv
  · exact False.elim (Fin.succ_ne_zero v₂ h0.symm)

/-- The contraction of `(starFin 350).steinerHypermatrix 6` with `cooperCounterexampleVec`
vanishes identically (`0 : Fin 351 → ℂ`). -/
theorem contract_starFin_350_six_cooperCounterexampleVec :
    Hypermatrix.contract
      ((starFin 350).steinerHypermatrix 6 : Hypermatrix 6 (Fin 351) ℂ)
      cooperCounterexampleVec = 0 := by
  funext y
  have hT := isTree_starFin 350
  rw [hT.contract_steinerHypermatrix_eq_sum (by decide : 1 ≤ 6) cooperCounterexampleVec y,
    starFin_edgeFinset 350, Finset.sum_image (fun v₁ _ v₂ _ h ↦ starFin_leaf_edge_inj h)]
  have hterm (v : Fin 350) :
      Sym2.lift
          ⟨fun u w ↦
            (∑ z : Fin 351, cooperCounterexampleVec z) ^ (6 - 1) -
              ((if y ∈ (starFin 350).edgeSide u w then
                  ∑ z ∈ (starFin 350).edgeSide u w, cooperCounterexampleVec z else 0) +
               (if y ∈ (starFin 350).edgeSide w u then
                  ∑ z ∈ (starFin 350).edgeSide w u, cooperCounterexampleVec z else 0)) ^
                (6 - 1),
          fun _ _ ↦ by simp only [add_comm]⟩ s((0 : Fin 351), v.succ) =
        1 - (cooperCounterexampleVec v.succ) ^ 5 := by
    have hadj : (starFin 350).Adj 0 v.succ :=
      (starFin_adj 350 0 v.succ).mpr (Or.inl ⟨rfl, v.succ_ne_zero⟩)
    rw [hT.contract_steinerHypermatrix_edge_term hadj cooperCounterexampleVec y,
      sum_cooperCounterexampleVec, show (6 - 1 : ℕ) = 5 from rfl, one_pow,
      starFin_edgeSide_center 350 v, starFin_edgeSide_leaf 350 v, Finset.sum_singleton]
    have hcompl_sum :
        (∑ z ∈ ({v.succ} : Finset (Fin 351))ᶜ, cooperCounterexampleVec z) =
          1 - cooperCounterexampleVec v.succ := by
      have hpart := Finset.sum_add_sum_compl ({v.succ} : Finset (Fin 351))
        cooperCounterexampleVec
      rw [Finset.sum_singleton, sum_cooperCounterexampleVec] at hpart
      linear_combination hpart
    rw [hcompl_sum]
    by_cases hy : y ∈ ({v.succ} : Finset (Fin 351))ᶜ
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim,
        one_sub_cooperCounterexampleVec_succ_pow_five v]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
  simp_rw [hterm, cooperCounterexampleVec_succ_eq]
  rw [sum_fin350_piecewise (fun z ↦ 1 - z ^ 5)]
  exact cooper_leaf_power_sum

/-- **Vanishing of `det(D_6(K_{1,350}))`**: `(starFin 350).steinerHyperdet 6 = 0`. -/
theorem starFin_350_steinerHyperdet_six_eq_zero :
    (starFin 350).steinerHyperdet 6 = 0 := by
  have hc_det :
      (((starFin 350).steinerHyperdet 6 : ℝ) : ℂ) =
        ((starFin 350).steinerHypermatrix 6 : Hypermatrix 6 (Fin 351) ℂ).resultantDet
          (by decide : 2 ≤ 6) := by
    change Complex.ofRealHom ((starFin 350).steinerHyperdet 6) = _
    rw [(starFin 350).steinerHyperdet_eq_resultantDet (by decide : 2 ≤ 6),
      Hypermatrix.map_resultantDet (by decide : 2 ≤ 6) Complex.ofRealHom]
    congr 1
    funext m
    exact SimpleGraph.steinerHypermatrix_map Complex.ofRealHom (starFin 350) 6 m
  have hc_zero :
      ((starFin 350).steinerHypermatrix 6 : Hypermatrix 6 (Fin 351) ℂ).resultantDet
          (by decide : 2 ≤ 6) = 0 :=
    (Hypermatrix.resultantDet_eq_zero_iff_exists_nonzero_contract_eq_zero (by decide : 2 ≤ 6)
      ((starFin 350).steinerHypermatrix 6 : Hypermatrix 6 (Fin 351) ℂ)).mpr
        ⟨cooperCounterexampleVec, cooperCounterexampleVec_ne_zero,
          contract_starFin_350_six_cooperCounterexampleVec⟩
  rw [hc_zero] at hc_det
  exact Complex.ofReal_eq_zero.mp hc_det

/-- **Refutation of `\cite{CoTa24b}` (`main.tex:39`)**: there exists a finite tree `T` with
`2 < Fintype.card V` and an even order `k ≥ 2` such that `T.steinerHyperdet k = 0` (witnessed
by `starFin 350` on `Fin 351` at `k = 6`). -/
theorem exists_even_order_tree_steinerHyperdet_eq_zero :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (k : ℕ),
      T.IsTree ∧ 2 ≤ k ∧ 2 < Fintype.card V ∧ Even k ∧ T.steinerHyperdet k = 0 :=
  ⟨Fin 351, inferInstance, starFin 350, 6, isTree_starFin 350, by decide, by simp, ⟨3, rfl⟩,
    starFin_350_steinerHyperdet_six_eq_zero⟩

/-- **Disproof of `\cite{CoTa24b}` (`main.tex:39`)**: the universal non-vanishing claim for
trees on `n > 2` vertices at even orders `k ≥ 2` is false under standard Lean axioms, refuted by
`starFin 350` at `k = 6`. -/
theorem not_coTa24b :
    ¬ (∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      T.IsTree → 2 < Fintype.card V → ∀ k : ℕ, 2 ≤ k → Even k → T.steinerHyperdet k ≠ 0) := by
  intro h
  exact h (Fin 351) (starFin 350) (isTree_starFin 350) (by simp) 6 (by decide) ⟨3, rfl⟩
    starFin_350_steinerHyperdet_six_eq_zero

/-- **Case-2 refutation of `\label{thm:mainthm}` (`main.tex:41-43`)**: the literal universal
iff statement of Theorem `\ref{thm:mainthm}` is false under standard Lean axioms, refuted by
`starFin 350` at even order `k = 6`. -/
theorem not_mainthm :
    ¬ (∀ (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → ∀ k : ℕ, 2 ≤ k →
      (T.steinerHyperdet k = 0 ↔
        Fintype.card V = 1 ∨ (Odd k ∧ 2 < Fintype.card V) ∨
          (k % 6 = 1 ∧ Fintype.card V = 2))) := by
  intro h
  have hiff :=
    (h (Fin 351) (starFin 350) (isTree_starFin 350) 6 (by decide)).mp
      starFin_350_steinerHyperdet_six_eq_zero
  simp only [Fintype.card_fin] at hiff
  rcases hiff with h1 | ⟨hodd, _⟩ | ⟨_, h2⟩
  · omega
  · exact (Nat.not_odd_iff_even.mpr ⟨3, rfl⟩) hodd
  · omega

/-- **Standing-hypothesis non-vacuity**: witnesses that the standing hypotheses of
`\label{thm:mainthm}` are jointly inhabited on genuine finite trees with `2 < |V|` (`pathGraph 4`
at `k = 4`, `starFin 350` at `k = 6`) as well as on `K_2 = completeGraph (Fin 2)` in both the
non-vanishing (`k = 2`, hyperdeterminant `-1 ≠ 0`) and vanishing (`k = 7`, hyperdeterminant `0`)
regimes. -/
theorem standing_hypotheses_nonvacuous :
    ((SimpleGraph.pathGraph 4).IsTree ∧ 2 < Fintype.card (Fin 4) ∧ (2 : ℕ) ≤ 4) ∧
      ((SimpleGraph.completeGraph (Fin 2)).IsTree ∧ Fintype.card (Fin 2) = 2 ∧
        (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 2 = -1 ∧
        (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 2 ≠ 0 ∧
        (SimpleGraph.completeGraph (Fin 2)).steinerHyperdet 7 = 0) ∧
      ((starFin 350).IsTree ∧ 2 < Fintype.card (Fin 351) ∧ (2 : ℕ) ≤ 6 ∧ Even 6 ∧
        (starFin 350).steinerHyperdet 6 = 0) :=
  ⟨⟨SimpleGraph.isTree_pathGraph_add_one 3, by simp, by decide⟩,
    ⟨SimpleGraph.isTree_completeGraph_fin_two, Fintype.card_fin 2,
      steinerHyperdet_completeGraph_fin_two_order_two.1,
      steinerHyperdet_completeGraph_fin_two_order_two.2,
      steinerHyperdet_completeGraph_fin_two_order_seven⟩,
    ⟨isTree_starFin 350, by simp, by decide, ⟨3, rfl⟩,
      starFin_350_steinerHyperdet_six_eq_zero⟩⟩

end Counterexample

/-! ### Section 3: Section 3 Conclusion Notes (`main.tex:210-226`) -/

section ConclusionNotes

/-- Conjecture 1 remark (`main.tex:210`): `T₁.steinerHyperdet k = T₂.steinerHyperdet k` for any
two trees of equal cardinality `≤ 3`. -/
theorem conjectureOne_holds_of_card_le_three {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) (hle : Fintype.card V ≤ 3) (k : ℕ) :
    T₁.steinerHyperdet k = T₂.steinerHyperdet k :=
  hT₁.steinerHyperdet_eq_of_card_le_three hT₂ hcard hle k

/-- Conjecture 1 remark (`main.tex:210`): `T₁.steinerHyperdet k = T₂.steinerHyperdet k` for any
two trees of equal cardinality at any odd order `k`. -/
theorem conjectureOne_holds_of_odd {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) {k : ℕ} (hodd : Odd k) :
    T₁.steinerHyperdet k = T₂.steinerHyperdet k :=
  hT₁.steinerHyperdet_eq_of_odd hT₂ hcard hodd

/-- Conjecture 2 base case (`main.tex:212-214`): `T.SteinerHypermatrixSignAt k` holds whenever
`Fintype.card V = 1` and `2 ≤ k`. -/
theorem conjectureTwo_holds_of_card_eq_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hcard : Fintype.card V = 1) {k : ℕ} (hk : 2 ≤ k) :
    T.SteinerHypermatrixSignAt k :=
  T.steinerHypermatrixSignAt_of_card_eq_one hcard hk

/-- Conjecture 2 base case (`main.tex:212-214`): `T.SteinerHypermatrixSignAt k` holds for every
two-vertex tree `T` and `2 ≤ k`. -/
theorem conjectureTwo_holds_of_card_eq_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) {k : ℕ} (hk : 2 ≤ k) :
    T.SteinerHypermatrixSignAt k := by
  obtain ⟨e⟩ := hT.nonempty_iso_of_card_le_three SimpleGraph.isTree_completeGraph_fin_two
    (by simpa using hcard) (by omega)
  rw [SimpleGraph.steinerHypermatrixSignAt_iff, e.steinerHyperdet_eq k, hcard]
  intro hne
  have hsign := (SimpleGraph.steinerHypermatrixSignAt_iff _ _).mp
    (SimpleGraph.steinerHypermatrixSignAt_completeGraph_fin_two hk) hne
  simpa using hsign

/-- Conjecture 2 odd-order case (`main.tex:212-214`): `T.SteinerHypermatrixSignAt k` holds for
every finite tree `T` with `2 < Fintype.card V`, `2 ≤ k`, and `Odd k`. -/
theorem conjectureTwo_holds_of_odd_of_two_lt_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 < Fintype.card V) {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    T.SteinerHypermatrixSignAt k :=
  hT.steinerHypermatrixSignAt_of_odd hcard hk hodd

/-- Question 2 base case (`main.tex:224-226`): for every finite graph `G` with
`Fintype.card V ≤ 2` and every `2 ≤ k`, the Steiner spectral radius of `G` is bounded above by
that of `SimpleGraph.pathGraph (Fintype.card V)`. -/
theorem questionTwo_base_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hle : Fintype.card V ≤ 2) {k : ℕ} (hk : 2 ≤ k) :
    (G.steinerHypermatrix k : Hypermatrix k V ℝ).spectralRadius ≤
      ((SimpleGraph.pathGraph (Fintype.card V)).steinerHypermatrix k :
        Hypermatrix k (Fin (Fintype.card V)) ℝ).spectralRadius :=
  SimpleGraph.steinerSpectralRadius_pathMax_of_card_le_two G hle hk

end ConclusionNotes

end Papers.arxiv_2403_02287
