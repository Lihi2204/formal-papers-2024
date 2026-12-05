module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge and Zixiang Xu and Chi Hoi Yip
   and Shengtong Zhang and Xiaochen Zhao, "The Frankl-Pach upper bound is not tight for any
   uniformity", arXiv:2412.11901 (v2), https://arxiv.org/abs/2412.11901 (DOI:
   https://doi.org/10.1016/j.jcta.2025.106078). Original paper copyright (c) 2024-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FranklPach
public import PaperLib.Combinatorics.SetFamily.LovaszShadow
public import Papers.arxiv_2412_11901.Polynomials

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Strict Improvement of the Frankl–Pach Bound for All Uniformities

This module formalizes Section 3 and the main theorem of Gennian Ge, Zixiang Xu, Chi Hoi Yip,
Shengtong Zhang, and Xiaochen Zhao, *The Frankl-Pach upper bound is not tight for any uniformity*
(`JCTA_RevisionV1.tex`), establishing that for every `d ≥ 1` (in particular
every `d ≥ 2`) and `n ≥ 2 * d + 2`, any `(d + 1)`-uniform set system `ℱ` on an `n`-element ground
set with VC-dimension at most `d` satisfies the strict inequality `#ℱ < n.choose d`.

## Main declarations

* `exactOneClaimMvPoly`, `exactOneClaimMvPoly_def`,
  `exactOneClaimMvPoly_inl`, `exactOneClaimMvPoly_inr_inl`,
  `exactOneClaimMvPoly_inr_inr`, `totalDegree_exactOneClaimMvPoly_le`,
  `evalCharVecLinearMap_exactOneClaimMvPoly_mem_multilinearSubmodule`: the augmented
  multilinear polynomial family combining an extra forbidden-intersection polynomial `y_{Y, Z}`
  (`forbiddenMvPoly ℝ Y Z`), the family polynomials `{f_F}_{F ∈ ℱ}`, and the degree-drop
  polynomials `{h_H}_{#H < d}`.
* `linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly`,
  `linearIndependent_exactOneClaimMvPoly`,
  `card_add_one_le_choose_of_card_filter_ne_one`,
  `existsUnique_mem_inter_eq_and_eq_of_card_eq_choose`,
  `existsUnique_mem_inter_eq_and_eq_of_subset_powersetCard`,
  `exists_nontrivial_linearIndependent_exactOneClaimMvPoly_fin_four`: Schur-complement
  block-elimination linear independence when `#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1`, the resulting
  bound `#ℱ + 1 ≤ (Fintype.card α).choose d`, the unique-realization structural consequence when
  `#ℱ = (Fintype.card α).choose d`, and a `[Nontrivial]` witness on `Fin 4`.
* `abs_choose_real_lt_one_of_pos_of_le`, `exists_counterexample_lovasz_kk_pos_empty`,
  `choose_le_card_shadow_and_eq_mul_div_of_lt`,
  `choose_le_card_shadow_and_eq_mul_div_of_pos_of_nonempty`: unit-ball bound
  `|Ring.choose α (d + 1)| < 1` on `(0, d]`, the empty-family counterexample to the unguarded
  real Kruskal–Katona statement at `α = d`, and the guarded real Kruskal–Katona shadow and
  absorption theorems under `(d : ℝ) < α` or `0 < α ∧ 𝒢.Nonempty`.
* `exists_counterexample_impossible_zero_fin_two`,
  `not_exists_indexed_powersetCard_card_eq_choose_exactOne_inter_ne`,
  `not_exists_sized_card_eq_choose_exactOne_inter_ne`: `d = 0, n = 2` boundary witness when
  `1 ≤ d` is omitted, and the impossibility of attaining `#ℱ = n.choose d` under the
  unique-realization and forbidden-intersection conditions for `1 ≤ d` and `2 * d + 2 ≤ n`.
* `card_lt_choose_of_sized_vcDim_le`,
  `card_lt_choose_of_subset_powersetCard_vcDim_le`,
  `exists_nontrivial_main_theorem_witness_fin_six`: strict improvement
  `#ℱ < (Fintype.card α).choose d` for `1 ≤ d` and `2 * d + 2 ≤ Fintype.card α` on arbitrary finite
  ground types, the paper's exact formulation on `Fin n` for `2 ≤ d`, and a concrete `[Nontrivial]`
  star-family witness on `Fin 6` at `d = 2`.

## Source correspondence

From `JCTA_RevisionV1.tex`:

- Extra polynomial `y_{Y, Z}` (lines 213–217): `exactOneClaimMvPoly`,
  `exactOneClaimMvPoly_def`, `exactOneClaimMvPoly_inl`,
  `exactOneClaimMvPoly_inr_inl`, `exactOneClaimMvPoly_inr_inr`,
  `totalDegree_exactOneClaimMvPoly_le`,
  `evalCharVecLinearMap_exactOneClaimMvPoly_mem_multilinearSubmodule`.
- Claim 3.1 (lines 219–260):
  `linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly`,
  `linearIndependent_exactOneClaimMvPoly`,
  `card_add_one_le_choose_of_card_filter_ne_one`,
  `existsUnique_mem_inter_eq_and_eq_of_card_eq_choose`,
  `existsUnique_mem_inter_eq_and_eq_of_subset_powersetCard`,
  `exists_nontrivial_linearIndependent_exactOneClaimMvPoly_fin_four`.
- Theorem 3.2 (lines 266–269): `abs_choose_real_lt_one_of_pos_of_le`,
  `exists_counterexample_lovasz_kk_pos_empty`,
  `choose_le_card_shadow_and_eq_mul_div_of_lt`,
  `choose_le_card_shadow_and_eq_mul_div_of_pos_of_nonempty`.
- Proposition 3.3 (lines 273–297):
  `exists_counterexample_impossible_zero_fin_two`,
  `not_exists_indexed_powersetCard_card_eq_choose_exactOne_inter_ne`,
  `not_exists_sized_card_eq_choose_exactOne_inter_ne`.
- Theorem 1.4 (lines 157–159): `card_lt_choose_of_sized_vcDim_le`,
  `card_lt_choose_of_subset_powersetCard_vcDim_le`,
  `exists_nontrivial_main_theorem_witness_fin_six`.
-/

@[expose] public section

open scoped FinsetFamily

namespace Papers.arxiv_2412_11901

open Finset

/-- For any `d : ℕ` and real number `α` with `0 < α ≤ d`, the real binomial coefficient satisfies
`|Ring.choose α (d + 1)| < 1`. -/
theorem abs_choose_real_lt_one_of_pos_of_le {d : ℕ} {α : ℝ} (hpos : 0 < α) (hle : α ≤ d) :
    |Ring.choose α (d + 1)| < 1 := by
  induction d with
  | zero =>
    rw [Nat.cast_zero] at hle
    linarith
  | succ k ih =>
    have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have habs_abs : (((k + 1 : ℕ) : ℝ) + 1) * |Ring.choose α (k + 2)| =
        |α - ((k + 1 : ℕ) : ℝ)| * |Ring.choose α (k + 1)| := by
      have hid := Ring.choose_real_sub_one_add_one α (k + 1)
      have hcongr := congrArg abs hid
      rwa [abs_mul, abs_mul, abs_of_pos hk2_pos] at hcongr
    suffices hlt_mul :
        |α - ((k + 1 : ℕ) : ℝ)| * |Ring.choose α (k + 1)| < ((k + 1 : ℕ) : ℝ) + 1 by
      nlinarith
    have hsub_nonpos : α - ((k + 1 : ℕ) : ℝ) ≤ 0 := sub_nonpos.mpr hle
    have habs_sub : |α - ((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) - α := by
      rw [abs_of_nonpos hsub_nonpos, neg_sub]
    rcases le_or_gt α (k : ℝ) with hαk | hαk
    · have hch_le : |Ring.choose α (k + 1)| ≤ 1 := (ih hαk).le
      have hfac_nonneg : 0 ≤ |α - ((k + 1 : ℕ) : ℝ)| := abs_nonneg _
      calc
        |α - ((k + 1 : ℕ) : ℝ)| * |Ring.choose α (k + 1)|
            ≤ |α - ((k + 1 : ℕ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left hch_le hfac_nonneg
        _ = ((k + 1 : ℕ) : ℝ) - α := by rw [mul_one, habs_sub]
        _ < ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    · have hch_pos : 0 < Ring.choose α (k + 1) :=
        Ring.choose_real_pos_of_sub_one_lt (Nat.succ_pos k) (by simpa using hαk)
      have hch_le_one : Ring.choose α (k + 1) ≤ 1 := by
        have hmono := (Ring.strictMonoOn_choose_real (r := k + 1) (Nat.succ_pos k)).monotoneOn
        have hmem_α : α ∈ Set.Ici (((k + 1 - 1 : ℕ) : ℝ)) := by
          rw [Set.mem_Ici, Nat.add_sub_cancel]
          exact hαk.le
        have hmem_k1 : ((k + 1 : ℕ) : ℝ) ∈ Set.Ici (((k + 1 - 1 : ℕ) : ℝ)) := by
          rw [Set.mem_Ici, Nat.add_sub_cancel]
          exact_mod_cast Nat.le_succ k
        calc
          Ring.choose α (k + 1) ≤ Ring.choose ((k + 1 : ℕ) : ℝ) (k + 1) :=
            hmono hmem_α hmem_k1 hle
          _ = 1 := by rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
      have habs_ch_le : |Ring.choose α (k + 1)| ≤ 1 := by
        rwa [abs_of_pos hch_pos]
      have hfac_lt_one : |α - ((k + 1 : ℕ) : ℝ)| < 1 := by
        rw [habs_sub]
        push_cast
        linarith
      calc
        |α - ((k + 1 : ℕ) : ℝ)| * |Ring.choose α (k + 1)|
            ≤ |α - ((k + 1 : ℕ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left habs_ch_le (abs_nonneg _)
        _ < 1 := by rw [mul_one]; exact hfac_lt_one
        _ < ((k + 1 : ℕ) : ℝ) + 1 := by
          have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith

/-! ### Augmented polynomial family and unique-realization claim -/

private lemma eval_forbiddenMvPoly_mul_eq_boole {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Finset α)} {B : Finset α → Finset α} {Y Z : Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F))
    (hY_notMem : Y ∉ ℱ) (hY_card : #Y = d + 1) (hZY : Z ⊂ Y) {F : Finset α} (hF : F ∈ ℱ) :
    MvPolynomial.eval (charVec ℝ F) (forbiddenMvPoly ℝ Y Z) *
        MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F (B F)) =
      if F ∩ Y = Z ∧ B F = Z then 1 else 0 := by
  have hFY_ne : F ≠ Y := fun hEq ↦ hY_notMem (hEq ▸ hF)
  rw [eval_charVec_forbiddenMvPoly_of_card_eq_of_ne hZY.subset ((hℱ hF).trans hY_card.symm) hFY_ne,
    eval_charVec_forbiddenMvPoly_of_card_eq_of_ne (hB F hF).subset
      (hY_card.trans (hℱ hF).symm) hFY_ne.symm,
    inter_comm Y F]
  by_cases hcond : F ∩ Y = Z ∧ B F = Z
  · rw [ite_eq_left hcond, ite_eq_left hcond.1, ite_eq_left (hcond.1.trans hcond.2.symm)]
    have hcard_sdiff : #(F \ B F) = #(Y \ Z) := by
      have h1 := card_sdiff_add_card_eq_card (hB F hF).subset
      have h2 := card_sdiff_add_card_eq_card hZY.subset
      have hBF_card : #(B F) = #Z := congrArg Finset.card hcond.2
      have hF_eq : #F = d + 1 := hℱ hF
      omega
    rw [hcard_sdiff, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · rw [ite_eq_right hcond]
    by_cases hFY : F ∩ Y = Z
    · have hBF_ne : F ∩ Y ≠ B F := fun hEq ↦ hcond ⟨hFY, (hFY.symm.trans hEq).symm⟩
      rw [ite_eq_right hBF_ne, mul_zero]
    · rw [ite_eq_right hFY, zero_mul]

section ExactOneClaim

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The augmented multilinear polynomial family indexed by
`Unit ⊕ ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d))`, mapping `Sum.inl ()` to the extra
forbidden-intersection polynomial `forbiddenMvPoly ℝ Y Z`, `Sum.inr (Sum.inl F)` to
`forbiddenMvPoly ℝ F.1 (B F.1)`, and `Sum.inr (Sum.inr H)` to `degDropMvPoly ℝ d H.1`. -/
noncomputable def exactOneClaimMvPoly (d : ℕ) (ℱ : Finset (Finset α))
    (B : Finset α → Finset α) (Y Z : Finset α) :
    Unit ⊕ ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d)) → MvPolynomial α ℝ :=
  Sum.elim (fun () ↦ forbiddenMvPoly ℝ Y Z)
    (Sum.elim (fun F ↦ forbiddenMvPoly ℝ F.1 (B F.1))
      (fun H ↦ degDropMvPoly ℝ d H.1))

/-- Definitional unfolding of `exactOneClaimMvPoly`. -/
theorem exactOneClaimMvPoly_def (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (Y Z : Finset α) :
    exactOneClaimMvPoly d ℱ B Y Z =
      Sum.elim (fun () ↦ forbiddenMvPoly ℝ Y Z)
        (Sum.elim (fun F ↦ forbiddenMvPoly ℝ F.1 (B F.1))
          (fun H ↦ degDropMvPoly ℝ d H.1)) :=
  rfl

@[simp, grind =]
theorem exactOneClaimMvPoly_inl (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (Y Z : Finset α) (u : Unit) :
    exactOneClaimMvPoly d ℱ B Y Z (Sum.inl u) = forbiddenMvPoly ℝ Y Z :=
  rfl

@[simp, grind =]
theorem exactOneClaimMvPoly_inr_inl (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (Y Z : Finset α) (F : ↥ℱ) :
    exactOneClaimMvPoly d ℱ B Y Z (Sum.inr (Sum.inl F)) = forbiddenMvPoly ℝ F.1 (B F.1) :=
  rfl

@[simp, grind =]
theorem exactOneClaimMvPoly_inr_inr (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (Y Z : Finset α) (H : ↥(univ.filter (fun H : Finset α ↦ #H < d))) :
    exactOneClaimMvPoly d ℱ B Y Z (Sum.inr (Sum.inr H)) = degDropMvPoly ℝ d H.1 :=
  rfl

/-- Every polynomial in `exactOneClaimMvPoly d ℱ B Y Z` has total degree at most `d` whenever `ℱ`
is `(d + 1)`-sized, `B F ⊂ F` for all `F ∈ ℱ`, `#Y = d + 1`, and `Z ⊂ Y`. -/
theorem totalDegree_exactOneClaimMvPoly_le {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} {Y Z : Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, B F ⊂ F) (hY : #Y = d + 1) (hZY : Z ⊂ Y)
    (i : Unit ⊕ ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d))) :
    (exactOneClaimMvPoly d ℱ B Y Z i).totalDegree ≤ d := by
  rcases i with u | F | H
  · rw [exactOneClaimMvPoly_inl]
    exact totalDegree_forbiddenMvPoly_le hY hZY
  · rw [exactOneClaimMvPoly_inr_inl]
    exact totalDegree_forbiddenMvPoly_le (hℱ F.2) (hB F.1 F.2)
  · rw [exactOneClaimMvPoly_inr_inr]
    exact totalDegree_degDropMvPoly_le (mem_filter.mp H.2).2

/-- Under `evalCharVecLinearMap ℝ α`, every polynomial in `exactOneClaimMvPoly d ℱ B Y Z` maps into
`multilinearSubmodule ℝ α d`. -/
theorem evalCharVecLinearMap_exactOneClaimMvPoly_mem_multilinearSubmodule {d : ℕ}
    {ℱ : Finset (Finset α)} {B : Finset α → Finset α} {Y Z : Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hB : ∀ F ∈ ℱ, B F ⊂ F) (hY : #Y = d + 1)
    (hZY : Z ⊂ Y) (i : Unit ⊕ ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d))) :
    evalCharVecLinearMap ℝ α (exactOneClaimMvPoly d ℱ B Y Z i) ∈
      multilinearSubmodule ℝ α d :=
  evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le
    (totalDegree_exactOneClaimMvPoly_le hℱ hB hY hZY i)

/-- **Schur-Complement Linear Independence on the Boolean Cube**: if `ℱ` is `(d + 1)`-sized with
forbidden subsets `B F ⊂ F`, `Y ∉ ℱ` has `#Y = d + 1`, `Z ⊂ Y`, and
`#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1`, then the Boolean-cube evaluations of
`exactOneClaimMvPoly d ℱ B Y Z` are `ℝ`-linearly independent. -/
theorem linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly {d : ℕ}
    {ℱ : Finset (Finset α)} {B : Finset α → Finset α} {Y Z : Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F))
    (hY_notMem : Y ∉ ℱ) (hY_card : #Y = d + 1) (hZY : Z ⊂ Y)
    (hm₀ : #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1) :
    LinearIndependent ℝ (fun i ↦ evalCharVecLinearMap ℝ α (exactOneClaimMvPoly d ℱ B Y Z i)) := by
  let ℋ : Finset (Finset α) := univ.filter (fun H : Finset α ↦ #H < d)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ S : Finset α,
      c (Sum.inl ()) * MvPolynomial.eval (charVec ℝ S) (forbiddenMvPoly ℝ Y Z) +
        (∑ F : ↥ℱ,
          c (Sum.inr (Sum.inl F)) *
            MvPolynomial.eval (charVec ℝ S) (forbiddenMvPoly ℝ F.1 (B F.1))) +
        (∑ H : ↥ℋ,
          c (Sum.inr (Sum.inr H)) *
            MvPolynomial.eval (charVec ℝ S) (degDropMvPoly ℝ d H.1)) = 0 := fun S ↦ by
    have hS := congr_fun hc S
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, exactOneClaimMvPoly_inl,
      exactOneClaimMvPoly_inr_inl, exactOneClaimMvPoly_inr_inr, evalCharVecLinearMap_apply,
      Pi.zero_apply] at hS
    rw [add_assoc]
    exact hS
  have hβ_eq : ∀ F : ↥ℱ,
      c (Sum.inr (Sum.inl F)) =
        c (Sum.inl ()) * MvPolynomial.eval (charVec ℝ F.1) (forbiddenMvPoly ℝ Y Z) := fun F ↦ by
    have hev := heval F.1
    have hH0 : ∑ H : ↥ℋ,
        c (Sum.inr (Sum.inr H)) *
          MvPolynomial.eval (charVec ℝ F.1) (degDropMvPoly ℝ d H.1) = 0 :=
      sum_eq_zero fun H _ ↦ by
        rw [eval_charVec_degDropMvPoly_of_card_eq H.1 (hℱ F.2), mul_zero]
    rw [hH0, add_zero, sum_eq_single F] at hev
    · rw [eval_charVec_forbiddenMvPoly_self (hB F.1 F.2).ssubset] at hev
      linarith
    · intro F' _ hne
      have hFne : F.1 ≠ F'.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
      rw [eval_charVec_forbiddenMvPoly_of_card_eq_of_ne (hB F'.1 F'.2).subset
        ((hℱ F.2).trans (hℱ F'.2).symm) hFne,
        ite_eq_right ((hB F'.1 F'.2).inter_ne_right F.2), mul_zero]
    · exact fun hm ↦ (hm (mem_univ F)).elim
  have hα_zero : c (Sum.inl ()) = 0 := by
    have hev := heval Y
    have hH0 : ∑ H : ↥ℋ,
        c (Sum.inr (Sum.inr H)) *
          MvPolynomial.eval (charVec ℝ Y) (degDropMvPoly ℝ d H.1) = 0 :=
      sum_eq_zero fun H _ ↦ by
        rw [eval_charVec_degDropMvPoly_of_card_eq H.1 hY_card, mul_zero]
    rw [hH0, add_zero, eval_charVec_forbiddenMvPoly_self hZY] at hev
    have hsum_F : (∑ F : ↥ℱ,
        c (Sum.inr (Sum.inl F)) *
          MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F.1 (B F.1))) =
        c (Sum.inl ()) * (#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} : ℝ) := by
      calc
        (∑ F : ↥ℱ,
            c (Sum.inr (Sum.inl F)) *
              MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F.1 (B F.1)))
            = ∑ F : ↥ℱ, c (Sum.inl ()) *
                (MvPolynomial.eval (charVec ℝ F.1) (forbiddenMvPoly ℝ Y Z) *
                  MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F.1 (B F.1))) := by
              refine sum_congr rfl fun F _ ↦ ?_
              rw [hβ_eq F, mul_assoc]
        _ = c (Sum.inl ()) * ∑ F ∈ ℱ.attach,
              (MvPolynomial.eval (charVec ℝ F.1) (forbiddenMvPoly ℝ Y Z) *
                MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F.1 (B F.1))) := by
              rw [← mul_sum, univ_eq_attach]
        _ = c (Sum.inl ()) * ∑ F ∈ ℱ,
              (MvPolynomial.eval (charVec ℝ F) (forbiddenMvPoly ℝ Y Z) *
                MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F (B F))) := by
              rw [sum_attach ℱ fun F ↦
                MvPolynomial.eval (charVec ℝ F) (forbiddenMvPoly ℝ Y Z) *
                  MvPolynomial.eval (charVec ℝ Y) (forbiddenMvPoly ℝ F (B F))]
        _ = c (Sum.inl ()) * ∑ F ∈ ℱ, (if F ∩ Y = Z ∧ B F = Z then (1 : ℝ) else 0) := by
              congr 1
              exact sum_congr rfl fun F hF ↦
                eval_forbiddenMvPoly_mul_eq_boole hℱ hB hY_notMem hY_card hZY hF
        _ = c (Sum.inl ()) * (#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} : ℝ) := by
              rw [sum_boole]
    rw [hsum_F] at hev
    have hmul : c (Sum.inl ()) * (-1 + (#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} : ℝ)) = 0 := by linarith
    refine (mul_eq_zero.mp hmul).resolve_right fun hzero ↦ hm₀ ?_
    have hcast : (#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} : ℝ) = (1 : ℕ) := by
      rw [Nat.cast_one]
      linarith
    exact Nat.cast_injective hcast
  have hβ_zero : ∀ F : ↥ℱ, c (Sum.inr (Sum.inl F)) = 0 := fun F ↦ by
    rw [hβ_eq F, hα_zero, zero_mul]
  have hγ_zero : ∀ k : ℕ, ∀ H : ↥ℋ, #H.1 = k → c (Sum.inr (Sum.inr H)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H₀ hH₀
      have hev := heval H₀.1
      have hF0 : ∑ F : ↥ℱ,
          c (Sum.inr (Sum.inl F)) *
            MvPolynomial.eval (charVec ℝ H₀.1) (forbiddenMvPoly ℝ F.1 (B F.1)) = 0 :=
        sum_eq_zero fun F _ ↦ by rw [hβ_zero F, zero_mul]
      rw [hα_zero, zero_mul, hF0, zero_add, zero_add, sum_eq_single H₀] at hev
      · rw [eval_charVec_degDropMvPoly_self] at hev
        have hlt_d : #H₀.1 < d := (mem_filter.mp H₀.2).2
        have hlt_real : (#H₀.1 : ℝ) < (d : ℝ) := by exact_mod_cast hlt_d
        have hdiag_ne : (#H₀.1 : ℝ) - (d : ℝ) - 1 ≠ 0 := by linarith
        exact (mul_eq_zero.mp hev).resolve_right hdiag_ne
      · intro H _ hne
        by_cases hsub : H.1 ⊆ H₀.1
        · have hssub : H.1 ⊂ H₀.1 :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hne (Subtype.ext hEq)⟩
          rw [ih #H.1 (hH₀ ▸ card_lt_card hssub) H rfl, zero_mul]
        · rw [eval_charVec_degDropMvPoly, ite_eq_right hsub, mul_zero]
      · exact fun hm ↦ (hm (mem_univ H₀)).elim
  rintro (⟨⟩ | F | H)
  · exact hα_zero
  · exact hβ_zero F
  · exact hγ_zero #H.1 H rfl

/-- **Schur-Complement Linear Independence in `MvPolynomial α ℝ`**: if `ℱ` is `(d + 1)`-sized with
forbidden subsets `B F ⊂ F`, `Y ∉ ℱ` has `#Y = d + 1`, `Z ⊂ Y`, and
`#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1`, then `exactOneClaimMvPoly d ℱ B Y Z` is `ℝ`-linearly
independent in `MvPolynomial α ℝ`. -/
theorem linearIndependent_exactOneClaimMvPoly {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} {Y Z : Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) (hY_notMem : Y ∉ ℱ) (hY_card : #Y = d + 1)
    (hZY : Z ⊂ Y) (hm₀ : #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1) :
    LinearIndependent ℝ (exactOneClaimMvPoly d ℱ B Y Z) :=
  LinearIndependent.of_comp (evalCharVecLinearMap ℝ α)
    (linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly hℱ hB hY_notMem hY_card hZY hm₀)

/-- If `ℱ` is `(d + 1)`-sized with forbidden subsets `B F ⊂ F` and some `Y ∉ ℱ` of size `d + 1`
and proper subset `Z ⊂ Y` satisfy `#{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1`, then
`#ℱ + 1 ≤ (Fintype.card α).choose d`. -/
theorem card_add_one_le_choose_of_card_filter_ne_one {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} {Y Z : Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) (hY_notMem : Y ∉ ℱ) (hY_card : #Y = d + 1)
    (hZY : Z ⊂ Y) (hm₀ : #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1) :
    #ℱ + 1 ≤ (Fintype.card α).choose d := by
  have hv_li :=
    linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly hℱ hB hY_notMem hY_card hZY hm₀
  have hv_mem := fun i ↦
    evalCharVecLinearMap_exactOneClaimMvPoly_mem_multilinearSubmodule hℱ
      (fun F hF ↦ (hB F hF).ssubset) hY_card hZY i
  let g : (Unit ⊕ ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d))) →
      multilinearSubmodule ℝ α d :=
    fun i ↦ ⟨evalCharVecLinearMap ℝ α (exactOneClaimMvPoly d ℱ B Y Z i), hv_mem i⟩
  have hg_li : LinearIndependent ℝ g :=
    LinearIndependent.of_comp (Submodule.subtype (multilinearSubmodule ℝ α d)) hv_li
  have hcard_le := hg_li.fintype_card_le_finrank
  have hℋ : #(univ.filter (fun H : Finset α ↦ #H < d)) =
      ∑ i ∈ range d, (Fintype.card α).choose i :=
    card_filter_card_lt_eq_sum_choose d
  rw [finrank_multilinearSubmodule, sum_range_succ, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_coe, Fintype.card_coe, hℋ] at hcard_le
  omega

/-- **Unique-Realization Claim (`Sized` Form)**: if `ℱ` is a `(d + 1)`-sized family of cardinality
`#ℱ = (Fintype.card α).choose d` with forbidden subsets `B F ⊂ F`, then for every `Y ∉ ℱ` with
`#Y = d + 1` and every proper subset `Z ⊂ Y`, there exists a unique `F ∈ ℱ` such that
`F ∩ Y = Z` and `B F = Z`. -/
theorem existsUnique_mem_inter_eq_and_eq_of_card_eq_choose {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) (hcard : #ℱ = (Fintype.card α).choose d)
    {Y : Finset α} (hY_notMem : Y ∉ ℱ) (hY_card : #Y = d + 1) {Z : Finset α} (hZY : Z ⊂ Y) :
    ∃! F, F ∈ ℱ ∧ F ∩ Y = Z ∧ B F = Z := by
  have hm₀ : #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} = 1 := by
    by_contra hne
    have hle := card_add_one_le_choose_of_card_filter_ne_one hℱ hB hY_notMem hY_card hZY hne
    omega
  obtain ⟨F₀, hF₀⟩ := card_eq_one.mp hm₀
  have hmem₀ : F₀ ∈ {F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} := hF₀ ▸ mem_singleton_self F₀
  rw [mem_filter] at hmem₀
  refine ⟨F₀, ⟨hmem₀.1, hmem₀.2⟩, fun F ⟨hF, hFY, hBF⟩ ↦ ?_⟩
  have hmem : F ∈ {F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} := mem_filter.mpr ⟨hF, hFY, hBF⟩
  rwa [hF₀, mem_singleton] at hmem

/-- **Unique-Realization Claim (`powersetCard` Form)**: if `ℱ ⊆ powersetCard (d + 1) univ` has
cardinality `#ℱ = (Fintype.card α).choose d` with forbidden subsets `B F ⊂ F`, then for every
`Y ∈ powersetCard (d + 1) univ \ ℱ` and every `Z ⊂ Y`, there exists a unique `F ∈ ℱ` such that
`F ∩ Y = Z` and `B F = Z`. -/
theorem existsUnique_mem_inter_eq_and_eq_of_subset_powersetCard {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} (hℱ : ℱ ⊆ powersetCard (d + 1) univ)
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) (hcard : #ℱ = (Fintype.card α).choose d)
    {Y : Finset α} (hY : Y ∈ powersetCard (d + 1) univ \ ℱ) {Z : Finset α} (hZY : Z ⊂ Y) :
    ∃! F, F ∈ ℱ ∧ F ∩ Y = Z ∧ B F = Z := by
  have hsz : (ℱ : Set (Finset α)).Sized (d + 1) := fun F hF ↦ (mem_powersetCard.mp (hℱ hF)).2
  obtain ⟨hY_pow, hY_notMem⟩ := mem_sdiff.mp hY
  exact existsUnique_mem_inter_eq_and_eq_of_card_eq_choose hsz hB hcard hY_notMem
    (mem_powersetCard.mp hY_pow).2 hZY

/-- Non-vacuous `[Nontrivial]` witness on `Fin 4` at `d = 1`: the `2`-uniform star family
`ℱ = (powersetCard 2 univ).filter ((0 : Fin 4) ∈ ·)` (`#ℱ = 3`) with `B _ = ∅`, `Y = {1, 2}`, and
`Z = {1}` satisfies all hypotheses of `linearIndependent_exactOneClaimMvPoly`, yielding `ℝ`-linear
independence of `exactOneClaimMvPoly 1 ℱ B Y Z` and `#ℱ + 1 = (Fintype.card (Fin 4)).choose 1`. -/
theorem exists_nontrivial_linearIndependent_exactOneClaimMvPoly_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ (ℱ : Finset (Finset (Fin 4))) (B : Finset (Fin 4) → Finset (Fin 4))
          (Y Z : Finset (Fin 4)),
        (ℱ : Set (Finset (Fin 4))).Sized (1 + 1) ∧
        (∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) ∧
        Y ∉ ℱ ∧
        #Y = 1 + 1 ∧
        Z ⊂ Y ∧
        #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1 ∧
        LinearIndependent ℝ (exactOneClaimMvPoly 1 ℱ B Y Z) ∧
        #ℱ + 1 = (Fintype.card (Fin 4)).choose 1 := by
  let ℱ : Finset (Finset (Fin 4)) :=
    (powersetCard 2 (univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·)
  let B : Finset (Fin 4) → Finset (Fin 4) := fun _ ↦ ∅
  let Y : Finset (Fin 4) := {1, 2}
  let Z : Finset (Fin 4) := {1}
  have hsz : (ℱ : Set (Finset (Fin 4))).Sized (1 + 1) := fun F hF ↦
    (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hF)).1).2
  have hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F) := by
    intro F hF
    have hF_card : #F = 2 := (mem_powersetCard.mp (mem_filter.mp hF).1).2
    have h0F : (0 : Fin 4) ∈ F := (mem_filter.mp hF).2
    rw [hasForbiddenSubset_iff]
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset F, fun hEq ↦ ?_⟩, fun F' hF' hFF' ↦ ?_⟩
    · have hc := congrArg Finset.card hEq
      rw [card_empty, hF_card] at hc
      omega
    · have h0F' : (0 : Fin 4) ∈ F' := (mem_filter.mp hF').2
      have hx₀ : (0 : Fin 4) ∈ F' ∩ F := mem_inter.mpr ⟨h0F', h0F⟩
      rw [hFF'] at hx₀
      exact notMem_empty 0 hx₀
  have hY_notMem : Y ∉ ℱ := by decide
  have hY_card : #Y = 1 + 1 := by decide
  have hZY : Z ⊂ Y := by decide
  have hm₀ : #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1 := by
    have hempty : {F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro F hF
      have hBZ : (∅ : Finset (Fin 4)) = {1} := (mem_filter.mp hF).2.2
      exact notMem_empty (1 : Fin 4) (hBZ ▸ mem_singleton_self 1)
    rw [hempty, card_empty]
    decide
  exact ⟨inferInstance, ℱ, B, Y, Z, hsz, hB, hY_notMem, hY_card, hZY, hm₀,
    linearIndependent_exactOneClaimMvPoly hsz hB hY_notMem hY_card hZY hm₀, by decide⟩

end ExactOneClaim

/-! ### Real-valued Kruskal–Katona shadow bound and empty-family boundary witness -/

section LovaszKK

/-- Counterexample to the unguarded `α > 0` real Kruskal–Katona statement on `Fin 3` at `d = 2`:
taking `α = 2` and `𝒢 = ∅` gives `0 < α`, `(𝒢 : Set _).Sized 3`, and
`(#𝒢 : ℝ) = 0 = Ring.choose 2 3`, while `Ring.choose 2 2 = 1 > 0 = #(∂ 𝒢)` and the absorption
denominator `α - 2` vanishes. -/
theorem exists_counterexample_lovasz_kk_pos_empty :
    ∃ (α : ℝ) (𝒢 : Finset (Finset (Fin 3))),
      0 < α ∧
      (𝒢 : Set (Finset (Fin 3))).Sized (2 + 1) ∧
      (#𝒢 : ℝ) = Ring.choose α (2 + 1) ∧
      ¬ (Ring.choose α 2 ≤ (#(∂ 𝒢) : ℝ)) ∧
      α - (2 : ℝ) = 0 := by
  refine ⟨(2 : ℝ), ∅, by norm_num, fun _ h ↦ (notMem_empty _ h).elim, ?_, ?_, sub_self 2⟩
  · have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [card_empty, Nat.cast_zero, h2, Ring.choose_natCast]
    norm_num
  · have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [shadow_empty, card_empty, Nat.cast_zero, h2, Ring.choose_natCast]
    norm_num

/-- **Repaired Real Kruskal–Katona Theorem under `(d : ℝ) < α`**: for any `(d + 1)`-sized finite
family `𝒢` and real parameter `α > d` satisfying `(#𝒢 : ℝ) = Ring.choose α (d + 1)`, the lower
shadow satisfies `Ring.choose α d ≤ (#(∂ 𝒢) : ℝ)` and
`Ring.choose α d = (#𝒢 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d))`. -/
theorem choose_le_card_shadow_and_eq_mul_div_of_lt {β : Type*} [DecidableEq β] {d : ℕ} {α : ℝ}
    {𝒢 : Finset (Finset β)} (hdα : (d : ℝ) < α) (h𝒢 : (𝒢 : Set (Finset β)).Sized (d + 1))
    (hcard : (#𝒢 : ℝ) = Ring.choose α (d + 1)) :
    Ring.choose α d ≤ (#(∂ 𝒢) : ℝ) ∧
      Ring.choose α d = (#𝒢 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d)) := by
  have hpos_ch : 0 < Ring.choose α (d + 1) :=
    Ring.choose_real_pos_of_sub_one_lt (Nat.succ_pos d) (by simpa using hdα)
  have hpos_card : 0 < #𝒢 := by
    have hreal : (0 : ℝ) < (#𝒢 : ℝ) := hcard ▸ hpos_ch
    exact_mod_cast hreal
  have hone_le_ch : (1 : ℝ) ≤ Ring.choose α (d + 1) := by
    rw [← hcard]
    exact_mod_cast hpos_card
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ α := by
    by_contra! hlt
    have hmono := Ring.strictMonoOn_choose_real (r := d + 1) (Nat.succ_pos d)
    have hmem_α : α ∈ Set.Ici (((d + 1 - 1 : ℕ) : ℝ)) := by
      rw [Set.mem_Ici, Nat.add_sub_cancel]
      exact hdα.le
    have hmem_d1 : ((d + 1 : ℕ) : ℝ) ∈ Set.Ici (((d + 1 - 1 : ℕ) : ℝ)) := by
      rw [Set.mem_Ici, Nat.add_sub_cancel]
      exact_mod_cast Nat.le_succ d
    have hlt_ch : Ring.choose α (d + 1) < Ring.choose ((d + 1 : ℕ) : ℝ) (d + 1) :=
      hmono hmem_α hmem_d1 hlt
    rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at hlt_ch
    linarith
  have hshad : Ring.choose α d ≤ (#(∂ 𝒢) : ℝ) := by
    simpa using choose_pred_le_card_shadow (Nat.succ_pos d) hd1_le h𝒢 hcard.symm.le
  refine ⟨hshad, ?_⟩
  have hsub_ne : α - (d : ℝ) ≠ 0 := sub_ne_zero.mpr hdα.ne'
  have habs := Ring.choose_real_sub_one_add_one α d
  rw [← hcard] at habs
  rw [Nat.cast_add, Nat.cast_one, mul_div_assoc', eq_div_iff hsub_ne]
  linarith

/-- **Repaired Real Kruskal–Katona Theorem for Nonempty Families**: if `0 < α` and `𝒢` is a
nonempty `(d + 1)`-sized finite family with `(#𝒢 : ℝ) = Ring.choose α (d + 1)`, then `(d : ℝ) < α`
automatically holds, `Ring.choose α d ≤ (#(∂ 𝒢) : ℝ)`, and
`Ring.choose α d = (#𝒢 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d))`. -/
theorem choose_le_card_shadow_and_eq_mul_div_of_pos_of_nonempty {β : Type*} [DecidableEq β]
    {d : ℕ} {α : ℝ} {𝒢 : Finset (Finset β)} (hα : 0 < α)
    (h𝒢 : (𝒢 : Set (Finset β)).Sized (d + 1)) (hne : 𝒢.Nonempty)
    (hcard : (#𝒢 : ℝ) = Ring.choose α (d + 1)) :
    (d : ℝ) < α ∧ Ring.choose α d ≤ (#(∂ 𝒢) : ℝ) ∧
      Ring.choose α d = (#𝒢 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d)) := by
  have hdα : (d : ℝ) < α := by
    by_contra! hle
    have hlt_one := abs_choose_real_lt_one_of_pos_of_le hα hle
    have hone_le : (1 : ℝ) ≤ Ring.choose α (d + 1) := by
      rw [← hcard]
      exact_mod_cast one_le_card.mpr hne
    have hle_abs : Ring.choose α (d + 1) ≤ |Ring.choose α (d + 1)| := le_abs_self _
    linarith
  obtain ⟨hshad, hdiv⟩ := choose_le_card_shadow_and_eq_mul_div_of_lt hdα h𝒢 hcard
  exact ⟨hdα, hshad, hdiv⟩

end LovaszKK

/-! ### Impossibility of equality via shadow double counting (`1 ≤ d` theorem and `d = 0`
boundary) -/

section Impossible

/-- Counterexample at `d = 0, n = 2` when `1 ≤ d` is omitted: `2 * 0 + 2 ≤ Fintype.card (Fin 2)`
holds, yet `ℱ = {{0}}` with `B _ = ∅` satisfies `ℱ ⊆ powersetCard (0 + 1) univ`,
`#ℱ = (Fintype.card (Fin 2)).choose 0`, `∀ F ∈ ℱ, B F ⊆ F`, unique realization for all
`Y ∈ powersetCard (0 + 1) univ \ ℱ` and `Z ⊂ Y`, and `∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ∩ F' ≠ B F`. -/
theorem exists_counterexample_impossible_zero_fin_two :
    2 * 0 + 2 ≤ Fintype.card (Fin 2) ∧
      ∃ (ℱ : Finset (Finset (Fin 2))) (B : Finset (Fin 2) → Finset (Fin 2)),
        ℱ ⊆ powersetCard (0 + 1) univ ∧
        #ℱ = (Fintype.card (Fin 2)).choose 0 ∧
        (∀ F ∈ ℱ, B F ⊆ F) ∧
        (∀ Y ∈ powersetCard (0 + 1) univ \ ℱ, ∀ Z ⊂ Y,
          ∃! F, F ∈ ℱ ∧ F ∩ Y = Z ∧ B F = Z) ∧
        (∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ∩ F' ≠ B F) := by
  refine ⟨by decide, {{0}}, fun _ ↦ ∅, by decide, by decide, fun _ _ ↦ empty_subset _, ?_,
    by decide⟩
  intro Y hY Z hZY
  have hY_eq : Y = {1} := by
    have hsdiff : powersetCard 1 (univ : Finset (Fin 2)) \ {{0}} = {{1}} := by decide
    exact mem_singleton.mp (hsdiff ▸ hY)
  subst hY_eq
  have hZ_eq : Z = ∅ := by
    have hlt : #Z < #({1} : Finset (Fin 2)) := card_lt_card hZY
    rw [card_singleton] at hlt
    exact card_eq_zero.mp (by omega)
  subst hZ_eq
  refine ⟨{0}, ⟨mem_singleton_self _, by decide, rfl⟩, fun F ⟨hF, _, _⟩ ↦ mem_singleton.mp hF⟩

private lemma card_powersetCard_supersets_fin {n d : ℕ} {Z : Finset (Fin n)} (hZ : #Z = d) :
    #{Y ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | Z ⊆ Y} = n - d := by
  have hbij : #{Y ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | Z ⊆ Y} = #(univ \ Z) := by
    refine (card_nbij (fun x : Fin n ↦ insert x Z) ?_ ?_ ?_).symm
    · intro x hx
      have hxZ : x ∉ Z := (mem_sdiff.mp (mem_coe.mp hx)).2
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem hxZ, hZ]⟩,
          subset_insert x Z⟩)
    · intro x₁ hx₁ x₂ _ hEq
      dsimp only at hEq
      have hx₁Z : x₁ ∉ Z := (mem_sdiff.mp (mem_coe.mp hx₁)).2
      have hx₁_mem : x₁ ∈ insert x₂ Z := hEq ▸ mem_insert_self x₁ Z
      exact (mem_insert.mp hx₁_mem).resolve_right hx₁Z
    · intro Y hY
      obtain ⟨hY_pow, hZY⟩ := mem_filter.mp (mem_coe.mp hY)
      have hY_card : #Y = d + 1 := (mem_powersetCard.mp hY_pow).2
      obtain ⟨x, hxY, hxZ⟩ := exists_mem_notMem_of_card_lt_card (by omega : #Z < #Y)
      have hins : insert x Z = Y :=
        eq_of_subset_of_card_le (insert_subset hxY hZY)
          (by rw [card_insert_of_notMem hxZ, hZ, hY_card])
      exact ⟨x, mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ x, hxZ⟩), hins⟩
  rw [hbij, card_sdiff_of_subset (subset_univ Z), card_univ, Fintype.card_fin, hZ]

/-- **Impossibility of Equality (`Fin n` Indexed Form)**: for `1 ≤ d` and `2 * d + 2 ≤ n`, there
exist no indexed family `F : Fin m → Finset (Fin n)` and subsets `B : Fin m → Finset (Fin n)` whose
image `ℱ = univ.image F` satisfies `ℱ ⊆ powersetCard (d + 1) univ`, `#ℱ = n.choose d`,
`∀ i, B i ⊆ F i`, unique realization for all `Y ∈ powersetCard (d + 1) univ \ ℱ` and `Z ⊂ Y`, and
`∀ i j, F i ∩ F j ≠ B i`. -/
theorem not_exists_indexed_powersetCard_card_eq_choose_exactOne_inter_ne {n d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d + 2 ≤ n) :
    ¬ ∃ (m : ℕ) (F B : Fin m → Finset (Fin n)),
      let ℱ : Finset (Finset (Fin n)) := univ.image F
      ℱ ⊆ powersetCard (d + 1) univ ∧
      #ℱ = n.choose d ∧
      (∀ i : Fin m, B i ⊆ F i) ∧
      (∀ Y ∈ powersetCard (d + 1) univ \ ℱ, ∀ Z ⊂ Y,
        ∃! i : Fin m, F i ∩ Y = Z ∧ B i = Z) ∧
      (∀ i j : Fin m, F i ∩ F j ≠ B i) := by
  rintro ⟨m, F, B, hℱ_sub, hℱ_card, hBF, h1, h2⟩
  let ℱ : Finset (Finset (Fin n)) := univ.image F
  let 𝒴 : Finset (Finset (Fin n)) := powersetCard (d + 1) univ \ ℱ
  have hF_card : ∀ i : Fin m, #(F i) = d + 1 := fun i ↦
    (mem_powersetCard.mp (hℱ_sub (mem_image_of_mem F (mem_univ i)))).2
  have h𝒴_sz : (𝒴 : Set (Finset (Fin n))).Sized (d + 1) := fun Y hY ↦
    (mem_powersetCard.mp (mem_sdiff.mp hY).1).2
  have h𝒴_card : #𝒴 = n.choose (d + 1) - n.choose d := by
    rw [card_sdiff_of_subset hℱ_sub, card_powersetCard, card_univ, Fintype.card_fin, hℱ_card]
  have hch_lt : n.choose d < n.choose (d + 1) := by
    have habs := Nat.choose_succ_right_eq n d
    have hpos : 0 < n.choose d := Nat.choose_pos (by omega)
    have hmul_lt : n.choose d * (d + 1) < n.choose d * (n - d) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [← habs] at hmul_lt
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have h𝒴_pos : 0 < #𝒴 := by omega
  have h𝒴_ne : 𝒴.Nonempty := card_pos.mp h𝒴_pos
  have hsup_card : ∀ Z ∈ ∂ 𝒴, #{Y ∈ 𝒴 | Z ⊆ Y} = n - d - 1 := by
    intro Z hZ
    obtain ⟨Y₀, hY₀, x₀, hx₀, rfl⟩ := mem_shadow_iff.mp hZ
    have hY₀_card : #Y₀ = d + 1 := h𝒴_sz hY₀
    have hZ_card : #(Y₀.erase x₀) = d := by
      rw [card_erase_of_mem hx₀, hY₀_card, Nat.add_sub_cancel]
    obtain ⟨i, ⟨_, hBi_eq⟩, _⟩ := h1 Y₀ hY₀ (Y₀.erase x₀) (erase_ssubset hx₀)
    have hfilter_eq : {Y ∈ 𝒴 | Y₀.erase x₀ ⊆ Y} =
        ({Y ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | Y₀.erase x₀ ⊆ Y}).erase (F i) := by
      ext W
      simp only [𝒴, mem_filter, mem_sdiff, mem_erase]
      refine ⟨fun ⟨⟨hW_pow, hW_notMem⟩, hZW⟩ ↦
        ⟨fun hEq ↦ hW_notMem (hEq ▸ mem_image_of_mem F (mem_univ i)), hW_pow, hZW⟩,
        fun ⟨hW_ne, hW_pow, hZW⟩ ↦ ⟨⟨hW_pow, fun hW_mem ↦ hW_ne ?_⟩, hZW⟩⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hW_mem
      have hsub_inter : B i ⊆ F i ∩ F j := subset_inter (hBF i) (hBi_eq ▸ hZW)
      have hssub_inter : B i ⊂ F i ∩ F j :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_inter, (h2 i j).symm⟩
      have hlt_inter : #(B i) < #(F i ∩ F j) := card_lt_card hssub_inter
      have hle_inter : #(F i ∩ F j) ≤ #(F i) := card_le_card inter_subset_left
      have hFi_card := hF_card i
      have hBi_card : #(B i) = d := hBi_eq ▸ hZ_card
      have hinter_card : #(F i ∩ F j) = d + 1 := by omega
      have hEq_i : F i ∩ F j = F i :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hFi_card, hinter_card])
      have hEq_j : F i ∩ F j = F j :=
        eq_of_subset_of_card_le inter_subset_right (by rw [hF_card j, hinter_card])
      exact hEq_j.symm.trans hEq_i
    have hFi_mem :
        F i ∈ {Y ∈ powersetCard (d + 1) (univ : Finset (Fin n)) | Y₀.erase x₀ ⊆ Y} :=
      mem_filter.mpr ⟨hℱ_sub (mem_image_of_mem F (mem_univ i)), hBi_eq ▸ hBF i⟩
    rw [hfilter_eq, card_erase_of_mem hFi_mem, card_powersetCard_supersets_fin hZ_card]
  have hdouble : #(∂ 𝒴) * (n - d - 1) = (d + 1) * #𝒴 := by
    have lhs_eq : #(∂ 𝒴) * (n - d - 1) = ∑ Z ∈ ∂ 𝒴, ∑ Y ∈ 𝒴, if Z ⊆ Y then 1 else 0 := by
      calc
        #(∂ 𝒴) * (n - d - 1) = ∑ _Z ∈ ∂ 𝒴, (n - d - 1) := by
          rw [sum_const, smul_eq_mul]
        _ = ∑ Z ∈ ∂ 𝒴, #{Y ∈ 𝒴 | Z ⊆ Y} :=
          sum_congr rfl fun Z hZ ↦ (hsup_card Z hZ).symm
        _ = ∑ Z ∈ ∂ 𝒴, ∑ Y ∈ 𝒴, if Z ⊆ Y then 1 else 0 :=
          sum_congr rfl fun Z _ ↦ card_filter _ _
    have rhs_eq : (d + 1) * #𝒴 = ∑ Y ∈ 𝒴, ∑ Z ∈ ∂ 𝒴, if Z ⊆ Y then 1 else 0 := by
      have hpow_sub : ∀ Y ∈ 𝒴, {Z ∈ ∂ 𝒴 | Z ⊆ Y} = Y.powersetCard d := by
        intro Y hY
        ext Z
        rw [mem_filter, mem_powersetCard]
        refine ⟨fun ⟨hZ_sh, hZY⟩ ↦ ⟨hZY, h𝒴_sz.shadow hZ_sh⟩, fun ⟨hZY, hZ_card⟩ ↦ ?_⟩
        refine ⟨mem_shadow_iff_exists_mem_card_add_one.mpr ⟨Y, hY, hZY, ?_⟩, hZY⟩
        rw [h𝒴_sz hY, hZ_card]
      calc
        (d + 1) * #𝒴 = #𝒴 * (d + 1) := Nat.mul_comm _ _
        _ = ∑ _Y ∈ 𝒴, (d + 1) := by rw [sum_const, smul_eq_mul]
        _ = ∑ Y ∈ 𝒴, #(Y.powersetCard d) := by
          refine sum_congr rfl fun Y hY ↦ ?_
          rw [card_powersetCard, h𝒴_sz hY, Nat.choose_succ_self_right]
        _ = ∑ Y ∈ 𝒴, #{Z ∈ ∂ 𝒴 | Z ⊆ Y} :=
          sum_congr rfl fun Y hY ↦ congrArg Finset.card (hpow_sub Y hY).symm
        _ = ∑ Y ∈ 𝒴, ∑ Z ∈ ∂ 𝒴, if Z ⊆ Y then 1 else 0 :=
          sum_congr rfl fun Y _ ↦ card_filter _ _
    rw [lhs_eq, rhs_eq, sum_comm]
  obtain ⟨α, hα_ge_d, hα_eq⟩ :=
    Ring.exists_choose_real_eq (r := d + 1) (Nat.succ_pos d) (Nat.cast_nonneg #𝒴)
  rw [Nat.add_sub_cancel] at hα_ge_d
  have hα_pos : 0 < α := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨hdα, hshad_le, hshad_div⟩ :=
    choose_le_card_shadow_and_eq_mul_div_of_pos_of_nonempty hα_pos h𝒴_sz h𝒴_ne hα_eq.symm
  have hα_ge_pred : ((n - 1 : ℕ) : ℝ) ≤ α := by
    have hdouble_real :
        (#(∂ 𝒴) : ℝ) * ((n - d - 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (#𝒴 : ℝ) := by
      exact_mod_cast hdouble
    have hnd_pos : (0 : ℝ) < ((n - d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - d - 1)
    have hineq :
        (#𝒴 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d)) * ((n - d - 1 : ℕ) : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * (#𝒴 : ℝ) := by
      calc
        (#𝒴 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d)) * ((n - d - 1 : ℕ) : ℝ)
            = Ring.choose α d * ((n - d - 1 : ℕ) : ℝ) := by rw [← hshad_div]
        _ ≤ (#(∂ 𝒴) : ℝ) * ((n - d - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hshad_le hnd_pos.le
        _ = ((d + 1 : ℕ) : ℝ) * (#𝒴 : ℝ) := hdouble_real
    have hsub_pos : 0 < α - (d : ℝ) := sub_pos.mpr hdα
    have h𝒴_real_pos : (0 : ℝ) < (#𝒴 : ℝ) := by exact_mod_cast h𝒴_pos
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hmul_ineq :
        (#𝒴 : ℝ) * ((d + 1 : ℕ) : ℝ) * ((n - d - 1 : ℕ) : ℝ) ≤
          (#𝒴 : ℝ) * ((d + 1 : ℕ) : ℝ) * (α - (d : ℝ)) := by
      have hdiv_eq :
          (#𝒴 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d)) * ((n - d - 1 : ℕ) : ℝ) =
            (#𝒴 : ℝ) * ((d + 1 : ℕ) : ℝ) * ((n - d - 1 : ℕ) : ℝ) / (α - d) := by ring
      rw [hdiv_eq, div_le_iff₀ hsub_pos] at hineq
      linarith
    have hnd_le : ((n - d - 1 : ℕ) : ℝ) ≤ α - (d : ℝ) :=
      le_of_mul_le_mul_left hmul_ineq (mul_pos h𝒴_real_pos hd1_pos)
    have hcast_nd : ((n - d - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (d : ℝ) := by
      have h1 : n - d - 1 + d = n - 1 := by omega
      have h1r : ((n - d - 1 : ℕ) : ℝ) + (d : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  have hchoose_le_𝒴 : (n - 1).choose (d + 1) ≤ #𝒴 := by
    have hmono := (Ring.strictMonoOn_choose_real (r := d + 1) (Nat.succ_pos d)).monotoneOn
    have hmem_l : ((n - 1 : ℕ) : ℝ) ∈ Set.Ici (((d + 1 - 1 : ℕ) : ℝ)) := by
      rw [Set.mem_Ici, Nat.add_sub_cancel]
      exact_mod_cast (by omega : d ≤ n - 1)
    have hmem_r : α ∈ Set.Ici (((d + 1 - 1 : ℕ) : ℝ)) := by
      rw [Set.mem_Ici, Nat.add_sub_cancel]
      exact hα_ge_d
    have hle_real : Ring.choose ((n - 1 : ℕ) : ℝ) (d + 1) ≤ Ring.choose α (d + 1) :=
      hmono hmem_l hmem_r hα_ge_pred
    rw [Ring.choose_natCast, hα_eq] at hle_real
    exact_mod_cast hle_real
  have hpascal_d1 : n.choose (d + 1) = (n - 1).choose d + (n - 1).choose (d + 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact Nat.choose_succ_succ (n - 1) d
  have hpascal_d : n.choose d = (n - 1).choose (d - 1) + (n - 1).choose d := by
    have hp := Nat.choose_succ_succ (n - 1) (d - 1)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel hd] at hp
  have hpos_dm1 : 0 < (n - 1).choose (d - 1) := Nat.choose_pos (by omega)
  omega

/-- **Impossibility of Equality (`Sized` Form)**: on any finite ground type `α` with `1 ≤ d` and
`2 * d + 2 ≤ Fintype.card α`, there exist no `(d + 1)`-sized family `ℱ : Finset (Finset α)` of
cardinality `#ℱ = (Fintype.card α).choose d` and subset assignment `B : Finset α → Finset α` with
`∀ F ∈ ℱ, B F ⊆ F`, unique realization for all `Y ∉ ℱ` of size `d + 1` and `Z ⊂ Y`, and
`∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ∩ F' ≠ B F`. -/
theorem not_exists_sized_card_eq_choose_exactOne_inter_ne {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 2 ≤ Fintype.card α) :
    ¬ ∃ (ℱ : Finset (Finset α)) (B : Finset α → Finset α),
      (ℱ : Set (Finset α)).Sized (d + 1) ∧
      #ℱ = (Fintype.card α).choose d ∧
      (∀ F ∈ ℱ, B F ⊆ F) ∧
      (∀ Y ∉ ℱ, #Y = d + 1 → ∀ Z ⊂ Y,
        ∃! F, F ∈ ℱ ∧ F ∩ Y = Z ∧ B F = Z) ∧
      (∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ∩ F' ≠ B F) := by
  rintro ⟨ℱ, B, hℱ_sz, hℱ_card, hBF, h1, h2⟩
  let n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let m := #ℱ
  let eℱ : Fin m ≃ ↥ℱ := (Fintype.equivFinOfCardEq (Fintype.card_coe ℱ)).symm
  let F_idx : Fin m → Finset (Fin n) := fun i ↦ (eℱ i).1.map e.toEmbedding
  let B_idx : Fin m → Finset (Fin n) := fun i ↦ (B (eℱ i).1).map e.toEmbedding
  have himg_eq : univ.image F_idx = ℱ.image (Finset.map e.toEmbedding) := by
    ext S
    simp only [F_idx, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨(eℱ i).1, (eℱ i).2, hi⟩, fun ⟨A, hA, hAS⟩ ↦ ?_⟩
    exact ⟨eℱ.symm ⟨A, hA⟩, by simp only [Equiv.apply_symm_apply, hAS]⟩
  refine not_exists_indexed_powersetCard_card_eq_choose_exactOne_inter_ne hd hn
    ⟨m, F_idx, B_idx, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS
    exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (hℱ_sz (eℱ i).2)⟩
  · rw [himg_eq, card_image_of_injective ℱ (map_injective e.toEmbedding), hℱ_card]
  · intro i
    exact map_subset_map.mpr (hBF (eℱ i).1 (eℱ i).2)
  · intro Y' hY' Z' hZ'Y'
    obtain ⟨hY'_pow, hY'_notMem⟩ := mem_sdiff.mp hY'
    let Y : Finset α := Y'.map e.symm.toEmbedding
    let Z : Finset α := Z'.map e.symm.toEmbedding
    have hmap_Y : Y.map e.toEmbedding = Y' := by
      ext x
      simp [Y]
    have hmap_Z : Z.map e.toEmbedding = Z' := by
      ext x
      simp [Z]
    have hY_notMem : Y ∉ ℱ := fun hYℱ ↦
      hY'_notMem (himg_eq ▸ hmap_Y ▸ mem_image_of_mem (Finset.map e.toEmbedding) hYℱ)
    have hY_card : #Y = d + 1 := (card_map _).trans (mem_powersetCard.mp hY'_pow).2
    have hZY : Z ⊂ Y := by
      rw [Finset.ssubset_iff_subset_ne] at hZ'Y' ⊢
      refine ⟨map_subset_map.mpr hZ'Y'.1, fun hEq ↦ hZ'Y'.2 ?_⟩
      rw [← hmap_Z, ← hmap_Y, hEq]
    obtain ⟨F₀, ⟨hF₀_mem, hF₀Y, hBF₀⟩, huniq⟩ := h1 Y hY_notMem hY_card Z hZY
    let i₀ : Fin m := eℱ.symm ⟨F₀, hF₀_mem⟩
    have hi₀_eq : (eℱ i₀).1 = F₀ := by simp [i₀]
    refine ⟨i₀, ⟨?_, ?_⟩, fun i ⟨hiY', hBi'⟩ ↦ ?_⟩
    · dsimp only [F_idx]
      rw [hi₀_eq, ← hmap_Y, ← map_inter, hF₀Y, hmap_Z]
    · dsimp only [B_idx]
      rw [hi₀_eq, hBF₀, hmap_Z]
    · have hFiY : (eℱ i).1 ∩ Y = Z := by
        apply map_injective e.toEmbedding
        rw [map_inter, hmap_Y, hmap_Z]
        exact hiY'
      have hBFi : B (eℱ i).1 = Z := by
        apply map_injective e.toEmbedding
        rw [hmap_Z]
        exact hBi'
      have hEq_F : (eℱ i).1 = F₀ := huniq (eℱ i).1 ⟨(eℱ i).2, hFiY, hBFi⟩
      exact eℱ.injective (Subtype.ext (hEq_F.trans hi₀_eq.symm))
  · intro i j hEq
    exact h2 (eℱ i).1 (eℱ i).2 (eℱ j).1 (eℱ j).2
      (map_injective e.toEmbedding ((Finset.map_inter _ _).trans hEq))

end Impossible

/-! ### Main theorem and `[Nontrivial]` non-vacuity witness -/

section MainTheorem

/-- **Strict Improvement of the Frankl–Pach Upper Bound (`Sized` Form)**: for any finite ground
type `α`, any `1 ≤ d` with `2 * d + 2 ≤ Fintype.card α`, and any `(d + 1)`-sized set family
`ℱ : Finset (Finset α)` with `ℱ.vcDim ≤ d`, we have `#ℱ < (Fintype.card α).choose d`. -/
theorem card_lt_choose_of_sized_vcDim_le {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d + 2 ≤ Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hvc : ℱ.vcDim ≤ d) :
    #ℱ < (Fintype.card α).choose d := by
  refine lt_of_le_of_ne (card_le_choose_of_sized_vcDim_le hℱ hvc) fun hcard ↦ ?_
  have hforb := exists_hasForbiddenSubset_of_sized_vcDim_le hℱ hvc
  let B : Finset α → Finset α := fun F ↦ if hF : F ∈ ℱ then (hforb F hF).choose else ∅
  have hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F) := fun F hF ↦ by
    simpa only [B, dite_eq_left hF] using (hforb F hF).choose_spec
  exact not_exists_sized_card_eq_choose_exactOne_inter_ne hd hn
    ⟨ℱ, B, hℱ, hcard, fun F hF ↦ (hB F hF).subset,
      fun Y hY_notMem hY_card Z hZY ↦
        existsUnique_mem_inter_eq_and_eq_of_card_eq_choose hℱ hB hcard hY_notMem hY_card hZY,
      fun F hF F' hF' ↦ (hB F hF).inter_ne_right hF'⟩

/-- **The Frankl–Pach Upper Bound Is Not Tight for Any Uniformity**: for integers `2 ≤ d` and
`2 * d + 2 ≤ n`, every set family `ℱ ⊆ powersetCard (d + 1) univ` on `Fin n` with `ℱ.vcDim ≤ d`
satisfies `#ℱ < n.choose d`. -/
theorem card_lt_choose_of_subset_powersetCard_vcDim_le {n d : ℕ} (hd : 2 ≤ d)
    (hn : 2 * d + 2 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ powersetCard (d + 1) univ) (hvc : ℱ.vcDim ≤ d) :
    #ℱ < n.choose d := by
  have hsz : (ℱ : Set (Finset (Fin n))).Sized (d + 1) := fun F hF ↦
    (mem_powersetCard.mp (hℱ hF)).2
  simpa only [Fintype.card_fin] using
    card_lt_choose_of_sized_vcDim_le (by omega : 1 ≤ d) (by simpa only [Fintype.card_fin] using hn)
      hsz hvc

/-- Non-vacuous `[Nontrivial]` witness on `Fin 6` at `d = 2`: the `3`-uniform star family
`{F ∈ powersetCard 3 univ | (0 : Fin 6) ∈ F}` satisfies `2 ≤ 2`, `2 * 2 + 2 ≤ 6`,
`ℱ.Nonempty` (`#ℱ = 10`), `ℱ ⊆ powersetCard (2 + 1) univ`, `ℱ.vcDim ≤ 2`, and
`#ℱ < (6 : ℕ).choose 2` (`10 < 15`), simultaneously realizing all hypotheses of
`card_lt_choose_of_subset_powersetCard_vcDim_le`. -/
theorem exists_nontrivial_main_theorem_witness_fin_six :
    Nontrivial (Fin 6) ∧
      2 ≤ 2 ∧
      2 * 2 + 2 ≤ 6 ∧
      let ℱ : Finset (Finset (Fin 6)) :=
        (powersetCard (2 + 1) univ).filter ((0 : Fin 6) ∈ ·)
      ℱ.Nonempty ∧
      #ℱ = 10 ∧
      ℱ ⊆ powersetCard (2 + 1) univ ∧
      ℱ.vcDim ≤ 2 ∧
      #ℱ < (6 : ℕ).choose 2 := by
  let ℱ : Finset (Finset (Fin 6)) :=
    (powersetCard (2 + 1) univ).filter ((0 : Fin 6) ∈ ·)
  have hsub : ℱ ⊆ powersetCard (2 + 1) (univ : Finset (Fin 6)) := filter_subset _ _
  have hcard : #ℱ = 10 := by
    have hbij : #ℱ = #(powersetCard 2 ((univ : Finset (Fin 6)).erase 0)) := by
      refine (card_nbij (insert (0 : Fin 6)) ?_ ?_ ?_).symm
      · intro S hS
        obtain ⟨hS_sub, hS_card⟩ := mem_powersetCard.mp (mem_coe.mp hS)
        have h0S : (0 : Fin 6) ∉ S := fun h0 ↦ (mem_erase.mp (hS_sub h0)).1 rfl
        exact mem_coe.mpr (mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem h0S, hS_card]⟩,
            mem_insert_self 0 S⟩)
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h0S₁ : (0 : Fin 6) ∉ S₁ :=
          fun h0 ↦ (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hS₁)).1 h0)).1 rfl
        have h0S₂ : (0 : Fin 6) ∉ S₂ :=
          fun h0 ↦ (mem_erase.mp ((mem_powersetCard.mp (mem_coe.mp hS₂)).1 h0)).1 rfl
        have h := congrArg (·.erase (0 : Fin 6)) hEq
        rwa [erase_insert h0S₁, erase_insert h0S₂] at h
      · intro F hF
        obtain ⟨hF_pow, h0F⟩ := mem_filter.mp (mem_coe.mp hF)
        have hF_card : #F = 3 := (mem_powersetCard.mp hF_pow).2
        refine ⟨F.erase 0, mem_coe.mpr (mem_powersetCard.mpr ⟨?_, ?_⟩), insert_erase h0F⟩
        · intro x hx
          exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
        · rw [card_erase_of_mem h0F, hF_card]
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ (0 : Fin 6)), card_univ,
      Fintype.card_fin]
    decide
  have hne : ℱ.Nonempty := card_pos.mp (by omega)
  have hvc : ℱ.vcDim ≤ 2 := by
    obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim hne
    rw [← hScard]
    by_contra! hlt
    have hsh := shatters_iff_forall_subset_exists_inter_eq.mp hS
    obtain ⟨F₀, hF₀, hdisj⟩ := hsh ∅ (empty_subset S)
    obtain ⟨F₁, hF₁, hsubS⟩ := hsh S Subset.rfl
    have h0F₀ : (0 : Fin 6) ∈ F₀ := (mem_filter.mp hF₀).2
    have h0F₁ : (0 : Fin 6) ∈ F₁ := (mem_filter.mp hF₁).2
    have hF₁_card : #F₁ = 3 := (mem_powersetCard.mp (mem_filter.mp hF₁).1).2
    have hSF₁ : S ⊆ F₁ := inter_eq_right.mp hsubS
    have h0notS : (0 : Fin 6) ∉ S := fun h0S ↦ by
      have h0mem : (0 : Fin 6) ∈ F₀ ∩ S := mem_inter.mpr ⟨h0F₀, h0S⟩
      rw [hdisj] at h0mem
      exact notMem_empty 0 h0mem
    have hS_sub_erase : S ⊆ F₁.erase 0 := subset_erase.mpr ⟨hSF₁, h0notS⟩
    have hle := card_le_card hS_sub_erase
    rw [card_erase_of_mem h0F₁, hF₁_card] at hle
    omega
  exact ⟨inferInstance, le_rfl, le_rfl, hne, hcard, hsub, hvc,
    card_lt_choose_of_subset_powersetCard_vcDim_le le_rfl le_rfl hsub hvc⟩

end MainTheorem

end Papers.arxiv_2412_11901
