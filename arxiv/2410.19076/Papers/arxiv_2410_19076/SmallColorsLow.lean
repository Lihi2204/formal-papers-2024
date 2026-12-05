module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19076.ColoringProblem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_19076.AreaBounds

/-!
# Exact Values of $g^*(r)$ for $r \in \{2, 3, 5, 6\}$

Formalizes the exact evaluations $g^*(2) = \frac{3}{2}$, $g^*(3) = \frac{5}{4}$,
$g^*(5) = \frac{11}{12}$, and $g^*(6) = \frac{5}{6}$ under standard Lean axioms, together with
the two structural claims on size-2 row supports used in the $r = 5$ lower bound.

## Main declarations

- `Papers.arxiv_2410_19076.bipartiteAsymptoticMonoTouch_two`: $g^*(2) = \frac{3}{2}$.
- `Papers.arxiv_2410_19076.bipartiteAsymptoticMonoTouch_three`: $g^*(3) = \frac{5}{4}$.
- `Papers.arxiv_2410_19076.prop3_claim1`: disjoint size-2 $b$-supports cannot coexist for
  $r = 5$ when $a_i + b_i \le \frac{11}{12}$ and $\sum_{|R| = 2} a(R) \ge \frac{17}{24}$.
- `Papers.arxiv_2410_19076.prop3_claim2`: overlapping distinct size-2 $b$-supports cannot
  coexist under the same hypotheses.
- `Papers.arxiv_2410_19076.bipartiteAsymptoticMonoTouch_five`: $g^*(5) = \frac{11}{12}$.
- `Papers.arxiv_2410_19076.bipartiteAsymptoticMonoTouch_six`: $g^*(6) = \frac{5}{6}$.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 5, Proposition 1 (lines 554–593): `bipartiteAsymptoticMonoTouch_two`.
- Section 5, Proposition 2 (lines 636–707): `bipartiteAsymptoticMonoTouch_three`.
- Section 5, Proposition 3, Claim 1 (lines 956–964): `prop3_claim1`.
- Section 5, Proposition 3, Claim 2 (lines 966–975): `prop3_claim2`.
- Section 5, Proposition 3 (lines 844–982): `bipartiteAsymptoticMonoTouch_five`.
- Section 5, Proposition 4 (lines 1097–1166): `bipartiteAsymptoticMonoTouch_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Private utility lemmas -/

private lemma colorMarginal_add {r : ℕ} (u v : Finset (Fin r) → ℝ) (i : Fin r) :
    colorMarginal (fun R ↦ u R + v R) i = colorMarginal u i + colorMarginal v i := by
  simp_rw [colorMarginal_def]
  exact Finset.sum_add_distrib

private lemma colorMarginal_ite_eq {r : ℕ} (S : Finset (Fin r)) (w : ℝ) (i : Fin r) :
    colorMarginal (fun R ↦ if R = S then w else 0) i = if i ∈ S then w else 0 := by
  rw [colorMarginal_eq_sum_ite]
  have hcongr : ∀ R : Finset (Fin r),
      (if i ∈ R then (if R = S then w else 0) else 0) =
      if R = S then (if i ∈ S then w else 0) else 0 := by
    intro R
    by_cases hRS : R = S
    · subst hRS; simp
    · simp [hRS]
  simp_rw [hcongr]
  simp

private lemma single_le_colorMarginal {r : ℕ} {u : Finset (Fin r) → ℝ} (hu : ∀ R, 0 ≤ u R)
    {R : Finset (Fin r)} {i : Fin r} (hi : i ∈ R) :
    u R ≤ colorMarginal u i := by
  rw [colorMarginal_def]
  exact Finset.single_le_sum (fun T _ ↦ hu T) (Finset.mem_filter.mpr ⟨Finset.mem_univ R, hi⟩)

private lemma mul_le_sq_div_four {x y k : ℝ} (hx : 0 ≤ x) (hxy : x + y ≤ k) :
    x * y ≤ k ^ 2 / 4 := by
  have h1 : x * y ≤ x * (k - x) := mul_le_mul_of_nonneg_left (by linarith) hx
  have h2 : 0 ≤ (x - k / 2) ^ 2 := sq_nonneg (x - k / 2)
  linarith

private lemma exists_ge_of_sum_ge {r : ℕ} (hr : 0 < r) {f : Fin r → ℝ} {c : ℝ}
    (hsum : (r : ℝ) * c ≤ ∑ i : Fin r, f i) :
    ∃ i : Fin r, c ≤ f i := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hr
  have hlt : ∑ i : Fin r, f i < ∑ _i : Fin r, c :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  linarith

private lemma familyWeight_inter_ge {r : ℕ} {u : Finset (Fin r) → ℝ}
    (hu : ∀ R, 0 ≤ u R) (hsum : ∑ R, u R = 1) (P Q : Finset (Finset (Fin r))) :
    familyWeight u P + familyWeight u Q - 1 ≤ familyWeight u (P ∩ Q) := by
  simp_rw [familyWeight_def]
  have hunion : ∑ R ∈ P ∪ Q, u R + ∑ R ∈ P ∩ Q, u R = ∑ R ∈ P, u R + ∑ R ∈ Q, u R :=
    Finset.sum_union_inter
  have hle : ∑ R ∈ P ∪ Q, u R ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg hu
  linarith

private lemma two_le_sum_card_mul_of_card_le_one_eq_zero {r : ℕ} {u : Finset (Fin r) → ℝ}
    (hu : ∀ R, 0 ≤ u R) (hsum : ∑ R, u R = 1) (hzero : ∀ R, R.card ≤ 1 → u R = 0) :
    2 ≤ ∑ R : Finset (Fin r), (R.card : ℝ) * u R := by
  calc
    (2 : ℝ) = ∑ R : Finset (Fin r), 2 * u R := by
      rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ R : Finset (Fin r), (R.card : ℝ) * u R := by
      refine Finset.sum_le_sum fun R _ ↦ ?_
      by_cases h1 : R.card ≤ 1
      · simp [hzero R h1]
      · have h2 : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ R.card)
        exact mul_le_mul_of_nonneg_right h2 (hu R)

private lemma card_two_weight_ge_of_sum_card_mul_le {r : ℕ} {u : Finset (Fin r) → ℝ}
    (hu : ∀ R, 0 ≤ u R) (hsum : ∑ R, u R = 1) (hzero : ∀ R, R.card ≤ 1 → u R = 0) :
    3 - ∑ R : Finset (Fin r), (R.card : ℝ) * u R ≤
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ R.card = 2), u R := by
  let P₂ : Finset (Finset (Fin r)) := Finset.univ.filter (fun R ↦ R.card = 2)
  let P₃ : Finset (Finset (Fin r)) := Finset.univ.filter (fun R ↦ 3 ≤ R.card)
  have hdisj : Disjoint P₂ P₃ := by
    rw [Finset.disjoint_left]
    intro R h2 h3
    simp only [P₂, P₃, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
    omega
  have hpart : ∀ f : Finset (Fin r) → ℝ, (∀ R, R.card ≤ 1 → f R = 0) →
      ∑ R : Finset (Fin r), f R = ∑ R ∈ P₂, f R + ∑ R ∈ P₃, f R := by
    intro f hf
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun R _ hR ↦ ?_
    refine hf R ?_
    by_contra hgt
    have hmem : R ∈ P₂ ∪ P₃ := by
      rw [Finset.mem_union]
      simp only [P₂, P₃, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact hR hmem
  have hsum_u : ∑ R ∈ P₂, u R + ∑ R ∈ P₃, u R = 1 := by
    rw [← hpart u hzero, hsum]
  have hsum_card : ∑ R : Finset (Fin r), (R.card : ℝ) * u R =
      ∑ R ∈ P₂, (R.card : ℝ) * u R + ∑ R ∈ P₃, (R.card : ℝ) * u R :=
    hpart (fun R ↦ (R.card : ℝ) * u R) (fun R hR ↦ by simp [hzero R hR])
  have hP₂ : ∑ R ∈ P₂, (R.card : ℝ) * u R = 2 * ∑ R ∈ P₂, u R := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    simp [hR]
  have hP₃ : 3 * ∑ R ∈ P₃, u R ≤ ∑ R ∈ P₃, (R.card : ℝ) * u R := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR ↦ ?_
    simp only [P₃, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    have h3 : (3 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR
    exact mul_le_mul_of_nonneg_right h3 (hu R)
  linarith

/-! ### Proposition 1: $g^*(2) = \frac{3}{2}$ -/

private lemma prop1_singleton_eq_one_sub {a b : Finset (Fin 2) → ℝ}
    (hsol : IsColoringSolution a b) :
    a {1} = 1 - colorMarginal a 0 := by
  have h0 := hsol.apply_empty_eq_zero.1
  have hsum := (isColoringSolution_iff.mp hsol).2.2.1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun R : Finset (Fin 2) ↦ (0 : Fin 2) ∈ R) a
  have hfilt : Finset.univ.filter (fun R : Finset (Fin 2) ↦ (0 : Fin 2) ∉ R) =
      ({∅, ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
    decide
  rw [← colorMarginal_def, hfilt, Finset.sum_pair (by decide), h0, zero_add, hsum] at hsplit
  linarith

/-- Exact evaluation $g^*(2) = \frac{3}{2}$. -/
theorem bipartiteAsymptoticMonoTouch_two : bipartiteAsymptoticMonoTouch 2 = 3 / 2 := by
  refine le_antisymm (bipartiteAsymptoticMonoTouch_le_three_halves (by norm_num)) ?_
  refine le_bipartiteAsymptoticMonoTouch_of_forall (by norm_num) fun a b hsol ↦ ?_
  by_cases h0 : colorMarginal a 0 + colorMarginal b 0 ≤ 3 / 2
  · refine ⟨1, ?_⟩
    have ha1 : a {1} = 1 - colorMarginal a 0 := prop1_singleton_eq_one_sub hsol
    have hb1 : b {1} = 1 - colorMarginal b 0 := prop1_singleton_eq_one_sub hsol.swap
    have ha0 : 0 ≤ a {1} := ((isColoringSolution_iff.mp hsol).1 {1}).1
    have hb0 : 0 ≤ b {1} := ((isColoringSolution_iff.mp hsol).2.1 {1}).1
    have hab_ge : 1 / 2 ≤ a {1} + b {1} := by linarith
    have ha_le : a {1} ≤ colorMarginal a 1 :=
      single_le_colorMarginal (fun R ↦ ((isColoringSolution_iff.mp hsol).1 R).1)
        (Finset.mem_singleton_self 1)
    have hb_le : b {1} ≤ colorMarginal b 1 :=
      single_le_colorMarginal (fun R ↦ ((isColoringSolution_iff.mp hsol).2.1 R).1)
        (Finset.mem_singleton_self 1)
    by_cases ha_pos : 0 < a {1}
    · have hb_one : 1 ≤ colorMarginal b 1 := by
        simpa using hsol.one_le_sum_colorMarginal_right_of_pos ha_pos
      by_cases hb_pos : 0 < b {1}
      · have ha_one : 1 ≤ colorMarginal a 1 := by
          simpa using hsol.one_le_sum_colorMarginal_left_of_pos hb_pos
        linarith
      · have hb_zero : b {1} = 0 := le_antisymm (not_lt.mp hb_pos) hb0
        linarith
    · have ha_zero : a {1} = 0 := le_antisymm (not_lt.mp ha_pos) ha0
      have hb_pos : 0 < b {1} := by linarith
      have ha_one : 1 ≤ colorMarginal a 1 := by
        simpa using hsol.one_le_sum_colorMarginal_left_of_pos hb_pos
      linarith
  · exact ⟨0, by linarith⟩

/-! ### Proposition 2: $g^*(3) = \frac{5}{4}$ -/

private lemma prop2_upper : bipartiteAsymptoticMonoTouch 3 ≤ 5 / 4 := by
  let a : Finset (Fin 3) → ℝ := fun R ↦
    (if R = {0} then 1 / 4 else 0) + (if R = {1, 2} then 3 / 4 else 0)
  let b : Finset (Fin 3) → ℝ := fun R ↦
    (if R = {0, 1} then 1 / 2 else 0) + (if R = {0, 2} then 1 / 2 else 0)
  have hsol : IsColoringSolution a b := by
    refine isColoringSolution_of_nonneg
      (fun R ↦ add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (fun R ↦ add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (by simp only [a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true];
          norm_num)
      (by simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true];
          norm_num) ?_
    intro R₁ R₂ hdisj
    by_cases h1 : R₁ = {0} ∨ R₁ = {1, 2}
    · right
      have h2a : R₂ ≠ {0, 1} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      have h2b : R₂ ≠ {0, 2} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      simp [b, h2a, h2b]
    · push Not at h1
      left
      simp [a, h1.1, h1.2]
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  have ha_m : colorMarginal a i =
      (if i ∈ ({0} : Finset (Fin 3)) then (1 / 4 : ℝ) else 0) +
      (if i ∈ ({1, 2} : Finset (Fin 3)) then (3 / 4 : ℝ) else 0) := by
    simp only [a, colorMarginal_add, colorMarginal_ite_eq]
  have hb_m : colorMarginal b i =
      (if i ∈ ({0, 1} : Finset (Fin 3)) then (1 / 2 : ℝ) else 0) +
      (if i ∈ ({0, 2} : Finset (Fin 3)) then (1 / 2 : ℝ) else 0) := by
    simp only [b, colorMarginal_add, colorMarginal_ite_eq]
  rw [ha_m, hb_m]
  fin_cases i <;> norm_num

private lemma prop2_case2_of_pos_singleton {a b : Finset (Fin 3) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin 3, colorMarginal a i + colorMarginal b i ≤ 5 / 4)
    (ha0 : 0 < a {0}) :
    5 / 4 ≤ colorMarginal a 2 + colorMarginal b 2 := by
  have hsol_raw := isColoringSolution_iff.mp hsol
  have hb0_ge : 1 ≤ colorMarginal b 0 := by
    simpa using hsol.one_le_sum_colorMarginal_right_of_pos ha0
  have ha0_le : colorMarginal a 0 ≤ 1 / 4 := by linarith [hle 0]
  have hb_sing0 : b {0} = 0 := by
    by_contra hne
    have hpos : 0 < b {0} := lt_of_le_of_ne (hsol_raw.2.1 {0}).1 (Ne.symm hne)
    have ha0_ge : 1 ≤ colorMarginal a 0 := by
      simpa using hsol.one_le_sum_colorMarginal_left_of_pos hpos
    linarith
  have hnot0_a : ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 3) ↦ (0 : Fin 3) ∉ R), a R =
      1 - colorMarginal a 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun R : Finset (Fin 3) ↦ (0 : Fin 3) ∈ R) a
    rw [← colorMarginal_def, hsol_raw.2.2.1] at hsplit
    linarith
  have hnot0_expand :
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 3) ↦ (0 : Fin 3) ∉ R), a R =
        a {1} + a {2} + a {1, 2} := by
    have hfilt : Finset.univ.filter (fun R : Finset (Fin 3) ↦ (0 : Fin 3) ∉ R) =
        ({∅, ({1} : Finset (Fin 3)), {2}, {1, 2}} : Finset (Finset (Fin 3))) := by
      decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hsol.apply_empty_eq_zero.1]
    ring
  have ha1_ge_sub : a {1} + a {1, 2} ≤ colorMarginal a 1 := by
    rw [colorMarginal_def]
    have hsub : ({({1} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))) ⊆
        Finset.univ.filter (fun R : Finset (Fin 3) ↦ (1 : Fin 3) ∈ R) := by
      decide
    have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun R _ _ ↦ (hsol_raw.1 R).1
    rw [Finset.sum_pair (by decide)] at hle_sum
    exact hle_sum
  have ha2_lower : 3 / 4 - colorMarginal a 1 ≤ a {2} := by linarith
  have hb_union_one : familyWeight b (upwardClosure {1} ∪ upwardClosure {2}) = 1 := by
    rw [familyWeight_def, ← hsol_raw.2.2.2.1]
    refine Finset.sum_subset (Finset.subset_univ _) fun R _ hR ↦ ?_
    have h1 : (1 : Fin 3) ∉ R := fun h ↦
      hR (Finset.mem_union_left _ (mem_upwardClosure_iff.mpr (Finset.singleton_subset_iff.mpr h)))
    have h2 : (2 : Fin 3) ∉ R := fun h ↦
      hR (Finset.mem_union_right _ (mem_upwardClosure_iff.mpr (Finset.singleton_subset_iff.mpr h)))
    have hcases : R = ∅ ∨ R = {0} := by
      by_cases h0 : (0 : Fin 3) ∈ R
      · right
        ext x
        fin_cases x <;> simp [h0, h1, h2]
      · left
        ext x
        fin_cases x <;> simp [h0, h1, h2]
    rcases hcases with rfl | rfl
    · exact hsol.apply_empty_eq_zero.2
    · exact hb_sing0
  let β : ℝ := familyWeight b (upwardClosure {2} \ upwardClosure {1})
  have hβ_eq : β = 1 - colorMarginal b 1 := by
    have hdisj : Disjoint (upwardClosure ({1} : Finset (Fin 3)))
        (upwardClosure ({2} : Finset (Fin 3)) \ upwardClosure {1}) := disjoint_sdiff_self_right
    have hunion : upwardClosure ({1} : Finset (Fin 3)) ∪
        (upwardClosure ({2} : Finset (Fin 3)) \ upwardClosure {1}) =
        upwardClosure {1} ∪ upwardClosure {2} := Finset.union_sdiff_self_eq_union
    have hsum : familyWeight b (upwardClosure {1}) + β =
        familyWeight b (upwardClosure {1} ∪ upwardClosure {2}) := by
      simp only [β, familyWeight_def]
      rw [← Finset.sum_union hdisj, hunion]
    rw [familyWeight_upwardClosure_singleton, hb_union_one] at hsum
    linarith
  have hβ_nonneg : 0 ≤ β := by
    rw [show β = ∑ R ∈ upwardClosure ({2} : Finset (Fin 3)) \ upwardClosure {1}, b R from
      familyWeight_def b _]
    exact Finset.sum_nonneg fun R _ ↦ (hsol_raw.2.1 R).1
  have hβ_le : β ≤ colorMarginal b 2 := by
    rw [show β = ∑ R ∈ upwardClosure ({2} : Finset (Fin 3)) \ upwardClosure {1}, b R from
      familyWeight_def b _, ← familyWeight_upwardClosure_singleton, familyWeight_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun R _ _ ↦ (hsol_raw.2.1 R).1
  have hsum_ge : 1 / 2 ≤ a {2} + β := by linarith [hle 1]
  have ha2_nonneg : 0 ≤ a {2} := (hsol_raw.1 {2}).1
  have ha2_le : a {2} ≤ colorMarginal a 2 :=
    single_le_colorMarginal (fun R ↦ (hsol_raw.1 R).1) (Finset.mem_singleton_self 2)
  have hβ_imp : 0 < β → 3 / 4 ≤ colorMarginal a 2 := by
    intro hβ_pos
    have hex : ∃ T ∈ upwardClosure ({2} : Finset (Fin 3)) \ upwardClosure {1}, 0 < b T := by
      by_contra hnone
      push Not at hnone
      have h0 : β = 0 := by
        rw [show β = ∑ R ∈ upwardClosure ({2} : Finset (Fin 3)) \ upwardClosure {1}, b R from
          familyWeight_def b _]
        exact Finset.sum_eq_zero fun T hT ↦ le_antisymm (hnone T hT) (hsol_raw.2.1 T).1
      linarith
    obtain ⟨T, hT, hbT_pos⟩ := hex
    rw [Finset.mem_sdiff, mem_upwardClosure_iff, mem_upwardClosure_iff,
      Finset.singleton_subset_iff, Finset.singleton_subset_iff] at hT
    have ha_sing1 : a {1} = 0 := by
      have hdisj : Disjoint ({1} : Finset (Fin 3)) T := Finset.disjoint_singleton_left.mpr hT.2
      exact (hsol_raw.2.2.2.2 {1} T hdisj).resolve_right hbT_pos.ne'
    have hge : a {2} + a {1, 2} ≤ colorMarginal a 2 := by
      rw [colorMarginal_def]
      have hsub : ({({2} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3))) ⊆
          Finset.univ.filter (fun R : Finset (Fin 3) ↦ (2 : Fin 3) ∈ R) := by
        decide
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun R _ _ ↦ (hsol_raw.1 R).1
      rw [Finset.sum_pair (by decide)] at hle_sum
      exact hle_sum
    linarith
  by_cases ha2_pos : 0 < a {2}
  · have hb2_ge : 1 ≤ colorMarginal b 2 := by
      simpa using hsol.one_le_sum_colorMarginal_right_of_pos ha2_pos
    by_cases hβ_pos : 0 < β
    · linarith [hβ_imp hβ_pos]
    · have hβ_zero : β = 0 := le_antisymm (not_lt.mp hβ_pos) hβ_nonneg
      linarith
  · have ha2_zero : a {2} = 0 := le_antisymm (not_lt.mp ha2_pos) ha2_nonneg
    have hβ_pos : 0 < β := by linarith
    linarith [hβ_imp hβ_pos]

/-- Exact evaluation $g^*(3) = \frac{5}{4}$. -/
theorem bipartiteAsymptoticMonoTouch_three : bipartiteAsymptoticMonoTouch 3 = 5 / 4 := by
  refine le_antisymm prop2_upper ?_
  refine le_bipartiteAsymptoticMonoTouch_of_le_imp (by norm_num) fun a b hsol hle ↦ ?_
  have hsol_raw := isColoringSolution_iff.mp hsol
  by_cases hno1 : ∀ R : Finset (Fin 3), R.card ≤ 1 → a R = 0 ∧ b R = 0
  · have hsum_a : 2 ≤ ∑ R : Finset (Fin 3), (R.card : ℝ) * a R :=
      two_le_sum_card_mul_of_card_le_one_eq_zero (fun R ↦ (hsol_raw.1 R).1) hsol_raw.2.2.1
        (fun R hR ↦ (hno1 R hR).1)
    have hsum_b : 2 ≤ ∑ R : Finset (Fin 3), (R.card : ℝ) * b R :=
      two_le_sum_card_mul_of_card_le_one_eq_zero (fun R ↦ (hsol_raw.2.1 R).1) hsol_raw.2.2.2.1
        (fun R hR ↦ (hno1 R hR).2)
    have htot : (3 : ℝ) * (5 / 4) ≤ ∑ i : Fin 3, (colorMarginal a i + colorMarginal b i) := by
      rw [Finset.sum_add_distrib, sum_colorMarginal_eq_sum_card_mul,
        sum_colorMarginal_eq_sum_card_mul]
      linarith
    exact exists_ge_of_sum_ge (by norm_num) htot
  · push Not at hno1
    obtain ⟨R, hRcard, hne⟩ := hno1
    have hR1 : R.card = 1 := by
      rcases Nat.eq_zero_or_pos R.card with h0 | hpos
      · rw [Finset.card_eq_zero.mp h0] at hne
        exact False.elim (hne hsol.apply_empty_eq_zero.1 hsol.apply_empty_eq_zero.2)
      · omega
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hR1
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 c
    have hmap0 : ({0} : Finset (Fin 3)).map σ.toEmbedding = {c} := by
      simp [σ]
    by_cases ha_pos : 0 < a {c}
    · have hsol' := hsol.perm σ
      have hle' : ∀ i : Fin 3, colorMarginal (fun R ↦ a (R.map σ.toEmbedding)) i +
          colorMarginal (fun R ↦ b (R.map σ.toEmbedding)) i ≤ 5 / 4 := by
        intro i
        rw [colorMarginal_perm, colorMarginal_perm]
        exact hle (σ i)
      have h2 := prop2_case2_of_pos_singleton hsol' hle' (by simpa [hmap0] using ha_pos)
      rw [colorMarginal_perm, colorMarginal_perm] at h2
      exact ⟨σ 2, h2⟩
    · have ha_zero : a {c} = 0 := le_antisymm (not_lt.mp ha_pos) (hsol_raw.1 {c}).1
      have hb_pos : 0 < b {c} :=
        lt_of_le_of_ne (hsol_raw.2.1 {c}).1 (Ne.symm (hne ha_zero))
      have hsol' := hsol.swap.perm σ
      have hle' : ∀ i : Fin 3, colorMarginal (fun R ↦ b (R.map σ.toEmbedding)) i +
          colorMarginal (fun R ↦ a (R.map σ.toEmbedding)) i ≤ 5 / 4 := by
        intro i
        rw [colorMarginal_perm, colorMarginal_perm, add_comm]
        exact hle (σ i)
      have h2 := prop2_case2_of_pos_singleton hsol' hle' (by simpa [hmap0] using hb_pos)
      rw [colorMarginal_perm, colorMarginal_perm, add_comm] at h2
      exact ⟨σ 2, h2⟩

/-! ### Proposition 3: $g^*(5) = \frac{11}{12}$ -/

private lemma prop3_upper : bipartiteAsymptoticMonoTouch 5 ≤ 11 / 12 := by
  let a : Finset (Fin 5) → ℝ := fun R ↦
    (if R = {0, 1} then 5 / 12 else 0) + (if R = {2, 3, 4} then 7 / 12 else 0)
  let b : Finset (Fin 5) → ℝ := fun R ↦
    (if R = {0, 2} then 1 / 3 else 0) +
    ((if R = {0, 3} then 1 / 6 else 0) +
    ((if R = {1, 3} then 1 / 6 else 0) + (if R = {1, 4} then 1 / 3 else 0)))
  have hsol : IsColoringSolution a b := by
    refine isColoringSolution_of_nonneg
      (fun R ↦ add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (fun R ↦ add_nonneg (by split_ifs <;> norm_num)
        (add_nonneg (by split_ifs <;> norm_num)
          (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))))
      (by simp only [a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true];
          norm_num)
      (by simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true];
          norm_num) ?_
    intro R₁ R₂ hdisj
    by_cases h1 : R₁ = {0, 1} ∨ R₁ = {2, 3, 4}
    · right
      have h2a : R₂ ≠ {0, 2} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      have h2b : R₂ ≠ {0, 3} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      have h2c : R₂ ≠ {1, 3} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      have h2d : R₂ ≠ {1, 4} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      simp [b, h2a, h2b, h2c, h2d]
    · push Not at h1
      left
      simp [a, h1.1, h1.2]
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  have ha_m : colorMarginal a i =
      (if i ∈ ({0, 1} : Finset (Fin 5)) then (5 / 12 : ℝ) else 0) +
      (if i ∈ ({2, 3, 4} : Finset (Fin 5)) then (7 / 12 : ℝ) else 0) := by
    simp only [a, colorMarginal_add, colorMarginal_ite_eq]
  have hb_m : colorMarginal b i =
      (if i ∈ ({0, 2} : Finset (Fin 5)) then (1 / 3 : ℝ) else 0) +
      ((if i ∈ ({0, 3} : Finset (Fin 5)) then (1 / 6 : ℝ) else 0) +
      ((if i ∈ ({1, 3} : Finset (Fin 5)) then (1 / 6 : ℝ) else 0) +
      (if i ∈ ({1, 4} : Finset (Fin 5)) then (1 / 3 : ℝ) else 0))) := by
    simp only [b, colorMarginal_add, colorMarginal_ite_eq]
  rw [ha_m, hb_m]
  fin_cases i <;> norm_num

private lemma prop3_card_le_one_eq_zero {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12)
    {R : Finset (Fin 5)} (hcard : R.card ≤ 1) :
    a R = 0 ∧ b R = 0 :=
  hsol.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num)
    (fun x ↦ by linarith [hle x]) hcard

private lemma prop3_size_two_right_ge {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12) :
    5 / 12 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2), b R := by
  have hsol_raw := isColoringSolution_iff.mp hsol
  have htot : ∑ R : Finset (Fin 5), (R.card : ℝ) * a R +
      ∑ R : Finset (Fin 5), (R.card : ℝ) * b R ≤ 55 / 12 := by
    rw [← sum_colorMarginal_eq_sum_card_mul, ← sum_colorMarginal_eq_sum_card_mul,
      ← Finset.sum_add_distrib]
    calc
      ∑ x : Fin 5, (colorMarginal a x + colorMarginal b x) ≤ ∑ _x : Fin 5, (11 / 12 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ hle x
      _ = 55 / 12 := by norm_num
  have ha_ge : 2 ≤ ∑ R : Finset (Fin 5), (R.card : ℝ) * a R :=
    two_le_sum_card_mul_of_card_le_one_eq_zero (fun R ↦ (hsol_raw.1 R).1) hsol_raw.2.2.1
      (fun R hR ↦ (prop3_card_le_one_eq_zero hsol hle hR).1)
  have hb_ge := card_two_weight_ge_of_sum_card_mul_le (fun R ↦ (hsol_raw.2.1 R).1)
    hsol_raw.2.2.2.1 (fun R hR ↦ (prop3_card_le_one_eq_zero hsol hle hR).2)
  linarith

private lemma prop3_claim1_oriented {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12)
    {i j k l : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hbij : 0 < b {i, j}) (hbkl : 0 < b {k, l})
    (hai_half : 1 / 2 ≤ colorMarginal a i) (haik : 0 < a {i, k}) :
    False := by
  have hij_sum : 1 ≤ colorMarginal a i + colorMarginal a j := by
    simpa [Finset.sum_pair hij] using hsol.one_le_sum_colorMarginal_left_of_pos hbij
  have hkl_sum : 1 ≤ colorMarginal a k + colorMarginal a l := by
    simpa [Finset.sum_pair hkl] using hsol.one_le_sum_colorMarginal_left_of_pos hbkl
  have hik_sum : 1 ≤ colorMarginal b i + colorMarginal b k := by
    simpa [Finset.sum_pair hik] using hsol.one_le_sum_colorMarginal_right_of_pos haik
  have hbi_le : colorMarginal b i ≤ 5 / 12 := by linarith [hle i]
  have hbk_ge : 7 / 12 ≤ colorMarginal b k := by linarith
  have hak_le : colorMarginal a k ≤ 1 / 3 := by linarith [hle k]
  have hal_ge : 2 / 3 ≤ colorMarginal a l := by linarith
  have hbl_le : colorMarginal b l ≤ 1 / 4 := by linarith [hle l]
  have hij_area : colorMarginal a i * colorMarginal b i +
      colorMarginal a j * colorMarginal b j ≤ 5 / 12 := by
    have hcard : ({i, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hij
    have hlem3 := sum_mul_le_sub_inv_card (S := ({i, j} : Finset (Fin 5)))
      (by simp) (c := colorMarginal a) (d := colorMarginal b) (k := 11 / 12)
      (fun x _ ↦ hsol.colorMarginal_nonneg_left x)
      (fun x _ ↦ hle x)
      (by simpa [Finset.sum_pair hij] using hij_sum)
      (by rw [hcard]; norm_num)
    rw [Finset.sum_pair hij, hcard] at hlem3
    linarith
  have hak_nonneg : 0 ≤ colorMarginal a k := hsol.colorMarginal_nonneg_left k
  have hbl_nonneg : 0 ≤ colorMarginal b l := hsol.colorMarginal_nonneg_right l
  have hk_area : colorMarginal a k * colorMarginal b k ≤ 7 / 36 := by
    have h1 : colorMarginal a k * colorMarginal b k ≤
        colorMarginal a k * (11 / 12 - colorMarginal a k) :=
      mul_le_mul_of_nonneg_left (by linarith [hle k]) hak_nonneg
    nlinarith
  have hl_area : colorMarginal a l * colorMarginal b l ≤ 1 / 6 := by
    have h1 : colorMarginal a l * colorMarginal b l ≤
        (11 / 12 - colorMarginal b l) * colorMarginal b l :=
      mul_le_mul_of_nonneg_right (by linarith [hle l]) hbl_nonneg
    nlinarith
  let S₄ : Finset (Fin 5) := {i, j, k, l}
  have hS₄_card : S₄.card = 4 := by
    simp [S₄, hij, hik, hil, hjk, hjl, hkl]
  have hcompl_card : S₄ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS₄_card]
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcompl_card
  have hsum_split : ∑ x : Fin 5, colorMarginal a x * colorMarginal b x =
      (∑ x ∈ S₄, colorMarginal a x * colorMarginal b x) +
      colorMarginal a m * colorMarginal b m := by
    rw [← Finset.sum_add_sum_compl S₄, hm, Finset.sum_singleton]
  have hS₄_sum : ∑ x ∈ S₄, colorMarginal a x * colorMarginal b x =
      colorMarginal a i * colorMarginal b i + colorMarginal a j * colorMarginal b j +
      colorMarginal a k * colorMarginal b k + colorMarginal a l * colorMarginal b l := by
    simp only [S₄]
    rw [Finset.sum_insert (by simp [hij, hik, hil]),
      Finset.sum_insert (by simp [hjk, hjl]),
      Finset.sum_pair hkl]
    ring
  have hm_area : colorMarginal a m * colorMarginal b m ≤ (11 / 12 : ℝ) ^ 2 / 4 :=
    mul_le_sq_div_four (hsol.colorMarginal_nonneg_left m) (hle m)
  have harea_ge := hsol.one_le_sum_mul_colorMarginal
  linarith

private lemma prop3_claim1_of_half {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12)
    (ha2 : 17 / 24 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2), a R)
    {i j k l : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hbij : 0 < b {i, j}) (hbkl : 0 < b {k, l})
    (hai_half : 1 / 2 ≤ colorMarginal a i) :
    False := by
  have hsol_raw := isColoringSolution_iff.mp hsol
  let P₁ : Finset (Finset (Fin 5)) := Finset.univ.filter (fun R ↦ i ∈ R)
  let P₂ : Finset (Finset (Fin 5)) := Finset.univ.filter (fun R ↦ R.card = 2)
  have hP₁ : familyWeight a P₁ = colorMarginal a i := by
    rw [familyWeight_def, colorMarginal_def]
  have hP₂ : 17 / 24 ≤ familyWeight a P₂ := by
    rw [familyWeight_def]
    exact ha2
  have hinter_pos : 0 < familyWeight a (P₁ ∩ P₂) := by
    have := familyWeight_inter_ge (fun R ↦ (hsol_raw.1 R).1) hsol_raw.2.2.1 P₁ P₂
    linarith
  have hex : ∃ R ∈ P₁ ∩ P₂, 0 < a R := by
    by_contra hnone
    push Not at hnone
    have h0 : familyWeight a (P₁ ∩ P₂) = 0 := by
      rw [familyWeight_def]
      exact Finset.sum_eq_zero fun R hR ↦ le_antisymm (hnone R hR) (hsol_raw.1 R).1
    linarith
  obtain ⟨R, hR, haR_pos⟩ := hex
  rw [Finset.mem_inter] at hR
  simp only [P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  have hnd : ¬ Disjoint R ({k, l} : Finset (Fin 5)) := fun hdisj ↦ by
    rcases hsol_raw.2.2.2.2 R {k, l} hdisj with h0 | h0 <;> linarith
  obtain ⟨x, hxR, hxkl⟩ := Finset.not_disjoint_iff.mp hnd
  rw [Finset.mem_insert, Finset.mem_singleton] at hxkl
  rcases hxkl with hxk | hxl
  · rw [hxk] at hxR
    have hReq : R = {i, k} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hik, hR.2])
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hR.1
      · exact hxR
    rw [hReq] at haR_pos
    exact prop3_claim1_oriented hsol hle hij hik hil hjk hjl hkl hbij hbkl hai_half haR_pos
  · rw [hxl] at hxR
    have hReq : R = {i, l} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hil, hR.2])
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hR.1
      · exact hxR
    rw [hReq] at haR_pos
    have hblk : 0 < b {l, k} := by rwa [Finset.pair_comm]
    exact prop3_claim1_oriented hsol hle hij hil hik hjl hjk hkl.symm hbij hblk hai_half haR_pos

/-- Under `a_x + b_x ≤ 11 / 12` for all `x : Fin 5` and `17 / 24 ≤ ∑_{|R| = 2} a(R)`, no two
disjoint pairs `{i, j}` and `{k, l}` can both have strictly positive `b`-weight. -/
theorem prop3_claim1 {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12)
    (ha2 : 17 / 24 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2), a R)
    {i j k l : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ (0 < b {i, j} ∧ 0 < b {k, l}) := by
  rintro ⟨hbij, hbkl⟩
  have hij_sum : 1 ≤ colorMarginal a i + colorMarginal a j := by
    simpa [Finset.sum_pair hij] using hsol.one_le_sum_colorMarginal_left_of_pos hbij
  by_cases hi : 1 / 2 ≤ colorMarginal a i
  · exact prop3_claim1_of_half hsol hle ha2 hij hik hil hjk hjl hkl hbij hbkl hi
  · have hj : 1 / 2 ≤ colorMarginal a j := by linarith
    have hbji : 0 < b {j, i} := by rwa [Finset.pair_comm]
    exact prop3_claim1_of_half hsol hle ha2 hij.symm hjk hjl hik hil hkl hbji hbkl hj

/-- Under `a_x + b_x ≤ 11 / 12` for all `x : Fin 5` and `17 / 24 ≤ ∑_{|R| = 2} a(R)`, no two
distinct pairs `{i, j}` and `{i, k}` sharing a color can both have strictly positive
`b`-weight. -/
theorem prop3_claim2 {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12)
    (ha2 : 17 / 24 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2), a R)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (0 < b {i, j} ∧ 0 < b {i, k}) := by
  rintro ⟨hbij, hbik⟩
  have hsol_raw := isColoringSolution_iff.mp hsol
  have haij : 1 ≤ colorMarginal a i + colorMarginal a j := by
    simpa [Finset.sum_pair hij] using hsol.one_le_sum_colorMarginal_left_of_pos hbij
  have haik : 1 ≤ colorMarginal a i + colorMarginal a k := by
    simpa [Finset.sum_pair hik] using hsol.one_le_sum_colorMarginal_left_of_pos hbik
  have hai_le : colorMarginal a i ≤ 11 / 16 := by
    have hcor := sum_subset_le_of_sum_mul_ge_one (S := ({i} : Finset (Fin 5)))
      (Finset.singleton_nonempty i) (c := colorMarginal a) (d := colorMarginal b) (k := 11 / 12)
      (fun x ↦ hsol.colorMarginal_nonneg_left x) hle hsol.one_le_sum_mul_colorMarginal
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, one_mul] at hcor
    have hrad : ((5 : ℕ) : ℝ) * (11 / 12 : ℝ) ^ 2 / 4 - 1 / 1 = 29 / 576 := by norm_num
    have hsqrt : Real.sqrt (29 / 576 : ℝ) ≤ 11 / 48 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [hrad] at hcor
    linarith
  let Q : Finset (Finset (Fin 5)) := upwardClosure {j, k} \ upwardClosure {i}
  let P₂ : Finset (Finset (Fin 5)) := Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2)
  have hQ_ge : 5 / 16 ≤ familyWeight a Q := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun R : Finset (Fin 5) ↦ i ∈ R) a
    rw [← colorMarginal_def, hsol_raw.2.2.1] at hsplit
    have hnoti_le : ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ i ∉ R), a R ≤
        familyWeight a Q := by
      rw [familyWeight_def]
      let S₀ : Finset (Finset (Fin 5)) := Finset.univ.filter (fun R ↦ i ∉ R)
      have heq_sub : ∑ R ∈ S₀, a R = ∑ R ∈ S₀ ∩ Q, a R := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun R hR hRnot ↦ ?_
        by_contra haR0
        apply hRnot
        refine Finset.mem_inter.mpr ⟨hR, ?_⟩
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hR
        have hnd_ij : ¬ Disjoint R ({i, j} : Finset (Fin 5)) := fun hdisj ↦ by
          rcases hsol_raw.2.2.2.2 R {i, j} hdisj with h0 | h0
          · exact haR0 h0
          · linarith
        have hnd_ik : ¬ Disjoint R ({i, k} : Finset (Fin 5)) := fun hdisj ↦ by
          rcases hsol_raw.2.2.2.2 R {i, k} hdisj with h0 | h0
          · exact haR0 h0
          · linarith
        obtain ⟨x, hxR, hxij⟩ := Finset.not_disjoint_iff.mp hnd_ij
        obtain ⟨y, hyR, hyik⟩ := Finset.not_disjoint_iff.mp hnd_ik
        have hjR : j ∈ R := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hxij
          rcases hxij with rfl | rfl
          · exact False.elim (hR hxR)
          · exact hxR
        have hkR : k ∈ R := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hyik
          rcases hyik with rfl | rfl
          · exact False.elim (hR hyR)
          · exact hyR
        rw [Finset.mem_sdiff, mem_upwardClosure_iff, mem_upwardClosure_iff,
          Finset.singleton_subset_iff]
        refine ⟨?_, hR⟩
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc
        ∑ R ∈ S₀, a R = ∑ R ∈ S₀ ∩ Q, a R := heq_sub
        _ ≤ ∑ R ∈ Q, a R :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun R _ _ ↦ (hsol_raw.1 R).1
    linarith
  have hinter_eq : Q ∩ P₂ = {({j, k} : Finset (Fin 5))} := by
    ext R
    simp only [Q, P₂, Finset.mem_inter, Finset.mem_sdiff, mem_upwardClosure_iff,
      Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hjk, hcard])).symm
    · rintro rfl
      refine ⟨⟨Finset.Subset.refl _, ?_⟩, Finset.card_pair hjk⟩
      simp [hij, hik]
  have hajk_pos : 0 < a {j, k} := by
    have hP₂ : 17 / 24 ≤ familyWeight a P₂ := by rw [familyWeight_def]; exact ha2
    have hge := familyWeight_inter_ge (fun R ↦ (hsol_raw.1 R).1) hsol_raw.2.2.1 Q P₂
    rw [hinter_eq] at hge
    have hsing : familyWeight a {({j, k} : Finset (Fin 5))} = a {j, k} := by
      rw [familyWeight_def, Finset.sum_singleton]
    linarith
  have hbjk_sum : 1 ≤ colorMarginal b j + colorMarginal b k := by
    simpa [Finset.sum_pair hjk] using hsol.one_le_sum_colorMarginal_right_of_pos hajk_pos
  have honly : ∀ R : Finset (Fin 5), R.card = 2 → 0 < b R → R = {i, j} ∨ R = {i, k} := by
    intro R hRcard hbR_pos
    have hnd : ¬ Disjoint ({j, k} : Finset (Fin 5)) R := fun hdisj ↦ by
      rcases hsol_raw.2.2.2.2 {j, k} R hdisj with h0 | h0 <;> linarith
    obtain ⟨u, hu_jk, huR⟩ := Finset.not_disjoint_iff.mp hnd
    rw [Finset.mem_insert, Finset.mem_singleton] at hu_jk
    rcases hu_jk with huj | huk
    · rw [huj] at huR
      have herase : (R.erase j).card = 1 := by rw [Finset.card_erase_of_mem huR, hRcard]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp herase
      have hxj : x ≠ j := fun h ↦ by
        have hmem : x ∈ R.erase j := by rw [hx]; exact Finset.mem_singleton_self x
        exact (Finset.mem_erase.mp hmem).1 h
      have hReq : R = {j, x} := by rw [← Finset.insert_erase huR, hx]
      by_cases hxi : x = i
      · left; rw [hReq, hxi, Finset.pair_comm]
      · by_cases hxk : x = k
        · rw [hReq, hxk] at hbR_pos
          have hajk_b : 1 ≤ colorMarginal a j + colorMarginal a k := by
            simpa [Finset.sum_pair hjk] using hsol.one_le_sum_colorMarginal_left_of_pos hbR_pos
          linarith [hle j, hle k]
        · rw [hReq] at hbR_pos
          exact False.elim (prop3_claim1 hsol hle ha2 hxj.symm hij.symm hjk hxi hxk hik
            ⟨hbR_pos, hbik⟩)
    · rw [huk] at huR
      have herase : (R.erase k).card = 1 := by rw [Finset.card_erase_of_mem huR, hRcard]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp herase
      have hxk : x ≠ k := fun h ↦ by
        have hmem : x ∈ R.erase k := by rw [hx]; exact Finset.mem_singleton_self x
        exact (Finset.mem_erase.mp hmem).1 h
      have hReq : R = {k, x} := by rw [← Finset.insert_erase huR, hx]
      by_cases hxi : x = i
      · right; rw [hReq, hxi, Finset.pair_comm]
      · by_cases hxj : x = j
        · rw [hReq, hxj, Finset.pair_comm] at hbR_pos
          have hajk_b : 1 ≤ colorMarginal a j + colorMarginal a k := by
            simpa [Finset.sum_pair hjk] using hsol.one_le_sum_colorMarginal_left_of_pos hbR_pos
          linarith [hle j, hle k]
        · rw [hReq] at hbR_pos
          exact False.elim (prop3_claim1 hsol hle ha2 hxk.symm hik.symm hjk.symm hxi hxj hij
            ⟨hbR_pos, hbij⟩)
  have hne_pair : ({i, j} : Finset (Fin 5)) ≠ {i, k} := fun heq ↦ by
    have hmem : j ∈ ({i, k} : Finset (Fin 5)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    simp [hij.symm, hjk] at hmem
  have hb2_sum : ∑ R ∈ P₂, b R = b {i, j} + b {i, k} := by
    have hsub : ({({i, j} : Finset (Fin 5)), {i, k}} : Finset (Finset (Fin 5))) ⊆ P₂ := by
      intro R hR
      rw [Finset.mem_insert, Finset.mem_singleton] at hR
      simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hR with rfl | rfl
      · exact Finset.card_pair hij
      · exact Finset.card_pair hik
    rw [← Finset.sum_pair hne_pair]
    symm
    refine Finset.sum_subset hsub fun R hRP₂ hRnot ↦ ?_
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hRP₂
    by_contra hne0
    have hpos : 0 < b R := lt_of_le_of_ne (hsol_raw.2.1 R).1 (Ne.symm hne0)
    rcases honly R hRP₂ hpos with rfl | rfl
    · exact hRnot (Finset.mem_insert_self _ _)
    · exact hRnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hb2_ge := prop3_size_two_right_ge hsol hle
  have hbi_ge : 5 / 12 ≤ colorMarginal b i := by
    have hsub : ({({i, j} : Finset (Fin 5)), {i, k}} : Finset (Finset (Fin 5))) ⊆
        Finset.univ.filter (fun R : Finset (Fin 5) ↦ i ∈ R) := by
      intro R hR
      rw [Finset.mem_insert, Finset.mem_singleton] at hR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hR with rfl | rfl <;> simp
    have hle_bi := Finset.sum_le_sum_of_subset_of_nonneg hsub fun R _ _ ↦ (hsol_raw.2.1 R).1
    rw [Finset.sum_pair hne_pair, ← colorMarginal_def] at hle_bi
    linarith
  have hai_half : colorMarginal a i ≤ 1 / 2 := by linarith [hle i]
  have haj_half : 1 / 2 ≤ colorMarginal a j := by linarith
  have hak_half : 1 / 2 ≤ colorMarginal a k := by linarith
  have hbj_le : colorMarginal b j ≤ 5 / 12 := by linarith [hle j]
  have hbk_le : colorMarginal b k ≤ 5 / 12 := by linarith [hle k]
  linarith

private lemma prop3_lower_of_sum_le {a b : Finset (Fin 5) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ x : Fin 5, colorMarginal a x + colorMarginal b x ≤ 11 / 12)
    (ha_sum : ∑ R : Finset (Fin 5), (R.card : ℝ) * a R ≤ 55 / 24) :
    ∃ x : Fin 5, 11 / 12 ≤ colorMarginal a x + colorMarginal b x := by
  have hsol_raw := isColoringSolution_iff.mp hsol
  have ha2 : 17 / 24 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2), a R := by
    have := card_two_weight_ge_of_sum_card_mul_le (fun R ↦ (hsol_raw.1 R).1) hsol_raw.2.2.1
      (fun R hR ↦ (prop3_card_le_one_eq_zero hsol hle hR).1)
    linarith
  have hb2 : 5 / 12 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2), b R :=
    prop3_size_two_right_ge hsol hle
  let P₂ : Finset (Finset (Fin 5)) := Finset.univ.filter (fun R : Finset (Fin 5) ↦ R.card = 2)
  have hex : ∃ R ∈ P₂, 0 < b R := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ R ∈ P₂, b R = 0 :=
      Finset.sum_eq_zero fun R hR ↦ le_antisymm (hnone R hR) (hsol_raw.2.1 R).1
    linarith
  obtain ⟨R₀, hR₀, hbR₀⟩ := hex
  simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hR₀
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hR₀
  have honly : ∀ R ∈ P₂, b R ≠ 0 → R = {i, j} := by
    intro R hRP₂ hbR0
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hRP₂
    have hbR : 0 < b R := lt_of_le_of_ne (hsol_raw.2.1 R).1 (Ne.symm hbR0)
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp hRP₂
    by_cases hki : k = i
    · by_cases hlj : l = j
      · rw [hki, hlj]
      · rw [hki] at hkl hbR
        exact False.elim (prop3_claim2 hsol hle ha2 hij hkl (Ne.symm hlj) ⟨hbR₀, hbR⟩)
    · by_cases hkj : k = j
      · by_cases hli : l = i
        · rw [hkj, hli, Finset.pair_comm]
        · rw [hkj] at hkl hbR
          have hbji : 0 < b {j, i} := by rwa [Finset.pair_comm]
          exact False.elim (prop3_claim2 hsol hle ha2 hij.symm hkl (Ne.symm hli) ⟨hbji, hbR⟩)
      · by_cases hli : l = i
        · rw [hli, Finset.pair_comm] at hbR
          exact False.elim (prop3_claim2 hsol hle ha2 hij (Ne.symm hki) (Ne.symm hkj) ⟨hbR₀, hbR⟩)
        · by_cases hlj : l = j
          · rw [hlj, Finset.pair_comm] at hbR
            have hbji : 0 < b {j, i} := by rwa [Finset.pair_comm]
            exact False.elim (prop3_claim2 hsol hle ha2 hij.symm (Ne.symm hkj) (Ne.symm hki)
              ⟨hbji, hbR⟩)
          · exact False.elim (prop3_claim1 hsol hle ha2 hij (Ne.symm hki) (Ne.symm hli)
              (Ne.symm hkj) (Ne.symm hlj) hkl ⟨hbR₀, hbR⟩)
  have hb2_eq : ∑ R ∈ P₂, b R = b {i, j} := by
    rw [← Finset.sum_singleton b {i, j}]
    symm
    refine Finset.sum_subset (by simp [P₂, Finset.card_pair hij]) fun R hRP₂ hRnot ↦ ?_
    by_contra hne0
    exact hRnot (Finset.mem_singleton.mpr (honly R hRP₂ hne0))
  have hbij_ge : 5 / 12 ≤ b {i, j} := by linarith
  have hbi_ge : 5 / 12 ≤ colorMarginal b i :=
    hbij_ge.trans (single_le_colorMarginal (fun R ↦ (hsol_raw.2.1 R).1)
      (Finset.mem_insert_self i _))
  have hbj_ge : 5 / 12 ≤ colorMarginal b j :=
    hbij_ge.trans (single_le_colorMarginal (fun R ↦ (hsol_raw.2.1 R).1)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have haij : 1 ≤ colorMarginal a i + colorMarginal a j := by
    simpa [Finset.sum_pair hij] using hsol.one_le_sum_colorMarginal_left_of_pos hbR₀
  by_cases hi : 11 / 12 ≤ colorMarginal a i + colorMarginal b i
  · exact ⟨i, hi⟩
  · exact ⟨j, by linarith⟩

/-- Exact evaluation $g^*(5) = \frac{11}{12}$. -/
theorem bipartiteAsymptoticMonoTouch_five : bipartiteAsymptoticMonoTouch 5 = 11 / 12 := by
  refine le_antisymm prop3_upper ?_
  refine le_bipartiteAsymptoticMonoTouch_of_le_imp (by norm_num) fun a b hsol hle ↦ ?_
  have htot : ∑ R : Finset (Fin 5), (R.card : ℝ) * a R +
      ∑ R : Finset (Fin 5), (R.card : ℝ) * b R ≤ 55 / 12 := by
    rw [← sum_colorMarginal_eq_sum_card_mul, ← sum_colorMarginal_eq_sum_card_mul,
      ← Finset.sum_add_distrib]
    calc
      ∑ x : Fin 5, (colorMarginal a x + colorMarginal b x) ≤ ∑ _x : Fin 5, (11 / 12 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ hle x
      _ = 55 / 12 := by norm_num
  by_cases ha : ∑ R : Finset (Fin 5), (R.card : ℝ) * a R ≤ 55 / 24
  · exact prop3_lower_of_sum_le hsol hle ha
  · have hb : ∑ R : Finset (Fin 5), (R.card : ℝ) * b R ≤ 55 / 24 := by linarith
    obtain ⟨x, hx⟩ := prop3_lower_of_sum_le hsol.swap
      (fun i ↦ by rw [add_comm]; exact hle i) hb
    exact ⟨x, by linarith⟩

/-! ### Proposition 4: $g^*(6) = \frac{5}{6}$ -/

private lemma prop4_upper : bipartiteAsymptoticMonoTouch 6 ≤ 5 / 6 := by
  let a : Finset (Fin 6) → ℝ := fun R ↦
    (if R = {0, 2, 4} then 1 / 2 else 0) + (if R = {1, 3, 5} then 1 / 2 else 0)
  let b : Finset (Fin 6) → ℝ := fun R ↦
    (if R = {0, 1} then 1 / 3 else 0) +
    ((if R = {2, 3} then 1 / 3 else 0) + (if R = {4, 5} then 1 / 3 else 0))
  have hsol : IsColoringSolution a b := by
    refine isColoringSolution_of_nonneg
      (fun R ↦ add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (fun R ↦ add_nonneg (by split_ifs <;> norm_num)
        (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
      (by simp only [a, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true];
          norm_num)
      (by simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true];
          norm_num) ?_
    intro R₁ R₂ hdisj
    by_cases h1 : R₁ = {0, 2, 4} ∨ R₁ = {1, 3, 5}
    · right
      have h2a : R₂ ≠ {0, 1} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      have h2b : R₂ ≠ {2, 3} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      have h2c : R₂ ≠ {4, 5} := by
        rintro rfl
        rcases h1 with rfl | rfl <;> exact absurd hdisj (by decide)
      simp [b, h2a, h2b, h2c]
    · push Not at h1
      left
      simp [a, h1.1, h1.2]
  refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
  have ha_m : colorMarginal a i =
      (if i ∈ ({0, 2, 4} : Finset (Fin 6)) then (1 / 2 : ℝ) else 0) +
      (if i ∈ ({1, 3, 5} : Finset (Fin 6)) then (1 / 2 : ℝ) else 0) := by
    simp only [a, colorMarginal_add, colorMarginal_ite_eq]
  have hb_m : colorMarginal b i =
      (if i ∈ ({0, 1} : Finset (Fin 6)) then (1 / 3 : ℝ) else 0) +
      ((if i ∈ ({2, 3} : Finset (Fin 6)) then (1 / 3 : ℝ) else 0) +
      (if i ∈ ({4, 5} : Finset (Fin 6)) then (1 / 3 : ℝ) else 0)) := by
    simp only [b, colorMarginal_add, colorMarginal_ite_eq]
  rw [ha_m, hb_m]
  fin_cases i <;> norm_num

private lemma prop4_no_pair_pair {a b : Finset (Fin 6) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin 6, colorMarginal a i + colorMarginal b i ≤ 5 / 6)
    {R₁ R₂ : Finset (Fin 6)} (hR₁ : R₁.card = 2) (hR₂ : R₂.card = 2)
    (haR₁ : 0 < a R₁) (hbR₂ : 0 < b R₂) :
    False := by
  have hsol_raw := isColoringSolution_iff.mp hsol
  have hnd : ¬ Disjoint R₁ R₂ := fun hdisj ↦ by
    rcases hsol_raw.2.2.2.2 R₁ R₂ hdisj with h0 | h0 <;> linarith
  have hb_sum : 1 ≤ ∑ i ∈ R₁, colorMarginal b i :=
    hsol.one_le_sum_colorMarginal_right_of_pos haR₁
  have ha_sum : 1 ≤ ∑ i ∈ R₂, colorMarginal a i :=
    hsol.one_le_sum_colorMarginal_left_of_pos hbR₂
  by_cases heq : R₁ = R₂
  · subst heq
    have hsum_le : ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤ (R₁.card : ℝ) * (5 / 6) := by
      calc
        ∑ i ∈ R₁, (colorMarginal a i + colorMarginal b i) ≤ ∑ _i ∈ R₁, (5 / 6 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hle i
        _ = (R₁.card : ℝ) * (5 / 6) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, hR₁] at hsum_le
    norm_num at hsum_le
    linarith
  · have hinter_pos : 0 < (R₁ ∩ R₂).card := by
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hinter_le : (R₁ ∩ R₂).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (R₁ ∩ R₂).card := by omega
      have hsub1 : R₁ ∩ R₂ = R₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by omega)
      have hsub2 : R₁ ⊆ R₂ := hsub1 ▸ Finset.inter_subset_right
      exact heq (Finset.eq_of_subset_of_card_le hsub2 (by omega))
    have hinter_eq : (R₁ ∩ R₂).card = 1 := by omega
    have hsdiff_eq : (R₁ \ R₂).card = 1 := by
      have := Finset.card_inter_add_card_sdiff R₁ R₂
      omega
    have hunion_card : (R₁ ∪ R₂).card = 3 := by
      have := Finset.card_union_add_card_inter R₁ R₂
      omega
    have hcross := sum_union_mul_le_cross (R₁ := R₁) (R₂ := R₂) (by omega)
      (Finset.card_pos.mp (by omega))
      (c := colorMarginal b) (d := colorMarginal a) (k := 5 / 6)
      (fun i _ ↦ hsol.colorMarginal_nonneg_right i)
      (fun i _ ↦ by rw [add_comm]; exact hle i)
      (by rw [hR₁]; norm_num) hb_sum ha_sum
    have hunion_area : ∑ i ∈ R₁ ∪ R₂, colorMarginal a i * colorMarginal b i ≤ 67 / 144 := by
      have hcomm : ∑ i ∈ R₁ ∪ R₂, colorMarginal a i * colorMarginal b i =
          ∑ i ∈ R₁ ∪ R₂, colorMarginal b i * colorMarginal a i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      rw [hinter_eq, hsdiff_eq] at hcross
      norm_num at hcross
      exact hcross
    have hcompl_card : (R₁ ∪ R₂)ᶜ.card = 3 := by
      rw [Finset.card_compl, Fintype.card_fin, hunion_card]
    have hcompl_area : ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal a i * colorMarginal b i ≤ 75 / 144 := by
      calc
        ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal a i * colorMarginal b i ≤
            ∑ _i ∈ (R₁ ∪ R₂)ᶜ, ((5 / 6 : ℝ) ^ 2 / 4) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_sq_div_four (hsol.colorMarginal_nonneg_left i) (hle i)
        _ = ((R₁ ∪ R₂)ᶜ.card : ℝ) * ((5 / 6 : ℝ) ^ 2 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = 75 / 144 := by rw [hcompl_card]; norm_num
    have htot : ∑ i : Fin 6, colorMarginal a i * colorMarginal b i =
        ∑ i ∈ R₁ ∪ R₂, colorMarginal a i * colorMarginal b i +
        ∑ i ∈ (R₁ ∪ R₂)ᶜ, colorMarginal a i * colorMarginal b i :=
      (Finset.sum_add_sum_compl (R₁ ∪ R₂) _).symm
    have hge1 := hsol.one_le_sum_mul_colorMarginal
    linarith

private lemma prop4_lower_of_no_size_two_left {a b : Finset (Fin 6) → ℝ}
    (hsol : IsColoringSolution a b)
    (hle : ∀ i : Fin 6, colorMarginal a i + colorMarginal b i ≤ 5 / 6)
    (ha2 : ∀ R : Finset (Fin 6), R.card = 2 → a R = 0) :
    ∃ i : Fin 6, 5 / 6 ≤ colorMarginal a i + colorMarginal b i := by
  have hsol_raw := isColoringSolution_iff.mp hsol
  have hzero1 : ∀ R : Finset (Fin 6), R.card ≤ 1 → a R = 0 ∧ b R = 0 := fun R hR ↦
    hsol.eq_zero_of_card_le_of_add_lt_inv (t := 1) (by norm_num) (fun i ↦ by linarith [hle i]) hR
  have hsum_a : 3 ≤ ∑ R : Finset (Fin 6), (R.card : ℝ) * a R := by
    calc
      (3 : ℝ) = ∑ R : Finset (Fin 6), 3 * a R := by
        rw [← Finset.mul_sum, hsol_raw.2.2.1, mul_one]
      _ ≤ ∑ R : Finset (Fin 6), (R.card : ℝ) * a R := by
        refine Finset.sum_le_sum fun R _ ↦ ?_
        by_cases h1 : R.card ≤ 1
        · simp [(hzero1 R h1).1]
        · by_cases h2 : R.card = 2
          · simp [ha2 R h2]
          · have h3 : (3 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast (by omega : 3 ≤ R.card)
            exact mul_le_mul_of_nonneg_right h3 (hsol_raw.1 R).1
  have hsum_b : 2 ≤ ∑ R : Finset (Fin 6), (R.card : ℝ) * b R :=
    two_le_sum_card_mul_of_card_le_one_eq_zero (fun R ↦ (hsol_raw.2.1 R).1) hsol_raw.2.2.2.1
      (fun R hR ↦ (hzero1 R hR).2)
  have htot : (6 : ℝ) * (5 / 6) ≤ ∑ i : Fin 6, (colorMarginal a i + colorMarginal b i) := by
    rw [Finset.sum_add_distrib, sum_colorMarginal_eq_sum_card_mul,
      sum_colorMarginal_eq_sum_card_mul]
    linarith
  exact exists_ge_of_sum_ge (by norm_num) htot

/-- Exact evaluation $g^*(6) = \frac{5}{6}$. -/
theorem bipartiteAsymptoticMonoTouch_six : bipartiteAsymptoticMonoTouch 6 = 5 / 6 := by
  refine le_antisymm prop4_upper ?_
  refine le_bipartiteAsymptoticMonoTouch_of_le_imp (by norm_num) fun a b hsol hle ↦ ?_
  have hsol_raw := isColoringSolution_iff.mp hsol
  by_cases ha2 : ∀ R : Finset (Fin 6), R.card = 2 → a R = 0
  · exact prop4_lower_of_no_size_two_left hsol hle ha2
  · push Not at ha2
    obtain ⟨R₁, hR₁, haR₁0⟩ := ha2
    have haR₁ : 0 < a R₁ := lt_of_le_of_ne (hsol_raw.1 R₁).1 (Ne.symm haR₁0)
    have hb2 : ∀ R : Finset (Fin 6), R.card = 2 → b R = 0 := by
      intro R₂ hR₂
      by_contra hbR₂0
      have hbR₂ : 0 < b R₂ := lt_of_le_of_ne (hsol_raw.2.1 R₂).1 (Ne.symm hbR₂0)
      exact prop4_no_pair_pair hsol hle hR₁ hR₂ haR₁ hbR₂
    obtain ⟨i, hi⟩ := prop4_lower_of_no_size_two_left hsol.swap
      (fun x ↦ by rw [add_comm]; exact hle x) hb2
    exact ⟨i, by linarith⟩

end Papers.arxiv_2410_19076

end
