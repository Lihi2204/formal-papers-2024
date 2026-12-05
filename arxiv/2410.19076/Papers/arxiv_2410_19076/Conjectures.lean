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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8: Column/Row Deletions (Proposition 7) and Open Conjectures

Formalizes Section 8 of Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*:
the column/row deletion proof showing that no color can strictly maximize $a_i + b_i$ in an
optimal coloring solution for $r \ge 2$ (Proposition 7), together with the formal `Prop` statements
of Conjectures 1–4.

## Main declarations

- **Proposition 7**: `not_exists_strict_max_colorMarginal_of_isOptimal`.
- **Open conjectures**: `Conjecture1`, `Conjecture2`, `Conjecture3`, `Conjecture4`, together with
  their `_def` and `@[simp]` `_iff` unfolding lemmas.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 8, Conjecture 1 (lines 2155–2157): `Conjecture1`.
- Section 8, Proposition 7 (lines 2161–2169): `not_exists_strict_max_colorMarginal_of_isOptimal`.
- Section 8, Conjecture 2 (lines 2173–2175): `Conjecture2`.
- Section 8, Conjecture 3 (lines 2181–2185): `Conjecture3`.
- Section 8, Conjecture 4 (lines 2187–2191): `Conjecture4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

/-! ### Private Helpers for Column/Row Deletions and Color Erasure -/

private noncomputable def eraseWeight {r : ℕ} (i : Fin r) (a : Finset (Fin r) → ℝ)
    (R : Finset (Fin r)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.erase i = R), a S

private lemma eraseWeight_nonneg {r : ℕ} (i : Fin r) {a : Finset (Fin r) → ℝ}
    (ha : ∀ R, 0 ≤ a R) (R : Finset (Fin r)) : 0 ≤ eraseWeight i a R := by
  unfold eraseWeight
  exact Finset.sum_nonneg fun S _ ↦ ha S

private lemma sum_eraseWeight {r : ℕ} (i : Fin r) (a : Finset (Fin r) → ℝ) :
    ∑ R : Finset (Fin r), eraseWeight i a R = ∑ S : Finset (Fin r), a S := by
  unfold eraseWeight
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) a

private lemma colorMarginal_eraseWeight {r : ℕ} (i k : Fin r) (a : Finset (Fin r) → ℝ) :
    colorMarginal (eraseWeight i a) k =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ k ∈ S.erase i), a S := by
  rw [colorMarginal_def]
  unfold eraseWeight
  rw [← Finset.sum_biUnion]
  · congr 1
    ext S
    simp
  · intro R₁ _ R₂ _ hne
    exact Finset.disjoint_filter.mpr fun S _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma exists_of_eraseWeight_pos {r : ℕ} {i : Fin r} {a : Finset (Fin r) → ℝ}
    (ha : ∀ R, 0 ≤ a R) {R : Finset (Fin r)} (hpos : 0 < eraseWeight i a R) :
    ∃ S : Finset (Fin r), S.erase i = R ∧ 0 < a S := by
  by_contra h
  push Not at h
  have hzero : eraseWeight i a R = 0 := by
    unfold eraseWeight
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS
    exact le_antisymm (h S hS.2) (ha S)
  linarith

private lemma isOptimalColoringSolution_swap {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hopt : IsOptimalColoringSolution a b) : IsOptimalColoringSolution b a := by
  rw [isOptimalColoringSolution_iff] at hopt ⊢
  refine ⟨hopt.1.swap, fun i ↦ ?_⟩
  rw [add_comm]
  exact hopt.2 i

private lemma colorMarginal_mem_Icc_of_sol {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hsol : IsColoringSolution a b) (i : Fin r) :
    0 ≤ colorMarginal a i ∧ colorMarginal a i ≤ 1 := by
  rw [isColoringSolution_iff] at hsol
  rw [colorMarginal_def]
  refine ⟨Finset.sum_nonneg fun R _ ↦ (hsol.1 R).1, ?_⟩
  calc
    ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), a R ≤ ∑ R, a R :=
      Finset.sum_le_univ_sum_of_nonneg fun R ↦ (hsol.1 R).1
    _ = 1 := hsol.2.2.1

private lemma colorMarginal_eq_asymptotic_of_strict_max {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hopt : IsOptimalColoringSolution a b) (i : Fin r)
    (hstrict : ∀ j : Fin r, j ≠ i →
      colorMarginal a j + colorMarginal b j < colorMarginal a i + colorMarginal b i) :
    colorMarginal a i + colorMarginal b i = bipartiteAsymptoticMonoTouch r := by
  rw [isOptimalColoringSolution_iff] at hopt
  refine le_antisymm (hopt.2 i) ?_
  refine bipartiteAsymptoticMonoTouch_le_of_solution hopt.1 fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; exact le_rfl
  · exact (hstrict j hj).le

private lemma false_of_strict_max_lt_one {r : ℕ} (hr : 2 ≤ r) {a b : Finset (Fin r) → ℝ}
    (hopt : IsOptimalColoringSolution a b) (i : Fin r)
    (hstrict : ∀ j : Fin r, j ≠ i →
      colorMarginal a j + colorMarginal b j < colorMarginal a i + colorMarginal b i)
    (ha_pos : 0 < colorMarginal a i) (ha_lt : colorMarginal a i < 1) : False := by
  have hsol : IsColoringSolution a b := (isOptimalColoringSolution_iff.mp hopt).1
  have hsol' := isColoringSolution_iff.mp hsol
  have hM : colorMarginal a i + colorMarginal b i = bipartiteAsymptoticMonoTouch r :=
    colorMarginal_eq_asymptotic_of_strict_max hopt i hstrict
  have hexR₀ : ∃ R₀ : Finset (Fin r), i ∈ R₀ ∧ 0 < a R₀ := by
    by_contra h
    push Not at h
    have hzero : colorMarginal a i = 0 := by
      rw [colorMarginal_def]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      rw [Finset.mem_filter] at hR
      exact le_antisymm (h R hR.2) (hsol'.1 R).1
    linarith
  obtain ⟨R₀, hiR₀, haR₀⟩ := hexR₀
  let S : Finset (Fin r) := Finset.univ.erase i
  have hSne : S.Nonempty := by
    by_cases hi0 : i.1 = 0
    · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
  let δ : ℝ := S.inf' hSne fun j ↦
    (colorMarginal a i + colorMarginal b i) - (colorMarginal a j + colorMarginal b j)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    linarith [hstrict j hne]
  have hδ_le : ∀ j : Fin r, j ≠ i →
      δ ≤ (colorMarginal a i + colorMarginal b i) - (colorMarginal a j + colorMarginal b j) := by
    intro j hne
    exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  let ε : ℝ := min (a R₀) (δ / (1 + δ)) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 : 0 < δ / (1 + δ) := by positivity
    exact half_pos (lt_min haR₀ h1)
  have hε_lt_aR₀ : ε < a R₀ := by
    have hle : min (a R₀) (δ / (1 + δ)) ≤ a R₀ := min_le_left _ _
    dsimp only [ε]
    linarith
  have hε_lt_one : ε < 1 := lt_of_lt_of_le hε_lt_aR₀ (hsol'.1 R₀).2
  have hε_lt_δfrac : ε < δ / (1 + δ) := by
    have hle : min (a R₀) (δ / (1 + δ)) ≤ δ / (1 + δ) := min_le_right _ _
    have hpos : 0 < δ / (1 + δ) := by positivity
    dsimp only [ε]
    linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hε_div_lt : ε / (1 - ε) < δ := by
    rw [div_lt_iff₀ h1mε_pos]
    have hmul : ε * (1 + δ) < δ := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ)).mp hε_lt_δfrac
    linarith
  let α : Finset (Fin r) → ℝ := fun R ↦ if R = R₀ then (a R₀ - ε) / (1 - ε) else a R / (1 - ε)
  have hα_nonneg : ∀ R, 0 ≤ α R := by
    intro R
    dsimp only [α]
    split_ifs
    · exact div_nonneg (by linarith) h1mε_pos.le
    · exact div_nonneg (hsol'.1 R).1 h1mε_pos.le
  have hα_sum : ∑ R, α R = 1 := by
    have hsplit : ∑ R : Finset (Fin r), α R =
        (∑ R : Finset (Fin r), a R - ε) / (1 - ε) := by
      have hterm : ∀ R : Finset (Fin r), α R =
          a R / (1 - ε) - (if R = R₀ then ε / (1 - ε) else 0) := by
        intro R
        dsimp only [α]
        split_ifs with hR
        · subst hR; ring
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [hsplit, hsol'.2.2.1]
    exact div_self h1mε_pos.ne'
  have hsol_α : IsColoringSolution α b := by
    refine isColoringSolution_of_nonneg hα_nonneg (fun R ↦ (hsol'.2.1 R).1) hα_sum hsol'.2.2.2.1 ?_
    intro R₁ R₂ hdisj
    rcases hsol'.2.2.2.2 R₁ R₂ hdisj with h1 | h2
    · left
      dsimp only [α]
      split_ifs with hR
      · subst hR; linarith
      · rw [h1, zero_div]
    · exact Or.inr h2
  have hα_strict : ∀ k : Fin r, colorMarginal α k + colorMarginal b k <
      bipartiteAsymptoticMonoTouch r := by
    intro k
    rw [← hM]
    rcases eq_or_ne k i with rfl | hk
    · have hαi : colorMarginal α k = (colorMarginal a k - ε) / (1 - ε) := by
        rw [colorMarginal_def, colorMarginal_def]
        have hterm : ∀ R : Finset (Fin r), α R =
            a R / (1 - ε) - (if R = R₀ then ε / (1 - ε) else 0) := by
          intro R
          dsimp only [α]
          split_ifs with hR
          · subst hR; ring
          · ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_ite_eq',
          Finset.mem_filter, Finset.mem_univ, true_and, hiR₀, ite_true]
        ring
      have hαi_lt : colorMarginal α k < colorMarginal a k := by
        rw [hαi, div_lt_iff₀ h1mε_pos]
        nlinarith
      linarith
    · have hαk_le : colorMarginal α k ≤ colorMarginal a k / (1 - ε) := by
        rw [colorMarginal_def, colorMarginal_def, Finset.sum_div]
        refine Finset.sum_le_sum fun R _ ↦ ?_
        dsimp only [α]
        split_ifs with hR
        · subst hR
          exact div_le_div_of_nonneg_right (by linarith) h1mε_pos.le
        · exact le_rfl
      have hak_le1 : colorMarginal a k ≤ 1 := (colorMarginal_mem_Icc_of_sol hsol k).2
      have hdiff : colorMarginal a k / (1 - ε) - colorMarginal a k ≤ ε / (1 - ε) := by
        have hrew : colorMarginal a k / (1 - ε) - colorMarginal a k =
            colorMarginal a k * (ε / (1 - ε)) := by
          field_simp
          ring
        rw [hrew]
        have hnonneg : 0 ≤ ε / (1 - ε) := div_nonneg hε_pos.le h1mε_pos.le
        nlinarith
      have hgap := hδ_le k hk
      linarith
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let m : ℝ := Finset.univ.sup' hne fun k ↦ colorMarginal α k + colorMarginal b k
  have hm_lt : m < bipartiteAsymptoticMonoTouch r := by
    rw [Finset.sup'_lt_iff]
    intro k _
    exact hα_strict k
  have hge : bipartiteAsymptoticMonoTouch r ≤ m :=
    bipartiteAsymptoticMonoTouch_le_of_solution hsol_α fun k ↦
      Finset.le_sup' (f := fun k ↦ colorMarginal α k + colorMarginal b k) (Finset.mem_univ k)
  linarith

private lemma false_of_strict_max_other_zero {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (hopt : IsOptimalColoringSolution a b) (i : Fin r)
    (hstrict : ∀ j : Fin r, j ≠ i →
      colorMarginal a j + colorMarginal b j < colorMarginal a i + colorMarginal b i)
    (ha_pos : 0 < colorMarginal a i) (hb_zero : colorMarginal b i = 0) : False := by
  have hsol : IsColoringSolution a b := (isOptimalColoringSolution_iff.mp hopt).1
  have hsol' := isColoringSolution_iff.mp hsol
  have hM : colorMarginal a i + colorMarginal b i = bipartiteAsymptoticMonoTouch r :=
    colorMarginal_eq_asymptotic_of_strict_max hopt i hstrict
  have hb_not_mem : ∀ R₂ : Finset (Fin r), 0 < b R₂ → i ∉ R₂ := by
    intro R₂ hbpos hiR₂
    have hle : b R₂ ≤ colorMarginal b i := by
      rw [colorMarginal_def]
      exact Finset.single_le_sum (fun R _ ↦ (hsol'.2.1 R).1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ R₂, hiR₂⟩)
    linarith
  let α : Finset (Fin r) → ℝ := eraseWeight i a
  have hsol_α : IsColoringSolution α b := by
    refine isColoringSolution_of_nonneg
      (eraseWeight_nonneg i fun R ↦ (hsol'.1 R).1) (fun R ↦ (hsol'.2.1 R).1)
      ((sum_eraseWeight i a).trans hsol'.2.2.1) hsol'.2.2.2.1 ?_
    intro R₁ R₂ hdisj
    by_contra hboth
    push Not at hboth
    have ha1 : 0 < α R₁ :=
      lt_of_le_of_ne (eraseWeight_nonneg i (fun R ↦ (hsol'.1 R).1) R₁) (Ne.symm hboth.1)
    have hb2 : 0 < b R₂ := lt_of_le_of_ne (hsol'.2.1 R₂).1 (Ne.symm hboth.2)
    obtain ⟨S, hS, haS⟩ := exists_of_eraseWeight_pos (fun R ↦ (hsol'.1 R).1) ha1
    have hnd : ¬ Disjoint S R₂ := by
      intro hdisjS
      rcases hsol'.2.2.2.2 S R₂ hdisjS with h0 | h0 <;> linarith
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨k, hkS, hkR₂⟩ := hnd
    have hki : k ≠ i := fun h ↦ hb_not_mem R₂ hb2 (h ▸ hkR₂)
    have hkR₁ : k ∈ R₁ := hS ▸ Finset.mem_erase.mpr ⟨hki, hkS⟩
    exact Finset.disjoint_left.mp hdisj hkR₁ hkR₂
  have hα_strict : ∀ k : Fin r, colorMarginal α k + colorMarginal b k <
      bipartiteAsymptoticMonoTouch r := by
    intro k
    rw [← hM]
    rcases eq_or_ne k i with rfl | hk
    · have hαi : colorMarginal α k = 0 := by
        rw [colorMarginal_eraseWeight]
        have hemp : Finset.univ.filter (fun S : Finset (Fin r) ↦ k ∈ S.erase k) = ∅ := by
          ext S
          simp
        rw [hemp, Finset.sum_empty]
      linarith
    · have hαk : colorMarginal α k = colorMarginal a k := by
        rw [colorMarginal_eraseWeight, colorMarginal_def]
        congr 1
        ext S
        simp [Finset.mem_erase, hk]
      rw [hαk]
      exact hstrict k hk
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let m : ℝ := Finset.univ.sup' hne fun k ↦ colorMarginal α k + colorMarginal b k
  have hm_lt : m < bipartiteAsymptoticMonoTouch r := by
    rw [Finset.sup'_lt_iff]
    intro k _
    exact hα_strict k
  have hge : bipartiteAsymptoticMonoTouch r ≤ m :=
    bipartiteAsymptoticMonoTouch_le_of_solution hsol_α fun k ↦
      Finset.le_sup' (f := fun k ↦ colorMarginal α k + colorMarginal b k) (Finset.mem_univ k)
  linarith

/-! ### Proposition 7 -/

/-- For `r ≥ 2`, in any optimal coloring solution `(a, b)`, there is no color `i` whose touching sum
`a_i + b_i` strictly exceeds `a_j + b_j` for all `j ≠ i`. -/
theorem not_exists_strict_max_colorMarginal_of_isOptimal {r : ℕ} (hr : 2 ≤ r)
    {a b : Finset (Fin r) → ℝ} (hopt : IsOptimalColoringSolution a b) :
    ¬ ∃ i : Fin r, ∀ j : Fin r, j ≠ i →
      colorMarginal a j + colorMarginal b j < colorMarginal a i + colorMarginal b i := by
  rintro ⟨i, hstrict⟩
  have hsol : IsColoringSolution a b := (isOptimalColoringSolution_iff.mp hopt).1
  have ha_bounds := colorMarginal_mem_Icc_of_sol hsol i
  have hb_bounds := colorMarginal_mem_Icc_of_sol hsol.swap i
  have hM : colorMarginal a i + colorMarginal b i = bipartiteAsymptoticMonoTouch r :=
    colorMarginal_eq_asymptotic_of_strict_max hopt i hstrict
  have hM_le : colorMarginal a i + colorMarginal b i ≤ 3 / 2 := by
    rw [hM]
    exact bipartiteAsymptoticMonoTouch_le_three_halves hr
  have hsum_pos : 0 < colorMarginal a i + colorMarginal b i := by
    have hexj : ∃ j : Fin r, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
        have := congrArg Fin.val heq
        dsimp only at this
        omega
    obtain ⟨j, hne⟩ := hexj
    have haj := (colorMarginal_mem_Icc_of_sol hsol j).1
    have hbj := (colorMarginal_mem_Icc_of_sol hsol.swap j).1
    linarith [hstrict j hne]
  have hstrict_swap : ∀ j : Fin r, j ≠ i →
      colorMarginal b j + colorMarginal a j < colorMarginal b i + colorMarginal a i := by
    intro j hne
    linarith [hstrict j hne]
  by_cases ha0 : colorMarginal a i = 0
  · exact false_of_strict_max_other_zero (isOptimalColoringSolution_swap hopt) i
      hstrict_swap (by linarith) ha0
  · have ha_pos : 0 < colorMarginal a i := lt_of_le_of_ne ha_bounds.1 (Ne.symm ha0)
    by_cases ha1 : colorMarginal a i < 1
    · exact false_of_strict_max_lt_one hr hopt i hstrict ha_pos ha1
    · by_cases hb0 : colorMarginal b i = 0
      · exact false_of_strict_max_other_zero hopt i hstrict ha_pos hb0
      · have hb_pos : 0 < colorMarginal b i := lt_of_le_of_ne hb_bounds.1 (Ne.symm hb0)
        have hb1 : colorMarginal b i < 1 := by linarith
        exact false_of_strict_max_lt_one hr (isOptimalColoringSolution_swap hopt) i
          hstrict_swap hb_pos hb1

/-! ### Conjectures 1–4 -/

/-- No double overlap in optimal solutions: for every `r ≥ 1` and every optimal coloring solution
`(a, b)`, no positively weighted column set `R₁` and row set `R₂` satisfy `2 ≤ (R₁ ∩ R₂).card`. -/
def Conjecture1 : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (a b : Finset (Fin r) → ℝ), IsOptimalColoringSolution a b →
    ¬ ∃ R₁ R₂ : Finset (Fin r), 2 ≤ (R₁ ∩ R₂).card ∧ 0 < a R₁ ∧ 0 < b R₂

/-- Unfolding identity for `Conjecture1`. -/
theorem conjecture1_def :
    Conjecture1 =
      (∀ (r : ℕ), 0 < r → ∀ (a b : Finset (Fin r) → ℝ), IsOptimalColoringSolution a b →
        ¬ ∃ R₁ R₂ : Finset (Fin r), 2 ≤ (R₁ ∩ R₂).card ∧ 0 < a R₁ ∧ 0 < b R₂) := by
  unfold Conjecture1
  rfl

@[simp]
theorem conjecture1_iff :
    Conjecture1 ↔
      ∀ (r : ℕ), 0 < r → ∀ (a b : Finset (Fin r) → ℝ), IsOptimalColoringSolution a b →
        ¬ ∃ R₁ R₂ : Finset (Fin r), 2 ≤ (R₁ ∩ R₂).card ∧ 0 < a R₁ ∧ 0 < b R₂ := by
  rw [conjecture1_def]

/-- Equal touching sums in optimal solutions: for every `r ≥ 1` and every optimal coloring solution
`(a, b)`, every pair of colors `i, j` satisfies `a_i + b_i = a_j + b_j`. -/
def Conjecture2 : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (a b : Finset (Fin r) → ℝ), IsOptimalColoringSolution a b →
    ∀ i j : Fin r, colorMarginal a i + colorMarginal b i = colorMarginal a j + colorMarginal b j

/-- Unfolding identity for `Conjecture2`. -/
theorem conjecture2_def :
    Conjecture2 =
      (∀ (r : ℕ), 0 < r → ∀ (a b : Finset (Fin r) → ℝ), IsOptimalColoringSolution a b →
        ∀ i j : Fin r,
          colorMarginal a i + colorMarginal b i = colorMarginal a j + colorMarginal b j) := by
  unfold Conjecture2
  rfl

@[simp]
theorem conjecture2_iff :
    Conjecture2 ↔
      ∀ (r : ℕ), 0 < r → ∀ (a b : Finset (Fin r) → ℝ), IsOptimalColoringSolution a b →
        ∀ i j : Fin r,
          colorMarginal a i + colorMarginal b i = colorMarginal a j + colorMarginal b j := by
  rw [conjecture2_def]

/-- Exact formula in the lower regime: for all positive integers `r, t` with `t^2 ≤ r ≤ t(t+1)`,
$g^*(r) = \frac{2}{t} + \frac{1}{t+1} + \frac{r}{t(t+1)} - \frac{r}{t^2}$. -/
def Conjecture3 : Prop :=
  ∀ (r t : ℕ), 0 < r → 0 < t → t ^ 2 ≤ r → r ≤ t * (t + 1) →
    bipartiteAsymptoticMonoTouch r =
      2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) -
        (r : ℝ) / ((t : ℝ) ^ 2)

/-- Unfolding identity for `Conjecture3`. -/
theorem conjecture3_def :
    Conjecture3 =
      (∀ (r t : ℕ), 0 < r → 0 < t → t ^ 2 ≤ r → r ≤ t * (t + 1) →
        bipartiteAsymptoticMonoTouch r =
          2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) -
            (r : ℝ) / ((t : ℝ) ^ 2)) := by
  unfold Conjecture3
  rfl

@[simp]
theorem conjecture3_iff :
    Conjecture3 ↔
      ∀ (r t : ℕ), 0 < r → 0 < t → t ^ 2 ≤ r → r ≤ t * (t + 1) →
        bipartiteAsymptoticMonoTouch r =
          2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) -
            (r : ℝ) / ((t : ℝ) ^ 2) := by
  rw [conjecture3_def]

/-- Exact formula in the upper regime: for all positive integers `r, t` with `t(t+1) ≤ r ≤ (t+1)^2`,
$g^*(r) = \frac{2}{t+1} + \frac{1}{t} + \frac{r}{(t+1)^2} - \frac{r}{t(t+1)}$. -/
def Conjecture4 : Prop :=
  ∀ (r t : ℕ), 0 < r → 0 < t → t * (t + 1) ≤ r → r ≤ (t + 1) ^ 2 →
    bipartiteAsymptoticMonoTouch r =
      2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / (((t : ℝ) + 1) ^ 2) -
        (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))

/-- Unfolding identity for `Conjecture4`. -/
theorem conjecture4_def :
    Conjecture4 =
      (∀ (r t : ℕ), 0 < r → 0 < t → t * (t + 1) ≤ r → r ≤ (t + 1) ^ 2 →
        bipartiteAsymptoticMonoTouch r =
          2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / (((t : ℝ) + 1) ^ 2) -
            (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1))) := by
  unfold Conjecture4
  rfl

@[simp]
theorem conjecture4_iff :
    Conjecture4 ↔
      ∀ (r t : ℕ), 0 < r → 0 < t → t * (t + 1) ≤ r → r ≤ (t + 1) ^ 2 →
        bipartiteAsymptoticMonoTouch r =
          2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / (((t : ℝ) + 1) ^ 2) -
            (r : ℝ) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  rw [conjecture4_def]

end Papers.arxiv_2410_19076
