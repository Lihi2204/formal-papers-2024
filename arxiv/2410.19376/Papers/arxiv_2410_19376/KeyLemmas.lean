module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alain Faure, "Elementary real
   analysis without compactness argument", arXiv:2410.19376 (v1),
   https://arxiv.org/abs/2410.19376v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Interval Induction Key Lemmas (`arXiv:2410.19376v1`)

This module formalizes the two interval-induction key lemmas ("First key-lemma" and
"Second key-lemma") from Claude-Alain Faure, *Elementary real analysis without compactness
argument* (`arXiv:2410.19376v1`). These two principles replace compactness, Heine–Borel, and
nested-interval bisection arguments throughout elementary real analysis on closed intervals
`[a, b]`.

## Main declarations

* `Papers.arxiv_2410_19376.first_key_lemma`: First key-lemma (additive interval induction from
  left-open-right-closed local stability `(L)` and right-extension `(r)`).
* `Papers.arxiv_2410_19376.second_key_lemma`: Second key-lemma (overlapping-additive interval
  induction from symmetric local neighborhood membership `(B)`).

## Source correspondence

* First key-lemma (`main.tex`, lines 62–90):
  `Papers.arxiv_2410_19376.first_key_lemma`.
* Second key-lemma (`main.tex`, lines 105–126):
  `Papers.arxiv_2410_19376.second_key_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19376

/-- **First key-lemma** (`arXiv:2410.19376v1`, lines 62–73). Let `ℐ` be a collection of subsets of
`ℝ` (viewed as subintervals of `[a, b]` with `a < b`) satisfying:
* `(A)` additivity: `[a, s] ∈ ℐ` and `[s, t] ∈ ℐ` implies `[a, t] ∈ ℐ` for `a < s < t ≤ b`;
* `(L)` left-sided local cover: for every `s ∈ (a, b]`, there exists `r ∈ [a, s)` such that
  `[x, s] ∈ ℐ` for all `x ∈ [r, s)`;
* `(r)` right-sided local step: for every `s ∈ [a, b)`, there exists `t ∈ (s, b]` such that
  `[s, t] ∈ ℐ`.

Then `[a, b] ∈ ℐ`. -/
theorem first_key_lemma {a b : ℝ} (hab : a < b) (ℐ : Set (Set ℝ))
    (hA : ∀ ⦃s t : ℝ⦄, a < s → s < t → t ≤ b →
      Set.Icc a s ∈ ℐ → Set.Icc s t ∈ ℐ → Set.Icc a t ∈ ℐ)
    (hL : ∀ s ∈ Set.Ioc a b, ∃ r ∈ Set.Ico a s, ∀ x ∈ Set.Ico r s, Set.Icc x s ∈ ℐ)
    (hr : ∀ s ∈ Set.Ico a b, ∃ t ∈ Set.Ioc s b, Set.Icc s t ∈ ℐ) :
    Set.Icc a b ∈ ℐ := by
  let E : Set ℝ := {a} ∪ {x ∈ Set.Ioc a b | Set.Icc a x ∈ ℐ}
  have haE : a ∈ E := Or.inl rfl
  have hE_ne : E.Nonempty := ⟨a, haE⟩
  have hb_ub : b ∈ upperBounds E := by
    intro x hx
    rcases hx with hxa | ⟨hx_ioc, _⟩
    · rw [Set.mem_singleton_iff.mp hxa]
      exact hab.le
    · exact hx_ioc.2
  have hE_bdd : BddAbove E := ⟨b, hb_ub⟩
  let s : ℝ := sSup E
  have ha_le_s : a ≤ s := le_csSup hE_bdd haE
  have hs_le_b : s ≤ b := csSup_le hE_ne hb_ub
  have hsE : s ∈ E := by
    by_cases hsa : s = a
    · exact hsa ▸ haE
    · have has : a < s := lt_of_le_of_ne ha_le_s (Ne.symm hsa)
      obtain ⟨r, ⟨har, hrs⟩, hr_mem⟩ := hL s ⟨has, hs_le_b⟩
      obtain ⟨x, hxE, hrx⟩ := exists_lt_of_lt_csSup hE_ne hrs
      have hxs : x ≤ s := le_csSup hE_bdd hxE
      have hax : a < x := lt_of_le_of_lt har hrx
      have hIcc_ax : Set.Icc a x ∈ ℐ := by
        rcases hxE with hxa | ⟨_, hI⟩
        · exact (lt_irrefl a (Set.mem_singleton_iff.mp hxa ▸ hax)).elim
        · exact hI
      rcases eq_or_lt_of_le hxs with rfl | hxs_lt
      · exact Or.inr ⟨⟨has, hs_le_b⟩, hIcc_ax⟩
      · have hIcc_xs : Set.Icc x s ∈ ℐ := hr_mem x ⟨hrx.le, hxs_lt⟩
        exact Or.inr ⟨⟨has, hs_le_b⟩, hA hax hxs_lt hs_le_b hIcc_ax hIcc_xs⟩
  have hsb : s = b := by
    by_contra hsb_ne
    have hsb_lt : s < b := lt_of_le_of_ne hs_le_b hsb_ne
    obtain ⟨t, ⟨hst, htb⟩, hIcc_st⟩ := hr s ⟨ha_le_s, hsb_lt⟩
    have htE : t ∈ E := by
      rcases eq_or_lt_of_le ha_le_s with hsa | has
      · rw [← hsa] at hst hIcc_st
        exact Or.inr ⟨⟨hst, htb⟩, hIcc_st⟩
      · have hIcc_as : Set.Icc a s ∈ ℐ := by
          rcases hsE with hsa_mem | ⟨_, hI⟩
          · exact (lt_irrefl a (Set.mem_singleton_iff.mp hsa_mem ▸ has)).elim
          · exact hI
        exact Or.inr ⟨⟨lt_trans has hst, htb⟩, hA has hst htb hIcc_as hIcc_st⟩
    exact not_lt_of_ge (le_csSup hE_bdd htE) hst
  rcases hsE with hsa | ⟨_, hI⟩
  · exact (hab.ne ((Set.mem_singleton_iff.mp hsa).symm.trans hsb)).elim
  · simpa [hsb] using hI

/-- **Second key-lemma** (`arXiv:2410.19376v1`, lines 105–114). Let `ℐ` be a collection of subsets
of `ℝ` (viewed as subintervals of `[a, b]` with `a ≤ b`) satisfying:
* `(O)` overlapping additivity: `[a, s] ∈ ℐ`, `[r, t] ∈ ℐ`, and `a ≤ r < s ≤ t ≤ b` implies
  `[a, t] ∈ ℐ`;
* `(B)` local ball property: for every `s ∈ [a, b]`, there exists `δ > 0` such that
  `[a, b] ∩ [s - δ, s + δ] ∈ ℐ`.

Then `[a, b] ∈ ℐ`. -/
theorem second_key_lemma {a b : ℝ} (hab : a ≤ b) (ℐ : Set (Set ℝ))
    (hO : ∀ ⦃r s t : ℝ⦄, a ≤ r → r < s → s ≤ t → t ≤ b →
      Set.Icc a s ∈ ℐ → Set.Icc r t ∈ ℐ → Set.Icc a t ∈ ℐ)
    (hB : ∀ s ∈ Set.Icc a b, ∃ δ > 0, Set.Icc a b ∩ Set.Icc (s - δ) (s + δ) ∈ ℐ) :
    Set.Icc a b ∈ ℐ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · obtain ⟨δ, hδ, hI⟩ := hB a ⟨le_rfl, le_rfl⟩
    have h_eq : Set.Icc a a ∩ Set.Icc (a - δ) (a + δ) = Set.Icc a a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
      rintro ⟨hax, hxa⟩
      exact ⟨by linarith, by linarith⟩
    rwa [h_eq] at hI
  · let E : Set ℝ := {x ∈ Set.Ioc a b | Set.Icc a x ∈ ℐ}
    have hE_ne : E.Nonempty := by
      obtain ⟨δ, hδ, hI⟩ := hB a ⟨le_rfl, hab⟩
      rw [Set.Icc_inter_Icc, max_eq_left (by linarith)] at hI
      refine ⟨min b (a + δ), ⟨lt_min hab_lt (by linarith), min_le_left _ _⟩, hI⟩
    have hE_bdd : BddAbove E := ⟨b, fun x hx ↦ hx.1.2⟩
    let s : ℝ := sSup E
    have has : a < s := by
      obtain ⟨x₀, hx₀⟩ := hE_ne
      exact lt_of_lt_of_le hx₀.1.1 (le_csSup hE_bdd hx₀)
    have hsb : s ≤ b := csSup_le hE_ne (fun x hx ↦ hx.1.2)
    obtain ⟨δ, hδ, hI_rt⟩ := hB s ⟨has.le, hsb⟩
    rw [Set.Icc_inter_Icc] at hI_rt
    set r : ℝ := max a (s - δ)
    set t : ℝ := min b (s + δ)
    have har : a ≤ r := le_max_left _ _
    have hrs : r < s := max_lt has (by linarith)
    have hst : s ≤ t := le_min hsb (by linarith)
    have htb : t ≤ b := min_le_left _ _
    obtain ⟨x, hxE, hrx⟩ := exists_lt_of_lt_csSup hE_ne hrs
    have hxs : x ≤ s := le_csSup hE_bdd hxE
    have hxt : x ≤ t := le_trans hxs hst
    have hI_at : Set.Icc a t ∈ ℐ := hO har hrx hxt htb hxE.2 hI_rt
    have htE : t ∈ E := ⟨⟨lt_of_lt_of_le hxE.1.1 hxt, htb⟩, hI_at⟩
    have hts : t ≤ s := le_csSup hE_bdd htE
    have hst_eq : s = t := le_antisymm hst hts
    have hsb_eq : s = b := by
      have hmin : min b (s + δ) = s := hst_eq.symm
      by_contra hne
      have hlt : s < b := lt_of_le_of_ne hsb hne
      exact (lt_min hlt (lt_add_of_pos_right s hδ)).ne hmin.symm
    rw [← hsb_eq, hst_eq]
    exact hI_at

end Papers.arxiv_2410_19376
