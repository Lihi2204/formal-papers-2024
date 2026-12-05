module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Montejano, "Rainbow considerations
   around the Hales-Jewett theorem", arXiv:2403.13726, https://arxiv.org/abs/2403.13726.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2403_13726.ArithProgHypergraph

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Disproofs (`arXiv:2403.13726v1`)

Formal disproofs of the four literal inaccuracies in `main.tex`
(`arXiv:2403.13726v1`, documented in `README.md#formalization-notes`):

1. **Literal condition `(3)` in the geometric line definition (`main.tex:89`)**:
   the paper writes `x_{i, j} = n - i` instead of `x_{i, j} = t - 1 - i`. When `n + 1 ≠ t`,
   the literal condition `(3)` can never hold, breaking the anti-Latin square equivalence in
   `C_4^2` (`literal_geometricLine_fails_antiLatin_equiv`).
2. **Swapped arguments `n ≥ HJ(k, t)` in the Hales–Jewett theorem (`main.tex:97`)**:
   at `(t, k, n) = (3, 2, 2)`, `geometricHalesJewettNumber 2 3 ≤ 2` while `C_3^2` admits a
   `2`-coloring with no monochromatic geometric line (`swapped_hj_threshold_false_at_three_two`).
3. **Literal border counts and right-diagonal claim in `Example 2.1` (`main.tex:164`)**:
   adding a new left-hand column and bottom row to a `t × t` matrix (`t ≥ 4`) cannot yield
   `t + 1` occurrences of the new symbol with exactly `2` in the new column and `2` in the
   new row (`border_exact_two_impossible`), and the anti-diagonal contains at most `1`
   occurrence of the new symbol rather than `2` (`border_antiDiag_at_most_one_new_symbol`).
4. **Omitted divisibility and order thresholds for `\overline{\chi}_b(P_n^t)` (`main.tex:278`)**:
   for odd `m`, `P_{3m}^3` admits no balanced `2`-coloring
   (`not_isBalancedRainbowFreeColorable_arithProgHypergraph_two_of_odd`), so
   `\overline{\chi}_b(P_{3m}^3) ≠ 2` (`balancedUpperChromatic_arithProgHypergraph_ne_two_of_odd`)
   and `\overline{\chi}_b(P_3^3) = 1` (`balancedUpperChromatic_arithProgHypergraph_three_three`);
   moreover, for every `t ≥ 3`, at `n = t` (`n ≡ 0 (mod t)`) we have
   `\overline{\chi}_b(P_t^t) < \lfloor t^2 / 4 \rfloor`
   (`balancedUpperChromatic_arithProgHypergraph_self_lt_sq_div_four`), with
   `\overline{\chi}_b(P_5^5) = 1 < 6` (`balancedUpperChromatic_arithProgHypergraph_five_five`).
-/

public section

namespace Papers.arxiv_2403_13726

/-! ### 1. Literal Equation (3) in Geometric Line Definition -/

section LiteralGeometricLine

/-- The literal geometric line condition obtained by reading `x_{i, j} = n - i` verbatim instead
of `x_{i, j} = t - 1 - i` for each coordinate `j : Fin n`. -/
def IsLiteralGeometricLine {t n : ℕ} (g : Finset (Fin n → Fin t)) : Prop :=
  ∃ v : Fin t → (Fin n → Fin t), Function.Injective v ∧ Finset.univ.image v = g ∧
    ∀ j : Fin n,
      (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) ∨
      (∀ i : Fin t, ((v i j : ℕ) : ℤ) = (i : ℤ)) ∨
      (∀ i : Fin t, ((v i j : ℕ) : ℤ) = (n : ℤ) - (i : ℤ))

/-- Definitional unfolding of `IsLiteralGeometricLine`. -/
lemma isLiteralGeometricLine_def {t n : ℕ} (g : Finset (Fin n → Fin t)) :
    IsLiteralGeometricLine g ↔
      ∃ v : Fin t → (Fin n → Fin t), Function.Injective v ∧ Finset.univ.image v = g ∧
        ∀ j : Fin n,
          (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) ∨
          (∀ i : Fin t, ((v i j : ℕ) : ℤ) = (i : ℤ)) ∨
          (∀ i : Fin t, ((v i j : ℕ) : ℤ) = (n : ℤ) - (i : ℤ)) :=
  Iff.rfl

/-- Logical characterization of `IsLiteralGeometricLine`. -/
@[simp, grind =]
theorem isLiteralGeometricLine_iff {t n : ℕ} {g : Finset (Fin n → Fin t)} :
    IsLiteralGeometricLine g ↔
      ∃ v : Fin t → (Fin n → Fin t), Function.Injective v ∧ Finset.univ.image v = g ∧
        ∀ j : Fin n,
          (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) ∨
          (∀ i : Fin t, ((v i j : ℕ) : ℤ) = (i : ℤ)) ∨
          (∀ i : Fin t, ((v i j : ℕ) : ℤ) = (n : ℤ) - (i : ℤ)) :=
  Iff.rfl

/-- Whenever `1 ≤ t` and `n + 1 ≠ t`, no coordinate sequence `u : Fin t → Fin t` can satisfy the
literal condition `((u i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ)` for every `i : Fin t`. -/
theorem no_literal_cond3_of_ne_sub_one {t n : ℕ} (ht : 1 ≤ t) (hne : n + 1 ≠ t)
    (u : Fin t → Fin t) :
    ¬ ∀ i : Fin t, ((u i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) := by
  intro h
  have h0 := h ⟨0, ht⟩
  have h0_lt : (u ⟨0, ht⟩ : ℕ) < t := (u ⟨0, ht⟩).2
  have hlast := h ⟨t - 1, by omega⟩
  dsimp only at h0 hlast
  omega

private def literalLineCounterexample (x : Fin 2 → Fin 4) : Fin 4 :=
  match (x 0).1, (x 1).1 with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 2
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 2
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 3 | _, _ => 3

private lemma literalLineCounterexample_balanced :
    IsBalancedColoring literalLineCounterexample := by
  have hfilter (c : Fin 4) :
      colorClass literalLineCounterexample c =
        Finset.univ.filter (fun x : Fin 2 → Fin 4 ↦ literalLineCounterexample x = c) := by
    ext x
    rw [mem_colorClass, Finset.mem_filter]
    exact (and_iff_right (Finset.mem_univ x)).symm
  have hcard : ∀ c : Fin 4,
      (Finset.univ.filter
        (fun x : Fin 2 → Fin 4 ↦ literalLineCounterexample x = c)).card = 4 := by
    decide
  rw [isBalancedColoring_iff]
  intro c₁ c₂
  rw [hfilter c₁, hfilter c₂, hcard c₁, hcard c₂]

private lemma literalLineCounterexample_no_literal_rainbow :
    ∀ g : Finset (Fin 2 → Fin 4),
      IsLiteralGeometricLine g → ¬ IsRainbow literalLineCounterexample g := by
  intro g hg hr
  rw [isLiteralGeometricLine_iff] at hg
  obtain ⟨v, hv, rfl, hcoord⟩ := hg
  rw [isRainbow_iff] at hr
  have hinj : Function.Injective (fun i ↦ literalLineCounterexample (v i)) := by
    intro i₁ i₂ hEq
    exact hv (hr (v i₁) (Finset.mem_image_of_mem v (Finset.mem_univ i₁))
      (v i₂) (Finset.mem_image_of_mem v (Finset.mem_univ i₂)) hEq)
  have hcoord2 (j : Fin 2) :
      (∀ i₁ i₂ : Fin 4, v i₁ j = v i₂ j) ∨ (∀ i : Fin 4, v i j = i) := by
    rcases hcoord j with hc | hi | h3
    · exact Or.inl hc
    · exact Or.inr fun i ↦ Fin.ext (by have := hi i; omega)
    · exact absurd h3 (no_literal_cond3_of_ne_sub_one (by decide) (by decide) _)
  rcases hcoord2 0 with h0c | h0i <;> rcases hcoord2 1 with h1c | h1i
  · have h01 : v 0 = v 1 := funext fun j ↦ by fin_cases j <;> [exact h0c 0 1; exact h1c 0 1]
    exact absurd (hv h01) (by decide)
  · have hv_eq : (fun i ↦ literalLineCounterexample (v i)) =
        (fun i ↦ literalLineCounterexample (fun j ↦ if j = 0 then v 0 0 else i)) :=
      funext fun i ↦ congrArg literalLineCounterexample
        (funext fun j ↦ by fin_cases j <;> [exact h0c i 0; exact h1i i])
    have hrow : ∀ r : Fin 4, ¬ Function.Injective
        (fun i : Fin 4 ↦ literalLineCounterexample (fun j ↦ if j = 0 then r else i)) := by
      decide
    exact hrow (v 0 0) (hv_eq ▸ hinj)
  · have hv_eq : (fun i ↦ literalLineCounterexample (v i)) =
        (fun i ↦ literalLineCounterexample (fun j ↦ if j = 0 then i else v 0 1)) :=
      funext fun i ↦ congrArg literalLineCounterexample
        (funext fun j ↦ by fin_cases j <;> [exact h0i i; exact h1c i 0])
    have hcol : ∀ c : Fin 4, ¬ Function.Injective
        (fun i : Fin 4 ↦ literalLineCounterexample (fun j ↦ if j = 0 then i else c)) := by
      decide
    exact hcol (v 0 1) (hv_eq ▸ hinj)
  · have hv_eq : (fun i ↦ literalLineCounterexample (v i)) =
        (fun i ↦ literalLineCounterexample (fun _ ↦ i)) :=
      funext fun i ↦ congrArg literalLineCounterexample
        (funext fun j ↦ by fin_cases j <;> [exact h0i i; exact h1i i])
    have hdiag : ¬ Function.Injective
        (fun i : Fin 4 ↦ literalLineCounterexample (fun _ ↦ i)) := by
      decide
    exact hdiag (hv_eq ▸ hinj)

private lemma literalLineCounterexample_not_rainbowFree :
    ¬ IsRainbowFree 4 2 literalLineCounterexample := by
  let v : Fin 4 → (Fin 2 → Fin 4) := fun i j ↦ if j = 0 then i else Fin.rev i
  have hv : Function.Injective v := fun i₁ i₂ hEq ↦ by
    simpa [v] using congr_fun hEq 0
  have hgeom : Combinatorics.IsGeometricLine (Finset.univ.image v) := by
    rw [isGeometricLine_iff_exists_seq (by decide)]
    refine ⟨v, hv, rfl, fun j ↦ ?_⟩
    fin_cases j
    · exact Or.inr (Or.inl fun i ↦ by simp [v])
    · exact Or.inr (Or.inr fun i ↦ by simp [v, Fin.val_rev])
  intro hrf
  have hni := hrf.not_injective_of_isGeometricLine hgeom
  have hinj : Function.Injective (fun i ↦ literalLineCounterexample (v i)) := by
    intro i₁ i₂ hEq
    revert i₁ i₂ hEq
    decide
  exact hni hinj

/-- There exists a balanced `4`-coloring of `C_4^2` that avoids rainbow literal geometric lines
(those with condition `x_{i, j} = n - i`) while containing a genuine rainbow geometric line (the
anti-diagonal). -/
theorem literal_geometricLine_fails_antiLatin_equiv :
    ∃ f : (Fin 2 → Fin 4) → Fin 4,
      IsBalancedColoring f ∧
      (∀ g : Finset (Fin 2 → Fin 4), IsLiteralGeometricLine g → ¬ IsRainbow f g) ∧
      ¬ IsRainbowFree 4 2 f :=
  ⟨literalLineCounterexample,
    literalLineCounterexample_balanced,
    literalLineCounterexample_no_literal_rainbow,
    literalLineCounterexample_not_rainbowFree⟩

end LiteralGeometricLine

/-! ### 2. Swapped Arguments in the Hales–Jewett Threshold -/

section SwappedHalesJewett

/-- For `t = 2` and `k = 3`, the geometric Hales–Jewett number satisfies `HJ_geom(2, 3) ≤ 2`. -/
theorem geometricHalesJewettNumber_two_three_le_two :
    geometricHalesJewettNumber 2 3 ≤ 2 := by
  rw [geometricHalesJewettNumber_def]
  refine Nat.sInf_le ((isGeometricHJThreshold_def 2 3 2).mpr ⟨by decide, fun C ↦ ?_⟩)
  obtain ⟨x₀, x₁, hne, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt C (by decide)
  let v : Fin 2 → (Fin 2 → Fin 2) := fun i ↦ if i = 0 then x₀ else x₁
  have hv : Function.Injective v := by
    intro i₁ i₂ hEq
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact absurd hEq hne
    · exact absurd hEq.symm hne
    · rfl
  have hgeom : Combinatorics.IsGeometricLine (Finset.univ.image v) := by
    refine ⟨v, hv, rfl, fun j ↦ ?_⟩
    refine ⟨((x₀ j : ℕ) : ℤ), ((x₁ j : ℕ) : ℤ) - ((x₀ j : ℕ) : ℤ), ?_, fun i ↦ ?_⟩
    · have h0 := (x₀ j).2
      have h1 := (x₁ j).2
      omega
    · fin_cases i <;> simp [v]
  refine ⟨Finset.univ.image v, Combinatorics.mem_geometricLines.mpr hgeom, C x₀, fun x hx ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  fin_cases i
  · simp [v]
  · simp [v, hc]

private def properThreeTwoColoring (x : Fin 2 → Fin 3) : Fin 2 :=
  match (x 0).1, (x 1).1 with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 1 | _, _ => 0

/-- There exists a `2`-coloring of `C_3^2` with no monochromatic geometric line. -/
theorem exists_proper_two_coloring_three_two :
    ∃ C : (Fin 2 → Fin 3) → Fin 2,
      ¬ (∃ g ∈ Combinatorics.geometricLines 3 2, ∃ c : Fin 2, ∀ x ∈ g, C x = c) := by
  refine ⟨properThreeTwoColoring, ?_⟩
  rintro ⟨g, hg, c, hc⟩
  obtain ⟨w, hw, rfl⟩ :=
    (Combinatorics.isGeometricLine_iff_exists_word (by decide)).mp
      (Combinatorics.mem_geometricLines.mp hg)
  have hnot : ∀ u : Fin 2 → Bool ⊕ Fin 3, (∃ j, (u j).isLeft) →
      ¬ (properThreeTwoColoring (Combinatorics.geometricLineOfWord u 0) =
          properThreeTwoColoring (Combinatorics.geometricLineOfWord u 1) ∧
        properThreeTwoColoring (Combinatorics.geometricLineOfWord u 0) =
          properThreeTwoColoring (Combinatorics.geometricLineOfWord u 2)) := by
    decide
  refine hnot w hw ⟨?_, ?_⟩
  · rw [hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)),
      hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))]
  · rw [hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)),
      hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2))]

/-- Refutation of the swapped Hales–Jewett threshold `n ≥ HJ_geom(k, t)` at
`(t, k, n) = (3, 2, 2)`. -/
theorem swapped_hj_threshold_false_at_three_two :
    ∃ t k n : ℕ, 1 ≤ t ∧ 1 ≤ k ∧ geometricHalesJewettNumber k t ≤ n ∧
      ∃ C : (Fin n → Fin t) → Fin k,
        ∀ g ∈ Combinatorics.geometricLines t n, ¬ ∃ c : Fin k, ∀ x ∈ g, C x = c := by
  obtain ⟨C, hC⟩ := exists_proper_two_coloring_three_two
  refine ⟨3, 2, 2, by decide, by decide, geometricHalesJewettNumber_two_three_le_two, C, ?_⟩
  intro g hg hc
  exact hC ⟨g, hg, hc⟩

end SwappedHalesJewett

/-! ### 3. Literal Border Counts and Anti-Diagonal in the Recursive Square Construction -/

section RecursiveBorderErrata

/-- For `t ≥ 4`, if a `(t + 1) × (t + 1)` matrix `B` restricts on its upper-right `t × t`
submatrix `(r.castSucc, c.succ)` to entries `< t`, then symbol `t` cannot appear `t + 1` times in
`B` while appearing exactly twice in column `0` and twice in row `Fin.last t`. -/
theorem border_exact_two_impossible {t : ℕ} (ht : 4 ≤ t)
    (B : Fin (t + 1) → Fin (t + 1) → Fin (t + 1))
    (hsub : ∀ r c : Fin t, (B r.castSucc c.succ).1 < t) :
    ¬ ((Finset.univ.filter
          (fun p : Fin (t + 1) × Fin (t + 1) ↦ (B p.1 p.2).1 = t)).card = t + 1 ∧
       (Finset.univ.filter (fun r : Fin (t + 1) ↦ (B r 0).1 = t)).card = 2 ∧
       (Finset.univ.filter (fun c : Fin (t + 1) ↦ (B (Fin.last t) c).1 = t)).card = 2) := by
  classical
  rintro ⟨htot, hcol, hrow⟩
  let S := Finset.univ.filter
    (fun p : Fin (t + 1) × Fin (t + 1) ↦ (B p.1 p.2).1 = t)
  let Scol := (Finset.univ.filter (fun r : Fin (t + 1) ↦ (B r 0).1 = t)).map
    ⟨fun r ↦ (r, (0 : Fin (t + 1))), fun a b h ↦ (Prod.ext_iff.mp h).1⟩
  let Srow := (Finset.univ.filter (fun c : Fin (t + 1) ↦ (B (Fin.last t) c).1 = t)).map
    ⟨fun c ↦ (Fin.last t, c), fun a b h ↦ (Prod.ext_iff.mp h).2⟩
  have hsubset : S ⊆ Scol ∪ Srow := by
    intro ⟨r, c⟩ hp
    have hB : (B r c).1 = t := (Finset.mem_filter.mp hp).2
    by_cases hc : c = 0
    · subst hc
      exact Finset.mem_union_left Srow
        (Finset.mem_map.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hB⟩, rfl⟩)
    · have hcpos : 0 < c.1 := Fin.pos_iff_ne_zero.mpr hc
      let c' : Fin t := ⟨c.1 - 1, by omega⟩
      have hcEq : c'.succ = c := Fin.ext (by simp [c']; omega)
      by_cases hr : r = Fin.last t
      · subst hr
        exact Finset.mem_union_right Scol
          (Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hB⟩, rfl⟩)
      · have hrlt : r.1 < t := by
          have hne : r.1 ≠ t := fun h ↦ hr (Fin.ext h)
          omega
        let r' : Fin t := ⟨r.1, hrlt⟩
        have hrEq : r'.castSucc = r := Fin.ext rfl
        have hlt := hsub r' c'
        rw [hrEq, hcEq] at hlt
        omega
  have hS : S.card = t + 1 := htot
  have hScol : Scol.card = 2 := by
    rw [Finset.card_map]
    exact hcol
  have hSrow : Srow.card = 2 := by
    rw [Finset.card_map]
    exact hrow
  have hcard : S.card ≤ Scol.card + Srow.card :=
    (Finset.card_le_card hsubset).trans (Finset.card_union_le Scol Srow)
  omega

/-- If a `(t + 1) × (t + 1)` matrix `B` restricts on its upper-right `t × t` submatrix
`(r.castSucc, c.succ)` to entries `< t`, then symbol `t` can appear at most once on the
anti-diagonal `(r, Fin.rev r)`. -/
theorem border_antiDiag_at_most_one_new_symbol {t : ℕ}
    (B : Fin (t + 1) → Fin (t + 1) → Fin (t + 1))
    (hsub : ∀ r c : Fin t, (B r.castSucc c.succ).1 < t) :
    (Finset.univ.filter (fun r : Fin (t + 1) ↦ (B r (Fin.rev r)).1 = t)).card ≤ 1 := by
  classical
  have hsubset :
      Finset.univ.filter (fun r : Fin (t + 1) ↦ (B r (Fin.rev r)).1 = t) ⊆ {Fin.last t} := by
    intro r hr
    have hB : (B r (Fin.rev r)).1 = t := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_singleton]
    by_contra hne
    have hrlt : r.1 < t := by
      have hval : r.1 ≠ t := fun h ↦ hne (Fin.ext h)
      omega
    let r' : Fin t := ⟨r.1, hrlt⟩
    let c' : Fin t := Fin.rev r'
    have hrEq : r'.castSucc = r := Fin.ext rfl
    have hcEq : c'.succ = Fin.rev r := Fin.ext (by
      simp only [Fin.val_succ, Fin.val_rev, c', r']
      omega)
    have hlt := hsub r' c'
    rw [hrEq, hcEq] at hlt
    omega
  exact (Finset.card_le_card hsubset).trans (Finset.card_singleton (Fin.last t)).le

end RecursiveBorderErrata

/-! ### 4. Omitted Divisibility and Order Thresholds on `P_n^t` -/

section ArithProgHypergraphErrata

open scoped Hypergraph

/-- Whenever `m` is odd, `P_{3m}^3` has odd order `3m` and therefore admits no balanced
rainbow-free `2`-coloring. -/
theorem not_isBalancedRainbowFreeColorable_arithProgHypergraph_two_of_odd {m : ℕ} (hm : Odd m) :
    ¬ IsBalancedRainbowFreeColorable (arithProgHypergraph (3 * m) 3) 2 := by
  intro hcol
  rcases hm with ⟨k, rfl⟩
  have hvne : V(arithProgHypergraph (3 * (2 * k + 1)) 3).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨_, hdvd⟩ := hcol.dvd_order (finite_vertexSet_arithProgHypergraph _ 3) hvne
  rw [order_arithProgHypergraph] at hdvd
  rcases hdvd with ⟨q, hq⟩
  omega

/-- Whenever `m` is odd, `\overline{\chi}_b(P_{3m}^3) ≠ 2`, refuting `\overline{\chi}_b(P_n^3) = 2`
for infinitely many `n ≡ 0 (mod 3)`. -/
theorem balancedUpperChromatic_arithProgHypergraph_ne_two_of_odd {m : ℕ} (hm : Odd m) :
    balancedUpperChromatic (arithProgHypergraph (3 * m) 3) ≠ 2 := by
  intro hEq
  have hne :
      {k : ℕ | IsBalancedRainbowFreeColorable (arithProgHypergraph (3 * m) 3) k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [balancedUpperChromatic_def, hemp, csSup_empty, Nat.bot_eq_zero] at hEq
    omega
  have hmem := balancedUpperChromatic_mem (finite_vertexSet_arithProgHypergraph (3 * m) 3) hne
  rw [hEq] at hmem
  exact not_isBalancedRainbowFreeColorable_arithProgHypergraph_two_of_odd hm hmem

/-- For every odd prime `p ≥ 3`, `\overline{\chi}_b(P_p^p) = 1`. -/
theorem balancedUpperChromatic_arithProgHypergraph_prime_self {p : ℕ} (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) :
    balancedUpperChromatic (arithProgHypergraph p p) = 1 := by
  have hge : 1 ≤ balancedUpperChromatic (arithProgHypergraph p p) :=
    one_le_balancedUpperChromatic_arithProgHypergraph (by omega) (by omega)
  have hle : balancedUpperChromatic (arithProgHypergraph p p) ≤ p - 1 :=
    balancedUpperChromatic_arithProgHypergraph_self_le_sub_one (by omega)
  have hne : {k : ℕ | IsBalancedRainbowFreeColorable (arithProgHypergraph p p) k}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [balancedUpperChromatic_def, hemp, csSup_empty, Nat.bot_eq_zero] at hge
    omega
  have hmem := balancedUpperChromatic_mem (finite_vertexSet_arithProgHypergraph p p) hne
  have hvne : V(arithProgHypergraph p p).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨_, hdvd⟩ := hmem.dvd_order (finite_vertexSet_arithProgHypergraph p p) hvne
  rw [order_arithProgHypergraph] at hdvd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exact h1
  · omega

/-- Counterexample to `\overline{\chi}_b(P_n^3) = 2` for `n ≡ 0 (mod 3)`: at `n = 3`,
`\overline{\chi}_b(P_3^3) = 1`. -/
theorem balancedUpperChromatic_arithProgHypergraph_three_three :
    balancedUpperChromatic (arithProgHypergraph 3 3) = 1 :=
  balancedUpperChromatic_arithProgHypergraph_prime_self (by decide) (by decide)

/-- Counterexample to `\lfloor t^2 / 4 \rfloor ≤ \overline{\chi}_b(P_n^t)` for `n ≡ 0 (mod t)` at
`(t, n) = (5, 5)`: `\overline{\chi}_b(P_5^5) = 1` while `5 ^ 2 / 4 = 6`. -/
theorem balancedUpperChromatic_arithProgHypergraph_five_five :
    balancedUpperChromatic (arithProgHypergraph 5 5) = 1 :=
  balancedUpperChromatic_arithProgHypergraph_prime_self (by decide) (by decide)

/-- For every `t ≥ 3`, at `n = t` (which satisfies `n ≡ 0 (mod t)`),
`\overline{\chi}_b(P_t^t) < t ^ 2 / 4`. -/
theorem balancedUpperChromatic_arithProgHypergraph_self_lt_sq_div_four {t : ℕ} (ht : 3 ≤ t) :
    balancedUpperChromatic (arithProgHypergraph t t) < t ^ 2 / 4 := by
  by_cases ht3 : t = 3
  · subst ht3
    rw [balancedUpperChromatic_arithProgHypergraph_three_three]
    decide
  · have ht4 : 4 ≤ t := by omega
    have hle : balancedUpperChromatic (arithProgHypergraph t t) ≤ t - 1 :=
      balancedUpperChromatic_arithProgHypergraph_self_le_sub_one (by omega)
    have hmul : t * 4 ≤ t ^ 2 := by
      calc t * 4 ≤ t * t := Nat.mul_le_mul_left t ht4
        _ = t ^ 2 := (sq t).symm
    have hdiv : t ≤ t ^ 2 / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr hmul
    omega

end ArithProgHypergraphErrata

end Papers.arxiv_2403_13726
