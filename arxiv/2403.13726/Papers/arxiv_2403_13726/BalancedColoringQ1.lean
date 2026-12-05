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

public import Papers.arxiv_2403_13726.AntiLatinSquare

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Complete Resolution of Question 1.2 (`arXiv:2403.13726v1`)

Formalizes the complete answer to Question 1.2 of Jungić et al. (2003) across all dimensions
`n ≥ 1` and alphabet sizes `t ≥ 2` from Amanda Montejano's *Rainbow considerations around the
Hales-Jewett theorem* (`arXiv:2403.13726v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_13726.jungicColoring`,
  `Papers.arxiv_2403_13726.jungicColoring_isBalanced`,
  `Papers.arxiv_2403_13726.jungicColoring_isRainbowFree`:
  the explicit balanced rainbow-free `3`-coloring of `C_3^3` due to Jungić et al. (2003).
- `Papers.arxiv_2403_13726.exists_rainbow_geometricLine_fin_three_dim_two`,
  `Papers.arxiv_2403_13726.exists_balanced_no_rainbow_combinatorialLine_fin_three_dim_two`:
  every balanced `3`-coloring of `C_3^2` contains a rainbow geometric line, whereas `C_3^2` admits
  a balanced `3`-coloring without rainbow combinatorial lines.
- `Papers.arxiv_2403_13726.exists_balanced_rainbowFree_coloring_of_ne`,
  `Papers.arxiv_2403_13726.exists_balanced_rainbowFree_coloring_iff`,
  `Papers.arxiv_2403_13726.forall_balanced_exists_rainbow_geometricLine_iff`:
  complete characterization of `(t, n)` admitting balanced rainbow-free `t`-colorings of `C_t^n`
  and complete resolution of Question 1.2 for all `t ≥ 2` and `n ≥ 1`.

## Source correspondence

- `main.tex`:
  Question `\ref{q:1}` (`main.tex:103-105`), Jungić et al. coloring (`main.tex:111-117`),
  full parameter discussion (`main.tex:119`), Theorem `\ref{thm:Q1}` (`main.tex:122-124`), and
  its proof (`main.tex:169-186`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_13726

/-! ### 1. Jungić et al. (2003) Explicit Coloring of `C_3^3` -/

section JungicColoring

/-- The explicit balanced rainbow-free `3`-coloring of `C_3^3` due to Jungić et al. (2003). -/
@[expose] def jungicColoring (x : Fin 3 → Fin 3) : Fin 3 :=
  match (x 0).1, (x 1).1, (x 2).1 with
  | 0, 0, _ => 0
  | 0, 1, _ => 1
  | 0, 2, 1 => 1
  | 0, 2, _ => 0
  | 1, 0, 1 => 1
  | 1, 0, _ => 2
  | 1, 1, 1 => 1
  | 1, 1, _ => 2
  | 1, 2, _ => 2
  | 2, 0, 1 => 1
  | 2, 0, _ => 0
  | 2, 1, 0 => 1
  | 2, 1, _ => 2
  | 2, 2, 1 => 1
  | 2, 2, _ => 0
  | _, _, _ => 0

/-- Definitional unfolding of `jungicColoring`. -/
lemma jungicColoring_def (x : Fin 3 → Fin 3) :
    jungicColoring x =
      match (x 0).1, (x 1).1, (x 2).1 with
      | 0, 0, _ => 0
      | 0, 1, _ => 1
      | 0, 2, 1 => 1
      | 0, 2, _ => 0
      | 1, 0, 1 => 1
      | 1, 0, _ => 2
      | 1, 1, 1 => 1
      | 1, 1, _ => 2
      | 1, 2, _ => 2
      | 2, 0, 1 => 1
      | 2, 0, _ => 0
      | 2, 1, 0 => 1
      | 2, 1, _ => 2
      | 2, 2, 1 => 1
      | 2, 2, _ => 0
      | _, _, _ => 0 :=
  rfl

/-- The explicit `3`-coloring `jungicColoring` of `C_3^3` is balanced (each color class has
cardinality `9`). -/
theorem jungicColoring_isBalanced : IsBalancedColoring jungicColoring := by
  have hcard : ∀ c : Fin 3,
      (Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ jungicColoring x = c)).card = 9 := by
    decide
  rw [isBalancedColoring_iff]
  intro c₁ c₂
  have heq : ∀ c : Fin 3,
      colorClass jungicColoring c =
        Finset.univ.filter (fun x : Fin 3 → Fin 3 ↦ jungicColoring x = c) := by
    intro c
    ext x
    simp [mem_colorClass]
  rw [heq c₁, heq c₂, hcard c₁, hcard c₂]

/-- The explicit `3`-coloring `jungicColoring` of `C_3^3` contains no rainbow geometric line. -/
theorem jungicColoring_isRainbowFree : IsRainbowFree 3 3 jungicColoring := by
  rw [isRainbowFree_iff_forall_word (by decide)]
  let step : Fin 5 → Fin 3 → Fin 3 := fun e k ↦
    match e.1 with | 0 => Fin.rev k | 1 => k | 2 => 0 | 3 => 1 | _ => 2
  let pt : Fin 5 → Fin 5 → Fin 5 → Fin 3 → Fin 3 → Fin 3 := fun e₀ e₁ e₂ k j ↦
    match j.1 with | 0 => step e₀ k | 1 => step e₁ k | _ => step e₂ k
  have hcheck : ∀ e₀ e₁ e₂ : Fin 5, (e₀.1 < 2 ∨ e₁.1 < 2 ∨ e₂.1 < 2) →
      jungicColoring (pt e₀ e₁ e₂ 0) = jungicColoring (pt e₀ e₁ e₂ 1) ∨
      jungicColoring (pt e₀ e₁ e₂ 0) = jungicColoring (pt e₀ e₁ e₂ 2) ∨
      jungicColoring (pt e₀ e₁ e₂ 1) = jungicColoring (pt e₀ e₁ e₂ 2) := by
    decide
  have hex : ∀ s : Bool ⊕ Fin 3, ∃ e : Fin 5,
      (s.isLeft → e.1 < 2) ∧
      ∀ k : Fin 3,
        step e k =
          match s with | Sum.inl true => k | Sum.inl false => Fin.rev k | Sum.inr c => c := by
    intro s
    rcases s with (_ | _) | c
    · exact ⟨0, fun _ ↦ by decide, fun _ ↦ rfl⟩
    · exact ⟨1, fun _ ↦ by decide, fun _ ↦ rfl⟩
    · fin_cases c
      · exact ⟨2, fun h ↦ by simp at h, fun _ ↦ rfl⟩
      · exact ⟨3, fun h ↦ by simp at h, fun _ ↦ rfl⟩
      · exact ⟨4, fun h ↦ by simp at h, fun _ ↦ rfl⟩
  intro w ⟨j₀, hj₀⟩ hinj
  obtain ⟨e₀, he₀, hs₀⟩ := hex (w 0)
  obtain ⟨e₁, he₁, hs₁⟩ := hex (w 1)
  obtain ⟨e₂, he₂, hs₂⟩ := hex (w 2)
  have hleft : e₀.1 < 2 ∨ e₁.1 < 2 ∨ e₂.1 < 2 := by
    fin_cases j₀
    · exact Or.inl (he₀ hj₀)
    · exact Or.inr (Or.inl (he₁ hj₀))
    · exact Or.inr (Or.inr (he₂ hj₀))
  have hpt : ∀ k : Fin 3,
      Combinatorics.geometricLineOfWord w k = pt e₀ e₁ e₂ k := by
    intro k
    funext j
    rw [Combinatorics.geometricLineOfWord_def]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl
    · change _ = step e₀ k; rw [hs₀ k]; rcases w 0 with (_ | _) | _ <;> rfl
    · change _ = step e₁ k; rw [hs₁ k]; rcases w 1 with (_ | _) | _ <;> rfl
    · change _ = step e₂ k; rw [hs₂ k]; rcases w 2 with (_ | _) | _ <;> rfl
  rcases hcheck e₀ e₁ e₂ hleft with h01 | h02 | h12
  · rw [← hpt 0, ← hpt 1] at h01
    exact absurd (hinj h01) (by decide)
  · rw [← hpt 0, ← hpt 2] at h02
    exact absurd (hinj h02) (by decide)
  · rw [← hpt 1, ← hpt 2] at h12
    exact absurd (hinj h12) (by decide)

end JungicColoring

/-! ### 2. The Exceptional Case `(t, n) = (3, 2)` -/

section CaseThreeTwo

private lemma not_injective_row_of_rainbowFree {f : (Fin 2 → Fin 3) → Fin 3}
    (hno : IsRainbowFree 3 2 f) (r : Fin 3) :
    ¬ Function.Injective (fun c : Fin 3 ↦ f ![r, c]) := by
  have hword := (isRainbowFree_iff_forall_word (by decide)).mp hno
    ![Sum.inr r, Sum.inl true] ⟨1, rfl⟩
  have hEq : (fun k : Fin 3 ↦ f (Combinatorics.geometricLineOfWord
      ![Sum.inr r, Sum.inl true] k)) = (fun c : Fin 3 ↦ f ![r, c]) := by
    funext c
    congr 1
    ext j
    fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
  rwa [hEq] at hword

private lemma not_injective_col_of_rainbowFree {f : (Fin 2 → Fin 3) → Fin 3}
    (hno : IsRainbowFree 3 2 f) (c : Fin 3) :
    ¬ Function.Injective (fun r : Fin 3 ↦ f ![r, c]) := by
  have hword := (isRainbowFree_iff_forall_word (by decide)).mp hno
    ![Sum.inl true, Sum.inr c] ⟨0, rfl⟩
  have hEq : (fun k : Fin 3 ↦ f (Combinatorics.geometricLineOfWord
      ![Sum.inl true, Sum.inr c] k)) = (fun r : Fin 3 ↦ f ![r, c]) := by
    funext r
    congr 1
    ext j
    fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
  rwa [hEq] at hword

private lemma not_injective_diag_of_rainbowFree {f : (Fin 2 → Fin 3) → Fin 3}
    (hno : IsRainbowFree 3 2 f) :
    ¬ Function.Injective (fun i : Fin 3 ↦ f ![i, i]) := by
  have hword := (isRainbowFree_iff_forall_word (by decide)).mp hno
    ![Sum.inl true, Sum.inl true] ⟨0, rfl⟩
  have hEq : (fun k : Fin 3 ↦ f (Combinatorics.geometricLineOfWord
      ![Sum.inl true, Sum.inl true] k)) = (fun i : Fin 3 ↦ f ![i, i]) := by
    funext i
    congr 1
    ext j
    fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
  rwa [hEq] at hword

private lemma not_injective_antiDiag_of_rainbowFree {f : (Fin 2 → Fin 3) → Fin 3}
    (hno : IsRainbowFree 3 2 f) :
    ¬ Function.Injective (fun i : Fin 3 ↦ f ![i, Fin.rev i]) := by
  have hword := (isRainbowFree_iff_forall_word (by decide)).mp hno
    ![Sum.inl true, Sum.inl false] ⟨0, rfl⟩
  have hEq : (fun k : Fin 3 ↦ f (Combinatorics.geometricLineOfWord
      ![Sum.inl true, Sum.inl false] k)) = (fun i : Fin 3 ↦ f ![i, Fin.rev i]) := by
    funext i
    congr 1
    ext j
    fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
  rwa [hEq] at hword

private lemma sum_row_count_eq_three {f : (Fin 2 → Fin 3) → Fin 3}
    (hf : IsBalancedColoring f) (k : Fin 3) :
    ∑ r : Fin 3, (Finset.univ.filter (fun c : Fin 3 ↦ f ![r, c] = k)).card = 3 := by
  have hcard : Fintype.card (Fin 2 → Fin 3) = Fintype.card (Fin 3) * 3 := by decide
  have hcc : (colorClass f k).card = 3 := hf.card_colorClass_eq hcard k
  have hbij : (colorClass f k).card =
      (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ f ![p.1, p.2] = k)).card := by
    refine Finset.card_bij (fun x _ ↦ (x 0, x 1))
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun x₁ _ x₂ _ hEq ↦ by
        funext j
        fin_cases j
        · exact congrArg Prod.fst hEq
        · exact congrArg Prod.snd hEq)
      (fun p hp ↦ ⟨![p.1, p.2],
        mem_colorClass.mpr (Finset.mem_filter.mp hp).2, rfl⟩)
    have hpt : ![x 0, x 1] = x := by
      funext j
      fin_cases j <;> rfl
    rw [hpt]
    exact mem_colorClass.mp hx
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type] at hcc
  simpa only [Finset.card_filter] using hcc

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

private lemma no_mono_row_of_rainbowFree {f : (Fin 2 → Fin 3) → Fin 3}
    (hf : IsBalancedColoring f) (hno : IsRainbowFree 3 2 f) (r₀ : Fin 3) :
    ¬ ∃ k : Fin 3, ∀ c : Fin 3, f ![r₀, c] = k := by
  rintro ⟨k, hk⟩
  have hzero : ∀ r : Fin 3, r ≠ r₀ → ∀ c : Fin 3, f ![r, c] ≠ k := by
    intro r hr c hrc
    set fcnt : Fin 3 → ℕ :=
      fun i ↦ (Finset.univ.filter (fun c' : Fin 3 ↦ f ![i, c'] = k)).card
    have hsum : fcnt 0 + fcnt 1 + fcnt 2 = 3 := by
      simpa only [Fin.sum_univ_three, fcnt] using sum_row_count_eq_three hf k
    have hge_r0 : fcnt r₀ = 3 := by
      dsimp only [fcnt]
      have hU : Finset.univ.filter (fun c' : Fin 3 ↦ f ![r₀, c'] = k) = Finset.univ :=
        Finset.filter_eq_self.mpr fun c' _ ↦ hk c'
      rw [hU, Finset.card_univ, Fintype.card_fin]
    have hge_r : 1 ≤ fcnt r :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hrc⟩⟩
    rcases fin3_cases r₀ with rfl | rfl | rfl <;>
      rcases fin3_cases r with rfl | rfl | rfl <;>
      (try exact absurd rfl hr) <;> omega
  let r₁ : Fin 3 := r₀ + 1
  let r₂ : Fin 3 := r₀ + 2
  have hr₁₀ : r₁ ≠ r₀ := by fin_cases r₀ <;> decide
  have hr₂₀ : r₂ ≠ r₀ := by fin_cases r₀ <;> decide
  have hcol_eq : ∀ c : Fin 3, f ![r₁, c] = f ![r₂, c] := by
    intro c
    have hni := not_injective_col_of_rainbowFree hno c
    by_contra hne
    apply hni
    intro a b hab
    have h01 : f ![r₀, c] ≠ f ![r₁, c] := by
      rw [hk c]
      exact (hzero r₁ hr₁₀ c).symm
    have h02 : f ![r₀, c] ≠ f ![r₂, c] := by
      rw [hk c]
      exact (hzero r₂ hr₂₀ c).symm
    have ha : a = r₀ ∨ a = r₁ ∨ a = r₂ := by fin_cases r₀ <;> fin_cases a <;> decide
    have hb : b = r₀ ∨ b = r₁ ∨ b = r₂ := by fin_cases r₀ <;> fin_cases b <;> decide
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm h02
    · exact absurd hab.symm hne
    · rfl
  let k' : Fin 3 := k + 1
  have hk'ne : k' ≠ k := by fin_cases k <;> decide
  set gcnt : Fin 3 → ℕ :=
    fun i ↦ (Finset.univ.filter (fun c : Fin 3 ↦ f ![i, c] = k')).card
  have hsum' : gcnt 0 + gcnt 1 + gcnt 2 = 3 := by
    simpa only [Fin.sum_univ_three, gcnt] using sum_row_count_eq_three hf k'
  have h0' : gcnt r₀ = 0 := by
    dsimp only [gcnt]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _
    rw [hk c]
    exact hk'ne.symm
  have h12' : gcnt r₁ = gcnt r₂ := by
    dsimp only [gcnt]
    congr 1
    ext c
    simp [hcol_eq c]
  rcases fin3_cases r₀ with rfl | rfl | rfl
  · change gcnt 1 = gcnt 2 at h12'; omega
  · change gcnt 2 = gcnt 0 at h12'; omega
  · change gcnt 0 = gcnt 1 at h12'; omega

private lemma exists_row_pattern {f : (Fin 2 → Fin 3) → Fin 3}
    (hf : IsBalancedColoring f) (hno : IsRainbowFree 3 2 f) (r : Fin 3) :
    ∃ maj minCol minColor : Fin 3,
      minColor ≠ maj ∧ f ![r, minCol] = minColor ∧
        ∀ c : Fin 3, c ≠ minCol → f ![r, c] = maj := by
  have hni := not_injective_row_of_rainbowFree hno r
  have hnm := no_mono_row_of_rainbowFree hf hno r
  by_contra hnone
  have h012 : f ![r, 0] = f ![r, 1] ∨ f ![r, 0] = f ![r, 2] ∨ f ![r, 1] = f ![r, 2] := by
    by_contra hdiff
    push Not at hdiff
    rcases hdiff with ⟨h01, h02, h12⟩
    apply hni
    intro a b hab
    dsimp only at hab
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      first | rfl | exact absurd hab h01 | exact absurd hab.symm h01 |
        exact absurd hab h02 | exact absurd hab.symm h02 |
        exact absurd hab h12 | exact absurd hab.symm h12
  rcases h012 with h01 | h02 | h12
  · have hne2 : f ![r, 2] ≠ f ![r, 0] := fun h ↦ hnm ⟨f ![r, 0], fun c ↦ by
      fin_cases c
      · rfl
      · exact h01.symm
      · exact h⟩
    apply hnone
    refine ⟨f ![r, 0], 2, f ![r, 2], hne2, rfl, fun c hc ↦ ?_⟩
    fin_cases c
    · rfl
    · exact h01.symm
    · exact absurd rfl hc
  · have hne1 : f ![r, 1] ≠ f ![r, 0] := fun h ↦ hnm ⟨f ![r, 0], fun c ↦ by
      fin_cases c
      · rfl
      · exact h
      · exact h02.symm⟩
    apply hnone
    refine ⟨f ![r, 0], 1, f ![r, 1], hne1, rfl, fun c hc ↦ ?_⟩
    fin_cases c
    · rfl
    · exact absurd rfl hc
    · exact h02.symm
  · have hne0 : f ![r, 0] ≠ f ![r, 1] := fun h ↦ hnm ⟨f ![r, 1], fun c ↦ by
      fin_cases c
      · exact h
      · rfl
      · exact h12.symm⟩
    apply hnone
    refine ⟨f ![r, 1], 0, f ![r, 0], hne0, rfl, fun c hc ↦ ?_⟩
    fin_cases c
    · exact absurd rfl hc
    · rfl
    · exact h12.symm

private lemma fin3_perm_cases (σ : Fin 3 → Fin 3) (hσ : Function.Injective σ) :
    (∀ r, σ r = r) ∨ (∀ r, σ r ≠ r) ∨
      (∀ r, σ r = Fin.rev r) ∨ (∀ r, σ r ≠ Fin.rev r) := by
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (hσ h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h ↦ absurd (hσ h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (hσ h) (by decide)
  generalize h0 : σ 0 = a₀ at h01 h02
  generalize h1 : σ 1 = a₁ at h01 h12
  generalize h2 : σ 2 = a₂ at h02 h12
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp at h01 h02 h12
  · exact Or.inl fun r ↦ by fin_cases r <;> simp [h0, h1, h2]
  · exact Or.inr (Or.inr (Or.inr fun r ↦ by fin_cases r <;> simp [h0, h1, h2]))
  · exact Or.inr (Or.inr (Or.inr fun r ↦ by fin_cases r <;> simp [h0, h1, h2]))
  · exact Or.inr (Or.inl fun r ↦ by fin_cases r <;> simp [h0, h1, h2])
  · exact Or.inr (Or.inl fun r ↦ by fin_cases r <;> simp [h0, h1, h2])
  · exact Or.inr (Or.inr (Or.inl fun r ↦ by fin_cases r <;> simp [h0, h1, h2]))

/-- Every balanced `3`-coloring of `C_3^2` contains a rainbow geometric line. -/
theorem exists_rainbow_geometricLine_fin_three_dim_two {f : (Fin 2 → Fin 3) → Fin 3}
    (hf : IsBalancedColoring f) :
    ∃ g ∈ Combinatorics.geometricLines 3 2, IsRainbow f g := by
  by_contra hno_ex
  push Not at hno_ex
  have hno : IsRainbowFree 3 2 f := isRainbowFree_iff.mpr fun g hg hr ↦ hno_ex g hg hr
  have hpat := exists_row_pattern hf hno
  choose maj minCol minColor hne_cm hmin hmaj using hpat
  have hrow_card : ∀ r : Fin 3,
      (Finset.univ.filter (fun c : Fin 3 ↦ f ![r, c] = maj r)).card = 2 := by
    intro r
    have hU : Finset.univ.filter (fun c : Fin 3 ↦ f ![r, c] = maj r) =
        Finset.univ.erase (minCol r) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      constructor
      · intro hc hEq
        rw [hEq, hmin r] at hc
        exact hne_cm r hc
      · intro hc
        exact hmaj r c hc
    rw [hU, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hmaj_inj : Function.Injective maj := by
    intro r₁ r₂ hEq
    by_contra hne
    set fcnt : Fin 3 → ℕ :=
      fun i ↦ (Finset.univ.filter (fun c : Fin 3 ↦ f ![i, c] = maj r₁)).card
    have hsum : fcnt 0 + fcnt 1 + fcnt 2 = 3 := by
      simpa only [Fin.sum_univ_three, fcnt] using sum_row_count_eq_three hf (maj r₁)
    have h1 : fcnt r₁ = 2 := hrow_card r₁
    have h2 : fcnt r₂ = 2 := by
      dsimp only [fcnt]
      rw [hEq]
      exact hrow_card r₂
    rcases fin3_cases r₁ with rfl | rfl | rfl <;>
      rcases fin3_cases r₂ with rfl | rfl | rfl <;>
      (try exact absurd rfl hne) <;> omega
  have hmaj_surj : Function.Surjective maj := Finite.injective_iff_surjective.mp hmaj_inj
  have hminColor_inj : Function.Injective minColor := by
    intro r₁ r₂ hEq
    by_contra hne
    obtain ⟨r₀, hr₀⟩ := hmaj_surj (minColor r₁)
    have hr₁₀ : r₁ ≠ r₀ := fun h ↦ hne_cm r₁ (by subst h; exact hr₀.symm)
    have hr₂₀ : r₂ ≠ r₀ := fun h ↦ hne_cm r₂ (by subst h; rw [← hEq, hr₀])
    set gcnt : Fin 3 → ℕ :=
      fun i ↦ (Finset.univ.filter (fun c : Fin 3 ↦ f ![i, c] = minColor r₁)).card
    have hsum : gcnt 0 + gcnt 1 + gcnt 2 = 3 := by
      simpa only [Fin.sum_univ_three, gcnt] using sum_row_count_eq_three hf (minColor r₁)
    have h0 : gcnt r₀ = 2 := by
      dsimp only [gcnt]
      rw [← hr₀]
      exact hrow_card r₀
    have h1 : 1 ≤ gcnt r₁ :=
      Finset.card_pos.mpr ⟨minCol r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin r₁⟩⟩
    have h2 : 1 ≤ gcnt r₂ :=
      Finset.card_pos.mpr ⟨minCol r₂, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hmin r₂, hEq]⟩⟩
    rcases fin3_cases r₀ with rfl | rfl | rfl <;>
      rcases fin3_cases r₁ with rfl | rfl | rfl <;>
      rcases fin3_cases r₂ with rfl | rfl | rfl <;>
      (try exact absurd rfl hne) <;> (try exact absurd rfl hr₁₀) <;>
      (try exact absurd rfl hr₂₀) <;> omega
  have hminCol_inj : Function.Injective minCol := by
    intro r₁ r₂ hEq
    by_contra hne
    have hr₃_ex : ∃ r₃ : Fin 3, r₃ ≠ r₁ ∧ r₃ ≠ r₂ := by
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd rfl hne
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact absurd rfl hne
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact absurd rfl hne
    obtain ⟨r₃, hr₃₁, hr₃₂⟩ := hr₃_ex
    have hc_ex : ∃ c : Fin 3, c ≠ minCol r₁ ∧ c ≠ minCol r₃ := by
      generalize hc₁ : minCol r₁ = c₁
      generalize hc₃ : minCol r₃ = c₃
      fin_cases c₁ <;> fin_cases c₃
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨c, hc₁, hc₃⟩ := hc_ex
    have hc₂ : c ≠ minCol r₂ := by rwa [← hEq]
    apply not_injective_col_of_rainbowFree hno c
    intro a b hab
    dsimp only at hab
    have hcol_eq : ∀ r : Fin 3, r = r₁ ∨ r = r₂ ∨ r = r₃ := by
      intro r
      fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> fin_cases r <;>
        first | exact absurd rfl hne | exact absurd rfl hr₃₁ | exact absurd rfl hr₃₂ | decide
    have hfa : f ![a, c] = maj a := by
      rcases hcol_eq a with ha | ha | ha <;> subst ha
      · exact hmaj a c hc₁
      · exact hmaj a c hc₂
      · exact hmaj a c hc₃
    have hfb : f ![b, c] = maj b := by
      rcases hcol_eq b with hb | hb | hb <;> subst hb
      · exact hmaj b c hc₁
      · exact hmaj b c hc₂
      · exact hmaj b c hc₃
    rw [hfa, hfb] at hab
    exact hmaj_inj hab
  rcases fin3_perm_cases minCol hminCol_inj with hId | hNoId | hRev | hNoRev
  · apply not_injective_diag_of_rainbowFree hno
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : f ![i₁, i₁] = minColor i₁ := by
      calc f ![i₁, i₁] = f ![i₁, minCol i₁] := by rw [hId i₁]
        _ = minColor i₁ := hmin i₁
    have h2 : f ![i₂, i₂] = minColor i₂ := by
      calc f ![i₂, i₂] = f ![i₂, minCol i₂] := by rw [hId i₂]
        _ = minColor i₂ := hmin i₂
    rw [h1, h2] at hEq
    exact hminColor_inj hEq
  · apply not_injective_diag_of_rainbowFree hno
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : f ![i₁, i₁] = maj i₁ := hmaj i₁ i₁ (hNoId i₁).symm
    have h2 : f ![i₂, i₂] = maj i₂ := hmaj i₂ i₂ (hNoId i₂).symm
    rw [h1, h2] at hEq
    exact hmaj_inj hEq
  · apply not_injective_antiDiag_of_rainbowFree hno
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : f ![i₁, Fin.rev i₁] = minColor i₁ := by
      calc f ![i₁, Fin.rev i₁] = f ![i₁, minCol i₁] := by rw [hRev i₁]
        _ = minColor i₁ := hmin i₁
    have h2 : f ![i₂, Fin.rev i₂] = minColor i₂ := by
      calc f ![i₂, Fin.rev i₂] = f ![i₂, minCol i₂] := by rw [hRev i₂]
        _ = minColor i₂ := hmin i₂
    rw [h1, h2] at hEq
    exact hminColor_inj hEq
  · apply not_injective_antiDiag_of_rainbowFree hno
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : f ![i₁, Fin.rev i₁] = maj i₁ := hmaj i₁ (Fin.rev i₁) (hNoRev i₁).symm
    have h2 : f ![i₂, Fin.rev i₂] = maj i₂ := hmaj i₂ (Fin.rev i₂) (hNoRev i₂).symm
    rw [h1, h2] at hEq
    exact hmaj_inj hEq

private def combThreeTwoWitness (x : Fin 2 → Fin 3) : Fin 3 :=
  match (x 0).1, (x 1).1 with
  | 0, 0 => 0 | 0, 1 => 0 | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => 2 | 1, _ => 1
  | _, 0 => 0 | _, 1 => 2 | _, _ => 2

/-- In contrast to geometric lines, `C_3^2` admits a balanced `3`-coloring with no rainbow
combinatorial line (the anti-diagonal is the sole rainbow geometric line). -/
theorem exists_balanced_no_rainbow_combinatorialLine_fin_three_dim_two :
    ∃ f : (Fin 2 → Fin 3) → Fin 3,
      IsBalancedColoring f ∧ ∀ g ∈ combinatorialLines 3 2, ¬ IsRainbow f g := by
  refine ⟨combThreeTwoWitness, ?_, ?_⟩
  · have hcard : ∀ c : Fin 3,
        (Finset.univ.filter (fun x : Fin 2 → Fin 3 ↦ combThreeTwoWitness x = c)).card = 3 := by
      decide
    rw [isBalancedColoring_iff]
    intro c₁ c₂
    have heq : ∀ c : Fin 3,
        colorClass combThreeTwoWitness c =
          Finset.univ.filter (fun x : Fin 2 → Fin 3 ↦ combThreeTwoWitness x = c) := by
      intro c
      ext x
      simp [mem_colorClass]
    rw [heq c₁, heq c₂, hcard c₁, hcard c₂]
  · intro g hg hrain
    obtain ⟨l, rfl⟩ := isCombinatorialLine_iff.mp (mem_combinatorialLines.mp hg)
    have hinj : Function.Injective (fun i : Fin 3 ↦ combThreeTwoWitness (l i)) := by
      intro i₁ i₂ hEq
      have hpt := (isRainbow_def _ _).mp hrain
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem l (Finset.mem_univ i₁)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem l (Finset.mem_univ i₂))) hEq
      obtain ⟨j₀, hj₀⟩ := l.proper
      have hj := congr_fun hpt j₀
      rwa [l.apply_none i₁ j₀ hj₀, l.apply_none i₂ j₀ hj₀] at hj
    let step : Fin 4 → Fin 3 → Fin 3 := fun e k ↦
      match e.1 with | 0 => k | 1 => 0 | 2 => 1 | _ => 2
    let pt : Fin 4 → Fin 4 → Fin 3 → Fin 2 → Fin 3 := fun e₀ e₁ k j ↦
      match j.1 with | 0 => step e₀ k | _ => step e₁ k
    have hcheck : ∀ e₀ e₁ : Fin 4, (e₀.1 = 0 ∨ e₁.1 = 0) →
        combThreeTwoWitness (pt e₀ e₁ 0) = combThreeTwoWitness (pt e₀ e₁ 1) ∨
        combThreeTwoWitness (pt e₀ e₁ 0) = combThreeTwoWitness (pt e₀ e₁ 2) ∨
        combThreeTwoWitness (pt e₀ e₁ 1) = combThreeTwoWitness (pt e₀ e₁ 2) := by
      decide
    have hex : ∀ o : Option (Fin 3), ∃ e : Fin 4,
        (o = none → e.1 = 0) ∧ ∀ k : Fin 3, step e k = o.getD k := by
      rintro (_ | c)
      · exact ⟨0, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · fin_cases c
        · exact ⟨1, fun h ↦ by simp at h, fun _ ↦ rfl⟩
        · exact ⟨2, fun h ↦ by simp at h, fun _ ↦ rfl⟩
        · exact ⟨3, fun h ↦ by simp at h, fun _ ↦ rfl⟩
    obtain ⟨e₀, he₀, hs₀⟩ := hex (l.idxFun 0)
    obtain ⟨e₁, he₁, hs₁⟩ := hex (l.idxFun 1)
    obtain ⟨j₀, hj₀⟩ := l.proper
    have hact : e₀.1 = 0 ∨ e₁.1 = 0 := by
      fin_cases j₀
      · exact Or.inl (he₀ hj₀)
      · exact Or.inr (he₁ hj₀)
    have hpt : ∀ k : Fin 3, l k = pt e₀ e₁ k := by
      intro k
      funext j
      rw [Combinatorics.Line.coe_apply]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hj with rfl | rfl
      · change _ = step e₀ k; rw [hs₀ k]
      · change _ = step e₁ k; rw [hs₁ k]
    rcases hcheck e₀ e₁ hact with h01 | h02 | h12
    · rw [← hpt 0, ← hpt 1] at h01
      exact absurd (hinj h01) (by decide)
    · rw [← hpt 0, ← hpt 2] at h02
      exact absurd (hinj h02) (by decide)
    · rw [← hpt 1, ← hpt 2] at h12
      exact absurd (hinj h12) (by decide)

end CaseThreeTwo

/-! ### 3. Complete Characterization for Balanced `t`-Colorings of `C_t^n` -/

section TheoremQ1

private def projCoord {k n t : ℕ} (hk : k ≤ n) (x : Fin n → Fin t) : Fin k → Fin t :=
  fun j ↦ x ⟨j.1, j.2.trans_le hk⟩

private lemma isBalancedColoring_proj {k n t : ℕ} (hk : k ≤ n)
    {f : (Fin k → Fin t) → Fin t} (hf : IsBalancedColoring f) :
    IsBalancedColoring (fun x : Fin n → Fin t ↦ f (projCoord hk x)) := by
  let e : (Fin n → Fin t) ≃ (Fin k → Fin t) × (Fin (n - k) → Fin t) :=
    { toFun := fun x ↦ (projCoord hk x, fun j ↦ x ⟨j.1 + k, by omega⟩)
      invFun := fun p j ↦ if h : j.1 < k then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - k, by omega⟩
      left_inv := fun x ↦ by
        funext j
        dsimp only [projCoord]
        split_ifs with hj
        · rfl
        · exact congrArg x (Fin.ext (by dsimp only; omega))
      right_inv := fun p ↦ Prod.ext
        (funext fun j ↦ by simp [projCoord, j.2])
        (funext fun j ↦ by
          dsimp only
          split_ifs with hnot
          · omega
          · exact congrArg p.2 (Fin.ext (by dsimp only; omega))) }
  have hcard : ∀ c : Fin t,
      (colorClass (fun x : Fin n → Fin t ↦ f (projCoord hk x)) c).card =
        (colorClass f c).card * Fintype.card (Fin (n - k) → Fin t) := by
    intro c
    have heq :
        (colorClass (fun x : Fin n → Fin t ↦ f (projCoord hk x)) c).card =
          ((colorClass f c) ×ˢ (Finset.univ : Finset (Fin (n - k) → Fin t))).card := by
      refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ?_)
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, mem_colorClass] at hx ⊢
        exact hx
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, mem_colorClass] at hp
        refine ⟨e.symm p, mem_colorClass.mpr ?_, e.apply_symm_apply p⟩
        have hproj : projCoord hk (e.symm p) = p.1 := by
          have h := congrArg Prod.fst (e.apply_symm_apply p)
          simpa [e] using h
        rw [hproj]
        exact hp
    rw [heq, Finset.card_product, Finset.card_univ]
  rw [isBalancedColoring_iff]
  intro c₁ c₂
  rw [hcard c₁, hcard c₂, isBalancedColoring_iff.mp hf c₁ c₂]

private lemma isRainbowFree_proj {k n t : ℕ} (ht : 2 ≤ t) (hk : k ≤ n)
    {f : (Fin k → Fin t) → Fin t} (hf : IsRainbowFree t k f) :
    IsRainbowFree t n (fun x : Fin n → Fin t ↦ f (projCoord hk x)) := by
  rw [isRainbowFree_iff_forall_word ht]
  intro w _ hinj
  let w' : Fin k → Bool ⊕ Fin t := fun j ↦ w ⟨j.1, j.2.trans_le hk⟩
  have hproj : ∀ i : Fin t,
      projCoord hk (Combinatorics.geometricLineOfWord w i) =
        Combinatorics.geometricLineOfWord w' i := by
    intro i
    ext j
    rw [projCoord, Combinatorics.geometricLineOfWord_def,
      Combinatorics.geometricLineOfWord_def]
  have hinj' : Function.Injective (fun i ↦ f (Combinatorics.geometricLineOfWord w' i)) := by
    intro i₁ i₂ hEq
    apply hinj
    dsimp only
    rw [hproj i₁, hproj i₂]
    exact hEq
  by_cases hw' : ∃ j : Fin k, (w' j).isLeft
  · exact (isRainbowFree_iff_forall_word ht).mp hf w' hw' hinj'
  · push Not at hw'
    have hconst : Combinatorics.geometricLineOfWord w' ⟨0, by omega⟩ =
        Combinatorics.geometricLineOfWord w' ⟨1, by omega⟩ := by
      ext j
      rw [Combinatorics.geometricLineOfWord_def, Combinatorics.geometricLineOfWord_def]
      rcases h : w' j with b | c
      · exact absurd (h ▸ rfl : (w' j).isLeft = true) (by simp [hw' j])
      · rfl
    have h01 : (⟨0, by omega⟩ : Fin t) = ⟨1, by omega⟩ :=
      hinj' (congrArg f hconst)
    simp only [Fin.mk.injEq, zero_ne_one] at h01

/-- For every `t ≥ 3` and `n ≥ 2` with `(t, n) ≠ (3, 2)`, there exists a balanced rainbow-free
`t`-coloring of `C_t^n`. -/
theorem exists_balanced_rainbowFree_coloring_of_ne {t n : ℕ} (ht : 3 ≤ t) (hn : 2 ≤ n)
    (hne : (t, n) ≠ (3, 2)) :
    ∃ f : (Fin n → Fin t) → Fin t, IsBalancedColoring f ∧ IsRainbowFree t n f := by
  by_cases ht3 : t = 3
  · subst ht3
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hn2 : n = 2 := by omega
      exact hne (by rw [hn2])
    exact ⟨fun x ↦ jungicColoring (projCoord hn3 x),
      isBalancedColoring_proj hn3 jungicColoring_isBalanced,
      isRainbowFree_proj (by decide) hn3 jungicColoring_isRainbowFree⟩
  · have ht4 : 4 ≤ t := by omega
    obtain ⟨f₂, hf₂_bal, hf₂_rf⟩ := exists_balanced_rainbowFree_dim_two ht4
    exact ⟨fun x ↦ f₂ (projCoord hn x),
      isBalancedColoring_proj hn hf₂_bal,
      isRainbowFree_proj (by omega) hn hf₂_rf⟩

/-- Exact characterization of balanced rainbow-free `t`-colorings of `C_t^n` for `t ≥ 3` and
`n ≥ 2`: such a coloring exists if and only if `(t, n) ≠ (3, 2)`. -/
theorem exists_balanced_rainbowFree_coloring_iff {t n : ℕ} (ht : 3 ≤ t) (hn : 2 ≤ n) :
    (∃ f : (Fin n → Fin t) → Fin t, IsBalancedColoring f ∧ IsRainbowFree t n f) ↔
      (t, n) ≠ (3, 2) := by
  constructor
  · rintro ⟨f, hf_bal, hf_rf⟩ hEq
    have ht3 : t = 3 := congrArg Prod.fst hEq
    have hn2 : n = 2 := congrArg Prod.snd hEq
    subst ht3
    subst hn2
    obtain ⟨g, hg, hrain⟩ := exists_rainbow_geometricLine_fin_three_dim_two hf_bal
    exact isRainbowFree_iff.mp hf_rf g hg hrain
  · exact exists_balanced_rainbowFree_coloring_of_ne ht hn

/-- Complete classification across all `t ≥ 2` and `n ≥ 1`: every balanced `t`-coloring of
`C_t^n` contains a rainbow geometric line if and only if `n = 1`, `t = 2`, or `(t, n) = (3, 2)`. -/
theorem forall_balanced_exists_rainbow_geometricLine_iff {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) :
    (∀ f : (Fin n → Fin t) → Fin t,
        IsBalancedColoring f → ∃ g ∈ Combinatorics.geometricLines t n, IsRainbow f g) ↔
      n = 1 ∨ t = 2 ∨ (t, n) = (3, 2) := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hn1, ht2, hne32⟩
    obtain ⟨f, hf_bal, hf_rf⟩ :=
      exists_balanced_rainbowFree_coloring_of_ne (by omega) (by omega) hne32
    obtain ⟨g, hg, hrain⟩ := hall f hf_bal
    exact isRainbowFree_iff.mp hf_rf g hg hrain
  · rintro (rfl | rfl | hEq) f hf
    · exact exists_rainbow_geometricLine_dim_one (by omega) hf
    · exact exists_rainbow_geometricLine_base_two hn hf
    · have ht3 : t = 3 := congrArg Prod.fst hEq
      have hn2 : n = 2 := congrArg Prod.snd hEq
      subst ht3
      subst hn2
      exact exists_rainbow_geometricLine_fin_three_dim_two hf

end TheoremQ1

end Papers.arxiv_2403_13726
