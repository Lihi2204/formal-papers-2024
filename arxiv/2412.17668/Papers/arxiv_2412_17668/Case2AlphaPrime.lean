module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case2Alpha

import Papers.arxiv_2412_17668.Case2AlphaPrimeHelpers
import Mathlib.Tactic.FinCases

/-!
# Case $2\alpha'$ (Non-Free Single-Column $\alpha$-Border) and Case 2 Dispatcher

Alice's winning response moves for Case $2\alpha'$ of the $4$-coloring game strategy on
$P_4 \square P_n$ when Bob colors a vertex of a non-free border in configuration $\alpha$ forming
a single-column block (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceX2`), together
with the unified Case 2 dispatcher `step_case2`. All proofs use standard Lean axioms.

## Main declarations

- `step_case2_alphaPrime`: Case $2\alpha'$ (subcases $2\alpha' 0$–$2\alpha' 6$, including the
  rightmost-column boundary and adjacent $\Delta$-configuration overlap).
- `step_case2`: Unified Case 2 dispatcher covering every left or right border move by Bob.

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in P_4 × P_n`), Case
$2\alpha'$ (Figure `fig:nextMoveAliceX2`) and the full Case 2 case split.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Leftward Case $2\alpha' 2$ and Rightmost-Column Boundary -/

section PartA

/-- Case $2\alpha' 2$: `j - 2` is not a left border (nor `sp.col + 2` of any active `.D`), so
Alice colors `(flipRow hf 1, jM1)` with `aB` and assigns `(flipRow hf 2, jM1)` doctors
`((flipRow hf 2, jM2), (flipRow hf 3, jM1))`. -/
private lemma alphaPrime_case2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB a : Fin 4} {hf : Bool} {jM1 jM2 : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hsc : IsSingleColBlock c vB.2) (hnfree : ¬ IsFreeBorder c vB.2 false)
    (hjM1 : (jM1 : ℤ) = (vB.2 : ℤ) - 1) (hjM2 : (jM2 : ℤ) = (vB.2 : ℤ) - 2)
    (hr3 : vB.1 = flipRow hf 3) (haB_ne : aB ≠ a)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1 : colAt c (flipRow hf 1) vB.2 = none)
    (hd1 : ¬ IsDoctor docs (flipRow hf 1, vB.2)) (hd3 : ¬ IsDoctor docs (flipRow hf 3, vB.2))
    (h1_m2 : colAt c (flipRow hf 1) ((vB.2 : ℤ) - 2) = some a)
    (h3_m2 : colAt c (flipRow hf 3) ((vB.2 : ℤ) - 2) = some a)
    (h2_m2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - 2) = none)
    (hm2_nlb : vB.2.val = 2 ∨ ¬ ColEmpty c ((vB.2 : ℤ) - 3))
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → (sp.col : ℤ) + 2 ≠ (vB.2 : ℤ) - 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hemp : ColEmpty c jM1 := by rw [hjM1]; exact hsc.1.2.2
  have hne1 : jM1 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hne2 : jM2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hne12 : jM2 ≠ jM1 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 1, jM1) aB :=
    isLegal_stepCol (isRight := false) hemp (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
      (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide)), h1]
          simp)
      (by rw [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega, h1_m2]
          exact fun heq ↦ haB_ne (Option.some.inj heq).symm)
  let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, jM1) (some aB)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  have hnbA : ¬ InBlock c jM1 := by
    rintro (hne' | ⟨hlast, _, _⟩); · exact hne' hemp
    · omega
  obtain ⟨hndA, hdocA⟩ := not_inBlock_docs_empty h hnbA
  have hndB : ¬ IsDoctor docs vB := by rwa [show vB = (flipRow hf 3, vB.2) from Prod.ext hr3 rfl]
  have hrb_m2 : IsRightBorder c jM2 := by
    refine ⟨Or.inl (not_colEmpty_of_colAt_eq_some (by rw [hjM2]; exact h1_m2)),
      by have := vB.2.isLt; omega,
      by rwa [show (jM2 : ℤ) + 1 = (jM1 : ℤ) by omega], ?_⟩
    rintro ⟨hpos, hemp3⟩
    rcases hm2_nlb with h2eq | hne3
    · omega
    · exact hne3 (by rwa [show (vB.2 : ℤ) - 3 = (jM2 : ℤ) - 1 by omega])
  have hd2_m2 : ¬ IsDoctor docs (flipRow hf 2, jM2) :=
    not_isDoctor_of_border_r1_some_r2_none (isRight := true) h hrb_m2
      (by rw [hjM2]; exact h1_m2) (by rw [hjM2]; exact h2_m2)
  have hcA : c₂ (flipRow hf 1, jM1) = some aB := by simp [c₂]
  have hA_ne : ¬ ColEmpty c₂ jM1 :=
    not_colEmpty_of_colAt_eq_some (r := flipRow hf 1) (a := aB) (by rw [colAt_fin]; exact hcA)
  have hdoc_jM1 := new_doc_col_jM1_ok h hsc.1 hnfree hext hjM1
  have hdoc_jM2 : (¬ IsLeftBorder c₂ jM2 ∧ ¬ IsRightBorder c₂ jM2) ∧
      (∀ sp ∈ specials, sp.kind = .D →
        (jM2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (jM2 : ℤ) ≠ (sp.col : ℤ) + 2) ∧
      (∀ sp ∈ specials, sp.kind.IsLambda →
        (jM2 : ℤ) ≠ (sp.col : ℤ) ∧ (jM2 : ℤ) ≠ (sp.col : ℤ) - 2) := by
    refine ⟨⟨fun hlb ↦ ?_, fun hrb ↦ hA_ne (by simpa [show (jM2 : ℤ) + 1 = (jM1 : ℤ) by omega]
        using hrb.2.2.1)⟩, fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
    · rcases hm2_nlb with h2eq | hne3
      · have := hlb.2.1; omega
      · exact hne3 (colEmpty_of_ext_imp hext
          (by rw [show (vB.2 : ℤ) - 3 = (jM2 : ℤ) - 1 by omega]; exact hlb.2.2))
    · refine ⟨fun heq ↦ ?_, fun heq ↦ hnoD sp hm hk (by omega)⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _⟩ :=
        (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
      exact not_colEmpty_of_colAt_eq_some h12
        (by rw [show (sp.col : ℤ) + 2 = (jM1 : ℤ) by omega]; exact hemp)
    · have hnh := hnoSpec sp hm; have hvsp := h.validSpecials hm
      have hne_col : (jM2 : ℤ) ≠ (sp.col : ℤ) := fun heq ↦ by
        cases hk : sp.kind <;> rw [hk] at hl
        · exact SpecialKind.isLambda_D hl
        · exact SpecialKind.isLambda_DP hl
        · exact SpecialKind.isLambda_DP2 hl
        · rw [SpecialConfig.valid_L_iff hk] at hvsp
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1⟩ := hvsp
          exact not_colEmpty_of_colAt_eq_some hp1
            (by rw [show (sp.col : ℤ) + 1 = (jM1 : ℤ) by omega]; exact hemp)
        · rw [SpecialConfig.valid_L2_iff hk] at hvsp
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1⟩ := hvsp
          exact not_colEmpty_of_colAt_eq_some hp1
            (by rw [show (sp.col : ℤ) + 1 = (jM1 : ℤ) by omega]; exact hemp)
        · rw [SpecialConfig.valid_LP_iff hk] at hvsp
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp3, _⟩ := hvsp
          exact not_colEmpty_of_colAt_eq_some hp3
            (by rw [show (sp.col : ℤ) + 1 = (jM1 : ℤ) by omega]; exact hemp)
        · rw [SpecialConfig.valid_LP2_iff hk] at hvsp
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp3, _⟩ := hvsp
          exact not_colEmpty_of_colAt_eq_some hp3
            (by rw [show (sp.col : ℤ) + 1 = (jM1 : ℤ) by omega]; exact hemp)
      refine ⟨hne_col, fun heq ↦ ?_⟩
      have hcol_j : (vB.2 : ℤ) = (sp.col : ℤ) := by omega
      cases hk : sp.kind <;> rw [hk] at hl
      · exact SpecialKind.isLambda_D hl
      · exact SpecialKind.isLambda_DP hl
      · exact SpecialKind.isLambda_DP2 hl
      · rw [SpecialConfig.hitsCase1_L_iff hk] at hnh; exact hnh (Or.inl hcol_j)
      · rw [SpecialConfig.hitsCase1_L2_iff hk] at hnh; exact hnh (Or.inl hcol_j)
      · rw [SpecialConfig.hitsCase1_LP_iff hk] at hnh; exact hnh (Or.inr (Or.inl hcol_j))
      · rw [SpecialConfig.hitsCase1_LP2_iff hk] at hnh; exact hnh (Or.inr (Or.inl hcol_j))
  obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndA _)
    (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
  obtain ⟨docs₁, hvd₁, hsound₁, hmono, hdoc_sub, hp_ok⟩ :=
    case2_add_patient hvd₀ hsound₀ (p := (flipRow hf 2, jM1))
      (d₁ := (flipRow hf 2, jM2)) (d₂ := (flipRow hf 3, jM1))
      (Or.inl hA_ne) (hdocA _) (fun heq ↦ hne12 (Prod.mk.inj heq).2)
      (adj_horiz_of_diff_one (Or.inr (by omega)) (flipRow hf 2))
      (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jM1)
      (by rw [Function.update_of_ne (fun h' ↦ hne12 (Prod.mk.inj h').2),
            Function.update_of_ne (fun h' ↦ hne2 (Prod.mk.inj h').2), ← colAt_fin c, hjM2]
          exact h2_m2)
      (update2_nextCol_none hemp hne1 (by decide))
      (isSafeVertex_of_flip_vert_two (by rw [hjM2]; exact colAt_of_ext hext h1_m2)
        (by rw [hjM2]; exact colAt_of_ext hext h3_m2))
      (isSafeVertex_of_flip_row _ hf jM1 (Or.inr rfl))
      (fun hd ↦ hd2_m2 (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ hndA _ (isDoctor_cleanDocs_imp hd))
  have hnd_j : ∀ r : Fin 4, IsDoctor docs₁ (r, vB.2) → IsDoctor docs (r, vB.2) := fun r hd ↦
    (hdoc_sub _ hd).elim id fun heq ↦
      False.elim (heq.elim (fun h1' ↦ hne2 (Prod.mk.inj h1').2.symm)
        (fun h2' ↦ hne1 (Prod.mk.inj h2').2.symm))
  have halpha_j : IsAlphaBorder c₂ docs₁ vB.2 := by
    refine ⟨hf, a, colAt_of_ext hext h0, colAt_of_ext hext h2,
      fun hd ↦ hd1 (hnd_j _ hd), fun hd ↦ hd3 (hnd_j _ hd), fun b hb1 _ ↦ ?_⟩
    rw [colAt_update_ne_col _ _ _ _ (by dsimp only; omega),
      colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide)), h1] at hb1
    cases hb1
  refine case2_step_std (isRight := false) h hB hA hnoSpec hnoDoc (hndA _) hsc.1
    (fun heq ↦ False.elim (hne1 heq))
    (Or.inr ⟨hemp, by simpa [stepDir_false, sub_eq_add_neg] using hjM1⟩)
    docs₁ hvd₁ hsound₁ (fun q x hq hns _ ↦ hmono q x hq hns) (fun v hv ↦ ?_)
    (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
    (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl)))
      (Or.inl (isSafe_update_self _ _ _)) hp_ok
      (Or.inl (isSafeVertex_of_flip_row _ hf jM1 (Or.inr rfl))))
    (fun _ ↦ Or.inl halpha_j)
    (fun hlb ↦ False.elim (hA_ne (by rw [hjM1]; exact hlb.2.2)))
    (fun hrb ↦ False.elim (hdoc_jM1.1.2 hrb)) (fun hlb ↦ False.elim (hdoc_jM1.1.1 hlb))
  rcases hdoc_sub v hv with h0' | rfl | rfl
  · exact Or.inl h0'
  · exact Or.inr hdoc_jM2
  · exact Or.inr hdoc_jM1

/-- Boundary move when `vB.2` is the rightmost column (`vB.2.val + 1 = n`): since `vB.2` is not a
right border in `c₂`, Alice colors `(flipRow hf 2, jM1)` with `aB` and assigns `(flipRow hf 1, jM1)`
doctors `((flipRow hf 1, vB.2), (flipRow hf 0, jM1))`, leaving column `j - 2` untouched. -/
private lemma alphaPrime_boundary_last {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB a : Fin 4} {hf : Bool} {jM1 : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hsc : IsSingleColBlock c vB.2) (hnfree : ¬ IsFreeBorder c vB.2 false)
    (hlast : vB.2.val + 1 = n) (hjM1 : (jM1 : ℤ) = (vB.2 : ℤ) - 1)
    (hr3 : vB.1 = flipRow hf 3) (haB_ne : aB ≠ a)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1 : colAt c (flipRow hf 1) vB.2 = none)
    (hd1 : ¬ IsDoctor docs (flipRow hf 1, vB.2)) (hd3 : ¬ IsDoctor docs (flipRow hf 3, vB.2))
    (h2_m2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - 2) = none) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hemp : ColEmpty c jM1 := by rw [hjM1]; exact hsc.1.2.2
  have hne1 : jM1 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a := by
    rw [colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide))]; exact h2
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 2, jM1) aB :=
    isLegal_stepCol (isRight := false) hemp (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
      (by rw [h2_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq).symm)
      (by rw [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega, h2_m2]; simp)
  let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, jM1) (some aB)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  have hnbA : ¬ InBlock c jM1 := by
    rintro (hne' | ⟨hlast', _, _⟩); · exact hne' hemp
    · omega
  obtain ⟨hndA, hdocA⟩ := not_inBlock_docs_empty h hnbA
  have hndB : ¬ IsDoctor docs vB := by rwa [show vB = (flipRow hf 3, vB.2) from Prod.ext hr3 rfl]
  have hcA : c₂ (flipRow hf 2, jM1) = some aB := by simp [c₂]
  have hA_ne : ¬ ColEmpty c₂ jM1 :=
    not_colEmpty_of_colAt_eq_some (r := flipRow hf 2) (a := aB) (by rw [colAt_fin]; exact hcA)
  have hdoc_jM1 := new_doc_col_jM1_ok h hsc.1 hnfree hext hjM1
  have hdoc_j : (¬ IsLeftBorder c₂ vB.2 ∧ ¬ IsRightBorder c₂ vB.2) ∧
      (∀ sp ∈ specials, sp.kind = .D →
        (vB.2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (vB.2 : ℤ) ≠ (sp.col : ℤ) + 2) ∧
      (∀ sp ∈ specials, sp.kind.IsLambda →
        (vB.2 : ℤ) ≠ (sp.col : ℤ) ∧ (vB.2 : ℤ) ≠ (sp.col : ℤ) - 2) := by
    refine ⟨⟨fun hlb ↦ hA_ne (by simpa [hjM1] using hlb.2.2),
        fun hrb ↦ by have := hrb.2.1; omega⟩, fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
    · have hnh := hnoSpec sp hm; rw [SpecialConfig.hitsCase1_D_iff hk] at hnh; push Not at hnh
      exact hnh
    · have hnh := hnoSpec sp hm; have hvsp := h.validSpecials hm
      have hsp_lt : sp.col + 1 < n := by
        cases hk : sp.kind <;> rw [hk] at hl
        · exact False.elim (SpecialKind.isLambda_D hl)
        · exact False.elim (SpecialKind.isLambda_DP hl)
        · exact False.elim (SpecialKind.isLambda_DP2 hl)
        · rw [SpecialConfig.valid_L_iff hk] at hvsp; exact hvsp.1.2
        · rw [SpecialConfig.valid_L2_iff hk] at hvsp; exact hvsp.1.2
        · rw [SpecialConfig.valid_LP_iff hk] at hvsp; have := hvsp.1.2; omega
        · rw [SpecialConfig.valid_LP2_iff hk] at hvsp; have := hvsp.1.2; omega
      refine ⟨?_, by omega⟩
      cases hk : sp.kind <;> rw [hk] at hl
      · exact False.elim (SpecialKind.isLambda_D hl)
      · exact False.elim (SpecialKind.isLambda_DP hl)
      · exact False.elim (SpecialKind.isLambda_DP2 hl)
      · rw [SpecialConfig.hitsCase1_L_iff hk] at hnh; push Not at hnh; exact hnh.1
      · rw [SpecialConfig.hitsCase1_L2_iff hk] at hnh; push Not at hnh; exact hnh.1
      · rw [SpecialConfig.hitsCase1_LP_iff hk] at hnh; push Not at hnh; exact hnh.2.1
      · rw [SpecialConfig.hitsCase1_LP2_iff hk] at hnh; push Not at hnh; exact hnh.2.1
  obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndA _)
    (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
  obtain ⟨docs₁, hvd₁, hsound₁, hmono, hdoc_sub, hp_ok⟩ :=
    case2_add_patient hvd₀ hsound₀ (p := (flipRow hf 1, jM1))
      (d₁ := (flipRow hf 1, vB.2)) (d₂ := (flipRow hf 0, jM1))
      (Or.inl hA_ne) (hdocA _) (fun heq ↦ hne1 (Prod.mk.inj heq).2.symm)
      (adj_horiz_of_diff_one (Or.inl (by omega)) (flipRow hf 1))
      (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jM1)
      (by rw [Function.update_of_ne (fun h' ↦ hne1 (Prod.mk.inj h').2.symm),
            Function.update_of_ne (fun h' ↦ flipRow_ne hf (by decide)
              ((Prod.mk.inj h').1.trans hr3)), ← colAt_fin c]
          exact h1)
      (update2_nextCol_none hemp hne1 (by decide))
      (isSafeVertex_of_flip_vert (colAt_of_ext hext h0) (colAt_of_ext hext h2))
      (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl))
      (fun hd ↦ hd1 (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ hndA _ (isDoctor_cleanDocs_imp hd))
  refine case2_step_std (isRight := false) h hB hA hnoSpec hnoDoc (hndA _) hsc.1
    (fun heq ↦ False.elim (hne1 heq))
    (Or.inr ⟨hemp, by simpa [stepDir_false, sub_eq_add_neg] using hjM1⟩)
    docs₁ hvd₁ hsound₁ (fun q x hq hns _ ↦ hmono q x hq hns) (fun v hv ↦ ?_)
    (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
    (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl)))
      hp_ok (Or.inl (isSafe_update_self _ _ _))
      (Or.inl (isSafeVertex_of_flip_row _ hf jM1 (Or.inr rfl))))
    (fun hrb ↦ False.elim (hdoc_j.1.2 hrb)) (fun hlb ↦ False.elim (hdoc_j.1.1 hlb))
    (fun hrb ↦ False.elim (hdoc_jM1.1.2 hrb)) (fun hlb ↦ False.elim (hdoc_jM1.1.1 hlb))
  rcases hdoc_sub v hv with h0' | rfl | rfl
  · exact Or.inl h0'
  · exact Or.inr hdoc_j
  · exact Or.inr hdoc_jM1

end PartA

/-! ### 3. Part B: Rightward Transitions Creating $\Lambda$, $\Lambda'$, and $\Delta$
(Cases $2\alpha' 3$–$2\alpha' 6$) -/

section PartB

/-- Shared constructor for `spL.Valid c₂ docs₁` when `vB = (flipRow hf 3, j)` and Alice plays
`(flipRow hf 1, j + 1)` with a color `e ≠ aB`. -/
private lemma mk_valid_L {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs₁ : DoctorMap n}
    {vB : Fin 4 × Fin n} {aB a e : Fin 4} {hf : Bool} {jP1 : Fin n}
    (hext : ∀ u x, c u = some x →
      Function.update (Function.update c vB (some aB)) (flipRow hf 1, jP1) (some e) u = some x)
    (h2le : 2 ≤ vB.2.val) (hjP1 : (jP1 : ℤ) = (vB.2 : ℤ) + 1)
    (hr3 : vB.1 = flipRow hf 3) (haB_ne : aB ≠ a) (he_ne : e ≠ aB)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1 : colAt c (flipRow hf 1) vB.2 = none)
    (hemp_m1 : ColEmpty c ((vB.2 : ℤ) - 1))
    (h1_m2 : colAt c (flipRow hf 1) ((vB.2 : ℤ) - 2) = some a)
    (h3_m2 : colAt c (flipRow hf 3) ((vB.2 : ℤ) - 2) = some a)
    (h0_m2 : colAt c (flipRow hf 0) ((vB.2 : ℤ) - 2) = none)
    (h2_m2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - 2) = none)
    (hnd_j1 : ¬ IsDoctor docs₁ (flipRow hf 1, vB.2))
    (hnd_m0 : ¬ IsDoctor docs₁ (flipRow hf 0, ⟨vB.2.val - 2, by omega⟩))
    (hnd_m2 : ¬ IsDoctor docs₁ (flipRow hf 2, ⟨vB.2.val - 2, by omega⟩)) :
    ({ kind := .L, col := vB.2.val, hflip := hf } : SpecialConfig).Valid
      (Function.update (Function.update c vB (some aB)) (flipRow hf 1, jP1) (some e)) docs₁ := by
  let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, jP1) (some e)
  have hj1_lt : vB.2.val + 1 < n := by have := jP1.isLt; omega
  have hne_p1 : (jP1 : ℤ) ≠ (vB.2 : ℤ) := by omega
  have hcol_ne : ∀ r (k : ℤ), k ≠ (vB.2 : ℤ) → k ≠ (jP1 : ℤ) → colAt c₂ r k = colAt c r k :=
    fun r k h1' h2' ↦ by
      dsimp only [c₂]
      rw [colAt_update_ne_col _ _ _ _ h2', colAt_update_ne_col _ _ _ _ h1']
  rw [SpecialConfig.valid_L_iff rfl]; dsimp only
  refine ⟨⟨h2le, hj1_lt⟩, a, aB, haB_ne.symm, colAt_of_ext hext h0, colAt_of_ext hext h2, ?_, ?_,
    fun r ↦ (hcol_ne r _ (by omega) (by omega)).trans (hemp_m1 r),
    colAt_of_ext hext h1_m2, colAt_of_ext hext h3_m2, hnd_j1, hnd_m0, hnd_m2,
    (hcol_ne _ _ (by omega) (by omega)).trans h0_m2,
    (hcol_ne _ _ (by omega) (by omega)).trans h2_m2, e, he_ne, ?_⟩
  · rw [colAt_update_ne_col _ _ _ _ hne_p1.symm, colAt_fin,
      show (flipRow hf 3, vB.2) = vB from Prod.ext hr3.symm rfl, Function.update_self]
  · rw [colAt_update_ne_col _ _ _ _ hne_p1.symm,
      colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide))]
    exact h1
  · rw [← hjP1, colAt_fin]; simp

/-- Cases $2\alpha' 3$–$6$: Alice plays in column `j + 1`, creating $\Lambda$ or $\Lambda'$ anchored
at `j` (and $\Delta$ in Case $2\alpha' 6$). -/
private lemma alphaPrime_right {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB a : Fin 4} {hf : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hsc : IsSingleColBlock c vB.2) (h2lt : vB.2.val + 2 < n)
    (hemp_p1 : ColEmpty c ((vB.2 : ℤ) + 1)) (hnb_p1 : ¬ InBlock c ⟨vB.2.val + 1, by omega⟩)
    (hr3 : vB.1 = flipRow hf 3) (haB_ne : aB ≠ a)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1 : colAt c (flipRow hf 1) vB.2 = none)
    (hd1 : ¬ IsDoctor docs (flipRow hf 1, vB.2)) (hd3 : ¬ IsDoctor docs (flipRow hf 3, vB.2))
    (h1_m2 : colAt c (flipRow hf 1) ((vB.2 : ℤ) - 2) = some a)
    (h3_m2 : colAt c (flipRow hf 3) ((vB.2 : ℤ) - 2) = some a)
    (h0_m2 : colAt c (flipRow hf 0) ((vB.2 : ℤ) - 2) = none)
    (h2_m2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - 2) = none)
    (hd0_m2 : ¬ IsDoctor docs (flipRow hf 0, ⟨vB.2.val - 2, by omega⟩))
    (hd2_m2 : ¬ IsDoctor docs (flipRow hf 2, ⟨vB.2.val - 2, by omega⟩)) :
    AliceRestores (Function.update c vB (some aB)) := by
  have h2le : 2 ≤ vB.2.val := h.two_le_of_isLeftBorder hsc.1
  let jP1 : Fin n := ⟨vB.2.val + 1, by omega⟩
  let jP2 : Fin n := ⟨vB.2.val + 2, h2lt⟩
  have hjP1 : (jP1 : ℤ) = (vB.2 : ℤ) + 1 := by simp [jP1]
  have hjP2 : (jP2 : ℤ) = (vB.2 : ℤ) + 2 := by simp [jP2]
  have hne_p1 : jP1 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hemp1 : ColEmpty c jP1 := by rwa [hjP1]
  obtain ⟨hndP1, hdocP1⟩ := not_inBlock_docs_empty h hnb_p1
  have hndB : ¬ IsDoctor docs vB := by rwa [show vB = (flipRow hf 3, vB.2) from Prod.ext hr3 rfl]
  let spL : SpecialConfig := { kind := .L, col := vB.2.val, hflip := hf }
  let spLP : SpecialConfig := { kind := .LP, col := vB.2.val, hflip := hf }
  let spD : SpecialConfig := { kind := .D, col := vB.2.val, hflip := hf }
  have halpha_of_docs : ∀ (vA : Fin 4 × Fin n) (aA : Fin 4) (docs₁ : DoctorMap n),
      vA.2 = jP1 →
      (∀ u x, c u = some x → Function.update (Function.update c vB (some aB)) vA (some aA) u =
        some x) →
      (∀ r, IsDoctor docs₁ (r, vB.2) → IsDoctor docs (r, vB.2)) →
      IsAlphaBorder (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 := fun vA aA docs₁ hvA hext hnd_j ↦ by
    refine ⟨hf, a, colAt_of_ext hext h0, colAt_of_ext hext h2,
      fun hd ↦ hd1 (hnd_j _ hd), fun hd ↦ hd3 (hnd_j _ hd), fun b hb1 _ ↦ ?_⟩
    rw [colAt_update_ne_col _ _ _ _ (by rw [hvA, hjP1]; omega),
      colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide)), h1] at hb1
    cases hb1
  by_cases h1_p2 : colAt c (flipRow hf 1) ((vB.2 : ℤ) + 2) = some a
  · -- Cases 2α'4–6: (r1, j + 2) = some a, so j + 2 is a left border
    have hlb_p2 : IsLeftBorder c jP2 :=
      ⟨Or.inl (not_colEmpty_of_colAt_eq_some (by rw [hjP2]; exact h1_p2)), by simp [jP2],
        by rwa [show (jP2 : ℤ) - 1 = (vB.2 : ℤ) + 1 by omega]⟩
    by_cases h3_p2 : colAt c (flipRow hf 3) ((vB.2 : ℤ) + 2) = some a
    · -- Cases 2α'5–6: Alice colors (r1, j + 1) with c'' ≠ a, aB
      obtain ⟨c'', hc''_a, hc''_aB⟩ := exists_color_ne_two a aB
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, jP1) c'' :=
        isLegal_stepCol (isRight := true) hemp1 (by simpa [stepDir_true] using hjP1)
          (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide)),
                h1]; simp)
          (by rw [show (vB.2 : ℤ) + 2 * stepDir true = (vB.2 : ℤ) + 2 by simp, h1_p2]
              exact fun heq ↦ hc''_a (Option.some.inj heq).symm)
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, jP1) (some c'')
      obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
      have hne_j₂ : ¬ ColEmpty c₂ vB.2 := case2_not_colEmpty_of_ext hext hsc.1.not_colEmpty
      have hne_p1₂ : ¬ ColEmpty c₂ jP1 :=
        not_colEmpty_of_colAt_eq_some (r := flipRow hf 1) (a := c'') (by rw [colAt_fin]; simp [c₂])
      have hne_p2₂ : ¬ ColEmpty c₂ jP2 :=
        not_colEmpty_of_colAt_eq_some (by rw [hjP2]; exact colAt_of_ext hext h1_p2)
      obtain ⟨h2_p2, hd2_p2, hinfo_emp3⟩ := leftBorder_r1_r3_some_info h hlb_p2
        (by rw [hjP2]; exact h1_p2) (by rw [hjP2]; exact h3_p2)
      obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndP1 _)
        (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
      by_cases h3_emp : vB.2.val + 3 < n ∧ ColEmpty c ((vB.2 : ℤ) + 3)
      · -- Case 2α'6: newSpecs = [spL, spD]
        obtain ⟨h0_p2, hd0_p2⟩ := hinfo_emp3 (by simpa [hjP2, add_assoc] using h3_emp.2)
        have hvL : spL.Valid c₂ (cleanDocs c₂ docs) :=
          mk_valid_L hext h2le hjP1 hr3 haB_ne hc''_aB h0 h2 h1 hsc.1.2.2
            h1_m2 h3_m2 h0_m2 h2_m2 (fun hd ↦ hd1 (isDoctor_cleanDocs_imp hd))
            (fun hd ↦ hd0_m2 (isDoctor_cleanDocs_imp hd))
            (fun hd ↦ hd2_m2 (isDoctor_cleanDocs_imp hd))
        have hcol_ne : ∀ r (k : ℤ), k ≠ (vB.2 : ℤ) → k ≠ (jP1 : ℤ) → colAt c₂ r k = colAt c r k :=
          fun r k h1' h2' ↦ by
            dsimp only [c₂]
            rw [colAt_update_ne_col _ _ _ _ h2', colAt_update_ne_col _ _ _ _ h1']
        have hvD : spD.Valid c₂ (cleanDocs c₂ docs) := by
          rw [SpecialConfig.valid_D_iff rfl]; dsimp only [spD]
          refine ⟨h3_emp.1, a, c'', hc''_a.symm, colAt_of_ext hext h0, colAt_of_ext hext h2,
            by rw [← hjP1, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
            by rw [← hjP1, colAt_fin]; simp [c₂],
            by rw [← hjP1, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
            by rw [← hjP1, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
            (hcol_ne _ _ (by omega) (by omega)).trans (by rwa [← hjP2]),
            colAt_of_ext hext h1_p2,
            (hcol_ne _ _ (by omega) (by omega)).trans (by rwa [← hjP2]),
            colAt_of_ext hext h3_p2,
            fun r ↦ (hcol_ne r _ (by omega) (by omega)).trans (h3_emp.2 r),
            fun hd ↦ hd0_p2 (isDoctor_cleanDocs_imp hd),
            fun hd ↦ hd2_p2 (isDoctor_cleanDocs_imp hd)⟩
        exact case2_step_single_right_nonborder h hB hA hnoSpec hnoDoc (hndP1 _) hsc hemp1 hjP1
          (cleanDocs c₂ docs) [spL, spD] hvd₀ hsound₀
          (fun sp hm ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                          rcases hm with rfl | rfl <;> assumption)
          (fun _ _ hq ↦ hq) (fun _ hv ↦ Or.inl hv)
          (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
          (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inl rfl)))
            (Or.inl (isSafe_update_self _ _ _))
            (Or.inr (Or.inr ⟨spD, by simp, by simp [spD, SpecialConfig.sickCoord_of_D, hjP1]⟩))
            (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inr rfl))))
          (fun hrb ↦ False.elim (hne_p1₂ (by rw [hjP1]; exact hrb.2.2.1)))
          (fun _ ↦ ⟨Or.inl (halpha_of_docs _ _ _ rfl hext
            (fun _ hd ↦ isDoctor_cleanDocs_imp hd)), ⟨spL, by simp, SpecialKind.isLambda_L, rfl⟩⟩)
          (fun hrb ↦ False.elim (hne_p2₂ (by simpa [show (jP1 : ℤ) + 1 = (jP2 : ℤ) by omega]
            using hrb.2.2.1)))
          (fun hlb ↦ hne_j₂ (by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hlb.2.2))
      · -- Case 2α'5: patient (r2, jP1) gets doctors ((r3, jP1), (r2, jP2)); newSpecs = [spL]
        have hne_p1_p2 : jP1 ≠ jP2 := fun heq ↦ by have := congrArg Fin.val heq; omega
        have hne_j_p2 : jP2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
        obtain ⟨docs₁, hvd₁, hsound₁, hmono₀, hdoc_sub, hp_ok⟩ :=
          add_patient_clean hvd₀ hsound₀ (p := (flipRow hf 2, jP1))
            (d₁ := (flipRow hf 3, jP1)) (d₂ := (flipRow hf 2, jP2))
            (Or.inl hne_p1₂) (hdocP1 _) (fun heq ↦ hne_p1_p2 (Prod.mk.inj heq).2)
            (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jP1)
            (adj_horiz_of_diff_one (Or.inl (by omega)) (flipRow hf 2))
            (update2_nextCol_none hemp1 hne_p1 (by decide))
            (by rw [Function.update_of_ne (fun h' ↦ hne_p1_p2 (Prod.mk.inj h').2.symm),
                  Function.update_of_ne (fun h' ↦ hne_j_p2 (Prod.mk.inj h').2), ← colAt_fin c]
                exact h2_p2)
            (isSafeVertex_of_flip_row _ hf jP1 (Or.inr rfl))
            (isSafeVertex_of_flip_vert_two (by rw [hjP2]; exact colAt_of_ext hext h1_p2)
              (by rw [hjP2]; exact colAt_of_ext hext h3_p2))
            (fun hd ↦ hndP1 _ (isDoctor_cleanDocs_imp hd))
            (fun hd ↦ hd2_p2 (isDoctor_cleanDocs_imp hd))
        have hnd_other : ∀ (r : Fin 4) (k : Fin n), k ≠ jP1 → k ≠ jP2 →
            IsDoctor docs₁ (r, k) → IsDoctor docs (r, k) := fun r k h1' h2' hd ↦
          (hdoc_sub _ hd).elim isDoctor_cleanDocs_imp fun heq ↦
            False.elim (heq.elim (fun e1 ↦ h1' (Prod.mk.inj e1).2)
              (fun e2 ↦ h2' (Prod.mk.inj e2).2))
        have hvL : spL.Valid c₂ docs₁ :=
          mk_valid_L hext h2le hjP1 hr3 haB_ne hc''_aB h0 h2 h1 hsc.1.2.2
            h1_m2 h3_m2 h0_m2 h2_m2
            (fun hd ↦ hd1 (hnd_other _ _ hne_p1.symm hne_j_p2.symm hd))
            (fun hd ↦ hd0_m2 (hnd_other _ _
              (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
              (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) hd))
            (fun hd ↦ hd2_m2 (hnd_other _ _
              (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
              (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) hd))
        have hnew_int : ∀ v, IsDoctor docs₁ v → IsDoctor (cleanDocs c₂ docs) v ∨
            (¬ ColEmpty c₂ ((v.2 : ℤ) - 1) ∧
              (v.2.val + 1 = n ∨ ¬ ColEmpty c₂ ((v.2 : ℤ) + 1))) := by
          intro v hv
          rcases hdoc_sub v hv with h0' | rfl | rfl
          · exact Or.inl h0'
          · exact Or.inr ⟨by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hne_j₂,
              Or.inr (by simpa [show (jP1 : ℤ) + 1 = (jP2 : ℤ) by omega] using hne_p2₂)⟩
          · refine Or.inr ⟨by simpa [show (jP2 : ℤ) - 1 = (jP1 : ℤ) by omega] using hne_p1₂, ?_⟩
            by_cases hlt3 : vB.2.val + 3 < n
            · refine Or.inr (case2_not_colEmpty_of_ext hext fun hemp3 ↦ h3_emp ⟨hlt3, ?_⟩)
              simpa [hjP2, add_assoc] using hemp3
            · exact Or.inl (by dsimp [jP2]; omega)
        exact case2_step_single_right_nonborder h hB hA hnoSpec hnoDoc (hndP1 _) hsc hemp1 hjP1
          docs₁ [spL] hvd₁ hsound₁
          (fun sp hm ↦ by simp only [List.mem_singleton] at hm; exact hm ▸ hvL)
          hmono₀ hnew_int
          (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
          (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inl rfl)))
            (Or.inl (isSafe_update_self _ _ _)) (hp_ok.imp id Or.inl)
            (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inr rfl))))
          (fun hrb ↦ False.elim (hne_p1₂ (by rw [hjP1]; exact hrb.2.2.1)))
          (fun _ ↦ ⟨Or.inl (halpha_of_docs _ _ _ rfl hext
            (fun r hd ↦ hnd_other r vB.2 hne_p1.symm hne_j_p2.symm hd)),
            ⟨spL, by simp, SpecialKind.isLambda_L, rfl⟩⟩)
          (fun hrb ↦ False.elim (hne_p2₂ (by simpa [show (jP1 : ℤ) + 1 = (jP2 : ℤ) by omega]
            using hrb.2.2.1)))
          (fun hlb ↦ hne_j₂ (by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hlb.2.2))
    · -- Case 2α'4: (r3, j + 2) ≠ some a; Alice colors (r3, j + 1) with a; newSpecs = [spLP]
      have h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some aB := by
        rw [colAt_fin, show (flipRow hf 3, vB.2) = vB from Prod.ext hr3.symm rfl,
          Function.update_self]
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 3, jP1) a :=
        isLegal_stepCol (isRight := true) hemp1 (by simpa [stepDir_true] using hjP1)
          (by rw [h3_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq))
          (by rwa [show (vB.2 : ℤ) + 2 * stepDir true = (vB.2 : ℤ) + 2 by simp])
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, jP1) (some a)
      obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
      have hne_j₂ : ¬ ColEmpty c₂ vB.2 := case2_not_colEmpty_of_ext hext hsc.1.not_colEmpty
      have hne_p1₂ : ¬ ColEmpty c₂ jP1 :=
        not_colEmpty_of_colAt_eq_some (r := flipRow hf 3) (a := a) (by rw [colAt_fin]; simp [c₂])
      have hne_p2₂ : ¬ ColEmpty c₂ jP2 :=
        not_colEmpty_of_colAt_eq_some (by rw [hjP2]; exact colAt_of_ext hext h1_p2)
      have hs2_p1 : IsSafeVertex c₂ (flipRow hf 2, jP1) :=
        isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 3) (s := -1)
          (by rw [pathGraph_adj]; decide) (Or.inr rfl)
          (by rw [colAt_fin]; simp [c₂])
          (by rw [← sub_eq_add_neg, show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega]
              exact colAt_of_ext hext h2)
      have hns1_p1 : ¬ IsSafeVertex c₂ (flipRow hf 1, jP1) := by
        refine not_isSafeVertex_of_one_colored (by cases hf <;> decide) (by dsimp [jP1]; omega)
          (by dsimp [jP1]; omega) (update2_nextCol_none hemp1 hne_p1 (by decide))
          ⟨(flipRow hf 1, jP2), fun ⟨ru, ju⟩ hadj hne_u ↦ ?_⟩
        rcases boxProd_adj.mp hadj with ⟨hr_adj, hcol⟩ | ⟨hj_adj, hrow⟩
        · dsimp at hcol; subst hcol
          have hru : ru = flipRow hf 0 ∨ ru = flipRow hf 2 := by
            rw [← flipRow_flipRow hf ru]
            have := (flipRow_adj_iff hf 1 (flipRow hf ru)).mp (by simpa using hr_adj)
            generalize flipRow hf ru = m at this ⊢
            fin_cases m <;> simp [pathGraph_adj] at this ⊢
          rcases hru with rfl | rfl
          · exact update2_nextCol_none hemp1 hne_p1 (by decide)
          · exact update2_nextCol_none hemp1 hne_p1 (by decide)
        · dsimp at hrow; subst hrow
          rcases pathGraph_adj.mp hj_adj with hlt | hgt
          · exact False.elim (hne_u (Prod.ext rfl (Fin.ext (by dsimp [jP1, jP2] at hlt ⊢; omega))))
          · have hju : ju = vB.2 := Fin.ext (by dsimp [jP1] at hgt; omega)
            subst hju; dsimp only [c₂]
            rw [Function.update_of_ne (fun h' ↦ hne_p1 (Prod.mk.inj h').2.symm),
              Function.update_of_ne (fun h' ↦ flipRow_ne hf (by decide)
                ((Prod.mk.inj h').1.trans hr3)), ← colAt_fin c]
            exact h1
      obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndP1 _)
        (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
      let docs₁ := Function.update (cleanDocs c₂ docs) (flipRow hf 1, jP1)
        (some ((flipRow hf 0, jP1), (flipRow hf 2, jP1)))
      have hvd₁ : ValidDoctorMap c₂ docs₁ :=
        validDoctorMap_update_some hvd₀ hns1_p1
          (fun heq ↦ flipRow_ne hf (by decide) (Prod.mk.inj heq).1)
          (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jP1)
          (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jP1)
          (update2_nextCol_none hemp1 hne_p1 (by decide))
          (update2_nextCol_none hemp1 hne_p1 (by decide))
          (isSafeVertex_of_flip_row _ hf jP1 (Or.inl rfl)) hs2_p1
          (fun h' ↦ hndP1 _ (isDoctor_cleanDocs_imp (isDoctor_update_none_imp h')))
          (fun h' ↦ hndP1 _ (isDoctor_cleanDocs_imp (isDoctor_update_none_imp h')))
      have hsound₁ : ∀ v, IsSoundVertex docs₁ v → InBlock c₂ v.2 := fun v hv ↦ by
        by_cases hvp : v = (flipRow hf 1, jP1)
        · exact hvp ▸ Or.inl hne_p1₂
        · dsimp only [docs₁] at hv; rw [isSoundVertex_iff, Function.update_of_ne hvp] at hv
          exact hsound₀ v hv
      have hmono₀ : ∀ q x, cleanDocs c₂ docs q = some x → docs₁ q = some x := fun q ⟨x₁, x₂⟩ hq ↦ by
        have hqp : q ≠ (flipRow hf 1, jP1) := fun heq ↦ by
          subst heq; have := ((cleanDocs_eq_some_iff c₂ docs _ x₁ x₂).mp hq).2
          rw [hdocP1] at this; cases this
        dsimp only [docs₁]; rwa [Function.update_of_ne hqp]
      have hdoc_sub : ∀ v, IsDoctor docs₁ v → IsDoctor (cleanDocs c₂ docs) v ∨
          v = (flipRow hf 0, jP1) ∨ v = (flipRow hf 2, jP1) := by
        rintro v ⟨q, x₁, x₂, hq, hv⟩
        by_cases hqp : q = (flipRow hf 1, jP1)
        · subst hqp; simp only [docs₁, Function.update_self, Option.some.injEq,
            Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, rfl⟩; exact Or.inr hv
        · dsimp only [docs₁] at hq; rw [Function.update_of_ne hqp] at hq
          exact Or.inl ⟨q, x₁, x₂, hq, hv⟩
      have hnd_other : ∀ (r : Fin 4) (k : Fin n), k ≠ jP1 →
          IsDoctor docs₁ (r, k) → IsDoctor docs (r, k) := fun r k hk hd ↦
        (hdoc_sub _ hd).elim isDoctor_cleanDocs_imp fun heq ↦
          False.elim (heq.elim (fun e1 ↦ hk (Prod.mk.inj e1).2) (fun e2 ↦ hk (Prod.mk.inj e2).2))
      have hcol_ne : ∀ r (k : ℤ), k ≠ (vB.2 : ℤ) → k ≠ (jP1 : ℤ) → colAt c₂ r k = colAt c r k :=
        fun r k h1' h2' ↦ by
          dsimp only [c₂]
          rw [colAt_update_ne_col _ _ _ _ h2', colAt_update_ne_col _ _ _ _ h1']
      have hvLP : spLP.Valid c₂ docs₁ := by
        rw [SpecialConfig.valid_LP_iff rfl]; dsimp only [spLP]
        refine ⟨⟨h2le, h2lt⟩, a, aB, haB_ne.symm, colAt_of_ext hext h0, colAt_of_ext hext h2,
          ?_, ?_, fun r ↦ (hcol_ne r _ (by omega) (by omega)).trans (hsc.1.2.2 r),
          colAt_of_ext hext h1_m2, colAt_of_ext hext h3_m2,
          fun hd ↦ hd1 (hnd_other _ _ hne_p1.symm hd),
          fun hd ↦ hd0_m2 (hnd_other _ _ (fun e ↦ by
            have := congrArg Fin.val e; dsimp at this; omega) hd),
          fun hd ↦ hd2_m2 (hnd_other _ _ (fun e ↦ by
            have := congrArg Fin.val e; dsimp at this; omega) hd),
          (hcol_ne _ _ (by omega) (by omega)).trans h0_m2,
          (hcol_ne _ _ (by omega) (by omega)).trans h2_m2,
          by rw [← hjP1, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
          by rw [← hjP1, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
          by rw [← hjP1, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
          by rw [← hjP1, colAt_fin]; simp [c₂],
          (leftBorder_r1_some_safe_r2 h hlb_p2 (by rw [hjP2]; exact h1_p2)).mono hc₂ hext,
          Or.inl (by simp [docs₁, jP1])⟩
        · dsimp only [c₂]
          rw [colAt_update_ne_col _ _ _ _ (by dsimp only; omega), colAt_fin,
            show (flipRow hf 3, vB.2) = vB from Prod.ext hr3.symm rfl, Function.update_self]
        · dsimp only [c₂]
          rw [colAt_update_ne_col _ _ _ _ (by dsimp only; omega),
            colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide))]
          exact h1
      have hnew_int : ∀ v, IsDoctor docs₁ v → IsDoctor (cleanDocs c₂ docs) v ∨
          (¬ ColEmpty c₂ ((v.2 : ℤ) - 1) ∧ (v.2.val + 1 = n ∨ ¬ ColEmpty c₂ ((v.2 : ℤ) + 1))) := by
        intro v hv
        rcases hdoc_sub v hv with h0' | rfl | rfl
        · exact Or.inl h0'
        · exact Or.inr ⟨by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hne_j₂,
            Or.inr (by simpa [show (jP1 : ℤ) + 1 = (jP2 : ℤ) by omega] using hne_p2₂)⟩
        · exact Or.inr ⟨by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hne_j₂,
            Or.inr (by simpa [show (jP1 : ℤ) + 1 = (jP2 : ℤ) by omega] using hne_p2₂)⟩
      exact case2_step_single_right_nonborder h hB hA hnoSpec hnoDoc (hndP1 _) hsc hemp1 hjP1
        docs₁ [spLP] hvd₁ hsound₁
        (fun sp hm ↦ by simp only [List.mem_singleton] at hm; exact hm ▸ hvLP)
        hmono₀ hnew_int
        (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
        (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inl rfl)))
          (Or.inr (Or.inl (by simp [docs₁]))) (Or.inl hs2_p1)
          (Or.inl (isSafe_update_self _ _ _)))
        (fun hrb ↦ False.elim (hne_p1₂ (by rw [hjP1]; exact hrb.2.2.1)))
        (fun _ ↦ ⟨Or.inl (halpha_of_docs _ _ _ rfl hext
            (fun r hd ↦ hnd_other r vB.2 hne_p1.symm hd)),
          ⟨spLP, by simp, SpecialKind.isLambda_LP, rfl⟩⟩)
        (fun hrb ↦ False.elim (hne_p2₂ (by simpa [show (jP1 : ℤ) + 1 = (jP2 : ℤ) by omega]
          using hrb.2.2.1)))
        (fun hlb ↦ hne_j₂ (by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hlb.2.2))
  · -- Case 2α'3: (r1, j + 2) ≠ some a; Alice colors (r1, j + 1) with a; newSpecs = [spL]
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, jP1) a :=
      isLegal_stepCol (isRight := true) hemp1 (by simpa [stepDir_true] using hjP1)
        (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne hf (by decide)),
              h1]; simp)
        (by rwa [show (vB.2 : ℤ) + 2 * stepDir true = (vB.2 : ℤ) + 2 by simp])
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, jP1) (some a)
    obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
    have hne_j₂ : ¬ ColEmpty c₂ vB.2 := case2_not_colEmpty_of_ext hext hsc.1.not_colEmpty
    have hne_p1₂ : ¬ ColEmpty c₂ jP1 :=
      not_colEmpty_of_colAt_eq_some (r := flipRow hf 1) (a := a) (by rw [colAt_fin]; simp [c₂])
    obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndP1 _)
      (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
    have hvL : spL.Valid c₂ (cleanDocs c₂ docs) :=
      mk_valid_L hext h2le hjP1 hr3 haB_ne haB_ne.symm h0 h2 h1 hsc.1.2.2
        h1_m2 h3_m2 h0_m2 h2_m2 (fun hd ↦ hd1 (isDoctor_cleanDocs_imp hd))
        (fun hd ↦ hd0_m2 (isDoctor_cleanDocs_imp hd))
        (fun hd ↦ hd2_m2 (isDoctor_cleanDocs_imp hd))
    have hbeta_p1 : IsBetaBorder c₂ jP1 true :=
      ⟨!hf, a, by rw [flipRow_not_two, colAt_fin]; simp [c₂],
        by rw [flipRow_not_one, colAt_fin]; exact update2_nextCol_none hemp1 hne_p1 (by decide),
        Or.inl (by rw [flipRow_not_one, stepDir_true, show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega]
                   exact colAt_of_ext hext h2)⟩
    exact case2_step_single_right_nonborder h hB hA hnoSpec hnoDoc (hndP1 _) hsc hemp1 hjP1
      (cleanDocs c₂ docs) [spL] hvd₀ hsound₀
      (fun sp hm ↦ by simp only [List.mem_singleton] at hm; exact hm ▸ hvL)
      (fun _ _ hq ↦ hq) (fun _ hv ↦ Or.inl hv)
      (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
      (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inl rfl)))
        (Or.inl (isSafe_update_self _ _ _))
        (Or.inl (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 1) (s := -1)
          (by rw [pathGraph_adj]; decide) (Or.inr rfl)
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [← sub_eq_add_neg, show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega]
              exact colAt_of_ext hext h2)))
        (Or.inl (isSafeVertex_of_flip_row _ hf jP1 (Or.inr rfl))))
      (fun hrb ↦ False.elim (hne_p1₂ (by rw [hjP1]; exact hrb.2.2.1)))
      (fun _ ↦ ⟨Or.inl (halpha_of_docs _ _ _ rfl hext (fun _ hd ↦ isDoctor_cleanDocs_imp hd)),
        ⟨spL, by simp, SpecialKind.isLambda_L, rfl⟩⟩)
      (fun _ ↦ Or.inr (Or.inl hbeta_p1))
      (fun hlb ↦ hne_j₂ (by simpa [show (jP1 : ℤ) - 1 = (vB.2 : ℤ) by omega] using hlb.2.2))

end PartB

/-! ### 4. Case $2\alpha'$ and Unified Case 2 Dispatcher -/

section Main

/-- **Case $2\alpha'$** (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceX2`): when Bob
colors a vertex of a non-free single-column block in configuration $\alpha$, Alice restores
`ValidGridState` via subcases $2\alpha' 0$–$2\alpha' 6$ (including the rightmost-column boundary
and adjacent $\Delta$-configuration overlap). -/
theorem step_case2_alphaPrime {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hsc : IsSingleColBlock c vB.2)
    (hnfree : ¬ IsFreeBorder c vB.2 false) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩ := h.isSingleColBlock_alpha hsc
  have h2le : 2 ≤ vB.2.val := h.two_le_of_isLeftBorder hsc.1
  let jM1 : Fin n := ⟨vB.2.val - 1, by omega⟩
  let jM2 : Fin n := ⟨vB.2.val - 2, by omega⟩
  have hjM1 : (jM1 : ℤ) = (vB.2 : ℤ) - 1 := by dsimp [jM1]; omega
  have hjM2 : (jM2 : ℤ) = (vB.2 : ℤ) - 2 := by dsimp [jM2]; omega
  have hemp : ColEmpty c jM1 := by rw [hjM1]; exact hsc.1.2.2
  have hne1 : jM1 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update c vB (some aB)) := h.proper.update_of_isLegalColorMove hB
  have hvB_row : vB.1 = flipRow hf 1 ∨ vB.1 = flipRow hf 3 := by
    have hn0 : vB.1 ≠ flipRow hf 0 := fun hr ↦ by
      have : c (flipRow hf 0, vB.2) = none := by rw [← hr]; exact hB.1
      rw [← colAt_fin c, h0] at this; cases this
    have hn2 : vB.1 ≠ flipRow hf 2 := fun hr ↦ by
      have : c (flipRow hf 2, vB.2) = none := by rw [← hr]; exact hB.1
      rw [← colAt_fin c, h2] at this; cases this
    rw [← flipRow_flipRow hf vB.1] at hn0 hn2 ⊢
    generalize flipRow hf vB.1 = k at hn0 hn2 ⊢
    fin_cases k
    · exact False.elim (hn0 rfl)
    · exact Or.inl rfl
    · exact False.elim (hn2 rfl)
    · exact Or.inr rfl
  have hndB : ¬ IsDoctor docs vB := by
    rcases hvB_row with hr | hr
    · rwa [show vB = (flipRow hf 1, vB.2) from Prod.ext hr rfl]
    · rwa [show vB = (flipRow hf 3, vB.2) from Prod.ext hr rfl]
  have haB_ne : aB ≠ a := fun heq ↦ by
    subst heq
    have hadj : (pathGraph 4 □ pathGraph n).Adj vB (flipRow hf 2, vB.2) := by
      rcases hvB_row with hr | hr
      · rw [show vB = (flipRow hf 1, vB.2) from Prod.ext hr rfl]
        exact adj_flip_vert hf (by rw [pathGraph_adj]; decide) vB.2
      · rw [show vB = (flipRow hf 3, vB.2) from Prod.ext hr rfl]
        exact adj_flip_vert hf (by rw [pathGraph_adj]; decide) vB.2
    exact hB.2 (flipRow hf 2, vB.2) hadj (by rw [← colAt_fin c]; exact h2)
  have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a :=
    colAt_of_ext (fun u b hu ↦ by
      rw [Function.update_of_ne (fun heq ↦ by subst heq; rw [hB.1] at hu; cases hu), hu]) h2
  by_cases h1_m2 : colAt c (flipRow hf 1) ((vB.2 : ℤ) - 2) = some a
  · rcases hvB_row with hr1 | hr3
    · -- Case 2α'0b: Bob colored (r1, j) with aB (mirror of Case 2α3)
      have h1_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 1) vB.2 = some aB := by
        rw [colAt_fin, show (flipRow hf 1, vB.2) = vB from Prod.ext hr1.symm rfl,
          Function.update_self]
      by_cases h2_m2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - 2) = some aB
      · -- Color (r3, j - 1) with aB
        have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
            (Function.update c vB (some aB)) (flipRow hf 3, jM1) aB :=
          isLegal_stepCol (isRight := false) hemp
            (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
            (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr1]; exact flipRow_ne hf (by decide)),
                  h3]; simp)
            (by rw [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega]
                exact colAt_adj_vert_ne h.proper
                  ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)) h2_m2)
        obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
        have hs2 := isSafeVertex_of_flip_corner
          (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, jM1) (some aB))
          (a := aB) (r₁ := 2) (r₂ := 3) (s := -1)
          (by rw [pathGraph_adj]; decide) (Or.inr rfl)
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [← sub_eq_add_neg, show (jM1 : ℤ) - 1 = (vB.2 : ℤ) - 2 by omega]
              exact colAt_of_ext hext h2_m2)
        exact single_left_top_patient h hB hA hnoSpec hnoDoc hsc hnfree hjM1 h0 h2 h1 h3 hd1 hd3
          hndB hs2
      · -- Color (r2, j - 1) with aB
        have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
            (Function.update c vB (some aB)) (flipRow hf 2, jM1) aB :=
          isLegal_stepCol (isRight := false) hemp
            (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
            (by rw [h2_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq).symm)
            (by rwa [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega])
        have h1_c2 : colAt (Function.update (Function.update c vB (some aB))
            (flipRow hf 2, jM1) (some aB)) (flipRow hf 1) vB.2 = some aB := by
          rw [colAt_update_ne_col _ _ _ _ (by dsimp only; omega)]; exact h1_c1
        exact single_left_clean h hB hA hnoSpec hnoDoc hsc hnfree hjM1 h0 h2 h1 h3 hd1 hd3 hndB
          (forall_row_flip hf (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl))
            (isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 2) (s := 1)
              (by rw [pathGraph_adj]; decide) (Or.inl rfl)
              (by rw [colAt_fin]; exact Function.update_self _ _ _)
              (by rw [show (jM1 : ℤ) + 1 = (vB.2 : ℤ) by omega]; exact h1_c2))
            (isSafe_update_self _ _ _) (isSafeVertex_of_flip_row _ hf jM1 (Or.inr rfl)))
    · -- Bob colored (r3, j) with aB
      by_cases h3_m2 : colAt c (flipRow hf 3) ((vB.2 : ℤ) - 2) = some a
      · cases h2_m2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - 2) with
        | some c'' =>
          -- Case 2α'1b: color (r1, j - 1) with c'' (making both (r1, j - 1) and (r2, j - 1) safe)
          have hc''_ne : c'' ≠ a := fun heq ↦ by
            subst heq
            exact colAt_adj_vert_ne h.proper
              ((flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide)) h1_m2 h2_m2
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 1, jM1) c'' :=
            isLegal_stepCol (isRight := false) hemp
              (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
              (by rw [colAt_update_ne_row _ _ _ _
                    (by rw [hr3]; exact flipRow_ne hf (by decide)), h1]; simp)
              (by rw [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega, h1_m2]
                  exact fun heq ↦ hc''_ne (Option.some.inj heq).symm)
          obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
          exact single_left_clean h hB hA hnoSpec hnoDoc hsc hnfree hjM1 h0 h2 h1 h3 hd1 hd3 hndB
            (forall_row_flip hf (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl))
              (isSafe_update_self _ _ _)
              (isSafeVertex_of_flip_corner (a := c'') (r₁ := 2) (r₂ := 1) (s := -1)
                (by rw [pathGraph_adj]; decide) (Or.inr rfl)
                (by rw [colAt_fin]; exact Function.update_self _ _ _)
                (by rw [← sub_eq_add_neg, show (jM1 : ℤ) - 1 = (vB.2 : ℤ) - 2 by omega]
                    exact colAt_of_ext hext h2_m2))
              (isSafeVertex_of_flip_row _ hf jM1 (Or.inr rfl)))
        | none =>
          -- (r2, j - 2) = none; split on Case 2α'2 vs (j - 3 empty or .D at j - 4)
          by_cases hcase2 :
              (vB.2.val = 2 ∨ ¬ ColEmpty c ((vB.2 : ℤ) - 3)) ∧
              (∀ sp ∈ specials, sp.kind = .D → (sp.col : ℤ) + 2 ≠ (vB.2 : ℤ) - 2)
          · exact alphaPrime_case2 h hB hnoSpec hnoDoc hsc hnfree hjM1 hjM2 hr3 haB_ne
              h0 h2 h1 hd1 hd3 h1_m2 h3_m2 h2_m2 hcase2.1 hcase2.2
          · rcases singleCol_right_dichotomy hsc with hlast | ⟨h2lt, hemp_p1, hnb_p1⟩
            · exact alphaPrime_boundary_last h hB hnoSpec hnoDoc hsc hnfree hlast hjM1 hr3 haB_ne
                h0 h2 h1 hd1 hd3 h2_m2
            · -- Extract (r0, j - 2) = none and doctor non-membership at j - 2 for Part B
              have hm2_info : colAt c (flipRow hf 0) ((vB.2 : ℤ) - 2) = none ∧
                  ¬ IsDoctor docs (flipRow hf 0, jM2) ∧ ¬ IsDoctor docs (flipRow hf 2, jM2) := by
                by_cases hnlb : vB.2.val = 2 ∨ ¬ ColEmpty c ((vB.2 : ℤ) - 3)
                · have hexD : ∃ sp ∈ specials, sp.kind = .D ∧
                      (sp.col : ℤ) + 2 = (vB.2 : ℤ) - 2 := by
                    by_contra hnoD; push Not at hnoD; exact hcase2 ⟨hnlb, hnoD⟩
                  obtain ⟨sp, hm, hk, hcol⟩ := hexD
                  obtain ⟨hbD, _, _, _, _, _, _, _, _, _, h02, h12, h22, _, _, hd0D, hd2D⟩ :=
                    (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
                  have hsf : sp.hflip = hf := by
                    by_contra hne_f
                    have hfeq : sp.hflip = !hf := by cases hf <;> cases sp.hflip <;> simp_all
                    rw [hfeq, flipRow_not_two, hcol, h1_m2] at h22; cases h22
                  subst hsf
                  have hjM2_eq : (⟨sp.col + 2, by omega⟩ : Fin n) = jM2 :=
                    Fin.ext (by dsimp [jM2]; omega)
                  exact ⟨by rwa [hcol] at h02, by rwa [hjM2_eq] at hd0D, by rwa [hjM2_eq] at hd2D⟩
                · push Not at hnlb
                  have hlb_m2 : IsLeftBorder c jM2 :=
                    ⟨Or.inl (not_colEmpty_of_colAt_eq_some (by rw [hjM2]; exact h1_m2)),
                      by dsimp [jM2]; omega,
                      by rw [show (jM2 : ℤ) - 1 = (vB.2 : ℤ) - 3 by omega]; exact hnlb.2⟩
                  obtain ⟨_, hd2m, h0info⟩ := leftBorder_r1_r3_some_info h hlb_m2
                    (by rw [hjM2]; exact h1_m2) (by rw [hjM2]; exact h3_m2)
                  obtain ⟨h0m, hd0m⟩ := h0info (by rwa [show (jM2 : ℤ) + 1 = (jM1 : ℤ) by omega])
                  exact ⟨by rwa [← hjM2], hd0m, hd2m⟩
              exact alphaPrime_right h hB hnoSpec hnoDoc hsc h2lt hemp_p1 hnb_p1 hr3 haB_ne
                h0 h2 h1 hd1 hd3 h1_m2 h3_m2 hm2_info.1 h2_m2 hm2_info.2.1 hm2_info.2.2
      · -- Case 2α'1a: (r3, j - 2) ≠ some a; Alice colors (r3, j - 1) with a
        have h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some aB := by
          rw [colAt_fin, show (flipRow hf 3, vB.2) = vB from Prod.ext hr3.symm rfl,
            Function.update_self]
        have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
            (Function.update c vB (some aB)) (flipRow hf 3, jM1) a :=
          isLegal_stepCol (isRight := false) hemp
            (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
            (by rw [h3_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq))
            (by rwa [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega])
        obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
        have hs2 := isSafeVertex_of_flip_corner
          (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, jM1) (some a))
          (a := a) (r₁ := 2) (r₂ := 3) (s := 1)
          (by rw [pathGraph_adj]; decide) (Or.inl rfl)
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [show (jM1 : ℤ) + 1 = (vB.2 : ℤ) by omega]; exact colAt_of_ext hext h2)
        exact single_left_top_patient h hB hA hnoSpec hnoDoc hsc hnfree hjM1 h0 h2 h1 h3 hd1 hd3
          hndB hs2
  · -- Case 2α'0a: (r1, j - 2) ≠ some a; Alice colors (r1, j - 1) with a
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, jM1) a :=
      isLegal_stepCol (isRight := false) hemp
        (by simpa [stepDir_false, sub_eq_add_neg] using hjM1)
        (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)) h2_c1)
        (by rwa [show (vB.2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 2 by simp; omega])
    obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
    exact single_left_clean h hB hA hnoSpec hnoDoc hsc hnfree hjM1 h0 h2 h1 h3 hd1 hd3 hndB
      (forall_row_flip hf (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl))
        (isSafe_update_self _ _ _)
        (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 1) (s := 1)
          (by rw [pathGraph_adj]; decide) (Or.inl rfl)
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [show (jM1 : ℤ) + 1 = (vB.2 : ℤ) by omega]; exact colAt_of_ext hext h2))
        (isSafeVertex_of_flip_row _ hf jM1 (Or.inr rfl)))

/-- **Case 2** (`arXiv:2412.17668v1`, Section 3): whenever Bob colors a vertex of a left or right
border column without triggering Case 1, Alice has a legal response restoring `ValidGridState`. -/
theorem step_case2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hborder : IsLeftBorder c vB.2 ∨ IsRightBorder c vB.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  by_cases hsc : IsSingleColBlock c vB.2
  · by_cases hfree : IsFreeBorder c vB.2 false
    · exact step_case2_free h hB hnoSpec hnoDoc ((isBorderInDir_false c vB.2).mpr hsc.1) hfree
        (Or.inl (h.isSingleColBlock_isAlphaBorder hsc))
    · exact step_case2_alphaPrime h hB hnoSpec hnoDoc hsc hfree
  · have hdir : ∃ isRight : Bool, IsBorderInDir c vB.2 isRight :=
      hborder.elim (fun hlb ↦ ⟨false, hlb⟩) (fun hrb ↦ ⟨true, hrb⟩)
    obtain ⟨isRight, hj⟩ := hdir
    rcases h.border_valid hj with halpha | hbeta | hgamma | hdelta | hpi
    · by_cases hfree : IsFreeBorder c vB.2 isRight
      · exact step_case2_free h hB hnoSpec hnoDoc hj hfree (Or.inl halpha)
      · exact step_case2_alpha h hB hnoSpec hnoDoc hj hfree hsc halpha
    · by_cases hfree : IsFreeBorder c vB.2 isRight
      · exact step_case2_free h hB hnoSpec hnoDoc hj hfree (Or.inr (Or.inl hbeta))
      · exact step_case2_beta h hB hnoSpec hnoDoc hj hfree hbeta
    · by_cases hfree : IsFreeBorder c vB.2 isRight
      · exact step_case2_free h hB hnoSpec hnoDoc hj hfree (Or.inr (Or.inr hgamma))
      · exact step_case2_gamma h hB hnoSpec hnoDoc hj hfree hgamma
    · exact step_case2_delta h hB hnoSpec hnoDoc hj hdelta
    · exfalso
      obtain ⟨hf, a, b, e, _, _, _, h0, h3, h2, h1, _, _⟩ := hpi
      have hv0 : c (vB.1, vB.2) = none := hB.1
      rw [← flipRow_flipRow hf vB.1] at hv0
      generalize flipRow hf vB.1 = k at hv0
      fin_cases k
      · change c (flipRow hf 0, vB.2) = none at hv0; rw [← colAt_fin c, h0] at hv0; cases hv0
      · change c (flipRow hf 1, vB.2) = none at hv0; rw [← colAt_fin c, h1] at hv0; cases hv0
      · change c (flipRow hf 2, vB.2) = none at hv0; rw [← colAt_fin c, h2] at hv0; cases hv0
      · change c (flipRow hf 3, vB.2) = none at hv0; rw [← colAt_fin c, h3] at hv0; cases hv0

end Main

end Papers.arxiv_2412_17668
