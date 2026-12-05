module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case2Infra

import Mathlib.Tactic.FinCases

/-!
# Case 2 Border Subcases ($2\delta$, $2\alpha\beta\gamma F$, $2\beta$, $2\gamma$)

Alice's winning response moves for Case 2 of the $4$-coloring game strategy on $P_4 \square P_n$
when Bob colors a vertex of a $\delta$-border, a free $\alpha/\beta/\gamma$-border, a non-free
$\beta$-border (including Case $2\beta 4$), or a non-free $\gamma$-border (`arXiv:2412.17668v1`,
Section 3). All proofs use standard Lean axioms.

## Main declarations

- `step_case2_delta`: Case $2\delta$ (subcases $2\delta 1$ and $2\delta 2$, Figure `fig:2S`).
- `step_case2_free`: Case $2\alpha\beta\gamma F$ (subcases $2\alpha F$, $2\beta F$, $2\gamma F1$,
  and $2\gamma F2$, Figure `fig:nextMoveAlice1`).
- `step_case2_beta`: Case $2\beta$ (subcases $2\beta 1$–$2\beta 4$, Figure `fig:nextMoveAliceXb`).
- `step_case2_gamma`: Case $2\gamma$ (subcases $2\gamma 1$–$2\gamma 3$,
  Figure `fig:nextMoveAliceXc`).

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in P_4 × P_n`), Case 2:
Cases $2\delta$, $2\alpha\beta\gamma F$, $2\beta$, and $2\gamma$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Private Geometry, Legality, and Transition Wrappers -/

section Helpers

private lemma forall_row_flip (hf : Bool) {P : Fin 4 → Prop}
    (h0 : P (flipRow hf 0)) (h1 : P (flipRow hf 1))
    (h2 : P (flipRow hf 2)) (h3 : P (flipRow hf 3)) (r : Fin 4) : P r := by
  rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma colAt_update_ne_col {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (val : Option (Fin 4)) (r : Fin 4) {k : ℤ} (hk : k ≠ (v.2 : ℤ)) :
    colAt (Function.update c v val) r k = colAt c r k := by
  rw [colAt_update]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hk h'.2)

private lemma colAt_update_ne_row {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (val : Option (Fin 4)) {r : Fin 4} (k : ℤ) (hr : r ≠ v.1) :
    colAt (Function.update c v val) r k = colAt c r k := by
  rw [colAt_update]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hr h'.1)

private lemma flipRow_ne_of_ne (hf : Bool) {r₁ r₂ : Fin 4} (h : r₁ ≠ r₂) :
    flipRow hf r₁ ≠ flipRow hf r₂ := fun heq ↦ h ((flipRow_inj hf).mp heq)

private lemma update2_nextCol_none {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf : Bool} {rA r : Fin 4} {j₁ : Fin n}
    (hemp : ColEmpty c j₁) (hne₁ : j₁ ≠ vB.2) (hr : r ≠ rA) :
    Function.update (Function.update c vB (some aB)) (flipRow hf rA, j₁) (some aA)
      (flipRow hf r, j₁) = none := by
  rw [Function.update_of_ne (fun h' ↦ hr ((flipRow_inj hf).mp (Prod.mk.inj h').1)),
    Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2), ← colAt_fin c]
  exact hemp _

private lemma colAt_update2_selfB {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {r : Fin 4}
    (hr : vB.1 = r) (hne : vA.2 ≠ vB.2) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) r vB.2 = some aB := by
  rw [colAt_fin, Function.update_of_ne (fun h' ↦ hne (Prod.mk.inj h').2.symm),
    show (r, vB.2) = vB from Prod.ext hr.symm rfl, Function.update_self]

private lemma isSafe_of_colAt_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {j : Fin n} {a : Fin 4} (h : colAt c r j = some a) :
    IsSafeVertex c (r, j) :=
  isSafeVertex_of_isSome (by rw [colAt_fin] at h; simp [h])

private lemma isSafe_update_self {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (a : Fin 4) :
    IsSafeVertex (Function.update c v (some a)) v :=
  isSafeVertex_of_isSome (by simp)

private lemma colEmpty_of_ext_imp {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u a, c₀ u = some a → c₂ u = some a) {k : ℤ}
    (h : ColEmpty c₂ k) : ColEmpty c₀ k := by
  by_contra hne
  exact case2_not_colEmpty_of_ext hext hne h

private lemma not_isSingleColBlock_of_isRight {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j : Fin n} (hj : IsBorderInDir c j true) : ¬ IsSingleColBlock c j := fun hsc ↦
  hj.2.2.2 ⟨hsc.1.2.1, hsc.1.2.2⟩

private lemma not_isSingleColBlock_of_prev_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j : Fin n} {isRight : Bool} {r : Fin 4} {a : Fin 4}
    (hj : IsBorderInDir c j isRight)
    (hprev : colAt c r ((j : ℤ) - stepDir isRight) = some a) : ¬ IsSingleColBlock c j := by
  cases isRight
  · intro hsc
    have hb := colAt_eq_some_imp_bounds hprev
    simp only [stepDir_false, sub_neg_eq_add] at hb hprev
    exact hsc.2 (by omega) (Or.inl (by
      simpa [Nat.cast_add, Nat.cast_one] using not_colEmpty_of_colAt_eq_some hprev))
  · exact not_isSingleColBlock_of_isRight hj

private lemma not_inBlock_nextCol {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j j₁ : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight)
    (hj₁ : (j₁ : ℤ) = (j : ℤ) + stepDir isRight) :
    ColEmpty c j₁ ∧ j₁ ≠ j ∧ ¬ InBlock c j₁ ∧
    (∀ r : Fin 4, ¬ IsDoctor docs (r, j₁)) ∧ (∀ r : Fin 4, docs (r, j₁) = none) := by
  obtain ⟨_, hb2, hemp1, _, _⟩ := h.border_step_bounds hj
  have hemp : ColEmpty c j₁ := by rwa [hj₁]
  have hne : j₁ ≠ j := fun heq ↦ by
    have := congrArg Fin.val heq
    rcases case2_stepDir_eq_one_or_neg_one isRight with hd | hd <;> omega
  have hnb : ¬ InBlock c j₁ := by
    rintro (h1 | ⟨hlast, _, _⟩)
    · exact h1 hemp
    · cases isRight <;> simp only [stepDir_true, stepDir_false] at hb2 hj₁ <;> omega
  refine ⟨hemp, hne, hnb, fun r ↦ h.not_isDoctor_of_not_inBlock hnb, fun r ↦ ?_⟩
  by_contra hne_d
  exact hnb (h.sound_inBlock (Option.isSome_iff_ne_none.mpr hne_d))

private lemma isLegal_nextCol {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf isRight : Bool} {rA : Fin 4} {j₁ : Fin n}
    (hemp : ColEmpty c j₁) (hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hprev : colAt (Function.update c vB (some aB)) (flipRow hf rA) vB.2 ≠ some aA)
    (hnext : colAt c (flipRow hf rA) ((vB.2 : ℤ) + 2 * stepDir isRight) ≠ some aA) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf rA, j₁) aA := by
  have hd := case2_stepDir_eq_one_or_neg_one isRight
  have hne1 : (j₁ : ℤ) ≠ (vB.2 : ℤ) := by rcases hd with h' | h' <;> omega
  have hne2 : (vB.2 : ℤ) + 2 * stepDir isRight ≠ (vB.2 : ℤ) := by
    rcases hd with h' | h' <;> omega
  rw [isLegalColorMove_grid_flip_iff hf isRight]
  refine ⟨?_, fun r' _ ↦ ?_, ?_, ?_⟩
  · rw [colAt_update_ne_col _ _ _ _ hne1]; exact hemp _
  · rw [colAt_update_ne_col _ _ _ _ hne1, hemp _]; simp
  · rwa [show (j₁ : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
  · rw [show (j₁ : ℤ) + stepDir isRight = (vB.2 : ℤ) + 2 * stepDir isRight by omega,
      colAt_update_ne_col _ _ _ _ hne2]
    exact hnext

private lemma not_borders_of_nextCol {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aA : Fin 4} {isRight : Bool}
    (hj : IsBorderInDir c vB.2 isRight)
    (hext : ∀ u a, c u = some a → c₂ u = some a)
    (hcA : c₂ vA = some aA)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight) :
    (¬ IsSingleColBlock c vB.2 → ¬ IsLeftBorder c₂ vB.2 ∧ ¬ IsRightBorder c₂ vB.2) ∧
    (¬ IsFreeBorder c vB.2 isRight → ¬ IsLeftBorder c₂ vA.2 ∧ ¬ IsRightBorder c₂ vA.2) := by
  have hA_ne : ¬ ColEmpty c₂ vA.2 := not_colEmpty_of_colAt_eq_some (by rw [colAt_fin]; exact hcA)
  have hB_ne : ¬ ColEmpty c₂ vB.2 := case2_not_colEmpty_of_ext hext hj.not_colEmpty
  constructor
  · intro hnsc
    cases isRight
    · refine ⟨fun hlb ↦ hA_ne (by
          simpa [show (vB.2 : ℤ) - 1 = (vA.2 : ℤ) by simp at hj₁; omega] using hlb.2.2),
        fun hrb ↦ hnsc ⟨hj, fun hlt hnb ↦ ?_⟩⟩
      have hemp₀ := colEmpty_of_ext_imp hext hrb.2.2.1
      rcases hnb with hne | ⟨hlast, _, _⟩
      · exact hne (by simpa [Nat.cast_add, Nat.cast_one] using hemp₀)
      · dsimp at hlast; have := hrb.2.1; omega
    · exact ⟨fun hlb ↦ hj.2.2.2 ⟨hlb.2.1, colEmpty_of_ext_imp hext hlb.2.2⟩,
        fun hrb ↦ hA_ne (by
          simpa [show (vB.2 : ℤ) + 1 = (vA.2 : ℤ) by simp at hj₁; omega] using hrb.2.2.1)⟩
  · intro hnfree
    have h2_ne : ¬ ColEmpty c₂ ((vB.2 : ℤ) + 2 * stepDir isRight) :=
      case2_not_colEmpty_of_ext hext ((h.border_step_bounds hj).2.2.2.1 hnfree)
    cases isRight
    · exact ⟨fun hlb ↦ h2_ne (by
          simpa [show (vA.2 : ℤ) - 1 = (vB.2 : ℤ) + 2 * stepDir false by simp at hj₁ ⊢; omega]
            using hlb.2.2),
        fun hrb ↦ hB_ne (by
          simpa [show (vA.2 : ℤ) + 1 = (vB.2 : ℤ) by simp at hj₁; omega] using hrb.2.2.1)⟩
    · exact ⟨fun hlb ↦ hB_ne (by
          simpa [show (vA.2 : ℤ) - 1 = (vB.2 : ℤ) by simp at hj₁; omega] using hlb.2.2),
        fun hrb ↦ h2_ne (by
          simpa [show (vA.2 : ℤ) + 1 = (vB.2 : ℤ) + 2 * stepDir true by simp at hj₁ ⊢; omega]
            using hrb.2.2.1)⟩

private lemma new_doc_col_ok {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA v : Fin 4 × Fin n} {aA : Fin 4} {isRight : Bool}
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hext : ∀ u a, c u = some a → c₂ u = some a)
    (hcA : c₂ vA = some aA)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hv : v.2 = vB.2 ∨ v.2 = vA.2) :
    (¬ IsLeftBorder c₂ v.2 ∧ ¬ IsRightBorder c₂ v.2) ∧
    (∀ sp ∈ specials, sp.kind = .D →
      (v.2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) + 2) ∧
    (∀ sp ∈ specials, sp.kind.IsLambda →
      (v.2 : ℤ) ≠ (sp.col : ℤ) ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) - 2) := by
  obtain ⟨hnbB, hnbA⟩ := not_borders_of_nextCol h hj hext hcA hj₁
  have hempA := (not_inBlock_nextCol h hj hj₁).1
  rcases hv with hvB | hvA
  · rw [hvB]
    refine ⟨hnbB hnsc, fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
    · have hnh := hnoSpec sp hm; rw [SpecialConfig.hitsCase1_D_iff hk] at hnh
      push Not at hnh; exact hnh
    · have hnh := hnoSpec sp hm
      cases hk : sp.kind <;> rw [hk] at hl
      · exact False.elim (SpecialKind.isLambda_D hl)
      · exact False.elim (SpecialKind.isLambda_DP hl)
      · exact False.elim (SpecialKind.isLambda_DP2 hl)
      · rw [SpecialConfig.hitsCase1_L_iff hk] at hnh; push Not at hnh
        exact ⟨hnh.1, fun heq ↦ hnsc (hnh.2.2 heq)⟩
      · rw [SpecialConfig.hitsCase1_L2_iff hk] at hnh; push Not at hnh
        exact ⟨hnh.1, fun heq ↦ hnsc (hnh.2.2 heq)⟩
      · rw [SpecialConfig.hitsCase1_LP_iff hk] at hnh; push Not at hnh
        exact ⟨hnh.2.1, fun heq ↦ hnsc (hnh.2.2.2 heq)⟩
      · rw [SpecialConfig.hitsCase1_LP2_iff hk] at hnh; push Not at hnh
        exact ⟨hnh.2.1, fun heq ↦ hnsc (hnh.2.2.2 heq)⟩
  · rw [hvA]
    refine ⟨hnbA hnfree, fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
    · have hvsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
      obtain ⟨_, _, _, _, _, _, _, h11, _, _, _, h12, _⟩ := hvsp
      exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h11 (heq ▸ hempA),
        fun heq ↦ not_colEmpty_of_colAt_eq_some h12 (heq ▸ hempA)⟩
    · have hvsp := h.validSpecials hm
      cases hk : sp.kind <;> rw [hk] at hl
      · exact False.elim (SpecialKind.isLambda_D hl)
      · exact False.elim (SpecialKind.isLambda_DP hl)
      · exact False.elim (SpecialKind.isLambda_DP2 hl)
      · rw [SpecialConfig.valid_L_iff hk] at hvsp
        obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
        exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hempA),
          fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hempA)⟩
      · rw [SpecialConfig.valid_L2_iff hk] at hvsp
        obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
        exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hempA),
          fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hempA)⟩
      · rw [SpecialConfig.valid_LP_iff hk] at hvsp
        obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
        exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hempA),
          fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hempA)⟩
      · rw [SpecialConfig.valid_LP2_iff hk] at hvsp
        obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
        exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hempA),
          fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hempA)⟩

private lemma case2_step_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hA_nd : ¬ IsDoctor docs vA)
    (hB_ok : ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p)
    (hj : IsBorderInDir c vB.2 isRight)
    (hA_eq_nsc : vA.2 = vB.2 → ¬ IsSingleColBlock c vB.2)
    (hjA : vA.2 = vB.2 ∨ (ColEmpty c vA.2 ∧ (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight))
    (hblock_j : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2))
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2))
    (hborder_jR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vB.2 true)
    (hborder_jL :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vB.2 false ∧
      LeftBorderProp5Core (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) vB.2)
    (hborder_jAR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vA.2 true)
    (hborder_jAL :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vA.2 false ∧
      LeftBorderProp5Core (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hvd₁, hsound₁⟩ := h.cleanDocs_valid_of_case2 hB hA hA_nd hB_ok
  exact case2_step_std h hB hA hnoSpec hnoDoc hA_nd hj hA_eq_nsc hjA (cleanDocs c₂ docs)
    hvd₁ hsound₁ (fun q ⟨x₁, x₂⟩ hq hns _ ↦ (cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩)
    (fun v hv ↦ Or.inl (isDoctor_cleanDocs_imp hv))
    (fun r ↦ Or.inl (hblock_j r)) (fun r ↦ Or.inl (hblock_jA r))
    hborder_jR hborder_jL hborder_jAR hborder_jAL

private lemma case2_step_extend_beta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hB_ok : ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p)
    (hj : IsBorderInDir c vB.2 isRight)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hblock_j : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2))
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2))
    (hbeta₁ : IsBetaBorder (Function.update (Function.update c vB (some aB)) vA (some aA))
      vA.2 isRight)
    (hborder_jR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vB.2 true)
    (hborder_jL :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
        vB.2 false ∧
      LeftBorderProp5Core (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) vB.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  obtain ⟨hemp, hne, _, hnd, _⟩ := not_inBlock_nextCol h hj hj₁
  have hB_ne : ¬ ColEmpty c₂ vB.2 := case2_not_colEmpty_of_ext hext hj.not_colEmpty
  refine case2_step_clean h hB hA hnoSpec hnoDoc (hnd vA.1) hB_ok hj
    (fun heq ↦ False.elim (hne heq)) (Or.inr ⟨hemp, hj₁⟩) hblock_j hblock_jA
    hborder_jR hborder_jL ?_ ?_
  · intro hrb; cases isRight
    · exact False.elim (hB_ne (by
        simpa [show (vA.2 : ℤ) + 1 = (vB.2 : ℤ) by simp at hj₁; omega] using hrb.2.2.1))
    · exact Or.inr (Or.inl hbeta₁)
  · intro hlb; cases isRight
    · exact ⟨Or.inr (Or.inl hbeta₁), Or.inl hbeta₁⟩
    · exact False.elim (hB_ne (by
        simpa [show (vA.2 : ℤ) - 1 = (vB.2 : ℤ) by simp at hj₁; omega] using hlb.2.2))

private lemma case2_step_merge_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hB_ok : ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hblock_j : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2))
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  obtain ⟨hemp, hne, _, hnd, _⟩ := not_inBlock_nextCol h hj hj₁
  obtain ⟨hnbB, hnbA⟩ := not_borders_of_nextCol h hj hext
    (Function.update_self vA (some aA) (Function.update c vB (some aB))) hj₁
  exact case2_step_clean h hB hA hnoSpec hnoDoc (hnd vA.1) hB_ok hj
    (fun heq ↦ False.elim (hne heq)) (Or.inr ⟨hemp, hj₁⟩) hblock_j hblock_jA
    (fun hrb ↦ False.elim ((hnbB hnsc).2 hrb)) (fun hlb ↦ False.elim ((hnbB hnsc).1 hlb))
    (fun hrb ↦ False.elim ((hnbA hnfree).2 hrb)) (fun hlb ↦ False.elim ((hnbA hnfree).1 hlb))

private lemma case2_step_merge_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hB_ok : ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    {p d₁ d₂ : Fin 4 × Fin n} (hp_col : p.2 = vA.2)
    (hd1_col : d₁.2 = vB.2 ∨ d₁.2 = vA.2) (hd2_col : d₂.2 = vB.2 ∨ d₂.2 = vA.2)
    (hne : d₁ ≠ d₂)
    (hadj₁ : (pathGraph 4 □ pathGraph n).Adj p d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj p d₂)
    (hc₁ : Function.update (Function.update c vB (some aB)) vA (some aA) d₁ = none)
    (hc₂ : Function.update (Function.update c vB (some aB)) vA (some aA) d₂ = none)
    (hs₁ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁)
    (hs₂ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂)
    (hnd₁ : ¬ IsDoctor (cleanDocs
      (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) d₁)
    (hnd₂ : ¬ IsDoctor (cleanDocs
      (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) d₂)
    (hblock_j : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2))
    (hblock_jA_ne : ∀ r, r ≠ p.1 →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  obtain ⟨hemp, hneA, _, hndA, hdocA⟩ := not_inBlock_nextCol h hj hj₁
  have hcA : c₂ vA = some aA := by simp [c₂]
  obtain ⟨hnbB, hnbA⟩ := not_borders_of_nextCol h hj hext hcA hj₁
  obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndA vA.1) hB_ok
  have hp_in : InBlock c₂ p.2 := Or.inl (by
    rw [hp_col]
    exact not_colEmpty_of_colAt_eq_some (r := vA.1) (a := aA) (by rw [colAt_fin]; exact hcA))
  have hp_none : docs p = none := by
    rcases p with ⟨rp, jp⟩; dsimp only at hp_col; subst hp_col; exact hdocA rp
  obtain ⟨docs₁, hvd₁, hsound₁, hmono, hdoc_sub, hp_ok⟩ :=
    case2_add_patient hvd₀ hsound₀ hp_in hp_none hne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂ hnd₁ hnd₂
  refine case2_step_std h hB hA hnoSpec hnoDoc (hndA vA.1) hj
    (fun heq ↦ False.elim (hneA heq)) (Or.inr ⟨hemp, hj₁⟩) docs₁ hvd₁ hsound₁
    (fun q x hq hns _ ↦ hmono q x hq hns) (fun v hv ↦ ?_)
    (fun r ↦ Or.inl (hblock_j r)) (fun r ↦ ?_)
    (fun hrb ↦ False.elim ((hnbB hnsc).2 hrb)) (fun hlb ↦ False.elim ((hnbB hnsc).1 hlb))
    (fun hrb ↦ False.elim ((hnbA hnfree).2 hrb)) (fun hlb ↦ False.elim ((hnbA hnfree).1 hlb))
  · rcases hdoc_sub v hv with h0 | rfl | rfl
    · exact Or.inl h0
    · exact Or.inr (new_doc_col_ok h hnoSpec hj hnfree hnsc hext hcA hj₁ hd1_col)
    · exact Or.inr (new_doc_col_ok h hnoSpec hj hnfree hnsc hext hcA hj₁ hd2_col)
  · by_cases hr : r = p.1
    · have hveq : (r, vA.2) = p := Prod.ext hr hp_col.symm
      rwa [hveq]
    · exact Or.inl (hblock_jA_ne r hr)

private lemma adj_nextCol_horiz {n : ℕ} {j j₁ : Fin n} {isRight : Bool}
    (hj₁ : (j₁ : ℤ) = (j : ℤ) + stepDir isRight) (r : Fin 4) :
    (pathGraph 4 □ pathGraph n).Adj (r, j₁) (r, j) :=
  boxProd_adj_right.mpr (pathGraph_adj.mpr (by
    cases isRight <;> simp only [stepDir_true, stepDir_false] at hj₁ <;> omega))

private lemma adj_flip_vert {n : ℕ} (hf : Bool) {r₁ r₂ : Fin 4}
    (hr : (pathGraph 4).Adj r₁ r₂) (j : Fin n) :
    (pathGraph 4 □ pathGraph n).Adj (flipRow hf r₁, j) (flipRow hf r₂, j) :=
  boxProd_adj_left.mpr ((flipRow_adj_iff hf r₁ r₂).mpr hr)

/-- Merge helper when Alice colors `(flipRow hf 3, j₁)` (resp. `0`) with `aA`, making `(r2, j₁)`
safe and `(r1, j₁)` sound with vertical doctors `(r0, j₁)` and `(r2, j₁)`. -/
private lemma case2_merge_top_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf isRight : Bool} {j₁ : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 3, j₁) aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hB_ok : ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex
        (Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some aA)) p)
    (hj : IsBorderInDir c vB.2 isRight) (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2) (hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hs2 : IsSafeVertex
      (Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some aA))
      (flipRow hf 2, j₁))
    (hblock_j : ∀ r, IsSafeVertex
      (Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some aA)) (r, vB.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hemp, hne₁, _, hnd₁, _⟩ := not_inBlock_nextCol h hj hj₁
  refine case2_step_merge_patient h hB hA hnoSpec hnoDoc hB_ok hj hnfree hnsc hj₁
    (p := (flipRow hf 1, j₁)) (d₁ := (flipRow hf 0, j₁)) (d₂ := (flipRow hf 2, j₁))
    rfl (Or.inr rfl) (Or.inr rfl)
    (fun heq ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj heq).1)
    (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
    (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
    (update2_nextCol_none hemp hne₁ (by decide))
    (update2_nextCol_none hemp hne₁ (by decide))
    (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl)) hs2
    (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd))
    (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd)) hblock_j
    (forall_row_flip hf (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
      (fun hne ↦ False.elim (hne rfl)) (fun _ ↦ hs2)
      (fun _ ↦ isSafe_update_self _ _ _))

private lemma gamma_hB_ok {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {hf isRight : Bool} {a : Fin 4}
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h3 : colAt c (flipRow hf 3) vB.2 = some a)
    (hm2 : colAt c (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some a)
    (hsafe1 : IsSafeVertex c₂ (flipRow hf 1, vB.2)) :
    ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) → IsSafeVertex c₂ p := by
  intro p d₁ d₂ hp hv
  have hcol : p.2 = vB.2 := by
    by_contra hne
    exact hnoDoc ⟨p, d₁, d₂, hp, hv, Or.inl (Ne.symm hne)⟩
  have hns : ¬ IsSafeVertex c p := (h.validDocs.1 p d₁ d₂ hp).1
  rcases p with ⟨rp, jp⟩; dsimp only at hcol; subst hcol
  have hr1 : rp = flipRow hf 1 := by
    by_contra hne
    rw [← flipRow_flipRow hf rp] at hns hne; generalize flipRow hf rp = k at hns hne
    fin_cases k
    · exact hns (isSafe_of_colAt_some h0)
    · exact hne rfl
    · exact hns (isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := -stepDir isRight)
        (by rw [pathGraph_adj]; decide)
        (by cases isRight <;> simp) h3 (by rwa [← sub_eq_add_neg]))
    · exact hns (isSafe_of_colAt_some h3)
  subst hr1; exact hsafe1

private lemma safe_col_of_no_sound {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {j : Fin n} {isRight : Bool}
    (hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂)
    (hext : ∀ u a, c u = some a → c₂ u = some a)
    (hbc : HasValidBorderConfig c (fun _ ↦ none) j isRight) (r : Fin 4) :
    IsSafeVertex c₂ (r, j) :=
  ((observation_border_safe_or_sound hbc r).resolve_right (by simp)).mono hc₂ hext

private lemma vB_row_of_two_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {hf : Bool} {r₁ r₂ : Fin 4} {a₁ a₂ : Fin 4}
    (hnone : c vB = none)
    (h1 : colAt c (flipRow hf r₁) vB.2 = some a₁)
    (h2 : colAt c (flipRow hf r₂) vB.2 = some a₂) :
    vB.1 ≠ flipRow hf r₁ ∧ vB.1 ≠ flipRow hf r₂ :=
  ⟨(fun hr ↦ by
      have : c (flipRow hf r₁, vB.2) = none := by rwa [← hr]
      rw [← colAt_fin c, h1] at this; cases this),
   (fun hr ↦ by
      have : c (flipRow hf r₂, vB.2) = none := by rwa [← hr]
      rw [← colAt_fin c, h2] at this; cases this)⟩

private lemma vB_row_one_or_three {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {hf : Bool} {a₀ a₂ : Fin 4}
    (hnone : c vB = none)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a₀)
    (h2 : colAt c (flipRow hf 2) vB.2 = some a₂) :
    vB.1 = flipRow hf 1 ∨ vB.1 = flipRow hf 3 := by
  obtain ⟨hn0, hn2⟩ := vB_row_of_two_some hnone h0 h2
  rw [← flipRow_flipRow hf vB.1] at hn0 hn2 ⊢
  generalize flipRow hf vB.1 = k at hn0 hn2 ⊢
  fin_cases k
  · exact False.elim (hn0 rfl)
  · exact Or.inl rfl
  · exact False.elim (hn2 rfl)
  · exact Or.inr rfl

private lemma vB_row_one_or_two {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {hf : Bool} {a₀ a₃ : Fin 4}
    (hnone : c vB = none)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a₀)
    (h3 : colAt c (flipRow hf 3) vB.2 = some a₃) :
    vB.1 = flipRow hf 1 ∨ vB.1 = flipRow hf 2 := by
  obtain ⟨hn0, hn3⟩ := vB_row_of_two_some hnone h0 h3
  rw [← flipRow_flipRow hf vB.1] at hn0 hn3 ⊢
  generalize flipRow hf vB.1 = k at hn0 hn3 ⊢
  fin_cases k
  · exact False.elim (hn0 rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hn3 rfl)

end Helpers

/-! ### 2. Case $2\delta$ -/

section Case2Delta

/-- **Case $2\delta$** (`arXiv:2412.17668v1`, Section 3, Figure `fig:2S`): when Bob colors a
vertex of a border in configuration $\delta$, Alice restores `ValidGridState` by coloring
$v_{3,j+d}$ with $c'$ (Case $2\delta 1$) or $v_{4,j+d}$ with $c'$ (Case $2\delta 2$). -/
theorem step_case2_delta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hdelta : IsDeltaBorder c vB.2 isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ := hdelta
  obtain ⟨hb1, _, _, _, _⟩ := h.border_step_bounds hj
  let d := stepDir isRight
  let j₁ : Fin n := ⟨((vB.2 : ℤ) + d).toNat, by omega⟩
  have hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + d := Int.toNat_of_nonneg hb1.1
  obtain ⟨hemp, hne₁, _, _, _⟩ := not_inBlock_nextCol h hj hj₁
  have hnsc : ¬ IsSingleColBlock c vB.2 := not_isSingleColBlock_of_prev_some hj hm2
  have hndB : ¬ IsDoctor docs vB :=
    h.not_isDoctor_of_delta hj ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ vB.1
  have hB_ok : ∀ c₂ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex c₂ p := fun _ p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update c vB (some aB)) := h.proper.update_of_isLegalColorMove hB
  obtain ⟨hn1, hn3⟩ := vB_row_of_two_some hB.1 h1 h3
  have h1_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 1) vB.2 = some b := by
    rw [colAt_update_ne_row _ _ _ _ hn1.symm]; exact h1
  have h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some a := by
    rw [colAt_update_ne_row _ _ _ _ hn3.symm]; exact h3
  have hbc0 : HasValidBorderConfig c (fun _ ↦ none) vB.2 isRight :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, h3, h2, h1, hm2⟩)))
  by_cases h22 : colAt c (flipRow hf 2) ((vB.2 : ℤ) + 2 * d) = some b
  · -- Case 2δ2: color (flipRow hf 3, j₁) with b; (r1, j₁) sound with doctors (r0, j₁), (r2, j₁)
    have hnfree : ¬ IsFreeBorder c vB.2 isRight := fun hfree ↦
      not_colEmpty_of_colAt_eq_some h22 hfree.2.2.2.2.2
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 3, j₁) b :=
      isLegal_nextCol hemp hj₁ (by rw [h3_c1]; exact fun heq ↦ hab (Option.some.inj heq))
        (colAt_adj_vert_ne h.proper ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide))
          h22)
    obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
    have hs2 := isSafeVertex_of_flip_corner
      (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some b))
      (a := b) (r₁ := 2) (r₂ := 3) (s := d)
      (by rw [pathGraph_adj]; decide) (case2_stepDir_eq_one_or_neg_one isRight)
      (by rw [colAt_fin]; exact Function.update_self _ _ _)
      (by rw [show (j₁ : ℤ) + d = (vB.2 : ℤ) + 2 * d by omega]; exact colAt_of_ext hext h22)
    exact case2_merge_top_patient h hB hA hnoSpec hnoDoc (hB_ok _) hj hnfree hnsc hj₁ hs2
      (safe_col_of_no_sound hc₂ hext hbc0)
  · -- Case 2δ1: color (flipRow hf 2, j₁) with b; j₁ becomes a β-border (or merges)
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, j₁) b :=
      isLegal_nextCol hemp hj₁
        (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide)) h1_c1)
        h22
    obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
    obtain ⟨hnbB, _⟩ := not_borders_of_nextCol h hj hext (Function.update_self _ _ _) hj₁
    have h1_c2 :
        colAt (Function.update (Function.update c vB (some aB)) (flipRow hf 2, j₁) (some b))
          (flipRow hf 1) ((j₁ : ℤ) - d) = some b := by
      rw [show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact colAt_of_ext hext h1
    exact case2_step_extend_beta h hB hA hnoSpec hnoDoc (hB_ok _) hj hj₁
      (safe_col_of_no_sound hc₂ hext hbc0)
      (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
        (isSafeVertex_of_flip_corner (a := b) (r₁ := 1) (r₂ := 2) (s := -d)
          (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
          (by rw [colAt_fin]; exact Function.update_self _ _ _) (by rwa [← sub_eq_add_neg]))
        (isSafe_update_self _ _ _)
        (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
      ⟨hf, b, by rw [colAt_fin]; exact Function.update_self _ _ _,
        by rw [colAt_fin]; exact update2_nextCol_none hemp hne₁ (by decide), Or.inl h1_c2⟩
      (fun hrb ↦ False.elim ((hnbB hnsc).2 hrb)) (fun hlb ↦ False.elim ((hnbB hnsc).1 hlb))

end Case2Delta

/-! ### 3. Case $2\alpha\beta\gamma F$ (Free Borders) -/

section Case2Free

/-- **Case $2\alpha\beta\gamma F$** (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAlice1`):
when Bob colors a vertex of a free border in configuration $\alpha$, $\beta$, or $\gamma$, Alice
extends the block by one column with a new border in configuration $\beta$. -/
theorem step_case2_free {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hfree : IsFreeBorder c vB.2 isRight)
    (hcfg : IsAlphaBorder c docs vB.2 ∨ IsBetaBorder c vB.2 isRight ∨
      IsGammaBorder c docs vB.2 isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hb1, _, _, _, _⟩ := h.border_step_bounds hj
  let d := stepDir isRight
  let j₁ : Fin n := ⟨((vB.2 : ℤ) + d).toNat, by omega⟩
  have hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + d := Int.toNat_of_nonneg hb1.1
  obtain ⟨hemp, hne₁, _, _, _⟩ := not_inBlock_nextCol h hj hj₁
  have hemp2 : ColEmpty c ((vB.2 : ℤ) + 2 * d) := hfree.2.2.2.2.2
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update c vB (some aB)) := h.proper.update_of_isLegalColorMove hB
  rcases hcfg with ⟨hf, a, h0, h2, hd1, hd3, hne13⟩ | hbeta | hgamma
  · -- Case 2αF: color (flipRow hf 1, j₁) with a
    have hvB_row := vB_row_one_or_three hB.1 h0 h2
    have hndB : ¬ IsDoctor docs vB := by
      rcases hvB_row with hr | hr
      · rwa [show vB = (flipRow hf 1, vB.2) from Prod.ext hr rfl]
      · rwa [show vB = (flipRow hf 3, vB.2) from Prod.ext hr rfl]
    have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a := by
      rw [colAt_update_ne_row _ _ _ _ (vB_row_of_two_some hB.1 h0 h2).2.symm]; exact h2
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, j₁) a :=
      isLegal_nextCol hemp hj₁
        (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)) h2_c1)
        (by rw [hemp2]; simp)
    obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
    obtain ⟨hnbB, _⟩ := not_borders_of_nextCol h hj hext (Function.update_self _ _ _) hj₁
    have hbc0 : HasValidBorderConfig c (fun _ ↦ none) vB.2 isRight :=
      Or.inl ⟨hf, a, h0, h2, (by rintro ⟨_, _, _, hd, _⟩; cases hd),
        (by rintro ⟨_, _, _, hd, _⟩; cases hd), hne13⟩
    refine case2_step_extend_beta h hB hA hnoSpec hnoDoc
      (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩)) hj hj₁
      (safe_col_of_no_sound hc₂ hext hbc0)
      (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
        (isSafe_update_self _ _ _)
        (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 1) (s := -d)
          (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
              exact colAt_of_ext hext h2))
        (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
      ⟨!hf, a, by rw [flipRow_not_two, colAt_fin]; exact Function.update_self _ _ _,
        by rw [flipRow_not_one, colAt_fin]; exact update2_nextCol_none hemp hne₁ (by decide),
        Or.inl (by rw [flipRow_not_one, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
                   exact colAt_of_ext hext h2)⟩ ?_ ?_
    · intro hrb
      by_cases hsc : IsSingleColBlock c vB.2
      · obtain ⟨hf₀, a₀, h0', h2', h1', h3', hd1', hd3'⟩ := h.isSingleColBlock_alpha hsc
        refine Or.inl ⟨hf₀, a₀, colAt_of_ext hext h0', colAt_of_ext hext h2',
          fun hd ↦ hd1' (isDoctor_cleanDocs_imp hd),
          fun hd ↦ hd3' (isDoctor_cleanDocs_imp hd), fun b hb1 hb3 ↦ ?_⟩
        rw [colAt_fin] at hb1 hb3 h1' h3'
        have hcol_ne : ∀ r, r ≠ vB.1 →
            Function.update (Function.update c vB (some aB)) (flipRow hf 1, j₁) (some a)
              (r, vB.2) = c (r, vB.2) := fun r hr ↦ by
          rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2.symm),
            Function.update_of_ne (fun h' ↦ hr (Prod.mk.inj h').1)]
        by_cases h1B : flipRow hf₀ 1 = vB.1
        · have h3B : flipRow hf₀ 3 ≠ vB.1 := fun heq ↦
            flipRow_ne_of_ne hf₀ (by decide) (heq.trans h1B.symm)
          rw [hcol_ne _ h3B, h3'] at hb3; cases hb3
        · rw [hcol_ne _ h1B, h1'] at hb1; cases hb1
      · exact False.elim ((hnbB hsc).2 hrb)
    · intro hlb
      cases isRight
      · have hA_ne : ¬ ColEmpty
            (Function.update (Function.update c vB (some aB)) (flipRow hf 1, j₁) (some a)) j₁ :=
          not_colEmpty_of_colAt_eq_some (r := flipRow hf 1) (a := a)
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
        exact False.elim (hA_ne (by
          simpa [show (vB.2 : ℤ) - 1 = (j₁ : ℤ) by simp [d] at hj₁; omega] using hlb.2.2))
      · exact False.elim ((hnbB (not_isSingleColBlock_of_isRight hj)).1 hlb)
  · -- Case 2βF: color (flipRow hf 1, j₁) with a
    obtain ⟨hf, a, h2, h1, hprev⟩ := hbeta
    have hnsc : ¬ IsSingleColBlock c vB.2 := by
      rcases hprev with hp | ⟨rfl, _⟩
      · exact not_isSingleColBlock_of_prev_some hj hp
      · exact not_isSingleColBlock_of_isRight hj
    have hndB : ¬ IsDoctor docs vB := h.not_isDoctor_of_beta hj ⟨hf, a, h2, h1, hprev⟩ vB.1
    have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a := by
      rw [colAt_update_ne_row _ _ _ _ (vB_row_of_two_some hB.1 h2 h2).1.symm]; exact h2
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, j₁) a :=
      isLegal_nextCol hemp hj₁
        (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)) h2_c1)
        (by rw [hemp2]; simp)
    obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
    obtain ⟨hnbB, _⟩ := not_borders_of_nextCol h hj hext (Function.update_self _ _ _) hj₁
    have hbc0 : HasValidBorderConfig c (fun _ ↦ none) vB.2 isRight :=
      Or.inr (Or.inl ⟨hf, a, h2, h1, hprev⟩)
    exact case2_step_extend_beta h hB hA hnoSpec hnoDoc
      (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩)) hj hj₁
      (safe_col_of_no_sound hc₂ hext hbc0)
      (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
        (isSafe_update_self _ _ _)
        (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 1) (s := -d)
          (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
              exact colAt_of_ext hext h2))
        (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
      ⟨!hf, a, by rw [flipRow_not_two, colAt_fin]; exact Function.update_self _ _ _,
        by rw [flipRow_not_one, colAt_fin]; exact update2_nextCol_none hemp hne₁ (by decide),
        Or.inl (by rw [flipRow_not_one, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
                   exact colAt_of_ext hext h2)⟩
      (fun hrb ↦ False.elim ((hnbB hnsc).2 hrb)) (fun hlb ↦ False.elim ((hnbB hnsc).1 hlb))
  · -- Case 2γF: subcases 2γF1 (vB.1 = r1) and 2γF2 (vB.1 = r2)
    obtain ⟨_, hf, a, h0, h3, h1, h2, hm2, _, _, _⟩ := hgamma
    have hnsc : ¬ IsSingleColBlock c vB.2 := not_isSingleColBlock_of_prev_some hj hm2
    rcases vB_row_one_or_two hB.1 h0 h3 with hr1 | hr2
    · -- Case 2γF1: Bob colored (r1, j) with aB; Alice colors (r2, j₁) with aB
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 2, j₁) aB :=
        isLegal_nextCol hemp hj₁
          (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr1]; exact flipRow_ne_of_ne hf (by decide)),
                h2]; simp)
          (by rw [hemp2]; simp)
      obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
      obtain ⟨hnbB, _⟩ := not_borders_of_nextCol h hj hext (Function.update_self _ _ _) hj₁
      have h1_c2 := colAt_update2_selfB (c := c) (aB := aB) (vA := (flipRow hf 2, j₁)) (aA := aB)
        hr1 hne₁
      have hs1_j := isSafe_of_colAt_some h1_c2
      exact case2_step_extend_beta h hB hA hnoSpec hnoDoc
        (gamma_hB_ok h hnoDoc h0 h3 hm2 hs1_j) hj hj₁
        (forall_row_flip hf (isSafe_of_colAt_some (colAt_of_ext hext h0)) hs1_j
          (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 3) (s := -d)
            (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
            (colAt_of_ext hext h3) (by rw [← sub_eq_add_neg]; exact colAt_of_ext hext hm2))
          (isSafe_of_colAt_some (colAt_of_ext hext h3)))
        (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
          (isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 2) (s := -d)
            (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
            (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h1_c2))
          (isSafe_update_self _ _ _)
          (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
        ⟨hf, aB, by rw [colAt_fin]; exact Function.update_self _ _ _,
          by rw [colAt_fin]; exact update2_nextCol_none hemp hne₁ (by decide),
          Or.inl (by rw [show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h1_c2)⟩
        (fun hrb ↦ False.elim ((hnbB hnsc).2 hrb)) (fun hlb ↦ False.elim ((hnbB hnsc).1 hlb))
    · -- Case 2γF2: Bob colored (r2, j) with aB; Alice colors (r1, j₁) with aB
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, j₁) aB :=
        isLegal_nextCol hemp hj₁
          (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr2]; exact flipRow_ne_of_ne hf (by decide)),
                h1]; simp)
          (by rw [hemp2]; simp)
      obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
      obtain ⟨hnbB, _⟩ := not_borders_of_nextCol h hj hext (Function.update_self _ _ _) hj₁
      have h2_c2 := colAt_update2_selfB (c := c) (aB := aB) (vA := (flipRow hf 1, j₁)) (aA := aB)
        hr2 hne₁
      have hs1_j := isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 2) (s := d)
        (by rw [pathGraph_adj]; decide) (case2_stepDir_eq_one_or_neg_one isRight) h2_c2
        (by rw [← hj₁, colAt_fin]; exact Function.update_self _ _ _)
      exact case2_step_extend_beta h hB hA hnoSpec hnoDoc
        (gamma_hB_ok h hnoDoc h0 h3 hm2 hs1_j) hj hj₁
        (forall_row_flip hf (isSafe_of_colAt_some (colAt_of_ext hext h0))
          hs1_j (isSafe_of_colAt_some h2_c2) (isSafe_of_colAt_some (colAt_of_ext hext h3)))
        (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
          (isSafe_update_self _ _ _)
          (isSafeVertex_of_flip_corner (a := aB) (r₁ := 2) (r₂ := 1) (s := -d)
            (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
            (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h2_c2))
          (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
        ⟨!hf, aB, by rw [flipRow_not_two, colAt_fin]; exact Function.update_self _ _ _,
          by rw [flipRow_not_one, colAt_fin]; exact update2_nextCol_none hemp hne₁ (by decide),
          Or.inl (by rw [flipRow_not_one, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h2_c2)⟩
        (fun hrb ↦ False.elim ((hnbB hnsc).2 hrb)) (fun hlb ↦ False.elim ((hnbB hnsc).1 hlb))

end Case2Free

/-! ### 4. Case $2\beta$ (Non-Free $\beta$-Border, Including $2\beta 4$) -/

section Case2Beta

/-- **Case $2\beta$** (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceXb`): when Bob
colors a vertex of a non-free border in configuration $\beta$, Alice merges the two adjacent blocks
while preserving `ValidGridState` (handling subcases $2\beta 1$, $2\beta 2$, $2\beta 3$, and
$2\beta 4$). -/
theorem step_case2_beta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hbeta : IsBetaBorder c vB.2 isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hf, a, h2, h1, hprev⟩ := hbeta
  obtain ⟨hb1, _, _, _, _⟩ := h.border_step_bounds hj
  let d := stepDir isRight
  let j₁ : Fin n := ⟨((vB.2 : ℤ) + d).toNat, by omega⟩
  have hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + d := Int.toNat_of_nonneg hb1.1
  obtain ⟨hemp, hne₁, _, hnd₁, _⟩ := not_inBlock_nextCol h hj hj₁
  have hnsc : ¬ IsSingleColBlock c vB.2 := by
    rcases hprev with hp | ⟨rfl, _⟩
    · exact not_isSingleColBlock_of_prev_some hj hp
    · exact not_isSingleColBlock_of_isRight hj
  have hnd_col : ∀ r : Fin 4, ¬ IsDoctor docs (r, vB.2) :=
    h.not_isDoctor_of_beta hj ⟨hf, a, h2, h1, hprev⟩
  have hB_ok : ∀ c₂ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex c₂ p := fun _ p d₁ d₂ hp hv ↦ False.elim (hnd_col vB.1 ⟨p, d₁, d₂, hp, hv⟩)
  have hbc0 : HasValidBorderConfig c (fun _ ↦ none) vB.2 isRight :=
    Or.inr (Or.inl ⟨hf, a, h2, h1, hprev⟩)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update c vB (some aB)) := h.proper.update_of_isLegalColorMove hB
  have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a := by
    rw [colAt_update_ne_row _ _ _ _ (vB_row_of_two_some hB.1 h2 h2).1.symm]; exact h2
  by_cases hvB1 : vB.1 = flipRow hf 1
  · -- Bob colored (flipRow hf 1, j) with aB
    have haB_ne : aB ≠ a := fun heq ↦ by
      subst heq
      exact hB.2 (flipRow hf 2, vB.2)
        (by rw [show vB = (flipRow hf 1, vB.2) from Prod.ext hvB1 rfl]
            exact adj_flip_vert hf (by rw [pathGraph_adj]; decide) vB.2)
        (by rw [← colAt_fin c]; exact h2)
    have h1_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 1) vB.2 = some aB := by
      rw [colAt_fin, show (flipRow hf 1, vB.2) = vB from Prod.ext hvB1.symm rfl,
        Function.update_self]
    by_cases h22 : colAt c (flipRow hf 2) ((vB.2 : ℤ) + 2 * d) = some aB
    · by_cases h3j : colAt c (flipRow hf 3) vB.2 = some aB
      · -- Case 2β4: (r1, j) = aB, (r2, j) = a, (r3, j) = aB, (r2, j + 2d) = aB
        by_cases h12 : colAt c (flipRow hf 1) ((vB.2 : ℤ) + 2 * d) = some a
        · by_cases h32 : colAt c (flipRow hf 3) ((vB.2 : ℤ) + 2 * d) = some a
          · by_cases h02 : colAt c (flipRow hf 0) ((vB.2 : ℤ) + 2 * d) = some aB
            · -- Column j + 2d uses only {a, aB}: impossible by Property (3)
              exfalso
              obtain ⟨hb2, _, hbc2⟩ := h.hasValidBorderConfig_across_empty hj hnfree
              let j₂ : Fin n := ⟨((vB.2 : ℤ) + 2 * d).toNat, by omega⟩
              have hj₂ : (j₂ : ℤ) = (vB.2 : ℤ) + 2 * d := Int.toNat_of_nonneg hb2.1
              refine not_two_colored_of_hasValidBorderConfig h.proper hbc2 a aB ?_
              exact forall_row_flip hf
                (Or.inr (by rw [← colAt_fin c, hj₂]; exact h02))
                (Or.inl (by rw [← colAt_fin c, hj₂]; exact h12))
                (Or.inr (by rw [← colAt_fin c, hj₂]; exact h22))
                (Or.inl (by rw [← colAt_fin c, hj₂]; exact h32))
            · -- Case 2β4 (2α4 branch): color (flipRow hf 0, j₁) with aB
              have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
                  (Function.update c vB (some aB)) (flipRow hf 0, j₁) aB :=
                isLegal_nextCol hemp hj₁
                  (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 1 0).mpr
                    (by rw [pathGraph_adj]; decide)) h1_c1) h02
              obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
              have hA' : (pathGraph 4 □ pathGraph n).IsLegalColorMove
                  (Function.update c vB (some aB)) (flipRow (!hf) 3, j₁) aB := by
                rwa [flipRow_not_three]
              have hs1 : IsSafeVertex
                  (Function.update (Function.update c vB (some aB)) (flipRow (!hf) 3, j₁) (some aB))
                  (flipRow (!hf) 2, j₁) := by
                rw [flipRow_not_three, flipRow_not_two]
                exact isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 0) (s := -d)
                  (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
                  (by rw [colAt_fin]; exact Function.update_self _ _ _)
                  (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
                      exact colAt_update2_selfB hvB1 hne₁)
              exact case2_merge_top_patient (hf := !hf) h hB hA' hnoSpec hnoDoc (hB_ok _)
                hj hnfree hnsc hj₁ hs1
                (safe_col_of_no_sound (by simpa [flipRow_not_three] using hc₂)
                  (by simpa [flipRow_not_three] using hext) hbc0)
          · -- Case 2β4 (2α5 branch): color (flipRow hf 3, j₁) with a
            have h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some aB := by
              rw [colAt_update_ne_row _ _ _ _ (by rw [hvB1]; exact flipRow_ne_of_ne hf (by decide))]
              exact h3j
            have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
                (Function.update c vB (some aB)) (flipRow hf 3, j₁) a :=
              isLegal_nextCol hemp hj₁
                (by rw [h3_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq)) h32
            obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
            have hs2 := isSafeVertex_of_flip_corner
              (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some a))
              (a := a) (r₁ := 2) (r₂ := 3) (s := -d)
              (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
              (by rw [colAt_fin]; exact Function.update_self _ _ _)
              (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
                  exact colAt_of_ext hext h2)
            exact case2_merge_top_patient h hB hA hnoSpec hnoDoc (hB_ok _) hj hnfree hnsc hj₁ hs2
              (safe_col_of_no_sound hc₂ hext hbc0)
        · -- Case 2β4 (2α6 branch): color (flipRow hf 1, j₁) with a
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 1, j₁) a :=
            isLegal_nextCol hemp hj₁
              (by rw [h1_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq)) h12
          obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
          exact case2_step_merge_clean h hB hA hnoSpec hnoDoc (hB_ok _) hj hnfree hnsc hj₁
            (safe_col_of_no_sound hc₂ hext hbc0)
            (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
              (isSafe_update_self _ _ _)
              (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 1) (s := -d)
                (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
                (by rw [colAt_fin]; exact Function.update_self _ _ _)
                (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
                    exact colAt_of_ext hext h2))
              (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
      · -- Case 2β3: (r3, j) ≠ some aB; color (flipRow hf 3, j₁) with aB
        have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
            (Function.update c vB (some aB)) (flipRow hf 3, j₁) aB :=
          isLegal_nextCol hemp hj₁
            (by rw [colAt_update_ne_row _ _ _ _
                  (by rw [hvB1]; exact flipRow_ne_of_ne hf (by decide))]
                exact h3j)
            (colAt_adj_vert_ne h.proper ((flipRow_adj_iff hf 2 3).mpr
              (by rw [pathGraph_adj]; decide)) h22)
        obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
        have hs2 := isSafeVertex_of_flip_corner
          (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some aB))
          (a := aB) (r₁ := 2) (r₂ := 3) (s := d)
          (by rw [pathGraph_adj]; decide) (case2_stepDir_eq_one_or_neg_one isRight)
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [show (j₁ : ℤ) + d = (vB.2 : ℤ) + 2 * d by omega]; exact colAt_of_ext hext h22)
        exact case2_merge_top_patient h hB hA hnoSpec hnoDoc (hB_ok _) hj hnfree hnsc hj₁ hs2
          (safe_col_of_no_sound hc₂ hext hbc0)
    · -- Case 2β2: (r2, j + 2d) ≠ some aB; color (flipRow hf 2, j₁) with aB
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 2, j₁) aB :=
        isLegal_nextCol hemp hj₁
          (by rw [h2_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq).symm) h22
      obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
      exact case2_step_merge_clean h hB hA hnoSpec hnoDoc (hB_ok _) hj hnfree hnsc hj₁
        (safe_col_of_no_sound hc₂ hext hbc0)
        (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
          (isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 2) (s := -d)
            (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
            (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
                exact colAt_update2_selfB hvB1 hne₁))
          (isSafe_update_self _ _ _)
          (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
  · -- Case 2β1: Bob colored a vertex other than (r1, j); Alice colors (r2, j₁) with any color
    have h2_j1_c1 : Function.update c vB (some aB) (flipRow hf 2, j₁) = none := by
      rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2), ← colAt_fin c]; exact hemp _
    have h3_j1_c1 : Function.update c vB (some aB) (flipRow hf 3, j₁) = none := by
      rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2), ← colAt_fin c]; exact hemp _
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_j1_c1
      ⟨(flipRow hf 3, j₁), adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁, h3_j1_c1⟩
    obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
    exact case2_step_merge_patient h hB hA hnoSpec hnoDoc (hB_ok _) hj hnfree hnsc hj₁
      (p := (flipRow hf 1, j₁)) (d₁ := (flipRow hf 1, vB.2)) (d₂ := (flipRow hf 0, j₁))
      rfl (Or.inl rfl) (Or.inr rfl)
      (fun heq ↦ hne₁ (Prod.mk.inj heq).2.symm)
      (adj_nextCol_horiz hj₁ (flipRow hf 1))
      (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
      (by rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2.symm),
            Function.update_of_ne (fun h' ↦ hvB1 (Prod.mk.inj h').1.symm), ← colAt_fin c]; exact h1)
      (update2_nextCol_none hemp hne₁ (by decide))
      (safe_col_of_no_sound hc₂ hext hbc0 (flipRow hf 1))
      (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
      (fun hd ↦ hnd_col _ (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd))
      (safe_col_of_no_sound hc₂ hext hbc0)
      (forall_row_flip hf (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
        (fun hne ↦ False.elim (hne rfl))
        (fun _ ↦ isSafe_update_self _ _ _)
        (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))

end Case2Beta

/-! ### 5. Case $2\gamma$ (Non-Free $\gamma$-Border) -/

section Case2Gamma

/-- **Case $2\gamma$** (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceXc`): when Bob
colors a vertex of a non-free border in configuration $\gamma$, Alice either merges the two blocks
(Cases $2\gamma 1$ and $2\gamma 2$) or colors $v_{2,j}$ to produce a border in configuration $\pi$
(Case $2\gamma 3$). -/
theorem step_case2_gamma {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hgamma : IsGammaBorder c docs vB.2 isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨_, hf, a, h0, h3, h1, h2, hm2, hm1, _, hdoc⟩ := hgamma
  obtain ⟨hb1, _, hemp_next, _, _⟩ := h.border_step_bounds hj
  let d := stepDir isRight
  let j₁ : Fin n := ⟨((vB.2 : ℤ) + d).toNat, by omega⟩
  have hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + d := Int.toNat_of_nonneg hb1.1
  obtain ⟨hemp, hne₁, _, hnd₁, _⟩ := not_inBlock_nextCol h hj hj₁
  have hnsc : ¬ IsSingleColBlock c vB.2 := not_isSingleColBlock_of_prev_some hj hm2
  rcases vB_row_one_or_two hB.1 h0 h3 with hr1 | hr2
  · -- Case 2γ1: Bob colored (r1, j); Alice colors (r1, j₁) with any available color
    have h1_j1_c1 : Function.update c vB (some aB) (flipRow hf 1, j₁) = none := by
      rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2), ← colAt_fin c]; exact hemp _
    have h0_j1_c1 : Function.update c vB (some aB) (flipRow hf 0, j₁) = none := by
      rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2), ← colAt_fin c]; exact hemp _
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_j1_c1
      ⟨(flipRow hf 0, j₁), adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁, h0_j1_c1⟩
    obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
    have hs1_j := isSafe_of_colAt_some
      (colAt_update2_selfB (c := c) (aB := aB) (vA := (flipRow hf 1, j₁)) (aA := aA) hr1 hne₁)
    have hs2_j := isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 3) (s := -d)
      (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
      (colAt_of_ext hext h3) (by rw [← sub_eq_add_neg]; exact colAt_of_ext hext hm2)
    have hnd2_j : ¬ IsDoctor
        (cleanDocs (Function.update (Function.update c vB (some aB)) (flipRow hf 1, j₁) (some aA))
          docs)
        (flipRow hf 2, vB.2) := by
      rcases hdoc with hd | hd
      · exact (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient hd hs1_j).2
      · exact (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient hd hs1_j).1
    exact case2_step_merge_patient h hB hA hnoSpec hnoDoc
      (gamma_hB_ok h hnoDoc h0 h3 hm2 hs1_j) hj hnfree hnsc hj₁
      (p := (flipRow hf 2, j₁)) (d₁ := (flipRow hf 2, vB.2)) (d₂ := (flipRow hf 3, j₁))
      rfl (Or.inl rfl) (Or.inr rfl)
      (fun heq ↦ hne₁ (Prod.mk.inj heq).2.symm)
      (adj_nextCol_horiz hj₁ (flipRow hf 2))
      (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
      (by rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2.symm),
            Function.update_of_ne (fun h' ↦
              flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj h').1.trans hr1)),
            ← colAt_fin c]; exact h2)
      (update2_nextCol_none hemp hne₁ (by decide))
      hs2_j (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)) hnd2_j
      (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd))
      (forall_row_flip hf (isSafe_of_colAt_some (colAt_of_ext hext h0))
        hs1_j hs2_j (isSafe_of_colAt_some (colAt_of_ext hext h3)))
      (forall_row_flip hf (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
        (fun _ ↦ isSafe_update_self _ _ _)
        (fun hne ↦ False.elim (hne rfl))
        (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
  · -- Bob colored (r2, j) with aB
    have haB_ne : aB ≠ a := fun heq ↦ by
      subst heq
      exact hB.2 (flipRow hf 3, vB.2)
        (by rw [show vB = (flipRow hf 2, vB.2) from Prod.ext hr2 rfl]
            exact adj_flip_vert hf (by rw [pathGraph_adj]; decide) vB.2)
        (by rw [← colAt_fin c]; exact h3)
    by_cases h12 : colAt c (flipRow hf 1) ((vB.2 : ℤ) + 2 * d) = some aB
    · -- Case 2γ3: (r1, j + 2d) = some aB; Alice colors (r1, j) with e ≠ a, aB → π-border
      obtain ⟨e, hea, heaB⟩ := exists_color_ne_two a aB
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, vB.2) e := by
        rw [isLegalColorMove_grid_flip_iff hf isRight]
        have hd := case2_stepDir_eq_one_or_neg_one isRight
        have hne_m : (vB.2 : ℤ) - d ≠ (vB.2 : ℤ) := by rcases hd with h' | h' <;> omega
        have hne_p : (vB.2 : ℤ) + d ≠ (vB.2 : ℤ) := by rcases hd with h' | h' <;> omega
        refine ⟨?_, fun r' hr' ↦ ?_, ?_, ?_⟩
        · rw [colAt_update_ne_row _ _ _ _ (by rw [hr2]; exact flipRow_ne_of_ne hf (by decide))]
          exact h1
        · fin_cases r'
          · change colAt (Function.update c vB (some aB)) (flipRow hf 0) vB.2 ≠ some e
            rw [colAt_update_ne_row _ _ _ _
                  (by rw [hr2]; exact flipRow_ne_of_ne hf (by decide)), h0]
            exact fun heq ↦ hea (Option.some.inj heq).symm
          · simp at hr'
          · change colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 ≠ some e
            rw [colAt_fin, show (flipRow hf 2, vB.2) = vB from Prod.ext hr2.symm rfl,
              Function.update_self]
            exact fun heq ↦ heaB (Option.some.inj heq).symm
          · simp [pathGraph_adj] at hr'
        · rw [colAt_update_ne_col _ _ _ _ hne_m, hm1]; simp
        · rw [colAt_update_ne_col _ _ _ _ hne_p, hemp_next _]; simp
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, vB.2) (some e)
      obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
      have hA_nd : ¬ IsDoctor docs (flipRow hf 1, vB.2) := by
        have hns : ¬ IsSafeVertex c (flipRow hf 1, vB.2) :=
          hdoc.elim (fun hd ↦ (h.validDocs.1 _ _ _ hd).1) (fun hd ↦ (h.validDocs.1 _ _ _ hd).1)
        rintro ⟨q, x₁, x₂, hq, rfl | rfl⟩
        · exact hns (h.validDocs.1 q _ x₂ hq).2.2.2.2.2.2.1
        · exact hns (h.validDocs.1 q x₁ _ hq).2.2.2.2.2.2.2
      have h0_c2 : colAt c₂ (flipRow hf 0) vB.2 = some a := colAt_of_ext hext h0
      have h3_c2 : colAt c₂ (flipRow hf 3) vB.2 = some a := colAt_of_ext hext h3
      have h1_c2 : colAt c₂ (flipRow hf 1) vB.2 = some e := by
        rw [colAt_fin]; exact Function.update_self _ _ _
      have h2_c2 : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
        rw [colAt_fin]; dsimp only [c₂]
        rw [Function.update_of_ne (fun h' ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj h').1),
          show (flipRow hf 2, vB.2) = vB from Prod.ext hr2.symm rfl, Function.update_self]
      have hs1_j := isSafe_of_colAt_some h1_c2
      have hblock_j : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) :=
        forall_row_flip hf (isSafe_of_colAt_some h0_c2) hs1_j
          (isSafe_of_colAt_some h2_c2) (isSafe_of_colAt_some h3_c2)
      have hpi : IsPiBorder c₂ vB.2 isRight :=
        ⟨hf, a, aB, e, haB_ne.symm, hea.symm, heaB.symm, h0_c2, h3_c2, h2_c2, h1_c2,
          colAt_of_ext hext h12, not_colEmpty_of_colAt_eq_some (colAt_of_ext hext hm2)⟩
      have hborderR : IsRightBorder c₂ vB.2 →
          HasValidBorderConfig c₂ (cleanDocs c₂ docs) vB.2 true := fun hrb ↦ by
        cases isRight
        · exact False.elim (not_colEmpty_of_colAt_eq_some (colAt_of_ext hext hm2)
            (by rw [stepDir_false, sub_neg_eq_add]; exact hrb.2.2.1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hpi)))
      have hborderL : IsLeftBorder c₂ vB.2 →
          HasValidBorderConfig c₂ (cleanDocs c₂ docs) vB.2 false ∧
          LeftBorderProp5Core c₂ (cleanDocs c₂ docs) vB.2 := fun hlb ↦ by
        cases isRight
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hpi))), Or.inr (Or.inr (Or.inr (Or.inl hpi)))⟩
        · exact False.elim (hj.2.2.2 ⟨hlb.2.1, colEmpty_of_ext_imp hext hlb.2.2⟩)
      exact case2_step_clean h hB hA hnoSpec hnoDoc hA_nd
        (gamma_hB_ok h hnoDoc h0 h3 hm2 hs1_j) hj (fun _ ↦ hnsc) (Or.inl rfl)
        hblock_j hblock_j hborderR hborderL hborderR hborderL
    · -- Case 2γ2: (r1, j + 2d) ≠ some aB; Alice colors (r1, j₁) with aB
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, j₁) aB :=
        isLegal_nextCol hemp hj₁
          (by rw [colAt_update_ne_row _ _ _ _ (by rw [hr2]; exact flipRow_ne_of_ne hf (by decide)),
                h1]; simp) h12
      obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
      have h2_c2 := colAt_update2_selfB (c := c) (aB := aB) (vA := (flipRow hf 1, j₁)) (aA := aB)
        hr2 hne₁
      have hs1_j := isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 2) (s := d)
        (by rw [pathGraph_adj]; decide) (case2_stepDir_eq_one_or_neg_one isRight) h2_c2
        (by rw [← hj₁, colAt_fin]; exact Function.update_self _ _ _)
      exact case2_step_merge_clean h hB hA hnoSpec hnoDoc
        (gamma_hB_ok h hnoDoc h0 h3 hm2 hs1_j) hj hnfree hnsc hj₁
        (forall_row_flip hf (isSafe_of_colAt_some (colAt_of_ext hext h0))
          hs1_j (isSafe_of_colAt_some h2_c2) (isSafe_of_colAt_some (colAt_of_ext hext h3)))
        (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
          (isSafe_update_self _ _ _)
          (isSafeVertex_of_flip_corner (a := aB) (r₁ := 2) (r₂ := 1) (s := -d)
            (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
            (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h2_c2))
          (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))

end Case2Gamma

end Papers.arxiv_2412_17668
