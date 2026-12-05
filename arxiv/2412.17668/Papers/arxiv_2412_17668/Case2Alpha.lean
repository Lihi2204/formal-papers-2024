module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case2Borders

import Mathlib.Tactic.FinCases

/-!
# Case $2\alpha$ (Non-Free $\alpha$-Border of a Multi-Column Block)

Alice's winning response moves for Case $2\alpha$ of the $4$-coloring game strategy on
$P_4 \square P_n$ when Bob colors a vertex of a non-free border in configuration $\alpha$ belonging
to a block with at least two columns (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceX`).
All proofs use standard Lean axioms.

## Main declarations

- `step_case2_alpha`: Case $2\alpha$ (subcases $2\alpha 1$, $2\alpha 2.1$, $2\alpha 2.2$,
  $2\alpha 3$, $2\alpha 4$, $2\alpha 5$, and $2\alpha 6$).

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in P_4 × P_n`), Case $2\alpha$
(Figure `fig:nextMoveAliceX`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Private Geometry, Legality, and Merge Helpers -/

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

private lemma isSafe_update_self {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (a : Fin 4) :
    IsSafeVertex (Function.update c v (some a)) v :=
  isSafeVertex_of_isSome (by simp)

private lemma colEmpty_of_ext_imp {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u a, c₀ u = some a → c₂ u = some a) {k : ℤ}
    (h : ColEmpty c₂ k) : ColEmpty c₀ k := by
  by_contra hne
  exact case2_not_colEmpty_of_ext hext hne h

private lemma adj_nextCol_horiz {n : ℕ} {j j₁ : Fin n} {isRight : Bool}
    (hj₁ : (j₁ : ℤ) = (j : ℤ) + stepDir isRight) (r : Fin 4) :
    (pathGraph 4 □ pathGraph n).Adj (r, j₁) (r, j) :=
  boxProd_adj_right.mpr (pathGraph_adj.mpr (by
    cases isRight <;> simp only [stepDir_true, stepDir_false] at hj₁ <;> omega))

private lemma adj_flip_vert {n : ℕ} (hf : Bool) {r₁ r₂ : Fin 4}
    (hr : (pathGraph 4).Adj r₁ r₂) (j : Fin n) :
    (pathGraph 4 □ pathGraph n).Adj (flipRow hf r₁, j) (flipRow hf r₂, j) :=
  boxProd_adj_left.mpr ((flipRow_adj_iff hf r₁ r₂).mpr hr)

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
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hext : ∀ u a, c u = some a → c₂ u = some a)
    (hcA : c₂ vA = some aA)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight) :
    (¬ IsLeftBorder c₂ vB.2 ∧ ¬ IsRightBorder c₂ vB.2) ∧
    (¬ IsLeftBorder c₂ vA.2 ∧ ¬ IsRightBorder c₂ vA.2) := by
  have hA_ne : ¬ ColEmpty c₂ vA.2 := not_colEmpty_of_colAt_eq_some (by rw [colAt_fin]; exact hcA)
  have hB_ne : ¬ ColEmpty c₂ vB.2 := case2_not_colEmpty_of_ext hext hj.not_colEmpty
  have h2_ne : ¬ ColEmpty c₂ ((vB.2 : ℤ) + 2 * stepDir isRight) :=
    case2_not_colEmpty_of_ext hext ((h.border_step_bounds hj).2.2.2.1 hnfree)
  cases isRight
  · refine ⟨⟨fun hlb ↦ hA_ne (by
        simpa [show (vB.2 : ℤ) - 1 = (vA.2 : ℤ) by simp at hj₁; omega] using hlb.2.2),
      fun hrb ↦ hnsc ⟨hj, fun hlt hnb ↦ ?_⟩⟩,
      ⟨fun hlb ↦ h2_ne (by
        simpa [show (vA.2 : ℤ) - 1 = (vB.2 : ℤ) + 2 * stepDir false by simp at hj₁ ⊢; omega]
          using hlb.2.2),
      fun hrb ↦ hB_ne (by
        simpa [show (vA.2 : ℤ) + 1 = (vB.2 : ℤ) by simp at hj₁; omega] using hrb.2.2.1)⟩⟩
    have hemp₀ := colEmpty_of_ext_imp hext hrb.2.2.1
    rcases hnb with hne | ⟨hlast, _, _⟩
    · exact hne (by simpa [Nat.cast_add, Nat.cast_one] using hemp₀)
    · dsimp at hlast; have := hrb.2.1; omega
  · exact ⟨⟨fun hlb ↦ hj.2.2.2 ⟨hlb.2.1, colEmpty_of_ext_imp hext hlb.2.2⟩,
      fun hrb ↦ hA_ne (by
        simpa [show (vB.2 : ℤ) + 1 = (vA.2 : ℤ) by simp at hj₁; omega] using hrb.2.2.1)⟩,
      ⟨fun hlb ↦ hB_ne (by
        simpa [show (vA.2 : ℤ) - 1 = (vB.2 : ℤ) by simp at hj₁; omega] using hlb.2.2),
      fun hrb ↦ h2_ne (by
        simpa [show (vA.2 : ℤ) + 1 = (vB.2 : ℤ) + 2 * stepDir true by simp at hj₁ ⊢; omega]
          using hrb.2.2.1)⟩⟩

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
  obtain ⟨hnbB, hnbA⟩ := not_borders_of_nextCol h hj hnfree hnsc hext hcA hj₁
  have hempA := (not_inBlock_nextCol h hj hj₁).1
  rcases hv with hvB | hvA
  · rw [hvB]
    refine ⟨hnbB, fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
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
    refine ⟨hnbA, fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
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

private lemma safe_col_of_alpha {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : Fin n} {a : Fin 4}
    (h0 : colAt c (flipRow hf 0) j = some a) (h2 : colAt c (flipRow hf 2) j = some a) (r : Fin 4) :
    IsSafeVertex c (r, j) := by
  refine forall_row_flip hf (P := fun r ↦ IsSafeVertex c (r, j))
    (isSafeVertex_of_flip_row c hf j (Or.inl rfl))
    (isSafeVertex_of_flip_vert h0 h2) ?_ (isSafeVertex_of_flip_row c hf j (Or.inr rfl)) r
  exact isSafeVertex_of_isSome (by rw [colAt_fin] at h2; simp [h2])

private lemma alpha_merge_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA a : Fin 4} {hf isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hndB : ¬ IsDoctor docs vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a)
    (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  obtain ⟨hemp, hne, _, hnd, _⟩ := not_inBlock_nextCol h hj hj₁
  obtain ⟨hnbB, hnbA⟩ := not_borders_of_nextCol h hj hnfree hnsc hext
    (Function.update_self vA (some aA) (Function.update c vB (some aB))) hj₁
  obtain ⟨hvd₁, hsound₁⟩ := h.cleanDocs_valid_of_case2 hB hA (hnd vA.1)
    (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
  exact case2_step_std h hB hA hnoSpec hnoDoc (hnd vA.1) hj
    (fun heq ↦ False.elim (hne heq)) (Or.inr ⟨hemp, hj₁⟩) (cleanDocs c₂ docs) hvd₁ hsound₁
    (fun q ⟨x₁, x₂⟩ hq hns _ ↦ (cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩)
    (fun v hv ↦ Or.inl (isDoctor_cleanDocs_imp hv))
    (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
    (fun r ↦ Or.inl (hblock_jA r))
    (fun hrb ↦ False.elim (hnbB.2 hrb)) (fun hlb ↦ False.elim (hnbB.1 hlb))
    (fun hrb ↦ False.elim (hnbA.2 hrb)) (fun hlb ↦ False.elim (hnbA.1 hlb))

private lemma alpha_merge_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA a : Fin 4} {hf isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hndB : ¬ IsDoctor docs vB)
    (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hj₁ : (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a)
    (h2 : colAt c (flipRow hf 2) vB.2 = some a)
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
    (hblock_jA_ne : ∀ r, r ≠ p.1 →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  obtain ⟨hemp, hneA, _, hndA, hdocA⟩ := not_inBlock_nextCol h hj hj₁
  have hcA : c₂ vA = some aA := by simp [c₂]
  obtain ⟨hnbB, hnbA⟩ := not_borders_of_nextCol h hj hnfree hnsc hext hcA hj₁
  obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndA vA.1)
    (fun q x₁ x₂ hq hv ↦ False.elim (hndB ⟨q, x₁, x₂, hq, hv⟩))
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
    (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
    (fun r ↦ ?_)
    (fun hrb ↦ False.elim (hnbB.2 hrb)) (fun hlb ↦ False.elim (hnbB.1 hlb))
    (fun hrb ↦ False.elim (hnbA.2 hrb)) (fun hlb ↦ False.elim (hnbA.1 hlb))
  · rcases hdoc_sub v hv with h0' | rfl | rfl
    · exact Or.inl h0'
    · exact Or.inr (new_doc_col_ok h hnoSpec hj hnfree hnsc hext hcA hj₁ hd1_col)
    · exact Or.inr (new_doc_col_ok h hnoSpec hj hnfree hnsc hext hcA hj₁ hd2_col)
  · by_cases hr : r = p.1
    · have hveq : (r, vA.2) = p := Prod.ext hr hp_col.symm
      rwa [hveq]
    · exact Or.inl (hblock_jA_ne r hr)

/-- Merge helper when Alice colors `(flipRow hf 3, j₁)` with `aA`, making `(flipRow hf 2, j₁)`
safe and `(flipRow hf 1, j₁)` sound with vertical doctors `(flipRow hf 0, j₁)` and
`(flipRow hf 2, j₁)`. -/
private lemma alpha_merge_top_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB aA a : Fin 4} {hf_a hf isRight : Bool} {j₁ : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 3, j₁) aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hndB : ¬ IsDoctor docs vB)
    (hj : IsBorderInDir c vB.2 isRight) (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2) (hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (h0 : colAt c (flipRow hf_a 0) vB.2 = some a)
    (h2 : colAt c (flipRow hf_a 2) vB.2 = some a)
    (hs2 : IsSafeVertex
      (Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some aA))
      (flipRow hf 2, j₁)) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hemp, hne₁, _, hnd₁, _⟩ := not_inBlock_nextCol h hj hj₁
  exact alpha_merge_patient h hB hA hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2
    (p := (flipRow hf 1, j₁)) (d₁ := (flipRow hf 0, j₁)) (d₂ := (flipRow hf 2, j₁))
    rfl (Or.inr rfl) (Or.inr rfl)
    (fun heq ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj heq).1)
    (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
    (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
    (update2_nextCol_none hemp hne₁ (by decide))
    (update2_nextCol_none hemp hne₁ (by decide))
    (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl)) hs2
    (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd))
    (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd))
    (forall_row_flip hf (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
      (fun hne ↦ False.elim (hne rfl)) (fun _ ↦ hs2) (fun _ ↦ isSafe_update_self _ _ _))

/-- Cases $2\alpha 4$, $2\alpha 5$, and $2\alpha 6$: column `vB.2` is completely colored after Bob's
move, and `(flipRow hf 1, j + 2d)` has color `a`. -/
private lemma alpha_cases456 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB a c1 c3 : Fin 4} {hf isRight : Bool} {j₁ : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hndB : ¬ IsDoctor docs vB)
    (hj : IsBorderInDir c vB.2 isRight) (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a)
    (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 1) vB.2 = some c1)
    (h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some c3)
    (h12 : colAt c (flipRow hf 1) ((vB.2 : ℤ) + 2 * stepDir isRight) = some a) :
    AliceRestores (Function.update c vB (some aB)) := by
  let d := stepDir isRight
  obtain ⟨hemp, hne₁, _, _, _⟩ := not_inBlock_nextCol h hj hj₁
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update c vB (some aB)) := h.proper.update_of_isLegalColorMove hB
  have h0_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 0) vB.2 = some a :=
    colAt_of_ext (fun u b hu ↦ by
      rw [Function.update_of_ne (fun heq ↦ by subst heq; rw [hB.1] at hu; cases hu), hu]) h0
  have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a :=
    colAt_of_ext (fun u b hu ↦ by
      rw [Function.update_of_ne (fun heq ↦ by subst heq; rw [hB.1] at hu; cases hu), hu]) h2
  have hc1_ne : c1 ≠ a := fun heq ↦ by
    subst heq
    exact colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 0 1).mpr (by rw [pathGraph_adj]; decide))
      h0_c1 h1_c1
  by_cases h32 : colAt c (flipRow hf 3) ((vB.2 : ℤ) + 2 * d) = some a
  · by_cases h02 : colAt c (flipRow hf 0) ((vB.2 : ℤ) + 2 * d) = some c1
    · -- Case 2α6: (r2, j + 2d) ≠ some c1 by Property (3); Alice colors (r2, j₁) with c1
      have h22_ne : colAt c (flipRow hf 2) ((vB.2 : ℤ) + 2 * d) ≠ some c1 := by
        intro h22
        obtain ⟨hb2, _, hbc2⟩ := h.hasValidBorderConfig_across_empty hj hnfree
        let j₂ : Fin n := ⟨((vB.2 : ℤ) + 2 * d).toNat, by omega⟩
        have hj₂ : (j₂ : ℤ) = (vB.2 : ℤ) + 2 * d := Int.toNat_of_nonneg hb2.1
        refine not_two_colored_of_hasValidBorderConfig h.proper hbc2 a c1 ?_
        exact forall_row_flip hf
          (Or.inr (by rw [← colAt_fin c, hj₂]; exact h02))
          (Or.inl (by rw [← colAt_fin c, hj₂]; exact h12))
          (Or.inr (by rw [← colAt_fin c, hj₂]; exact h22))
          (Or.inl (by rw [← colAt_fin c, hj₂]; exact h32))
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 2, j₁) c1 :=
        isLegal_nextCol hemp hj₁
          (by rw [h2_c1]; exact fun heq ↦ hc1_ne (Option.some.inj heq).symm) h22_ne
      have h1_c2 : colAt (Function.update (Function.update c vB (some aB))
          (flipRow hf 2, j₁) (some c1)) (flipRow hf 1) vB.2 = some c1 := by
        rw [colAt_update_ne_col _ _ _ _ (fun heq ↦ hne₁ (Fin.ext (by dsimp at heq; omega)).symm)]
        exact h1_c1
      exact alpha_merge_clean h hB hA hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2
        (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
          (isSafeVertex_of_flip_corner (a := c1) (r₁ := 1) (r₂ := 2) (s := -d)
            (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
            (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h1_c2))
          (isSafe_update_self _ _ _)
          (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
    · -- Case 2α5: (r0, j + 2d) ≠ some c1; Alice colors (r0, j₁) with c1
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 0, j₁) c1 :=
        isLegal_nextCol hemp hj₁
          (by rw [h0_c1]; exact fun heq ↦ hc1_ne (Option.some.inj heq).symm) h02
      have hA' : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow (!hf) 3, j₁) c1 := by
        rwa [flipRow_not_three]
      have h1_c2 : colAt (Function.update (Function.update c vB (some aB))
          (flipRow (!hf) 3, j₁) (some c1)) (flipRow hf 1) vB.2 = some c1 := by
        rw [colAt_update_ne_col _ _ _ _ (fun heq ↦ hne₁ (Fin.ext (by dsimp at heq; omega)).symm)]
        exact h1_c1
      have hs1 : IsSafeVertex
          (Function.update (Function.update c vB (some aB)) (flipRow (!hf) 3, j₁) (some c1))
          (flipRow (!hf) 2, j₁) := by
        rw [flipRow_not_two]
        exact isSafeVertex_of_flip_corner (a := c1) (r₁ := 1) (r₂ := 0) (s := -d)
          (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
          (by rw [← flipRow_not_three, colAt_fin]; exact Function.update_self _ _ _)
          (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h1_c2)
      exact alpha_merge_top_patient (hf_a := hf) (hf := !hf) h hB hA' hnoSpec hnoDoc hndB
        hj hnfree hnsc hj₁ h0 h2 hs1
  · -- Case 2α4: (r3, j + 2d) ≠ some a; Alice colors (r3, j₁) with a
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 3, j₁) a :=
      isLegal_nextCol hemp hj₁
        (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)) h2_c1)
        h32
    obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
    have hs2 := isSafeVertex_of_flip_corner
      (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some a))
      (a := a) (r₁ := 2) (r₂ := 3) (s := -d)
      (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
      (by rw [colAt_fin]; exact Function.update_self _ _ _)
      (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
          exact colAt_of_ext hext h2)
    exact alpha_merge_top_patient (hf_a := hf) (hf := hf) h hB hA hnoSpec hnoDoc hndB
      hj hnfree hnsc hj₁ h0 h2 hs2

end Helpers

/-! ### 2. Case $2\alpha$ -/

section Case2Alpha

/-- **Case $2\alpha$** (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceX`): when Bob
colors a vertex of a non-free border in configuration $\alpha$ belonging to a block with at least
two columns, Alice merges the two adjacent blocks while preserving `ValidGridState` (handling
subcases $2\alpha 1$, $2\alpha 2.1$, $2\alpha 2.2$, $2\alpha 3$, $2\alpha 4$, $2\alpha 5$, and
$2\alpha 6$). -/
theorem step_case2_alpha {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    {isRight : Bool} (hj : IsBorderInDir c vB.2 isRight)
    (hnfree : ¬ IsFreeBorder c vB.2 isRight)
    (hnsc : ¬ IsSingleColBlock c vB.2)
    (halpha : IsAlphaBorder c docs vB.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hf, a, h0, h2, hd1, hd3, _⟩ := halpha
  obtain ⟨hb1, _, _, _, _⟩ := h.border_step_bounds hj
  let d := stepDir isRight
  let j₁ : Fin n := ⟨((vB.2 : ℤ) + d).toNat, by omega⟩
  have hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + d := Int.toNat_of_nonneg hb1.1
  obtain ⟨hemp, hne₁, _, hnd₁, _⟩ := not_inBlock_nextCol h hj hj₁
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
  have h2_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 2) vB.2 = some a :=
    colAt_of_ext (fun u b hu ↦ by
      rw [Function.update_of_ne (fun heq ↦ by subst heq; rw [hB.1] at hu; cases hu), hu]) h2
  by_cases h12 : colAt c (flipRow hf 1) ((vB.2 : ℤ) + 2 * d) = some a
  · -- Cases 2α2–2α6: (r1, j + 2d) = some a
    have haB_ne : aB ≠ a := fun heq ↦ by
      subst heq
      have hadj : (pathGraph 4 □ pathGraph n).Adj vB (flipRow hf 2, vB.2) := by
        rcases hvB_row with hr | hr
        · rw [show vB = (flipRow hf 1, vB.2) from Prod.ext hr rfl]
          exact adj_flip_vert hf (by rw [pathGraph_adj]; decide) vB.2
        · rw [show vB = (flipRow hf 3, vB.2) from Prod.ext hr rfl]
          exact adj_flip_vert hf (by rw [pathGraph_adj]; decide) vB.2
      exact hB.2 (flipRow hf 2, vB.2) hadj (by rw [← colAt_fin c]; exact h2)
    rcases hvB_row with hr1 | hr3
    · -- Bob colored (r1, j) with aB
      have h1_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 1) vB.2 = some aB := by
        rw [colAt_fin, show (flipRow hf 1, vB.2) = vB from Prod.ext hr1.symm rfl,
          Function.update_self]
      cases h3j : colAt c (flipRow hf 3) vB.2 with
      | none =>
        -- Case 2α3: (r3, j) uncolored
        by_cases h22 : colAt c (flipRow hf 2) ((vB.2 : ℤ) + 2 * d) = some aB
        · -- Case 2α3.2: (r2, j + 2d) = some aB; Alice colors (r3, j₁) with aB
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 3, j₁) aB :=
            isLegal_nextCol hemp hj₁
              (by rw [colAt_update_ne_row _ _ _ _
                    (by rw [hr1]; exact flipRow_ne_of_ne hf (by decide)), h3j]; simp)
              (colAt_adj_vert_ne h.proper
                ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)) h22)
          obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
          have hs2 := isSafeVertex_of_flip_corner
            (c := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j₁) (some aB))
            (a := aB) (r₁ := 2) (r₂ := 3) (s := d)
            (by rw [pathGraph_adj]; decide) (case2_stepDir_eq_one_or_neg_one isRight)
            (by rw [colAt_fin]; exact Function.update_self _ _ _)
            (by rw [show (j₁ : ℤ) + d = (vB.2 : ℤ) + 2 * d by omega]
                exact colAt_of_ext hext h22)
          exact alpha_merge_top_patient (hf_a := hf) (hf := hf) h hB hA hnoSpec hnoDoc hndB
            hj hnfree hnsc hj₁ h0 h2 hs2
        · -- Case 2α3.1: (r2, j + 2d) ≠ some aB; Alice colors (r2, j₁) with aB
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 2, j₁) aB :=
            isLegal_nextCol hemp hj₁
              (by rw [h2_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq).symm) h22
          have h1_c2 : colAt (Function.update (Function.update c vB (some aB))
              (flipRow hf 2, j₁) (some aB)) (flipRow hf 1) vB.2 = some aB := by
            rw [colAt_update_ne_col _ _ _ _
              (fun heq ↦ hne₁ (Fin.ext (by dsimp at heq; omega)).symm)]
            exact h1_c1
          exact alpha_merge_clean h hB hA hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2
            (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
              (isSafeVertex_of_flip_corner (a := aB) (r₁ := 1) (r₂ := 2) (s := -d)
                (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
                (by rw [colAt_fin]; exact Function.update_self _ _ _)
                (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]; exact h1_c2))
              (isSafe_update_self _ _ _)
              (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
      | some c3 =>
        -- Cases 2α4–2α6 (all four vertices of column j are colored)
        have h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some c3 := by
          rw [colAt_update_ne_row _ _ _ _ (by rw [hr1]; exact flipRow_ne_of_ne hf (by decide))]
          exact h3j
        exact alpha_cases456 h hB hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2 h1_c1 h3_c1 h12
    · -- Bob colored (r3, j) with aB
      have h3_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 3) vB.2 = some aB := by
        rw [colAt_fin, show (flipRow hf 3, vB.2) = vB from Prod.ext hr3.symm rfl,
          Function.update_self]
      cases h1j : colAt c (flipRow hf 1) vB.2 with
      | none =>
        -- Case 2α2: (r1, j) uncolored
        by_cases h22 : colAt c (flipRow hf 2) ((vB.2 : ℤ) + 2 * d) = some aB
        · -- Case 2α2.2: (r2, j + 2d) = some aB; Alice colors (r1, j₁) with aB
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 1, j₁) aB :=
            isLegal_nextCol hemp hj₁
              (by rw [colAt_update_ne_row _ _ _ _
                    (by rw [hr3]; exact flipRow_ne_of_ne hf (by decide)), h1j]; simp)
              (by rw [h12]; exact fun heq ↦ haB_ne (Option.some.inj heq).symm)
          obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
          exact alpha_merge_clean h hB hA hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2
            (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
              (isSafe_update_self _ _ _)
              (isSafeVertex_of_flip_corner (a := aB) (r₁ := 2) (r₂ := 1) (s := d)
                (by rw [pathGraph_adj]; decide) (case2_stepDir_eq_one_or_neg_one isRight)
                (by rw [colAt_fin]; exact Function.update_self _ _ _)
                (by rw [show (j₁ : ℤ) + d = (vB.2 : ℤ) + 2 * d by omega]
                    exact colAt_of_ext hext h22))
              (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
        · -- Case 2α2.1: (r2, j + 2d) ≠ some aB; Alice colors (r2, j₁) with aB
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 2, j₁) aB :=
            isLegal_nextCol hemp hj₁
              (by rw [h2_c1]; exact fun heq ↦ haB_ne (Option.some.inj heq).symm) h22
          obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
          exact alpha_merge_patient h hB hA hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2
            (p := (flipRow hf 1, j₁)) (d₁ := (flipRow hf 1, vB.2)) (d₂ := (flipRow hf 0, j₁))
            rfl (Or.inl rfl) (Or.inr rfl)
            (fun heq ↦ hne₁ (Prod.mk.inj heq).2.symm)
            (adj_nextCol_horiz hj₁ (flipRow hf 1))
            (adj_flip_vert hf (by rw [pathGraph_adj]; decide) j₁)
            (by rw [Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2.symm),
                  Function.update_of_ne (fun h' ↦
                    flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj h').1.trans hr3)),
                  ← colAt_fin c]; exact h1j)
            (update2_nextCol_none hemp hne₁ (by decide))
            (isSafeVertex_of_flip_vert (colAt_of_ext hext h0) (colAt_of_ext hext h2))
            (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
            (fun hd ↦ hd1 (isDoctor_cleanDocs_imp hd))
            (fun hd ↦ hnd₁ _ (isDoctor_cleanDocs_imp hd))
            (forall_row_flip hf (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
              (fun hne ↦ False.elim (hne rfl))
              (fun _ ↦ isSafe_update_self _ _ _)
              (fun _ ↦ isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))
      | some c1 =>
        -- Cases 2α4–2α6 (all four vertices of column j are colored)
        have h1_c1 : colAt (Function.update c vB (some aB)) (flipRow hf 1) vB.2 = some c1 := by
          rw [colAt_update_ne_row _ _ _ _ (by rw [hr3]; exact flipRow_ne_of_ne hf (by decide))]
          exact h1j
        exact alpha_cases456 h hB hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2 h1_c1 h3_c1 h12
  · -- Case 2α1: (r1, j + 2d) ≠ some a; Alice colors (r1, j₁) with a
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, j₁) a :=
      isLegal_nextCol hemp hj₁
        (colAt_adj_vert_ne hc₁ ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)) h2_c1)
        h12
    obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
    exact alpha_merge_clean h hB hA hnoSpec hnoDoc hndB hj hnfree hnsc hj₁ h0 h2
      (forall_row_flip hf (isSafeVertex_of_flip_row _ hf j₁ (Or.inl rfl))
        (isSafe_update_self _ _ _)
        (isSafeVertex_of_flip_corner (a := a) (r₁ := 2) (r₂ := 1) (s := -d)
          (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp [d])
          (by rw [colAt_fin]; exact Function.update_self _ _ _)
          (by rw [← sub_eq_add_neg, show (j₁ : ℤ) - d = (vB.2 : ℤ) by omega]
              exact colAt_of_ext hext h2))
        (isSafeVertex_of_flip_row _ hf j₁ (Or.inr rfl)))

end Case2Alpha

end Papers.arxiv_2412_17668
