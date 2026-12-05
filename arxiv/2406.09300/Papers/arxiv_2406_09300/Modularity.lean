module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Marin, Paaras Padhiar, "Nested
   Sequents for Quasi-transitive Modal Logics", arXiv:2406.09300 (v1),
   https://arxiv.org/abs/2406.09300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09300.CutElimination

/-!
# Modularity and Cut-Free Completeness for $\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}$

This module formalizes Section 4 (`\label{sec:modular}`, lines 875–1058) of Sonia Marin and Paaras
Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`), together
with non-vacuity witnesses and compiling counterexamples documenting source discrepancies:

- **Proposition 5** (`main.tex:897-903`): height- and cut-rank-preserving admissibility of
  weakening (`wk`) in `\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}` (`prop_wk_n4`).
- **Proposition 6** (`\label{prop:translation}`, `main.tex:905-939`): translation from
  `\mathsf{nK} + \Diamond_{\mathsf{k}\mathsf{X}}` to
  `\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}` (`prop_translation`).
- **Lemma 2** (`\label{lem:sysred}`, `main.tex:941-985`): system completion reduction from
  `\mathsf{nK} + \Diamond_{\mathsf{4}\hat{\mathsf{X}}}` to
  `\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}` (`lem_sysred`).
- **Soundness of `\mathsf{nK} + \Diamond_{\mathsf{4}\mathsf{X}}`** (`n4_soundness`): full proof
  using Lemma 3 (`lem_soundnesslemma`) and iterated-diamond lifting.
- **Theorem 3** (`\label{thm:modular}`, `main.tex:999-1057`): soundness and cut-free completeness
  `K + 4^X ⊢ A ↔ nK + ◇_{4 X} ⊢ A` (`thm_modular`).
- Non-vacuity and multi-modal correspondence witnesses on `X = {2, 3}`, finite quasi-transitive
  Kripke frames `(Fin 4, R)`, and `MultiModal.normalLogicClosure`.
- Compiling counterexamples for the three errata recorded in `README.md#formalization-notes`.

## Main declarations

- `prop_wk_n4` (Proposition 5), `deriv_k_to_n4`, `prop_translation` (Proposition 6).
- `dia4_stage_admissible`, `lem_sysred` (Lemma 2).
- `n4_soundness_deriv`, `n4_soundness`, `thm_modular` (Theorem 3).
- Non-vacuity examples and `README.md#formalization-notes` counterexamples in
  `section NonVacuityAndErrata`.

## Source correspondence

- `main.tex` (`\label{sec:modular}`, lines 875–1058).
-/

namespace Papers.arxiv_2406_09300

universe u

public section

section Modularity

variable {Atm : Type u}

/-! ### Proposition 5: Admissibility of Weakening in `nK + ◇_{4 X}` (`main.tex:897-903`) -/

/-- **Proposition 5** (`main.tex:897-903`): for any `X ⊆ { n : ℕ | n > 1 }`, height- and
cut-rank-preserving admissibility of `wk` holds in `nK + ◇_{4 X}` (and with arbitrary cut bound
`b`). -/
theorem prop_wk_n4_preserving {X : Set ℕ} (_hX : ∀ n ∈ X, 1 < n) {b : Option ℕ}
    {Γ : NestedSequent Atm} (d : Deriv ∅ X b Γ)
    (C : Context Atm) (Y Δ : NestedSequent Atm) (hΓ : Γ = C.fill Y) :
    ∃ d' : Deriv ∅ X b (C.fill (Y + Δ)), d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  wk_admissible d.height d le_rfl C Y Δ hΓ

/-- **Proposition 5** (`main.tex:897-903`): for any `X ⊆ { n : ℕ | n > 1 }`, weakening `wk` is
admissible in `nK + ◇_{4 X}`. -/
theorem prop_wk_n4 {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n)
    {C : Context Atm} {Y Δ : NestedSequent Atm}
    (h : N4Proves X (C.fill Y)) : N4Proves X (C.fill (Y + Δ)) := by
  rcases h with ⟨d⟩
  obtain ⟨d', _, _⟩ := prop_wk_n4_preserving hX d C Y Δ rfl
  exact ⟨d'⟩

/-! ### Proposition 6: Translation from `nK + ◇_{k X}` to `nK + ◇_{4 X}` (`main.tex:905-939`) -/

/-- Translation of arbitrary derivations from `Deriv X ∅ b` to `Deriv ∅ X b` for any
`X ⊆ { n : ℕ | n > 1 }` (`main.tex:908-939`). Each `◇_{k n}` step is simulated by
`◇_{4 n}` followed by `◇` and `wk`. -/
theorem deriv_k_to_n4 {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) {b : Option ℕ} :
    ∀ {Γ : NestedSequent Atm}, Deriv X ∅ b Γ → Nonempty (Deriv ∅ X b Γ)
  | _, .id C p Δ => ⟨.id C p Δ⟩
  | _, .or C A B Δ d => by
      obtain ⟨d'⟩ := deriv_k_to_n4 hX d
      exact ⟨.or C A B Δ d'⟩
  | _, .and C A B Δ d₁ d₂ => by
      obtain ⟨d₁'⟩ := deriv_k_to_n4 hX d₁
      obtain ⟨d₂'⟩ := deriv_k_to_n4 hX d₂
      exact ⟨.and C A B Δ d₁' d₂'⟩
  | _, .box C A Δ d => by
      obtain ⟨d'⟩ := deriv_k_to_n4 hX d
      exact ⟨.box C A Δ d'⟩
  | _, .dia C A Δ Ξ d => by
      obtain ⟨d'⟩ := deriv_k_to_n4 hX d
      exact ⟨.dia C A Δ Ξ d'⟩
  | _, .diak (n := n) hn C A Δs Δ_last Ξ hlen d => by
      obtain ⟨d'⟩ := deriv_k_to_n4 hX d
      have hn1 : 1 < n := hX n hn
      have hne : Δs ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hlen
        omega
      let Δs' : List (NestedSequent Atm) := Δs.dropLast
      let Δ_mid : NestedSequent Atm := Δs.getLast hne
      have hsplit : Δs = Δs' ++ [Δ_mid] := (List.dropLast_append_getLast hne).symm
      have hlen' : Δs'.length + 2 = n := by
        have hs := congrArg List.length hsplit
        simp only [List.length_append, List.length_singleton] at hs
        omega
      let C_dia : Context Atm :=
        C.compose (.addOuter (NestedSequent.singleton (.dia A) + Ξ)
          ((Context.chain Δs').compose (.box 0 (.hole 0))))
      have hwk_prem : C.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) +
            Ξ) =
          C_dia.fill (Δ_mid + NestedSequent.box (NestedSequent.singleton A + Δ_last)) := by
        simp only [C_dia, Context.fill_compose, Context.fill_addOuter, Context.fill_box,
          Context.fill_hole, hsplit, fill_chain_append, Context.fill_chain_cons,
          Context.fill_chain_nil, zero_add]
        congr 1; ac_rfl
      obtain ⟨d_wk, _, _⟩ := wk_admissible d'.height d' le_rfl C_dia
        (Δ_mid + NestedSequent.box (NestedSequent.singleton A + Δ_last))
        (NestedSequent.singleton (.dia A)) hwk_prem
      have hdia_prem : C_dia.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_last) + Δ_mid) =
          C_dia.fill ((Δ_mid + NestedSequent.box (NestedSequent.singleton A + Δ_last)) +
            NestedSequent.singleton (.dia A)) := by
        congr 1; ac_rfl
      have d_dia := Deriv.dia C_dia A Δ_last Δ_mid (castDeriv hdia_prem d_wk)
      let Δ_last' : NestedSequent Atm := Δ_mid + NestedSequent.box Δ_last
      have hdia4_prem : C.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs').fill
              (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last')) + Ξ) =
          C_dia.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box Δ_last + Δ_mid) := by
        simp only [C_dia, Δ_last', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
          Context.fill_hole, zero_add]
        congr 1; ac_rfl
      have d_dia4 := Deriv.dia4 hn C A Δs' Δ_last' Ξ hlen' (castDeriv hdia4_prem d_dia)
      have hconcl : C.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ) =
          C.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs').fill (NestedSequent.box Δ_last') + Ξ) := by
        simp only [Δ_last', hsplit, fill_chain_append, Context.fill_chain_cons,
          Context.fill_chain_nil]
      exact ⟨castDeriv hconcl d_dia4⟩
  | _, .dia4 hn _ _ _ _ _ _ _ => absurd hn (Set.notMem_empty _)
  | _, .cut C A Δ hbound d₁ d₂ => by
      obtain ⟨d₁'⟩ := deriv_k_to_n4 hX d₁
      obtain ⟨d₂'⟩ := deriv_k_to_n4 hX d₂
      exact ⟨.cut C A Δ hbound d₁' d₂'⟩

/-- **Proposition 6** (`\label{prop:translation}`, `main.tex:905-939`):
for any `X ⊆ { n : ℕ | n > 1 }` and nested sequent `Γ`, if `nK + ◇_{k X} ⊢ Γ`, then
`nK + ◇_{4 X} ⊢ Γ`. -/
theorem prop_translation {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) {Γ : NestedSequent Atm}
    (h : NKProves X Γ) : N4Proves X Γ := by
  rcases h with ⟨d⟩
  exact deriv_k_to_n4 hX d

/-! ### Lemma 2: System Completion Reduction (`main.tex:941-985`) -/

/-- Admissibility of `◇_{4 n}` for every `n ∈ completionStage X p` in `Deriv ∅ X b`
(main induction in Lemma 2, `main.tex:945-985`). -/
theorem dia4_stage_admissible {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {b : Option ℕ} :
    ∀ (p n : ℕ), n ∈ completionStage X p →
      ∀ (C : Context Atm) (A : Formula Atm) (Δs : List (NestedSequent Atm))
        (Δ_last Ξ : NestedSequent Atm),
        Δs.length + 2 = n →
        Deriv ∅ X b (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) + Ξ)) →
        Nonempty (Deriv ∅ X b (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ)))
  | 0, n, hn, C, A, Δs, Δ_last, Ξ, hlen, d => by
      rw [completionStage_zero] at hn
      exact ⟨.dia4 hn C A Δs Δ_last Ξ hlen d⟩
  | p + 1, n, hn, C, A, Δs, Δ_last, Ξ, hlen, d => by
      rw [completionStage_succ] at hn
      rcases hn with hp | ⟨m, hm, l, hl, rfl⟩
      · exact dia4_stage_admissible hX p n hp C A Δs Δ_last Ξ hlen d
      · have hm1 : 1 < m := gt_one_of_mem_completionStage hX hm
        have hl1 : 1 < l := gt_one_of_mem_completionStage hX hl
        let Δs₁ := Δs.take (l - 2)
        let Δs_rem := Δs.drop (l - 2)
        have hsplit_len : l - 2 ≤ Δs.length := by omega
        have hrem_ne : Δs_rem ≠ [] := by
          intro hnil
          have hlen_rem : Δs_rem.length = Δs.length - (l - 2) := List.length_drop
          rw [hnil, List.length_nil] at hlen_rem
          omega
        cases hrem : Δs_rem with
        | nil => exact absurd hrem hrem_ne
        | cons Δ_mid Δs₂ =>
          have hΔs_eq : Δs = Δs₁ ++ (Δ_mid :: Δs₂) := by
            simpa [Δs₁, Δs_rem, hrem] using (List.take_append_drop (l - 2) Δs).symm
          have hlen₁ : Δs₁.length + 2 = l := by
            have hl_eq : Δs₁.length = min (l - 2) Δs.length := List.length_take
            omega
          have hlen₂ : Δs₂.length + 2 = m := by
            have hs := congrArg List.length hΔs_eq
            simp only [List.length_append, List.length_cons] at hs
            omega
          let C_m : Context Atm :=
            C.compose (.addOuter (NestedSequent.singleton (.dia A) + Ξ)
              ((Context.chain Δs₁).compose (.box 0 (.hole Δ_mid))))
          have hwk_prem : C.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) + Ξ) =
              C_m.fill ((Context.chain Δs₂).fill
                (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last))) := by
            simp only [C_m, hΔs_eq, fill_chain_append, Context.fill_chain_cons,
              Context.fill_compose, Context.fill_addOuter, Context.fill_box, Context.fill_hole,
              zero_add]
            congr 1; ac_rfl
          obtain ⟨d_wk, _, _⟩ := wk_admissible d.height d le_rfl C_m
            ((Context.chain Δs₂).fill
              (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)))
            (NestedSequent.singleton (.dia A)) hwk_prem
          have hm_prem : C_m.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs₂).fill
                  (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) + 0) =
              C_m.fill ((Context.chain Δs₂).fill
                (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
                NestedSequent.singleton (.dia A)) := by
            simp only [add_zero]; congr 1; ac_rfl
          obtain ⟨d_m⟩ := dia4_stage_admissible hX p m hm C_m A Δs₂ Δ_last 0 hlen₂
            (castDeriv hm_prem d_wk)
          let Δ_last_l : NestedSequent Atm :=
            Δ_mid + (Context.chain Δs₂).fill (NestedSequent.box Δ_last)
          have hl_prem : C.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs₁).fill
                  (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last_l)) + Ξ) =
              C_m.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs₂).fill (NestedSequent.box Δ_last) + 0) := by
            simp only [C_m, Δ_last_l, Context.fill_compose, Context.fill_addOuter, Context.fill_box,
              Context.fill_hole, zero_add, add_zero]
            congr 1; ac_rfl
          obtain ⟨d_l⟩ := dia4_stage_admissible hX p l hl C A Δs₁ Δ_last_l Ξ hlen₁
            (castDeriv hl_prem d_m)
          have hconcl : C.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ) =
              C.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs₁).fill (NestedSequent.box Δ_last_l) + Ξ) := by
            simp only [Δ_last_l, hΔs_eq, fill_chain_append, Context.fill_chain_cons]
          exact ⟨castDeriv hconcl d_l⟩

/-- Translation of arbitrary derivations from `Deriv ∅ (completion X) b` to `Deriv ∅ X b` for
any `X ⊆ { n : ℕ | n > 1 }`. -/
theorem deriv_n4_completion_to_n4 {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {b : Option ℕ} :
    ∀ {Γ : NestedSequent Atm}, Deriv ∅ (completion X) b Γ → Nonempty (Deriv ∅ X b Γ)
  | _, .id C p Δ => ⟨.id C p Δ⟩
  | _, .or C A B Δ d => by
      obtain ⟨d'⟩ := deriv_n4_completion_to_n4 hX d
      exact ⟨.or C A B Δ d'⟩
  | _, .and C A B Δ d₁ d₂ => by
      obtain ⟨d₁'⟩ := deriv_n4_completion_to_n4 hX d₁
      obtain ⟨d₂'⟩ := deriv_n4_completion_to_n4 hX d₂
      exact ⟨.and C A B Δ d₁' d₂'⟩
  | _, .box C A Δ d => by
      obtain ⟨d'⟩ := deriv_n4_completion_to_n4 hX d
      exact ⟨.box C A Δ d'⟩
  | _, .dia C A Δ Ξ d => by
      obtain ⟨d'⟩ := deriv_n4_completion_to_n4 hX d
      exact ⟨.dia C A Δ Ξ d'⟩
  | _, .diak hn _ _ _ _ _ _ _ => absurd hn (Set.notMem_empty _)
  | _, .dia4 (n := n) hn C A Δs Δ_last Ξ hlen d => by
      obtain ⟨d'⟩ := deriv_n4_completion_to_n4 hX d
      obtain ⟨p, hp⟩ := mem_completion_iff.mp hn
      exact dia4_stage_admissible hX p n hp C A Δs Δ_last Ξ hlen d'
  | _, .cut C A Δ hbound d₁ d₂ => by
      obtain ⟨d₁'⟩ := deriv_n4_completion_to_n4 hX d₁
      obtain ⟨d₂'⟩ := deriv_n4_completion_to_n4 hX d₂
      exact ⟨.cut C A Δ hbound d₁' d₂'⟩

/-- **Lemma 2** (`\label{lem:sysred}`, `main.tex:941-985`):
for any `X ⊆ { n : ℕ | n > 1 }` and nested sequent `Γ`, if `nK + ◇_{4 \hat{X}} ⊢ Γ`, then
`nK + ◇_{4 X} ⊢ Γ`. -/
theorem lem_sysred {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) {Γ : NestedSequent Atm}
    (h : N4Proves (completion X) Γ) : N4Proves X Γ := by
  rcases h with ⟨d⟩
  exact deriv_n4_completion_to_n4 hX d

/-! ### Soundness of `nK + ◇_{4 X}` and Theorem 3 (`main.tex:999-1057`) -/

section SoundnessAndTheorem3

variable [Inhabited Atm]

/-- Helper equivalence stripping `∅` (`0.form`) from `0.form ∨ B` in `K + 4^X`. -/
private theorem hilbertEquiv_bot_or (X : Set ℕ) (B : Formula Atm) :
    HilbertEquiv X ((0 : NestedSequent Atm).form.or B) B := by
  have h0 := hilbertEquiv_form_zero (Atm := Atm) X
  have h1 : HilbertProves X (((0 : NestedSequent Atm).form.or B).imp (Formula.bot.or B)) :=
    HilbertProves.or_mono h0.1 (HilbertProves.imp_refl X B)
  have h2 : HilbertProves X ((Formula.bot.or B).imp B) := .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot]
    cases B.propEval v bBox <;> rfl
  exact ⟨HilbertProves.imp_trans h1 h2, HilbertProves.or_intro_right X _ _⟩

/-- Lifting a Hilbert implication inside any nested context `C`:
`K + 4^X ⊢ form(X₁) ⊃ form(X₂) → K + 4^X ⊢ form(C { X₁ }) ⊃ form(C { X₂ })`. -/
private theorem hilbertProves_form_context_mono {X : Set ℕ} (C : Context Atm)
    {X₁ X₂ : NestedSequent Atm} (h : HilbertProves X (X₁.form.imp X₂.form)) :
    HilbertProves X ((C.fill X₁).form.imp (C.fill X₂).form) := by
  induction C with
  | hole Δ =>
    simp only [Context.fill_hole]
    have eL := hilbertEquiv_form_add X Δ X₁
    have eR := hilbertEquiv_form_add X Δ X₂
    exact HilbertProves.imp_trans eL.1
      (HilbertProves.imp_trans (HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form) h) eR.2)
  | box Δ C ih =>
    simp only [Context.fill_box]
    have eL := hilbertEquiv_form_add_box X Δ (C.fill X₁)
    have eR := hilbertEquiv_form_add_box X Δ (C.fill X₂)
    exact HilbertProves.imp_trans eL.1
      (HilbertProves.imp_trans
        (HilbertProves.or_mono (HilbertProves.imp_refl X Δ.form) (HilbertProves.box_mono ih))
        eR.2)

/-- Lifting an axiom/provable sequent inside any nested context `C`:
if `K + 4^X ⊢ S.form`, then `K + 4^X ⊢ (C.fill S).form`. -/
private theorem hilbertProves_form_context_fill {X : Set ℕ} (C : Context Atm)
    {S : NestedSequent Atm} (h : HilbertProves X S.form) :
    HilbertProves X (C.fill S).form := by
  induction C with
  | hole Δ =>
    simp only [Context.fill_hole]
    exact .mp (hilbertEquiv_form_add X Δ S).2 (.mp (HilbertProves.or_intro_right X Δ.form S.form) h)
  | box Δ C ih =>
    simp only [Context.fill_box]
    exact .mp (hilbertEquiv_form_add_box X Δ (C.fill S)).2
      (.mp (HilbertProves.or_intro_right X Δ.form (C.fill S).form.box) (.nec ih))

/-- Soundness of the `◇` propagation step inside `K + 4^X`:
`K + 4^X ⊢ form((chain Δs).fill (box (B + Δ_last))) ⊃
  (◇^(Δs.length + 1) B ∨ form((chain Δs).fill (box Δ_last)))`. -/
private theorem hilbertProves_chain_box_dia_lift (X : Set ℕ) (B : Formula Atm)
    (Δ_last : NestedSequent Atm) :
    ∀ (Δs : List (NestedSequent Atm)),
      HilbertProves X
        (((Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last))).form.imp
         ((Formula.diaIter (Δs.length + 1) B).or
          ((Context.chain Δs).fill (NestedSequent.box Δ_last)).form))
  | [] => by
      simp only [Context.fill_chain_nil, List.length_nil, Nat.zero_add,
        Formula.diaIter_succ, Formula.diaIter_zero]
      have eL := hilbertEquiv_form_add_box X 0 (NestedSequent.singleton B + Δ_last)
      have eR := hilbertEquiv_form_add_box X 0 Δ_last
      rw [zero_add] at eL eR
      have ebL := hilbertEquiv_bot_or X (NestedSequent.singleton B + Δ_last).form.box
      have ebR := hilbertEquiv_bot_or X Δ_last.form.box
      have eS := hilbertEquiv_form_singleton_add X B Δ_last
      have hmid := HilbertProves.imp_trans (HilbertProves.box_mono eS.1)
        (HilbertProves.box_or_imp_dia_or_box X B Δ_last.form)
      exact HilbertProves.imp_trans eL.1
        (HilbertProves.imp_trans ebL.1
          (HilbertProves.imp_trans hmid
            (HilbertProves.or_mono (HilbertProves.imp_refl X _)
              (HilbertProves.imp_trans ebR.2 eR.2))))
  | Δ₀ :: Δs => by
      have ih := hilbertProves_chain_box_dia_lift X B Δ_last Δs
      simp only [Context.fill_chain_cons, List.length_cons]
      let Q := ((Context.chain Δs).fill (NestedSequent.box Δ_last)).form
      let D := Formula.diaIter (Δs.length + 1) B
      have eL := hilbertEquiv_form_add_box X 0
        (Δ₀ + (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last)))
      have eR := hilbertEquiv_form_add_box X 0
        (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last))
      rw [zero_add] at eL eR
      have ebL := hilbertEquiv_bot_or X
        (Δ₀ + (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton B + Δ_last))).form.box
      have ebR := hilbertEquiv_bot_or X
        (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)).form.box
      have eaL := hilbertEquiv_form_add X Δ₀
        ((Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last)))
      have eaR := hilbertEquiv_form_add X Δ₀
        ((Context.chain Δs).fill (NestedSequent.box Δ_last))
      have hcomm : HilbertProves X
          ((Δ₀.form.or (D.or Q)).imp (D.or (Δ₀.form.or Q))) := .taut fun v bBox ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or]
        cases Δ₀.form.propEval v bBox <;> cases D.propEval v bBox <;>
          cases Q.propEval v bBox <;> rfl
      have h_in_box : HilbertProves X
          (((Δ₀ + (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton B + Δ_last))).form).imp
            (D.or (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)).form)) :=
        HilbertProves.imp_trans (HilbertEquiv.mp eaL)
          (HilbertProves.imp_trans
            (HilbertProves.or_mono (HilbertProves.imp_refl X Δ₀.form) ih)
            (HilbertProves.imp_trans hcomm
              (HilbertProves.or_mono (HilbertProves.imp_refl X D) (HilbertEquiv.mpr eaR))))
      have h_dist := HilbertProves.imp_trans (HilbertProves.box_mono h_in_box)
        (HilbertProves.box_or_imp_dia_or_box X D
          (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)).form)
      have h_dia_eq : D.dia = Formula.diaIter ((Δ₀ :: Δs).length + 1) B := by
        simp [D, Formula.diaIter_succ]
      rw [h_dia_eq] at h_dist
      exact HilbertProves.imp_trans (HilbertEquiv.mp eL)
        (HilbertProves.imp_trans (HilbertEquiv.mp ebL)
          (HilbertProves.imp_trans h_dist
            (HilbertProves.or_mono (HilbertProves.imp_refl X _)
              (HilbertProves.imp_trans (HilbertEquiv.mpr ebR) (HilbertEquiv.mpr eR)))))

/-- Soundness of `◇_{4 n}` (`main.tex:1010-1056`):
`K + 4^X ⊢ form(C { ◇ A, (chain Δs).fill [◇ A, Δ_last], Ξ }) ⊃
  form(C { ◇ A, (chain Δs).fill [Δ_last], Ξ })` when `Δs.length + 2 ∈ X`. -/
private theorem hilbertProves_dia4_rule {X : Set ℕ} {n : ℕ} (hn : n ∈ X) (C : Context Atm)
    (A : Formula Atm) (Δs : List (NestedSequent Atm)) (Δ_last Ξ : NestedSequent Atm)
    (hlen : Δs.length + 2 = n) :
    HilbertProves X
      ((C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) + Ξ)).form.imp
       (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ)).form) := by
  let S₁ := (Context.chain Δs).fill
    (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last))
  let S₂ := (Context.chain Δs).fill (NestedSequent.box Δ_last)
  have hlift := hilbertProves_chain_box_dia_lift X (Formula.dia A) Δ_last Δs
  have h_lift_ax : HilbertProves X
      ((S₁.form).imp ((Formula.diaIter n A).or S₂.form)) := by
    have heq : Formula.diaIter (Δs.length + 1) (.dia A) = Formula.diaIter n A := by
      have hshift : ∀ k : ℕ, Formula.diaIter k (.dia A) = Formula.diaIter (k + 1) A := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => simp [Formula.diaIter_succ, ihk]
      rw [hshift, ← hlen]
    simpa only [heq] using hlift
  have h_collapse : HilbertProves X ((Formula.diaIter n A).imp (.dia A)) :=
    HilbertProves.ax4 hn A
  have h_s1_s2 : HilbertProves X (S₁.form.imp ((Formula.dia A).or S₂.form)) :=
    HilbertProves.imp_trans h_lift_ax
      (HilbertProves.or_mono h_collapse (HilbertProves.imp_refl X S₂.form))
  have h_inner : HilbertProves X
      ((NestedSequent.singleton (.dia A) + S₁ + Ξ).form.imp
        (NestedSequent.singleton (.dia A) + S₂ + Ξ).form) := by
    have eL := hilbertEquiv_form_add X (NestedSequent.singleton (.dia A) + S₁) Ξ
    have eR := hilbertEquiv_form_add X (NestedSequent.singleton (.dia A) + S₂) Ξ
    have eL1 := hilbertEquiv_form_singleton_add X (.dia A) S₁
    have eR1 := hilbertEquiv_form_singleton_add X (.dia A) S₂
    have hcontract : HilbertProves X
        (((Formula.dia A).or ((Formula.dia A).or S₂.form)).imp
          ((Formula.dia A).or S₂.form)) := .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or]
      cases (Formula.dia A).propEval v bBox <;> cases S₂.form.propEval v bBox <;> rfl
    have hstep := HilbertProves.or_mono (HilbertProves.imp_refl X (Formula.dia A)) h_s1_s2
    have hmid := HilbertProves.imp_trans eL1.1
      (HilbertProves.imp_trans hstep (HilbertProves.imp_trans hcontract eR1.2))
    exact HilbertProves.imp_trans eL.1
      (HilbertProves.imp_trans (HilbertProves.or_mono hmid (HilbertProves.imp_refl X Ξ.form)) eR.2)
  exact hilbertProves_form_context_mono C h_inner

/-- Soundness of `◇`: `K + 4^X ⊢ form(C { ◇ A, [A, Δ], Ξ }) ⊃ form(C { ◇ A, [Δ], Ξ })`. -/
private theorem hilbertProves_dia_rule (X : Set ℕ) (C : Context Atm)
    (A : Formula Atm) (Δ Ξ : NestedSequent Atm) :
    HilbertProves X
      ((C.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ)).form.imp
       (C.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ + Ξ)).form) := by
  have hlift := hilbertProves_chain_box_dia_lift X A Δ []
  simp only [Context.fill_chain_nil, List.length_nil, Nat.zero_add,
    Formula.diaIter_succ, Formula.diaIter_zero] at hlift
  have h_inner : HilbertProves X
      ((NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ).form.imp
        (NestedSequent.singleton (.dia A) + NestedSequent.box Δ + Ξ).form) := by
    have eL := hilbertEquiv_form_add X
      (NestedSequent.singleton (.dia A) + NestedSequent.box (NestedSequent.singleton A + Δ)) Ξ
    have eR := hilbertEquiv_form_add X
      (NestedSequent.singleton (.dia A) + NestedSequent.box Δ) Ξ
    have eL1 := hilbertEquiv_form_singleton_add X (.dia A)
      (NestedSequent.box (NestedSequent.singleton A + Δ))
    have eR1 := hilbertEquiv_form_singleton_add X (.dia A) (NestedSequent.box Δ)
    have hcontract : HilbertProves X
        (((Formula.dia A).or ((Formula.dia A).or (NestedSequent.box Δ).form)).imp
          ((Formula.dia A).or (NestedSequent.box Δ).form)) := .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or]
      cases (Formula.dia A).propEval v bBox <;> cases (NestedSequent.box Δ).form.propEval v bBox <;>
        rfl
    have hstep := HilbertProves.or_mono (HilbertProves.imp_refl X (Formula.dia A)) hlift
    have hmid := HilbertProves.imp_trans eL1.1
      (HilbertProves.imp_trans hstep (HilbertProves.imp_trans hcontract eR1.2))
    exact HilbertProves.imp_trans eL.1
      (HilbertProves.imp_trans (HilbertProves.or_mono hmid (HilbertProves.imp_refl X Ξ.form)) eR.2)
  exact hilbertProves_form_context_mono C h_inner

/-- Soundness of `∨`: `K + 4^X ⊢ form(C { A, B, Δ }) ⊃ form(C { A ∨ B, Δ })`. -/
private theorem hilbertProves_or_rule (X : Set ℕ) (C : Context Atm)
    (A B : Formula Atm) (Δ : NestedSequent Atm) :
    HilbertProves X
      ((C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ)).form.imp
       (C.fill (NestedSequent.singleton (.or A B) + Δ)).form) := by
  have eL := hilbertEquiv_form_add X (NestedSequent.singleton A + NestedSequent.singleton B) Δ
  have eLA := hilbertEquiv_form_singleton_add X A (NestedSequent.singleton B)
  have eLB := hilbertEquiv_form_singleton_add X B 0
  simp only [add_zero] at eLB
  have eR := hilbertEquiv_form_add X (NestedSequent.singleton (.or A B)) Δ
  have eR1 := hilbertEquiv_form_singleton_add X (.or A B) 0
  simp only [add_zero] at eR1
  have h0 := hilbertEquiv_form_zero (Atm := Atm) X
  have hp : HilbertProves X
      ((A.or (B.or Formula.bot)).imp ((A.or B).or Formula.bot)) := .taut fun v bBox ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot]
    cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl
  have h_top : HilbertProves X
      ((NestedSequent.singleton A + NestedSequent.singleton B + Δ).form.imp
        (NestedSequent.singleton (.or A B) + Δ).form) := by
    have h1 := HilbertProves.or_mono (HilbertProves.imp_refl X A)
      (HilbertProves.imp_trans eLB.1
        (HilbertProves.or_mono (HilbertProves.imp_refl X B) h0.1))
    have h2 := HilbertProves.or_mono (HilbertProves.imp_refl X (A.or B)) h0.2
    have hpair := HilbertProves.imp_trans eLA.1
      (HilbertProves.imp_trans h1 (HilbertProves.imp_trans hp (HilbertProves.imp_trans h2 eR1.2)))
    exact HilbertProves.imp_trans eL.1
      (HilbertProves.imp_trans (HilbertProves.or_mono hpair (HilbertProves.imp_refl X Δ.form)) eR.2)
  exact hilbertProves_form_context_mono C h_top

/-- Soundness of `□`: `K + 4^X ⊢ form(C { [A], Δ }) ⊃ form(C { □ A, Δ })`. -/
private theorem hilbertProves_box_rule (X : Set ℕ) (C : Context Atm)
    (A : Formula Atm) (Δ : NestedSequent Atm) :
    HilbertProves X
      ((C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ)).form.imp
       (C.fill (NestedSequent.singleton (.box A) + Δ)).form) := by
  have h_top : HilbertProves X
      ((NestedSequent.box (NestedSequent.singleton A) + Δ).form.imp
        (NestedSequent.singleton (.box A) + Δ).form) := by
    have eL := hilbertEquiv_form_add X (NestedSequent.box (NestedSequent.singleton A)) Δ
    have eR := hilbertEquiv_form_add X (NestedSequent.singleton (.box A)) Δ
    have eLb := hilbertEquiv_form_add_box X 0 (NestedSequent.singleton A)
    rw [zero_add] at eLb
    have eb := hilbertEquiv_bot_or X (NestedSequent.singleton A).form.box
    have eA := hilbertEquiv_form_singleton_add X A 0
    simp only [add_zero] at eA
    have h0 := hilbertEquiv_form_zero (Atm := Atm) X
    have hp1 : HilbertProves X ((A.or Formula.bot).imp A) := .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot]
      cases A.propEval v bBox <;> rfl
    have hbox_to_A : HilbertProves X ((NestedSequent.singleton A).form.box.imp A.box) :=
      HilbertProves.box_mono
        (HilbertProves.imp_trans eA.1
          (HilbertProves.imp_trans (HilbertProves.or_mono (HilbertProves.imp_refl X A) h0.1) hp1))
    have eR1 := hilbertEquiv_form_singleton_add X (.box A) 0
    simp only [add_zero] at eR1
    have htoR := HilbertProves.imp_trans (HilbertProves.or_intro_left X A.box _) eR1.2
    have hbox_part := HilbertProves.imp_trans eLb.1
      (HilbertProves.imp_trans eb.1 (HilbertProves.imp_trans hbox_to_A htoR))
    exact HilbertProves.imp_trans eL.1
      (HilbertProves.imp_trans
        (HilbertProves.or_mono hbox_part (HilbertProves.imp_refl X Δ.form)) eR.2)
  exact hilbertProves_form_context_mono C h_top

/-- Soundness of `∧` using `hilbertProves_form_context_and` from `Hilbert.lean`:
from `⊢ form(C { A, Δ })` and `⊢ form(C { B, Δ })`, deduce `⊢ form(C { A ∧ B, Δ })`. -/
private theorem hilbertProves_and_rule {X : Set ℕ} (C : Context Atm)
    {A B : Formula Atm} {Δ : NestedSequent Atm}
    (hA : HilbertProves X (C.fill (NestedSequent.singleton A + Δ)).form)
    (hB : HilbertProves X (C.fill (NestedSequent.singleton B + Δ)).form) :
    HilbertProves X (C.fill (NestedSequent.singleton (.and A B) + Δ)).form := by
  let C' := C.addInner Δ
  have hA' : HilbertProves X (C'.fill (NestedSequent.singleton A)).form := by
    have heq : C'.fill (NestedSequent.singleton A) = C.fill (NestedSequent.singleton A + Δ) := by
      simp only [C', Context.fill_addInner]; congr 1; ac_rfl
    rwa [heq]
  have hB' : HilbertProves X (C'.fill (NestedSequent.singleton B)).form := by
    have heq : C'.fill (NestedSequent.singleton B) = C.fill (NestedSequent.singleton B + Δ) := by
      simp only [C', Context.fill_addInner]; congr 1; ac_rfl
    rwa [heq]
  have hand := hilbertProves_form_context_and C' hA' hB'
  have heq : C'.fill (NestedSequent.singleton (.and A B)) =
      C.fill (NestedSequent.singleton (.and A B) + Δ) := by
    simp only [C', Context.fill_addInner]; congr 1; ac_rfl
  rwa [heq] at hand

/-- Soundness of `id`: `K + 4^X ⊢ form(C { p, \bar{p}, Δ })`. -/
private theorem hilbertProves_id_rule (X : Set ℕ) (C : Context Atm)
    (p : Atm) (Δ : NestedSequent Atm) :
    HilbertProves X
      (C.fill (NestedSequent.singleton (.var p) +
        NestedSequent.singleton (.negVar p) + Δ)).form := by
  apply hilbertProves_form_context_fill C
  have e1 := hilbertEquiv_form_add X
    (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p)) Δ
  have eA := hilbertEquiv_form_singleton_add X (.var p) (NestedSequent.singleton (.negVar p))
  have eB := hilbertEquiv_form_singleton_add X (.negVar p) 0
  simp only [add_zero] at eB
  have h_pp : HilbertProves X
      ((Formula.var p).or ((Formula.negVar p).or (0 : NestedSequent Atm).form)) :=
    .taut fun v bBox ↦ by
      simp only [Formula.propEval_or, Formula.propEval_var, Formula.propEval_negVar]
      cases v p <;> rfl
  exact .mp e1.2 (.mp (HilbertProves.or_intro_left X _ Δ.form)
    (.mp eA.2 (.mp (HilbertProves.or_mono (HilbertProves.imp_refl X (.var p)) eB.2) h_pp)))

/-- Soundness of `Deriv ∅ X b Γ` (hence `N4Proves X Γ` when `b = some 0`) with respect to
`HilbertProves X Γ.form` (`main.tex:1009-1056`). -/
theorem n4_soundness_deriv {X : Set ℕ} {b : Option ℕ} :
    ∀ {Γ : NestedSequent Atm}, Deriv ∅ X b Γ → HilbertProves X Γ.form
  | _, .id C p Δ => hilbertProves_id_rule X C p Δ
  | _, .or C A B Δ d =>
      .mp (hilbertProves_or_rule X C A B Δ) (n4_soundness_deriv d)
  | _, .and C _ _ _ d₁ d₂ =>
      hilbertProves_and_rule C (n4_soundness_deriv d₁) (n4_soundness_deriv d₂)
  | _, .box C A Δ d =>
      .mp (hilbertProves_box_rule X C A Δ) (n4_soundness_deriv d)
  | _, .dia C A Δ Ξ d =>
      .mp (hilbertProves_dia_rule X C A Δ Ξ) (n4_soundness_deriv d)
  | _, .diak hn _ _ _ _ _ _ _ => absurd hn (Set.notMem_empty _)
  | _, .dia4 hn C A Δs Δ_last Ξ hlen d =>
      .mp (hilbertProves_dia4_rule hn C A Δs Δ_last Ξ hlen) (n4_soundness_deriv d)
  | _, .cut C A Δ _ d₁ d₂ => by
      have h1 := n4_soundness_deriv d₁
      have h2 := n4_soundness_deriv d₂
      have he1 : (C.addInner Δ).fill (NestedSequent.singleton A) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [Context.fill_addInner]; congr 1; ac_rfl
      have he2 : (C.addInner Δ).fill (NestedSequent.singleton A.neg) =
          C.fill (NestedSequent.singleton A.neg + Δ) := by
        simp only [Context.fill_addInner]; congr 1; ac_rfl
      have hand := hilbertProves_form_context_and (C.addInner Δ) (he1 ▸ h1) (he2 ▸ h2)
      have hbot : HilbertProves X ((A.and A.neg).imp (0 : NestedSequent Atm).form) := by
        have h0 := hilbertEquiv_form_zero (Atm := Atm) X
        have ht : HilbertProves X ((A.and A.neg).imp Formula.bot) := .taut fun v bBox ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_neg,
            Formula.propEval_bot]
          cases A.propEval v bBox <;> rfl
        exact HilbertProves.imp_trans ht h0.2
      have hlift := lem_soundnesslemma (C.addInner Δ) hbot
      have hzero_bot : HilbertProves X
          (((C.addInner Δ).fill (NestedSequent.singleton (0 : NestedSequent Atm).form)).form.imp
            (C.fill Δ).form) := by
        have hbot_eq : HilbertProves X
            ((NestedSequent.singleton (0 : NestedSequent Atm).form).form.imp
              (0 : NestedSequent Atm).form) := by
          have e := hilbertEquiv_form_singleton_add X (0 : NestedSequent Atm).form 0
          simp only [add_zero] at e
          have ht : HilbertProves X
              (((0 : NestedSequent Atm).form.or (0 : NestedSequent Atm).form).imp
                (0 : NestedSequent Atm).form) := .taut fun v bBox ↦ by
            simp only [Formula.propEval_imp, Formula.propEval_or]
            cases (0 : NestedSequent Atm).form.propEval v bBox <;> rfl
          exact HilbertProves.imp_trans e.1 ht
        have heq : (C.addInner Δ).fill 0 = C.fill Δ := by
          simp only [Context.fill_addInner, add_zero]
        simpa only [heq] using hilbertProves_form_context_mono (C.addInner Δ) hbot_eq
      exact .mp hzero_bot (.mp hlift hand)

/-- Cut-free soundness of `nK + ◇_{4 X}` with respect to `K + 4^X`. -/
theorem n4_soundness {X : Set ℕ} {Γ : NestedSequent Atm} (h : N4Proves X Γ) :
    HilbertProves X Γ.form := by
  rcases h with ⟨d⟩
  exact n4_soundness_deriv d

/-- **Theorem 3** (`\label{thm:modular}`, `main.tex:999-1057`):
for any `X ⊆ { n : ℕ | n > 1 }` and formula `A`, `K + 4^X ⊢ A ↔ nK + ◇_{4 X} ⊢ A`. -/
theorem thm_modular {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) (A : Formula Atm) :
    HilbertProves X A ↔ N4Proves X (NestedSequent.singleton A) := by
  constructor
  · intro h
    have h1 : NKProves (completion X) (NestedSequent.singleton A) := cor_firstresult hX h
    have h2 : N4Proves (completion X) (NestedSequent.singleton A) :=
      prop_translation (fun _ hn ↦ gt_one_of_mem_completion hX hn) h1
    exact lem_sysred hX h2
  · intro h
    have hs := n4_soundness h
    have e := hilbertEquiv_form_singleton_add X A 0
    simp only [add_zero] at e
    have h0 := hilbertEquiv_form_zero (Atm := Atm) X
    have hp : HilbertProves X ((A.or Formula.bot).imp A) := .taut fun v bBox ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot]
      cases A.propEval v bBox <;> rfl
    exact .mp hp (.mp (HilbertProves.or_mono (HilbertProves.imp_refl X A) h0.1) (.mp e.1 hs))

end SoundnessAndTheorem3

end Modularity

/-! ### Non-Vacuity Witnesses and Errata Counterexamples -/

section NonVacuityAndErrata

private theorem mem_twoThree_gt_one : ∀ n ∈ ({2, 3} : Set ℕ), 1 < n := by
  intro n hn
  rcases hn with rfl | rfl <;> omega

/-- Non-vacuity witness (`main.tex:878`): completion is non-modular because `6 ∈ \widehat{\{3, 4\}}`
while `6 ∉ \widehat{\{3\}} ∪ \widehat{\{4\}}` (since every element of `\widehat{\{3\}}` is `≡ 1
(mod 2)` and every element of `\widehat{\{4\}}` is `≡ 1 (mod 3)`). -/
theorem nonvacuity_completion_non_modular :
    (6 ∈ completion ({3, 4} : Set ℕ)) ∧
    (6 ∉ completion ({3} : Set ℕ) ∪ completion ({4} : Set ℕ)) := by
  constructor
  · refine mem_completion_iff.mpr ⟨1, ?_⟩
    rw [completionStage_succ, completionStage_zero]
    exact Or.inr ⟨3, Or.inl rfl, 4, Or.inr rfl, by decide⟩
  · have h3_mod : ∀ p k : ℕ, k ∈ completionStage ({3} : Set ℕ) p → k % 2 = 1 := by
      intro p
      induction p with
      | zero =>
        intro k hk
        rw [completionStage_zero, Set.mem_singleton_iff] at hk
        omega
      | succ p ih =>
        intro k hk
        rw [completionStage_succ] at hk
        rcases hk with hp | ⟨m, hm, n, hn, rfl⟩
        · exact ih k hp
        · have hm' := ih m hm
          have hn' := ih n hn
          omega
    have h4_mod : ∀ p k : ℕ, k ∈ completionStage ({4} : Set ℕ) p → k % 3 = 1 := by
      intro p
      induction p with
      | zero =>
        intro k hk
        rw [completionStage_zero, Set.mem_singleton_iff] at hk
        omega
      | succ p ih =>
        intro k hk
        rw [completionStage_succ] at hk
        rcases hk with hp | ⟨m, hm, n, hn, rfl⟩
        · exact ih k hp
        · have hm' := ih m hm
          have hn' := ih n hn
          omega
    rintro (h6_3 | h6_4)
    · rcases mem_completion_iff.mp h6_3 with ⟨p, hp⟩
      have h := h3_mod p 6 hp
      omega
    · rcases mem_completion_iff.mp h6_4 with ⟨p, hp⟩
      have h := h4_mod p 6 hp
      omega

/-- Joint non-vacuity witness on `{2, 3}`: `◇^4 p ⊃ ◇ p` is cut-free provable in
both `nK + ◇_{4 {2,3}}` and `K + 4^{2,3}`, is valid on every finite `(2,3)`-quasi-transitive
Kripke frame `(Fin 4, R)`, and embeds into `MultiModal.normalLogicClosure`. -/
theorem nonvacuity_modular_example (p : ℕ) :
    N4Proves ({2, 3} : Set ℕ)
      (NestedSequent.singleton ((Formula.diaIter 4 (.var p)).imp (.dia (.var p)))) ∧
    HilbertProves ({2, 3} : Set ℕ) ((Formula.diaIter 4 (.var p)).imp (.dia (.var p))) ∧
    ((Formula.diaIter 4 (.var p)).imp (.dia (.var p))).toMultiModal ∈
      MultiModal.normalLogicClosure (quasiTransMultiModalAxioms ({2, 3} : Set ℕ)) ∧
    (∀ (R : SetRel (Fin 4) (Fin 4)),
      (∀ n ∈ ({2, 3} : Set ℕ), IsQuasiTransitive n R) →
      ((Formula.diaIter 4 (.var p)).imp (.dia (.var p))).toModalFormula.ValidOnFrame R) := by
  have h4 : HilbertProves ({2, 3} : Set ℕ) ((Formula.diaIter 4 (.var p)).imp (.dia (.var p))) := by
    have h2 : HilbertProves ({2, 3} : Set ℕ) ((Formula.diaIter 2 (.var p)).imp (.dia (.var p))) :=
      HilbertProves.ax4 (Or.inl rfl) (.var p)
    have h3 : HilbertProves ({2, 3} : Set ℕ) ((Formula.diaIter 3 (.var p)).imp (.dia (.var p))) :=
      HilbertProves.ax4 (Or.inr rfl) (.var p)
    have h4to3 : HilbertProves ({2, 3} : Set ℕ)
        ((Formula.diaIter 4 (.var p)).imp (Formula.diaIter 3 (.var p))) := by
      simpa only [Formula.diaIter_succ, Formula.diaIter_zero] using
        HilbertProves.dia_mono (HilbertProves.dia_mono h2)
    exact HilbertProves.imp_trans h4to3 h3
  refine ⟨(thm_modular mem_twoThree_gt_one _).mp h4, h4,
    toMultiModal_mem_normalLogicClosure_of_hilbertProves h4,
    fun R hR ↦ HilbertProves.validOnFrame hR h4⟩

/-- Non-trivial non-reflexive `(2,3)`-quasi-transitive frame on `Fin 4`: worlds `2, 3` can reach
the `{0, 1}` cluster without loops at `2` or `3`, satisfying `IsQuasiTransitive n R` for all
`n ∈ {2, 3}` while falsifying reflexivity (`¬ (2, 2) ∈ R`). -/
theorem nonvacuity_fin4_quasi_transitive_frame :
    (∀ n ∈ ({2, 3} : Set ℕ), IsQuasiTransitive n ({ x : Fin 4 × Fin 4 | x.2.val < 2 })) ∧
    ((2, 2) ∉ ({ x : Fin 4 × Fin 4 | x.2.val < 2 })) ∧
    (∃ u v : Fin 4,
      (u, v) ∈ ({ x : Fin 4 × Fin 4 | x.2.val < 2 }) ∧
      (v, u) ∉ ({ x : Fin 4 × Fin 4 | x.2.val < 2 })) := by
  refine ⟨?_, by decide, 2, 0, by decide, by decide⟩
  intro n hn
  rw [isQuasiTransitive_iff_validOnFrame_ax4 _ n 0]
  rcases hn with rfl | rfl
  · intro V u
    simp only [Formula.imp_def, Formula.diaIter_succ, Formula.diaIter_zero,
      Formula.toModalFormula_or, ModalFormula.satisfies_or, Formula.satisfies_toModalFormula_neg,
      Formula.toModalFormula_dia, ModalFormula.satisfies_dia, Formula.toModalFormula_var,
      ModalFormula.satisfies_var]
    by_cases h : ∃ v : Fin 4, (u, v) ∈ { x : Fin 4 × Fin 4 | x.2.val < 2 } ∧
        ∃ w : Fin 4, (v, w) ∈ { x : Fin 4 × Fin 4 | x.2.val < 2 } ∧ w ∈ V 0
    · rcases h with ⟨v, _, w, hvw, hw⟩
      exact Or.inr ⟨w, hvw, hw⟩
    · exact Or.inl h
  · intro V u
    simp only [Formula.imp_def, Formula.diaIter_succ, Formula.diaIter_zero,
      Formula.toModalFormula_or, ModalFormula.satisfies_or, Formula.satisfies_toModalFormula_neg,
      Formula.toModalFormula_dia, ModalFormula.satisfies_dia, Formula.toModalFormula_var,
      ModalFormula.satisfies_var]
    by_cases h : ∃ v₁ : Fin 4, (u, v₁) ∈ { x : Fin 4 × Fin 4 | x.2.val < 2 } ∧
        ∃ v₂ : Fin 4, (v₁, v₂) ∈ { x : Fin 4 × Fin 4 | x.2.val < 2 } ∧
          ∃ w : Fin 4, (v₂, w) ∈ { x : Fin 4 × Fin 4 | x.2.val < 2 } ∧ w ∈ V 0
    · rcases h with ⟨_, _, _, _, w, hvw, hw⟩
      exact Or.inr ⟨w, hvw, hw⟩
    · exact Or.inl h

/-- **Erratum 1 counterexample** (`main.tex:127, 243-249, 857`): Definition 2 defines
`deg(B ∧ C) = deg(B ∨ C) = deg B + deg C` without `+ 1`. On propositional formulas `p ∧ q`,
`degree = 0` (`< size = 3`), and there exists a derivation `d` in `nK + cut` that uses `cut`
(`0 < d.maxCutSize`, so `d` is not cut-free) yet has `d.cutRank = 0`. -/
theorem erratum1_degree_zero_compound (p q : ℕ) :
    (Formula.and (.var p) (.var q)).degree = 0 ∧
    1 < (Formula.and (.var p) (.var q)).size ∧
    ∃ (Γ : NestedSequent ℕ) (d : Deriv ∅ ∅ none Γ),
      d.cutRank = 0 ∧ 0 < d.maxCutSize := by
  refine ⟨by simp, by simp, ?_⟩
  let A : Formula ℕ := Formula.and (.var p) (.var q)
  let Δ : NestedSequent ℕ := NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p)
  let c₁ : Deriv ∅ ∅ none ((Context.hole 0).fill (NestedSequent.singleton A + Δ)) :=
    castDeriv (by simp only [Δ, Context.fill_hole, zero_add]; ac_rfl)
      (.id (.hole 0) p (NestedSequent.singleton A))
  let c₂ : Deriv ∅ ∅ none ((Context.hole 0).fill (NestedSequent.singleton A.neg + Δ)) :=
    castDeriv (by simp only [Δ, Context.fill_hole, zero_add]; ac_rfl)
      (.id (.hole 0) p (NestedSequent.singleton A.neg))
  let d : Deriv ∅ ∅ none ((Context.hole 0).fill Δ) :=
    .cut (.hole 0) A Δ (fun _ h ↦ by cases h) c₁ c₂
  refine ⟨(Context.hole 0).fill Δ, d, ?_, ?_⟩
  · change (Deriv.cut (.hole 0) A Δ _ c₁ c₂).cutRank = 0
    rw [Deriv.cutRank_cut]
    simp only [A, Formula.degree_and, Formula.degree_var, add_zero, zero_max, Nat.max_eq_zero_iff]
    exact ⟨cutRank_castDeriv _ _, cutRank_castDeriv _ _⟩
  · change 0 < (Deriv.cut (.hole 0) A Δ _ c₁ c₂).maxCutSize
    rw [Deriv.maxCutSize_cut]
    simp [A]

/-- **Erratum 2 counterexample** (`main.tex:512, 955`): Definition 10 literally prints
`X_{p+1} := X_p ∪ { m + n - 1 : m, n ∈ X_n }`, binding `n` inside its own membership condition
`n ∈ X_n` instead of `X_p`. Taking `X = {3}` and `p = 0`, the intended stage `X_1` contains
`3 + 3 - 1 = 5`, whereas for `n = 3` the literal condition `m, n ∈ X_3` references the unconstructed
future stage `X_3` (and if read on a stage-indexed family `Y_0 = {3}, Y_3 = ∅`, `5 ∉ Y_0 ∪
{ m + n - 1 : m, n ∈ Y_n }`). -/
theorem erratum2_completion_index_typo :
    let Y : ℕ → Set ℕ := fun i ↦ if i = 0 then {3} else ∅
    (5 ∈ completionStage ({3} : Set ℕ) 1) ∧
    (5 ∉ Y 0 ∪ { k : ℕ | ∃ m n : ℕ, m ∈ Y n ∧ n ∈ Y n ∧ k = m + n - 1 }) := by
  refine ⟨?_, ?_⟩
  · rw [completionStage_succ, completionStage_zero]
    exact Or.inr ⟨3, rfl, 3, rfl, by decide⟩
  · rintro (h0 | ⟨m, n, hm, hn, heq⟩)
    · simp only [↓reduceIte, Set.mem_singleton_iff] at h0
      omega
    · by_cases hn0 : n = 0
      · subst hn0
        simp at hn
      · simp [hn0] at hn

/-- **Erratum 3 counterexample** (`main.tex:536, 796, 799`): Figure 5 writes `\Delta_j` for the
innermost node of the premise `[Δ], [Δ₁, [..., [Δ_{n-1}, [Δ_j]] ...]]` whereas the conclusion
writes `[Δ₁, [..., [Δ_{n-1}, [Δ_n, Δ]] ...]]`. If `Δ_j` is allowed to differ from `Δ_n` (taking
`X = {2}`, `Δ = ∅`, `Δ₁ = ∅`, `Δ_j = {p, \bar{p}}`, `Δ_n = {p}`), the premise is cut-free
derivable in `nK` while the conclusion `[[p]]` is falsified on the transitive total frame on
`Unit` (hence not derivable in `K + 4^{2}`). -/
theorem erratum3_unbound_inner_sequent_unsound :
    let Δ_j : NestedSequent ℕ :=
      NestedSequent.singleton (.var 0) + NestedSequent.singleton (.negVar 0)
    let Δ_n : NestedSequent ℕ := NestedSequent.singleton (.var 0)
    NKProves ({2} : Set ℕ)
      (NestedSequent.box 0 + (Context.chain [0]).fill (NestedSequent.box Δ_j)) ∧
    ¬ NKProves ({2} : Set ℕ)
      ((Context.chain [0]).fill (NestedSequent.box (Δ_n + 0))) := by
  intro Δ_j Δ_n
  constructor
  · let C_id : Context ℕ := Context.box (NestedSequent.box 0) (.box 0 (.hole 0))
    have heq : NestedSequent.box 0 + (Context.chain [0]).fill (NestedSequent.box Δ_j) =
        C_id.fill (NestedSequent.singleton (.var 0) + NestedSequent.singleton (.negVar 0) + 0) := by
      simp only [C_id, Δ_j, Context.fill_chain_cons, Context.fill_chain_nil, Context.fill_box,
        Context.fill_hole, zero_add, add_zero]
    exact ⟨castDeriv heq (.id C_id 0 0)⟩
  · intro hprov
    have h2gt : ∀ k ∈ ({2} : Set ℕ), 1 < k := by
      intro k hk; rw [Set.mem_singleton_iff] at hk; omega
    have hn4 : N4Proves ({2} : Set ℕ)
        ((Context.chain [0]).fill (NestedSequent.box (Δ_n + 0))) :=
      prop_translation h2gt hprov
    have hhilb : HilbertProves ({2} : Set ℕ)
        ((Context.chain [0]).fill (NestedSequent.box (Δ_n + 0))).form :=
      n4_soundness hn4
    let R : SetRel Unit Unit := Set.univ
    have hR : ∀ k ∈ ({2} : Set ℕ), IsQuasiTransitive k R := by
      intro k _
      rw [isQuasiTransitive_iff_validOnFrame_ax4 (p := 0)]
      intro V u
      simp only [Formula.imp_def, Formula.toModalFormula_or, ModalFormula.satisfies_or,
        Formula.satisfies_toModalFormula_neg, Formula.toModalFormula_dia,
        ModalFormula.satisfies_dia, Formula.toModalFormula_var, ModalFormula.satisfies_var]
      by_cases h0 : () ∈ V 0
      · exact Or.inr ⟨(), trivial, h0⟩
      · cases u
        refine Or.inl ?_
        have hfalse : ¬ (Formula.diaIter k (Formula.var 0)).toModalFormula.Satisfies R V () := by
          clear * - h0
          induction k with
          | zero => simpa using h0
          | succ m ih =>
            simp only [Formula.diaIter_succ, Formula.toModalFormula_dia,
              ModalFormula.satisfies_dia]
            rintro ⟨⟨⟩, _, hm⟩
            exact ih hm
        exact hfalse
    have heq_seq : (Context.chain [0]).fill (NestedSequent.box (Δ_n + 0)) =
        NestedSequent.box (NestedSequent.box (NestedSequent.singleton (.var 0))) := by
      simp [Δ_n]
    have e1 := hilbertEquiv_form_add_box ({2} : Set ℕ) 0
      (NestedSequent.box (NestedSequent.singleton (.var 0)))
    have e2 := hilbertEquiv_form_add_box ({2} : Set ℕ) 0
      (NestedSequent.singleton (.var 0))
    have e3 := hilbertEquiv_form_singleton_add ({2} : Set ℕ) (.var 0) 0
    have e0 := hilbertEquiv_form_zero (Atm := ℕ) ({2} : Set ℕ)
    rw [zero_add] at e1 e2
    rw [add_zero] at e3
    have h_to_boxbox : HilbertProves ({2} : Set ℕ)
        ((NestedSequent.box (NestedSequent.box (NestedSequent.singleton (.var 0)))).form.imp
          (Formula.box (Formula.box (.var 0)))) := by
      have hp0 : HilbertProves ({2} : Set ℕ)
          (((Formula.var 0).or Formula.bot).imp (.var 0)) := .taut fun v bBox ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or, Formula.propEval_bot,
          Formula.propEval_var]
        cases v 0 <;> rfl
      have h_s : HilbertProves ({2} : Set ℕ)
          ((NestedSequent.singleton (.var 0)).form.imp (.var 0)) :=
        HilbertProves.imp_trans e3.1
          (HilbertProves.imp_trans
            (HilbertProves.or_mono (HilbertProves.imp_refl _ _) e0.1) hp0)
      have h_b1 : HilbertProves ({2} : Set ℕ)
          ((NestedSequent.box (NestedSequent.singleton (.var 0))).form.imp
            (Formula.box (.var 0))) :=
        HilbertProves.imp_trans e2.1
          (HilbertProves.imp_trans (hilbertEquiv_bot_or _ _).1
            (HilbertProves.box_mono h_s))
      exact HilbertProves.imp_trans e1.1
        (HilbertProves.imp_trans (hilbertEquiv_bot_or _ _).1
          (HilbertProves.box_mono h_b1))
    have hval_box := HilbertProves.validOnFrame hR (.mp h_to_boxbox (heq_seq ▸ hhilb))
      (fun _ ↦ ∅) ()
    simp only [Formula.toModalFormula_box, Formula.toModalFormula_var, ModalFormula.satisfies_box,
      ModalFormula.satisfies_var] at hval_box
    exact hval_box () trivial () trivial

end NonVacuityAndErrata

end

end Papers.arxiv_2406_09300
