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

public import Papers.arxiv_2406_09300.Contraction

/-!
# Completeness with Cut (Theorem 1)

This module proves **Theorem 1** (`\label{thm:cutcompleteness}`, lines 455–491) of Sonia Marin
and Paaras Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`):
for every `X ⊆ { n : ℕ | n > 1 }` and formula `A`, if `K + 4^X ⊢ A`, then
`nK + ◇_{k X} + cut ⊢ A`.

## Main declarations

- `deriv_lift_context`: context-lifting admissibility `Γ / C { Γ }`.
- `deriv_ax4_in_nK`: cut-free derivation of axiom `4^n` (`◇^n A ⊃ ◇ A`) in `nK + ◇_{k X}`
  for `n ∈ X`, `n ≥ 1`.
- `thm_cutcompleteness`: **Theorem 1**.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, Theorem 1, lines 455–491).
-/

namespace Papers.arxiv_2406_09300

universe u

public section

section CutCompleteness

variable {Atm : Type u}

/-- Propositional complexity of a formula, counting only `∧` and `∨` connectives
(treating literals, `□ A`, and `◇ A` as propositional atoms). -/
private def propComplexity : Formula Atm → ℕ
  | .var _ => 0
  | .negVar _ => 0
  | .box _ => 0
  | .dia _ => 0
  | .and A B => 1 + propComplexity A + propComplexity B
  | .or A B => 1 + propComplexity A + propComplexity B

/-- Total propositional complexity of a list of formulas. -/
private def listPropComplexity : List (Formula Atm) → ℕ
  | [] => 0
  | A :: As => propComplexity A + listPropComplexity As

/-- Flat nested sequent built from a list of formulas. -/
private def listToSequent : List (Formula Atm) → NestedSequent Atm
  | [] => 0
  | A :: As => NestedSequent.singleton A + listToSequent As

private theorem listToSequent_append (L₁ L₂ : List (Formula Atm)) :
    listToSequent (L₁ ++ L₂) = listToSequent L₁ + listToSequent L₂ := by
  induction L₁ with
  | nil => simp [listToSequent]
  | cons A As ih => simp [listToSequent, ih, add_assoc]

/-- Propositional semantic validity of a formula list: under every assignment `(v, bBox)`,
at least one formula in `L` evaluates to `true`. -/
private def ListPropValid (L : List (Formula Atm)) : Prop :=
  ∀ (v : Atm → Bool) (bBox : Formula Atm → Bool), ∃ F ∈ L, F.propEval v bBox = true

/-- A propositional list containing no `∧`/`∨` that is propositionally valid must contain a
complementary pair `F` and `F.neg`. -/
private theorem exists_comp_pair_of_atomic_valid (L : List (Formula Atm))
    (h0 : listPropComplexity L = 0) (hval : ListPropValid L) :
    ∃ F ∈ L, F.neg ∈ L := by
  classical
  by_contra hno
  push Not at hno
  let v : Atm → Bool := fun p ↦ decide (Formula.negVar p ∈ L)
  let bBox : Formula Atm → Bool := fun B ↦ decide (Formula.dia B.neg ∈ L)
  obtain ⟨F, hF_mem, hF_true⟩ := hval v bBox
  have hcomp0 : propComplexity F = 0 := by
    clear hval hno hF_true v bBox
    induction L with
    | nil => cases hF_mem
    | cons G Gs ih =>
      simp only [listPropComplexity, Nat.add_eq_zero_iff] at h0
      rcases List.mem_cons.mp hF_mem with rfl | hmem
      · exact h0.1
      · exact ih h0.2 hmem
  cases F with
  | var p =>
    simp only [Formula.propEval_var, v, decide_eq_true_eq] at hF_true
    exact hno (.var p) hF_mem (by simpa [Formula.neg_var] using hF_true)
  | negVar p =>
    simp only [Formula.propEval_negVar, v, Bool.not_eq_true', decide_eq_false_iff_not] at hF_true
    exact hF_true hF_mem
  | box B =>
    simp only [Formula.propEval_box, bBox, decide_eq_true_eq] at hF_true
    exact hno (.box B) hF_mem (by simpa [Formula.neg_box] using hF_true)
  | dia B =>
    simp only [Formula.propEval_dia, bBox, Bool.not_eq_true', decide_eq_false_iff_not,
      Formula.neg_neg] at hF_true
    exact hF_true hF_mem
  | and A B => simp [propComplexity] at hcomp0
  | or A B => simp [propComplexity] at hcomp0

/-- Every propositionally valid list of formulas is cut-free derivable in `nK`
(using `∨`, `∧`, and `gid`). -/
private theorem deriv_of_listPropValid {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (k : ℕ) (L : List (Formula Atm)),
      listPropComplexity L ≤ k →
      ListPropValid L →
      Nonempty (Deriv Krules F4rules b (listToSequent L))
  | 0, L, hk, hval => by
      have h0 : listPropComplexity L = 0 := Nat.eq_zero_of_le_zero hk
      obtain ⟨F, hF, hFneg⟩ := exists_comp_pair_of_atomic_valid L h0 hval
      have hmem1 : F ∈ (listToSequent L).formulas := by
        clear hk h0 hval hFneg
        induction L with
        | nil => cases hF
        | cons G Gs ih =>
          rcases List.mem_cons.mp hF with rfl | hmem
          · simp [listToSequent]
          · simp [listToSequent, ih hmem]
      obtain ⟨Δ₁, hΔ₁⟩ := NestedSequent.mem_formulas_iff.mp hmem1
      have hmem2 : F.neg ∈ Δ₁.formulas := by
        have hFneg_ne : F.neg ≠ F := by
          intro heq
          cases F with
          | var p => cases heq
          | negVar p => cases heq
          | and _ _ => cases heq
          | or _ _ => cases heq
          | box _ => cases heq
          | dia _ => cases heq
        have hmem_all : F.neg ∈ (listToSequent L).formulas := by
          clear hk h0 hval hF hmem1 Δ₁ hΔ₁ hFneg_ne
          induction L with
          | nil => cases hFneg
          | cons G Gs ih =>
            rcases List.mem_cons.mp hFneg with rfl | hmem
            · simp [listToSequent]
            · simp [listToSequent, ih hmem]
        rw [hΔ₁, NestedSequent.formulas_add, NestedSequent.formulas_singleton,
          Multiset.mem_add, Multiset.mem_singleton] at hmem_all
        exact hmem_all.resolve_left hFneg_ne
      obtain ⟨Δ₂, hΔ₂⟩ := NestedSequent.mem_formulas_iff.mp hmem2
      obtain ⟨d⟩ := gid_admissible (Krules := Krules) (F4rules := F4rules) (b := b)
        F.size F (.hole 0) Δ₂ le_rfl
      have hconcl : listToSequent L =
          (Context.hole 0).fill
            (NestedSequent.singleton F + NestedSequent.singleton F.neg + Δ₂) := by
        simp only [Context.fill_hole, zero_add]
        rw [hΔ₁, hΔ₂]; ac_rfl
      exact ⟨castDeriv hconcl d⟩
  | k + 1, L, hk, hval => by
      by_cases h0 : listPropComplexity L = 0
      · exact deriv_of_listPropValid 0 L (by omega) hval
      · have hex : ∃ L₁ F L₂, L = L₁ ++ F :: L₂ ∧ 0 < propComplexity F := by
          clear hk hval
          induction L with
          | nil => simp [listPropComplexity] at h0
          | cons G Gs ih =>
            by_cases hG : 0 < propComplexity G
            · exact ⟨[], G, Gs, rfl, hG⟩
            · have hG0 : propComplexity G = 0 := by omega
              have hGs0 : listPropComplexity Gs ≠ 0 := by
                intro h; simp [listPropComplexity, hG0, h] at h0
              obtain ⟨L₁, F, L₂, hEq, hF⟩ := ih hGs0
              exact ⟨G :: L₁, F, L₂, by simp [hEq], hF⟩
        obtain ⟨L₁, F, L₂, rfl, hFpos⟩ := hex
        have hcomp_app : ∀ (M₁ M₂ : List (Formula Atm)),
            listPropComplexity (M₁ ++ M₂) = listPropComplexity M₁ + listPropComplexity M₂ := by
          intro M₁ M₂
          induction M₁ with
          | nil => simp [listPropComplexity]
          | cons G Gs ih => simp [listPropComplexity, ih, Nat.add_assoc]
        cases F with
        | var _ | negVar _ | box _ | dia _ => simp [propComplexity] at hFpos
        | or A B =>
          have hval' : ListPropValid (L₁ ++ A :: B :: L₂) := by
            intro v bBox
            obtain ⟨G, hG, hGt⟩ := hval v bBox
            simp only [List.mem_append, List.mem_cons] at hG
            rcases hG with h1 | rfl | h2
            · exact ⟨G, by simp [h1], hGt⟩
            · simp only [Formula.propEval_or, Bool.or_eq_true] at hGt
              rcases hGt with hA | hB
              · exact ⟨A, by simp, hA⟩
              · exact ⟨B, by simp, hB⟩
            · exact ⟨G, by simp [h2], hGt⟩
          have hk' : listPropComplexity (L₁ ++ A :: B :: L₂) ≤ k := by
            simp only [hcomp_app, listPropComplexity, propComplexity] at hk ⊢; omega
          obtain ⟨d'⟩ := deriv_of_listPropValid (Krules := Krules) (F4rules := F4rules) (b := b)
            k (L₁ ++ A :: B :: L₂) hk' hval'
          have hprem : (Context.hole 0).fill
              (NestedSequent.singleton A + NestedSequent.singleton B +
                (listToSequent L₁ + listToSequent L₂)) =
              listToSequent (L₁ ++ A :: B :: L₂) := by
            simp only [Context.fill_hole, zero_add, listToSequent_append, listToSequent]; ac_rfl
          have hconcl : listToSequent (L₁ ++ .or A B :: L₂) =
              (Context.hole 0).fill (NestedSequent.singleton (.or A B) +
                (listToSequent L₁ + listToSequent L₂)) := by
            simp only [Context.fill_hole, zero_add, listToSequent_append, listToSequent]; ac_rfl
          exact ⟨castDeriv hconcl
            (.or (.hole 0) A B (listToSequent L₁ + listToSequent L₂) (castDeriv hprem d'))⟩
        | and A B =>
          have hval₁ : ListPropValid (L₁ ++ A :: L₂) := by
            intro v bBox
            obtain ⟨G, hG, hGt⟩ := hval v bBox
            simp only [List.mem_append, List.mem_cons] at hG
            rcases hG with h1 | rfl | h2
            · exact ⟨G, by simp [h1], hGt⟩
            · simp only [Formula.propEval_and, Bool.and_eq_true] at hGt
              exact ⟨A, by simp, hGt.1⟩
            · exact ⟨G, by simp [h2], hGt⟩
          have hval₂ : ListPropValid (L₁ ++ B :: L₂) := by
            intro v bBox
            obtain ⟨G, hG, hGt⟩ := hval v bBox
            simp only [List.mem_append, List.mem_cons] at hG
            rcases hG with h1 | rfl | h2
            · exact ⟨G, by simp [h1], hGt⟩
            · simp only [Formula.propEval_and, Bool.and_eq_true] at hGt
              exact ⟨B, by simp, hGt.2⟩
            · exact ⟨G, by simp [h2], hGt⟩
          have hk₁ : listPropComplexity (L₁ ++ A :: L₂) ≤ k := by
            simp only [hcomp_app, listPropComplexity, propComplexity] at hk ⊢; omega
          have hk₂ : listPropComplexity (L₁ ++ B :: L₂) ≤ k := by
            simp only [hcomp_app, listPropComplexity, propComplexity] at hk ⊢; omega
          obtain ⟨d₁⟩ := deriv_of_listPropValid (Krules := Krules) (F4rules := F4rules) (b := b)
            k (L₁ ++ A :: L₂) hk₁ hval₁
          obtain ⟨d₂⟩ := deriv_of_listPropValid (Krules := Krules) (F4rules := F4rules) (b := b)
            k (L₁ ++ B :: L₂) hk₂ hval₂
          have hprem₁ : (Context.hole 0).fill
              (NestedSequent.singleton A + (listToSequent L₁ + listToSequent L₂)) =
              listToSequent (L₁ ++ A :: L₂) := by
            simp only [Context.fill_hole, zero_add, listToSequent_append, listToSequent]; ac_rfl
          have hprem₂ : (Context.hole 0).fill
              (NestedSequent.singleton B + (listToSequent L₁ + listToSequent L₂)) =
              listToSequent (L₁ ++ B :: L₂) := by
            simp only [Context.fill_hole, zero_add, listToSequent_append, listToSequent]; ac_rfl
          have hconcl : listToSequent (L₁ ++ .and A B :: L₂) =
              (Context.hole 0).fill (NestedSequent.singleton (.and A B) +
                (listToSequent L₁ + listToSequent L₂)) := by
            simp only [Context.fill_hole, zero_add, listToSequent_append, listToSequent]; ac_rfl
          exact ⟨castDeriv hconcl
            (.and (.hole 0) A B (listToSequent L₁ + listToSequent L₂)
              (castDeriv hprem₁ d₁) (castDeriv hprem₂ d₂))⟩

/-- Embedding a derivation into an arbitrary outer context `C_out`:
if `⊢ Γ`, then `⊢ C_out.fill Γ` (derived directly by lifting every rule into `C_out.compose`). -/
theorem deriv_lift_context {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C_out : Context Atm) {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b Γ) :
    ∃ d' : Deriv Krules F4rules b (C_out.fill Γ),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  induction d with
  | id C p Δ =>
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm (.id (C_out.compose C) p Δ),
      by simp, by simp⟩
  | or C A B Δ d ih =>
    obtain ⟨d', hh, hr⟩ := ih
    have hp : (C_out.compose C).fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ) =
        C_out.fill (C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ)) :=
      Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.or (C_out.compose C) A B Δ (castDeriv hp d')), by simp; omega, by simpa using hr⟩
  | and C A B Δ d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂
    have hp₁ : (C_out.compose C).fill (NestedSequent.singleton A + Δ) =
        C_out.fill (C.fill (NestedSequent.singleton A + Δ)) := Context.fill_compose C_out C _
    have hp₂ : (C_out.compose C).fill (NestedSequent.singleton B + Δ) =
        C_out.fill (C.fill (NestedSequent.singleton B + Δ)) := Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.and (C_out.compose C) A B Δ (castDeriv hp₁ d₁') (castDeriv hp₂ d₂')),
      by simp; omega, by simp; omega⟩
  | box C A Δ d ih =>
    obtain ⟨d', hh, hr⟩ := ih
    have hp : (C_out.compose C).fill (NestedSequent.box (NestedSequent.singleton A) + Δ) =
        C_out.fill (C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ)) :=
      Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.box (C_out.compose C) A Δ (castDeriv hp d')), by simp; omega, by simpa using hr⟩
  | dia C A Δ Ξ d ih =>
    obtain ⟨d', hh, hr⟩ := ih
    have hp : (C_out.compose C).fill (NestedSequent.singleton (.dia A) +
        NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ) =
        C_out.fill (C.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ)) :=
      Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.dia (C_out.compose C) A Δ Ξ (castDeriv hp d')), by simp; omega, by simpa using hr⟩
  | diak hn C A Δs Δ_last Ξ hlen d ih =>
    obtain ⟨d', hh, hr⟩ := ih
    have hp : (C_out.compose C).fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ) =
        C_out.fill (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ)) :=
      Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.diak hn (C_out.compose C) A Δs Δ_last Ξ hlen (castDeriv hp d')),
      by simp; omega, by simpa using hr⟩
  | dia4 hn C A Δs Δ_last Ξ hlen d ih =>
    obtain ⟨d', hh, hr⟩ := ih
    have hp : (C_out.compose C).fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
          Ξ) =
        C_out.fill (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
            Ξ)) :=
      Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.dia4 hn (C_out.compose C) A Δs Δ_last Ξ hlen (castDeriv hp d')),
      by simp; omega, by simpa using hr⟩
  | cut C A Δ hbound d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂
    have hp₁ : (C_out.compose C).fill (NestedSequent.singleton A + Δ) =
        C_out.fill (C.fill (NestedSequent.singleton A + Δ)) := Context.fill_compose C_out C _
    have hp₂ : (C_out.compose C).fill (NestedSequent.singleton A.neg + Δ) =
        C_out.fill (C.fill (NestedSequent.singleton A.neg + Δ)) := Context.fill_compose C_out C _
    refine ⟨castDeriv (Context.fill_compose C_out C _).symm
        (.cut (C_out.compose C) A Δ hbound (castDeriv hp₁ d₁') (castDeriv hp₂ d₂')),
      by simp; omega, by simp; omega⟩

/-- Helper for deriving `□^k A` in a context `C_out` from a derivation of
`C_out.fill (emptyChain k [A])` by `k` applications of the `□` rule. -/
private def deriv_boxIter_chain {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (k : ℕ) (C_out : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm),
      Deriv Krules F4rules b
        (C_out.fill ((Context.emptyChain k).fill (NestedSequent.singleton A) + Δ)) →
      Deriv Krules F4rules b
        (C_out.fill (NestedSequent.singleton (Formula.boxIter k A) + Δ))
  | 0, _, _, _, d => d
  | k + 1, C_out, A, Δ, d => by
      let C_inner := C_out.compose (Context.box Δ (.hole 0))
      have hprem : C_inner.fill ((Context.emptyChain k).fill (NestedSequent.singleton A) + 0) =
          C_out.fill ((Context.emptyChain (k + 1)).fill (NestedSequent.singleton A) + Δ) := by
        simp only [C_inner, Context.fill_compose, Context.fill_box, Context.fill_hole,
          Context.fill_emptyChain_succ, add_zero]; congr 1; ac_rfl
      have d_inner := deriv_boxIter_chain k C_inner A 0 (castDeriv hprem d)
      have hbox_prem : C_out.fill
          (NestedSequent.box (NestedSequent.singleton (Formula.boxIter k A)) + Δ) =
          C_inner.fill (NestedSequent.singleton (Formula.boxIter k A) + 0) := by
        simp only [C_inner, Context.fill_compose, Context.fill_box, Context.fill_hole, add_zero]
        congr 1; ac_rfl
      exact .box C_out (Formula.boxIter k A) Δ (castDeriv hbox_prem d_inner)

/-- Derivation of axiom `4^n : ◇^n A ⊃ ◇ A` (i.e. `□^n \bar{A} ∨ ◇ A`) in `nK + ◇_{k X}`
for every `n ∈ X` with `n ≥ 1` (`main.tex:460-490`). -/
theorem deriv_ax4_in_nK {X : Set ℕ} {b : Option ℕ} {n : ℕ} (hn : n ∈ X) (hn_pos : 1 ≤ n)
    (A : Formula Atm) :
    Nonempty (Deriv X ∅ b (NestedSequent.singleton ((Formula.diaIter n A).imp (.dia A)))) := by
  have h1 : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ := h1
  let Δs : List (NestedSequent Atm) := List.replicate k 0
  have hlen : Δs.length + 1 = k + 1 := by simp [Δs]
  have hchain : (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A.neg)) =
      (Context.emptyChain (k + 1)).fill (NestedSequent.singleton A.neg) := by
    dsimp only [Δs]
    clear hn hn_pos hlen
    induction k with
    | zero =>
      simp only [List.replicate_zero, Context.fill_chain_nil, Context.fill_emptyChain_succ,
        Context.fill_emptyChain_zero]
    | succ m ih =>
      simp only [List.replicate_succ, Context.fill_chain_cons, zero_add,
        Context.fill_emptyChain_succ, ih]
  let C_gid : Context Atm :=
    (Context.hole (NestedSequent.singleton (.dia A))).compose
      ((Context.chain Δs).compose (Context.box 0 (.hole 0)))
  obtain ⟨d_gid⟩ := gid_admissible (Krules := X) (F4rules := ∅) (b := b)
    A.size A C_gid 0 le_rfl
  have hgid_eq : (Context.hole 0).fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill
        (NestedSequent.box (NestedSequent.singleton A + NestedSequent.singleton A.neg)) + 0) =
      C_gid.fill (NestedSequent.singleton A + NestedSequent.singleton A.neg + 0) := by
    simp only [C_gid, Context.fill_hole, Context.fill_compose, Context.fill_box,
      zero_add, add_zero]
  have d_diak : Deriv X ∅ b ((Context.hole 0).fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A.neg)) + 0)) :=
    .diak hn (.hole 0) A Δs (NestedSequent.singleton A.neg) 0 hlen (castDeriv hgid_eq d_gid)
  have hbox_prem : (Context.hole 0).fill
      ((Context.emptyChain (k + 1)).fill (NestedSequent.singleton A.neg) +
        NestedSequent.singleton (.dia A)) =
      (Context.hole 0).fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A.neg)) + 0) := by
    simp only [Context.fill_hole, zero_add, add_zero, hchain]; ac_rfl
  have d_box := deriv_boxIter_chain (k + 1) (.hole 0) A.neg
    (NestedSequent.singleton (.dia A)) (castDeriv hbox_prem d_diak)
  have hor_prem : (Context.hole 0).fill
      (NestedSequent.singleton (Formula.diaIter (k + 1) A).neg +
        NestedSequent.singleton (.dia A) + 0) =
      (Context.hole 0).fill
        (NestedSequent.singleton (Formula.boxIter (k + 1) A.neg) +
          NestedSequent.singleton (.dia A)) := by
    simp only [Context.fill_hole, zero_add, add_zero, Formula.neg_diaIter]
  have d_or : Deriv X ∅ b ((Context.hole 0).fill
      (NestedSequent.singleton ((Formula.diaIter (k + 1) A).imp (.dia A)) + 0)) := by
    simpa only [Formula.imp_def] using
      Deriv.or (.hole 0) (Formula.diaIter (k + 1) A).neg (.dia A) 0 (castDeriv hor_prem d_box)
  have hconcl : NestedSequent.singleton ((Formula.diaIter (k + 1) A).imp (.dia A)) =
      (Context.hole 0).fill
        (NestedSequent.singleton ((Formula.diaIter (k + 1) A).imp (.dia A)) + 0) := by
    simp
  exact ⟨castDeriv hconcl d_or⟩

/-- **Theorem 1** (`\label{thm:cutcompleteness}`, `main.tex:455-491`):
for any `X ⊆ { n : ℕ | n > 1 }` and formula `A`, if `K + 4^X ⊢ A`, then
`nK + ◇_{k X} + cut ⊢ A`. -/
theorem thm_cutcompleteness {X : Set ℕ} (hX : ∀ n ∈ X, 1 < n) {A : Formula Atm}
    (h : HilbertProves X A) :
    NKCutProves X (NestedSequent.singleton A) := by
  induction h with
  | @taut A ht =>
    have hval : ListPropValid [A] := fun v bBox ↦ ⟨A, by simp, ht v bBox⟩
    obtain ⟨d⟩ := deriv_of_listPropValid (Krules := X) (F4rules := ∅) (b := none)
      (listPropComplexity [A]) [A] le_rfl hval
    have hconcl : NestedSequent.singleton A = listToSequent [A] := by simp [listToSequent]
    exact ⟨castDeriv hconcl d⟩
  | axK A B =>
    let C_top : Context Atm :=
      Context.hole (NestedSequent.singleton (.dia (.and A B.neg)) +
        NestedSequent.singleton (.dia A.neg))
    let C_in : Context Atm := C_top.compose (Context.box 0 (.hole 0))
    obtain ⟨d_gidA⟩ := gid_admissible (Krules := X) (F4rules := ∅) (b := none)
      A.size A C_in (NestedSequent.singleton B) le_rfl
    obtain ⟨d_gidB⟩ := gid_admissible (Krules := X) (F4rules := ∅) (b := none)
      B.size B C_in (NestedSequent.singleton A.neg) le_rfl
    have h_and_p1 : C_in.fill (NestedSequent.singleton A +
        (NestedSequent.singleton A.neg + NestedSequent.singleton B)) =
        C_in.fill (NestedSequent.singleton A + NestedSequent.singleton A.neg +
          NestedSequent.singleton B) :=
      congrArg C_in.fill (add_assoc _ _ _).symm
    have h_and_p2 : C_in.fill (NestedSequent.singleton B.neg +
        (NestedSequent.singleton A.neg + NestedSequent.singleton B)) =
        C_in.fill (NestedSequent.singleton B + NestedSequent.singleton B.neg +
          NestedSequent.singleton A.neg) := by
      congr 1; ac_rfl
    have d_and := Deriv.and C_in A B.neg
      (NestedSequent.singleton A.neg + NestedSequent.singleton B)
      (castDeriv h_and_p1 d_gidA) (castDeriv h_and_p2 d_gidB)
    have h_dia1_p : (Context.hole 0).fill (NestedSequent.singleton (.dia (.and A B.neg)) +
        NestedSequent.box (NestedSequent.singleton (.and A B.neg) +
          (NestedSequent.singleton A.neg + NestedSequent.singleton B)) +
        NestedSequent.singleton (.dia A.neg)) =
        C_in.fill (NestedSequent.singleton (.and A B.neg) +
          (NestedSequent.singleton A.neg + NestedSequent.singleton B)) := by
      simp only [C_in, C_top, Context.fill_hole, Context.fill_compose, Context.fill_box, zero_add]
      ac_rfl
    have d_dia1 := Deriv.dia (.hole 0) (.and A B.neg)
      (NestedSequent.singleton A.neg + NestedSequent.singleton B)
      (NestedSequent.singleton (.dia A.neg)) (castDeriv h_dia1_p d_and)
    have h_dia2_p : (Context.hole 0).fill (NestedSequent.singleton (.dia A.neg) +
        NestedSequent.box (NestedSequent.singleton A.neg + NestedSequent.singleton B) +
        NestedSequent.singleton (.dia (.and A B.neg))) =
        (Context.hole 0).fill (NestedSequent.singleton (.dia (.and A B.neg)) +
          NestedSequent.box (NestedSequent.singleton A.neg + NestedSequent.singleton B) +
          NestedSequent.singleton (.dia A.neg)) := by
      simp only [Context.fill_hole, zero_add]; ac_rfl
    have d_dia2 := Deriv.dia (.hole 0) A.neg (NestedSequent.singleton B)
      (NestedSequent.singleton (.dia (.and A B.neg))) (castDeriv h_dia2_p d_dia1)
    have h_box_p : (Context.hole 0).fill (NestedSequent.box (NestedSequent.singleton B) +
        (NestedSequent.singleton (.dia (.and A B.neg)) + NestedSequent.singleton (.dia A.neg))) =
        (Context.hole 0).fill (NestedSequent.singleton (.dia A.neg) +
          NestedSequent.box (NestedSequent.singleton B) +
          NestedSequent.singleton (.dia (.and A B.neg))) := by
      simp only [Context.fill_hole, zero_add]; ac_rfl
    have d_box := Deriv.box (.hole 0) B
      (NestedSequent.singleton (.dia (.and A B.neg)) + NestedSequent.singleton (.dia A.neg))
      (castDeriv h_box_p d_dia2)
    have h_or1_p : (Context.hole 0).fill (NestedSequent.singleton (.dia A.neg) +
        NestedSequent.singleton (.box B) + NestedSequent.singleton (.dia (.and A B.neg))) =
        (Context.hole 0).fill (NestedSequent.singleton (.box B) +
          (NestedSequent.singleton (.dia (.and A B.neg)) +
            NestedSequent.singleton (.dia A.neg))) := by
      simp only [Context.fill_hole, zero_add]; ac_rfl
    have d_or1 := Deriv.or (.hole 0) (.dia A.neg) (.box B)
      (NestedSequent.singleton (.dia (.and A B.neg))) (castDeriv h_or1_p d_box)
    have h_or2_p : (Context.hole 0).fill (NestedSequent.singleton (.dia (.and A B.neg)) +
        NestedSequent.singleton (.or (.dia A.neg) (.box B)) + 0) =
        (Context.hole 0).fill (NestedSequent.singleton (.or (.dia A.neg) (.box B)) +
          NestedSequent.singleton (.dia (.and A B.neg))) := by
      simp only [Context.fill_hole, zero_add, add_zero]; ac_rfl
    have d_or2 := Deriv.or (.hole 0) (.dia (.and A B.neg)) (.or (.dia A.neg) (.box B)) 0
      (castDeriv h_or2_p d_or1)
    have hconcl : NestedSequent.singleton ((A.imp B).box.imp (A.box.imp B.box)) =
        (Context.hole 0).fill (NestedSequent.singleton
          (.or (.dia (.and A B.neg)) (.or (.dia A.neg) (.box B))) + 0) := by
      simp [Formula.imp_def]
    exact ⟨castDeriv hconcl d_or2⟩
  | ax4 hn A =>
    exact deriv_ax4_in_nK hn (by have := hX _ hn; omega) A
  | @mp A B _ _ ih₁ ih₂ =>
    obtain ⟨d_imp⟩ := ih₁
    obtain ⟨d_A⟩ := ih₂
    have h_imp_eq : (Context.hole 0).fill
        (NestedSequent.singleton (.or A.neg B) + 0) = NestedSequent.singleton (A.imp B) := by
      simp [Formula.imp_def]
    obtain ⟨d_inv, _, _⟩ := or_inv_admissible (castDeriv h_imp_eq d_imp)
    obtain ⟨d_A_wk, _, _⟩ := wk_admissible d_A.height d_A le_rfl
      (.hole 0) (NestedSequent.singleton A) (NestedSequent.singleton B) (by simp)
    have hcut_p2 : (Context.hole 0).fill
        (NestedSequent.singleton A.neg + NestedSequent.singleton B) =
        (Context.hole 0).fill (NestedSequent.singleton A.neg + NestedSequent.singleton B + 0) := by
      simp
    have d_cut : Deriv X ∅ none ((Context.hole 0).fill (NestedSequent.singleton B)) :=
      Deriv.cut (.hole 0) A (NestedSequent.singleton B)
        (fun _ h ↦ by cases h) d_A_wk (castDeriv hcut_p2 d_inv)
    exact ⟨castDeriv (by simp) d_cut⟩
  | @nec A _ ih =>
    obtain ⟨d_A⟩ := ih
    obtain ⟨d_box_in, _, _⟩ := deriv_lift_context (Context.box 0 (.hole 0)) d_A
    have hp : (Context.hole 0).fill (NestedSequent.box (NestedSequent.singleton A) + 0) =
        (Context.box 0 (.hole 0)).fill (NestedSequent.singleton A) := by
      simp
    have d_box := Deriv.box (.hole 0) A 0 (castDeriv hp d_box_in)
    exact ⟨castDeriv (by simp) d_box⟩

end CutCompleteness

end

end Papers.arxiv_2406_09300
