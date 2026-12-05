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

public import Papers.arxiv_2406_09300.Completion

/-!
# Syntactic Cut-Elimination and Cut-Free Completeness (Lemma 1, Theorem 2, Corollary 1)

This module formalizes Subsection 3.2 (`\label{sec:cutelim}`, lines 732–872) of Sonia Marin and
Paaras Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`):

- **Lemma 1** (`\label{lem:cutred}`, lines 737–851): single-step syntactic cut reduction
  from `cut_{r+1}` to `cut_r` in `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}} + \mathsf{cut}`
  (`lem_cutred`).
- **Theorem 2** (`\label{thm:cutelim}`, lines 853–860): full syntactic cut-elimination for
  `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}} + \mathsf{cut}` (`thm_cutelim`).
- **Corollary 1** (`\label{cor:firstresult}`, lines 865–871): cut-free completeness of
  `\mathsf{nK} + \Diamond_{k \hat{\mathsf{X}}}` vs `\mathsf{K} + \mathsf{4}^{\mathsf{X}}`
  (`cor_firstresult`).

## Main declarations

- `cut_single_reduce`: elimination of a single cut of structural size `≤ r + 1` above derivations
  with cut-bound `some r`, by induction on `d₁.height + d₂.height`.
- `lem_cutred`: **Lemma 1**.
- `thm_cutelim`: **Theorem 2**.
- `cor_firstresult`: **Corollary 1**.

## Source correspondence

- `main.tex` (`\label{sec:cutelim}`, lines 732–872).

## Formalization Notes

- Definition 2 (`main.tex:127`) defines `\mathrm{deg}(B \wedge C) = \mathrm{deg}(B \vee C) =
  \mathrm{deg}(B) + \mathrm{deg}(C)` (so propositional compounds of atoms have degree `0`), and
  Theorem 2 (`main.tex:857`) treats maximal cut-rank `0` as already cut-free even though atomic
  and propositional cuts have degree `0`. Indexing `cut_r` (`NKCutSizeProves`) by structural
  connective complexity `Formula.size` (`1 ≤ A.size`, strict drop on immediate subformulas)
  makes `r = 0` genuinely cut-free and makes every propositional and modal cut-reduction step in
  Lemma 1 strictly decrease the cut bound from `r + 1` to `r`.
- In the proof of Lemma 1 (`main.tex:796, 799`), two intermediate sequents write `\Delta_{j-1},
  \Delta_j` for `\Delta_{n-1}, \Delta_n`.
-/

namespace Papers.arxiv_2406_09300

universe u

public section

section CutElimination

variable {Atm : Type u}

/-! ### Overlap Helpers for Cut Reduction -/

private theorem mem_boxes_of_eq_box_add_c {P Δ_r Ξ M : NestedSequent Atm}
    (hP : P.boxes = 0) (h : P + Δ_r = Ξ + NestedSequent.box M) :
    M ∈ Δ_r.boxes := by
  have hb := congrArg NestedSequent.boxes h
  simp only [NestedSequent.boxes_add, hP, zero_add, NestedSequent.boxes_box] at hb
  have hm : M ∈ Ξ.boxes + {M} := by simp
  rwa [← hb] at hm

private theorem cancel_box_left_c {P Δ_r Δ_r' Ξ M : NestedSequent Atm}
    (hX₁ : P + Δ_r = Ξ + NestedSequent.box M)
    (hΔ_r' : Δ_r = NestedSequent.box M + Δ_r') :
    Ξ = P + Δ_r' := by
  apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
  calc
    Ξ + NestedSequent.box M = P + Δ_r := hX₁.symm
    _ = P + (NestedSequent.box M + Δ_r') := by rw [hΔ_r']
    _ = (P + Δ_r') + NestedSequent.box M := by ac_rfl

private theorem split_singleton_rightAbove {F : Formula Atm} {Δ Ξ M : NestedSequent Atm}
    (h : NestedSequent.singleton F + Δ = Ξ + NestedSequent.box M) :
    ∃ Δ' : NestedSequent Atm,
      Δ = NestedSequent.box M + Δ' ∧ Ξ = NestedSequent.singleton F + Δ' := by
  have hm : M ∈ Δ.boxes := by
    have hb := congrArg NestedSequent.boxes h
    simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, zero_add,
      NestedSequent.boxes_box] at hb
    have h0 : M ∈ Ξ.boxes + {M} := by simp
    rwa [← hb] at h0
  obtain ⟨Δ', hΔ'⟩ := NestedSequent.mem_boxes_iff.mp hm
  refine ⟨Δ', hΔ', ?_⟩
  apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
  calc
    Ξ + NestedSequent.box M = NestedSequent.singleton F + Δ := h.symm
    _ = NestedSequent.singleton F + (NestedSequent.box M + Δ') := by rw [hΔ']
    _ = (NestedSequent.singleton F + Δ') + NestedSequent.box M := by ac_rfl

private theorem split_formula_of_disj {P Δ₁ Δ_r Δ₂ Δ : NestedSequent Atm} {F : Formula Atm}
    (hP : F ∉ P.formulas)
    (h : Δ₁ + (P + Δ_r) = Δ₂ + (NestedSequent.singleton F + Δ)) :
    ∃ Γ_rest : NestedSequent Atm,
      Δ₁ + Δ_r = NestedSequent.singleton F + Γ_rest ∧
      Γ_rest + P = Δ₂ + Δ := by
  have hm : F ∈ (Δ₁ + Δ_r).formulas := by
    have hf := congrArg NestedSequent.formulas h
    simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
    have h0 : F ∈ Δ₂.formulas + ({F} + Δ.formulas) := by simp
    rw [← hf] at h0
    simp only [NestedSequent.formulas_add, Multiset.mem_add] at h0 ⊢
    tauto
  obtain ⟨Γ_rest, hΓ_rest⟩ := NestedSequent.mem_formulas_iff.mp hm
  refine ⟨Γ_rest, hΓ_rest, ?_⟩
  apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
  calc
    NestedSequent.singleton F + (Γ_rest + P) = Δ₁ + (P + Δ_r) := by
      have h1 : Δ₁ + (P + Δ_r) = (Δ₁ + Δ_r) + P := by ac_rfl
      rw [h1, hΓ_rest]; ac_rfl
    _ = Δ₂ + (NestedSequent.singleton F + Δ) := h
    _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl

/-! ### Base & Commutative Step Lemmas for Single-Cut Reduction -/

private theorem cut_id_right_step {Krules : Set ℕ} {b : Option ℕ}
    {A : Formula Atm} {C : Context Atm} {Δ : NestedSequent Atm}
    (d₁ : Deriv Krules ∅ b (C.fill (NestedSequent.singleton A + Δ)))
    (C_id : Context Atm) (p : Atm) (Δ_id : NestedSequent Atm)
    (hΓ₂ : C_id.fill (NestedSequent.singleton (.var p) +
      NestedSequent.singleton (.negVar p) + Δ_id) =
      C.fill (NestedSequent.singleton A.neg + Δ)) :
    Nonempty (Deriv Krules ∅ b (C.fill Δ)) := by
  let P := NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p)
  have hP_box : P.boxes = 0 := by simp [P]
  rcases Context.overlap C_id C (P + Δ_id) (NestedSequent.singleton A.neg + Δ) hΓ₂ with
    ⟨C₀, Δ₁, Δ₂, _, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, _, hC₂⟩ |
    ⟨B_ctx, _, hB₂⟩
  · by_cases hA_var : A.neg = .var p
    · have hA : A = .negVar p := by
        have h := congrArg Formula.neg hA_var
        simpa using h
      have hrest : Δ₁ + (NestedSequent.singleton (.negVar p) + Δ_id) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.var p))
        calc
          NestedSequent.singleton (.var p) +
              (Δ₁ + (NestedSequent.singleton (.negVar p) + Δ_id)) =
              Δ₁ + (P + Δ_id) := by dsimp only [P]; ac_rfl
          _ = Δ₂ + (NestedSequent.singleton A.neg + Δ) := hnode
          _ = NestedSequent.singleton (.var p) + (Δ₂ + Δ) := by rw [hA_var]; ac_rfl
      have hdup : C.fill (NestedSequent.singleton A + Δ) =
          C₀.fill (NestedSequent.singleton (.negVar p) +
            NestedSequent.singleton (.negVar p) + (Δ₁ + Δ_id)) := by
        rw [hC₂, hA]; congr 1
        calc
          Δ₂ + (NestedSequent.singleton (.negVar p) + Δ) =
              (Δ₂ + Δ) + NestedSequent.singleton (.negVar p) := by ac_rfl
          _ = (Δ₁ + (NestedSequent.singleton (.negVar p) + Δ_id)) +
              NestedSequent.singleton (.negVar p) := by rw [← hrest]
          _ = NestedSequent.singleton (.negVar p) +
              NestedSequent.singleton (.negVar p) + (Δ₁ + Δ_id) := by ac_rfl
      obtain ⟨d_c, _, _⟩ := cont_formula_admissible d₁.height d₁ le_rfl
        C₀ (.negVar p) (Δ₁ + Δ_id) hdup
      have hconcl : C.fill Δ =
          C₀.fill (NestedSequent.singleton (.negVar p) + (Δ₁ + Δ_id)) := by
        rw [hC₂, ← hrest]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl d_c⟩
    · by_cases hA_neg : A.neg = .negVar p
      · have hA : A = .var p := by
          have h := congrArg Formula.neg hA_neg
          simpa using h
        have hrest : Δ₁ + (NestedSequent.singleton (.var p) + Δ_id) = Δ₂ + Δ := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.negVar p))
          calc
            NestedSequent.singleton (.negVar p) +
                (Δ₁ + (NestedSequent.singleton (.var p) + Δ_id)) =
                Δ₁ + (P + Δ_id) := by dsimp only [P]; ac_rfl
            _ = Δ₂ + (NestedSequent.singleton A.neg + Δ) := hnode
            _ = NestedSequent.singleton (.negVar p) + (Δ₂ + Δ) := by rw [hA_neg]; ac_rfl
        have hdup : C.fill (NestedSequent.singleton A + Δ) =
            C₀.fill (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.var p) + (Δ₁ + Δ_id)) := by
          rw [hC₂, hA]; congr 1
          calc
            Δ₂ + (NestedSequent.singleton (.var p) + Δ) =
                (Δ₂ + Δ) + NestedSequent.singleton (.var p) := by ac_rfl
            _ = (Δ₁ + (NestedSequent.singleton (.var p) + Δ_id)) +
                NestedSequent.singleton (.var p) := by rw [← hrest]
            _ = NestedSequent.singleton (.var p) +
                NestedSequent.singleton (.var p) + (Δ₁ + Δ_id) := by ac_rfl
        obtain ⟨d_c, _, _⟩ := cont_formula_admissible d₁.height d₁ le_rfl
          C₀ (.var p) (Δ₁ + Δ_id) hdup
        have hconcl : C.fill Δ =
            C₀.fill (NestedSequent.singleton (.var p) + (Δ₁ + Δ_id)) := by
          rw [hC₂, ← hrest]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl d_c⟩
      · have hP_not : A.neg ∉ P.formulas := by simp [P, hA_var, hA_neg]
        obtain ⟨Γ_rest, _, hrest⟩ := split_formula_of_disj hP_not hnode
        have hconcl : C.fill Δ = (C₀.addInner Γ_rest).fill (P + 0) := by
          simp only [hC₂, Context.fill_addInner, add_zero]; congr 1; rw [← hrest]
        exact ⟨castDeriv hconcl (.id (C₀.addInner Γ_rest) p 0)⟩
  · have hm := mem_boxes_of_eq_box_add_c hP_box hX₁
    obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_id' := cancel_box_left_c hX₁ hΔ_id'
    have hconcl : C.fill Δ = C_id.fill
        (P + (Δ_id' + NestedSequent.box (C_in.fill Δ))) := by
      rw [hC₂, hC₁, hΞ]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_id p (Δ_id' + NestedSequent.box (C_in.fill Δ)))⟩
  · obtain ⟨Δ', hΔ', _⟩ := split_singleton_rightAbove hX₂
    let C_new := C_out.compose (.addOuter (Δ_o + Δ') (Context.box 0 C_in))
    have hconcl : C.fill Δ = C_new.fill (P + Δ_id) := by
      simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_new p Δ_id)⟩
  · have hconcl : C.fill Δ = (B_ctx.leftContext Δ).fill (P + Δ_id) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (.id (B_ctx.leftContext Δ) p Δ_id)⟩

private theorem cut_right_boxfree_step {Krules : Set ℕ} {b : Option ℕ}
    {A : Formula Atm} (P K₁ K₂ : NestedSequent Atm) (hP_box : P.boxes = 0)
    (inv₁ : ∀ {C_i : Context Atm} {Δ_i : NestedSequent Atm}
      (d : Deriv Krules ∅ b (C_i.fill (P + Δ_i))),
      ∃ d' : Deriv Krules ∅ b (C_i.fill (K₁ + Δ_i)), d'.height ≤ d.height)
    (inv₂ : ∀ {C_i : Context Atm} {Δ_i : NestedSequent Atm}
      (d : Deriv Krules ∅ b (C_i.fill (P + Δ_i))),
      ∃ d' : Deriv Krules ∅ b (C_i.fill (K₂ + Δ_i)), d'.height ≤ d.height)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {C : Context Atm} {Δ : NestedSequent Atm}
    (d₁ : Deriv Krules ∅ b (C.fill (NestedSequent.singleton A + Δ)))
    (hsame_principal : ∀ (C₀ : Context Atm) (Δ₁ Δ₂ : NestedSequent Atm),
      (∀ Y, C_r.fill Y = C₀.fill (Δ₁ + Y)) →
      (∀ Z, C.fill Z = C₀.fill (Δ₂ + Z)) →
      Δ₁ + (P + Δ_r) = Δ₂ + (NestedSequent.singleton A.neg + Δ) →
      A.neg ∈ P.formulas →
      Nonempty (Deriv Krules ∅ b (C.fill Δ)))
    (ih₁ : ∀ (C' : Context Atm) (Δ' : NestedSequent Atm)
      (d₁' : Deriv Krules ∅ b (C'.fill (NestedSequent.singleton A + Δ'))),
      d₁'.height ≤ d₁.height →
      C_r.fill (K₁ + Δ_r) = C'.fill (NestedSequent.singleton A.neg + Δ') →
      Nonempty (Deriv Krules ∅ b (C'.fill Δ')))
    (ih₂ : ∀ (C' : Context Atm) (Δ' : NestedSequent Atm)
      (d₁' : Deriv Krules ∅ b (C'.fill (NestedSequent.singleton A + Δ'))),
      d₁'.height ≤ d₁.height →
      C_r.fill (K₂ + Δ_r) = C'.fill (NestedSequent.singleton A.neg + Δ') →
      Nonempty (Deriv Krules ∅ b (C'.fill Δ')))
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules ∅ b (C_new.fill (K₁ + Δ_new)) →
      Deriv Krules ∅ b (C_new.fill (K₂ + Δ_new)) →
      Deriv Krules ∅ b (C_new.fill (P + Δ_new)))
    (hΓ₂ : C_r.fill (P + Δ_r) = C.fill (NestedSequent.singleton A.neg + Δ)) :
    Nonempty (Deriv Krules ∅ b (C.fill Δ)) := by
  have happly_inv : ∀ (C_inv : Context Atm) (Δ_inv : NestedSequent Atm)
      (heq : C_inv.fill (P + Δ_inv) = C.fill (NestedSequent.singleton A + Δ)),
      (∃ w₁ : Deriv Krules ∅ b (C_inv.fill (K₁ + Δ_inv)), w₁.height ≤ d₁.height) ∧
      (∃ w₂ : Deriv Krules ∅ b (C_inv.fill (K₂ + Δ_inv)), w₂.height ≤ d₁.height) := by
    intro C_inv Δ_inv heq
    obtain ⟨w₁, hw₁⟩ := inv₁ (castDeriv heq d₁)
    obtain ⟨w₂, hw₂⟩ := inv₂ (castDeriv heq d₁)
    simp only [height_castDeriv] at hw₁ hw₂
    exact ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  rcases Context.overlap C_r C (P + Δ_r) (NestedSequent.singleton A.neg + Δ) hΓ₂ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · by_cases hA_in : A.neg ∈ P.formulas
    · exact hsame_principal C₀ Δ₁ Δ₂ hC₁ hC₂ hnode hA_in
    · obtain ⟨Γ_rest, hA_split, hrest⟩ := split_formula_of_disj hA_in hnode
      have hd1_eq : (C₀.addInner (Γ_rest + NestedSequent.singleton A)).fill (P + 0) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Γ_rest + NestedSequent.singleton A + P =
              (Γ_rest + P) + NestedSequent.singleton A := by ac_rfl
          _ = (Δ₂ + Δ) + NestedSequent.singleton A := by rw [hrest]
          _ = Δ₂ + (NestedSequent.singleton A + Δ) := by ac_rfl
      rcases happly_inv (C₀.addInner (Γ_rest + NestedSequent.singleton A)) 0 hd1_eq with
        ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
      have hw_cast : ∀ K, (C₀.addInner (Γ_rest + K)).fill (NestedSequent.singleton A + 0) =
          (C₀.addInner (Γ_rest + NestedSequent.singleton A)).fill (K + 0) := by
        intro K; simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hprem : ∀ K, C_r.fill (K + Δ_r) =
          (C₀.addInner (Γ_rest + K)).fill (NestedSequent.singleton A.neg + 0) := by
        intro K; simp only [hC₁, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₁ + (K + Δ_r) = (Δ₁ + Δ_r) + K := by ac_rfl
          _ = (NestedSequent.singleton A.neg + Γ_rest) + K := by rw [hA_split]
          _ = Γ_rest + K + NestedSequent.singleton A.neg := by ac_rfl
      obtain ⟨u₁⟩ := ih₁ (C₀.addInner (Γ_rest + K₁)) 0
        (castDeriv (hw_cast K₁) w₁) (by simpa using hw₁) (hprem K₁)
      obtain ⟨u₂⟩ := ih₂ (C₀.addInner (Γ_rest + K₂)) 0
        (castDeriv (hw_cast K₂) w₂) (by simpa using hw₂) (hprem K₂)
      have hu : ∀ K, (C₀.addInner Γ_rest).fill (K + 0) = (C₀.addInner (Γ_rest + K)).fill 0 := by
        intro K; simp only [Context.fill_addInner, add_zero]
      have hconcl : C.fill Δ = (C₀.addInner Γ_rest).fill (P + 0) := by
        simp only [hC₂, Context.fill_addInner, add_zero, ← hrest]
      exact ⟨castDeriv hconcl
        (mk (C₀.addInner Γ_rest) 0 (castDeriv (hu K₁) u₁) (castDeriv (hu K₂) u₂))⟩
  · have hm := mem_boxes_of_eq_box_add_c hP_box hX₁
    obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_r' := cancel_box_left_c hX₁ hΔ_r'
    let B_A := NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ))
    have hd1_eq : (C_out.addInner (Δ_o + Δ_r' + B_A)).fill (P + 0) =
        C.fill (NestedSequent.singleton A + Δ) := by
      simp only [B_A, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
    rcases happly_inv (C_out.addInner (Δ_o + Δ_r' + B_A)) 0 hd1_eq with
      ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    let C_pre := fun K ↦ C_out.compose (.addOuter (Δ_o + Δ_r' + K) (Context.box 0 C_in))
    have hw_cast : ∀ K, (C_pre K).fill (NestedSequent.singleton A + Δ) =
        (C_out.addInner (Δ_o + Δ_r' + B_A)).fill (K + 0) := by
      intro K
      simp only [C_pre, B_A, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    have hprem : ∀ K, C_r.fill (K + Δ_r) =
        (C_pre K).fill (NestedSequent.singleton A.neg + Δ) := by
      intro K
      simp only [C_pre, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    obtain ⟨u₁⟩ := ih₁ (C_pre K₁) Δ (castDeriv (hw_cast K₁) w₁) (by simpa using hw₁) (hprem K₁)
    obtain ⟨u₂⟩ := ih₂ (C_pre K₂) Δ (castDeriv (hw_cast K₂) w₂) (by simpa using hw₂) (hprem K₂)
    let C_new := C_out.addInner (Δ_o + Δ_r' + NestedSequent.box (C_in.fill Δ))
    have hu : ∀ K, C_new.fill (K + 0) = (C_pre K).fill Δ := by
      intro K
      simp only [C_new, C_pre, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add, add_zero]; congr 1; ac_rfl
    have hconcl : C.fill Δ = C_new.fill (P + 0) := by
      simp only [C_new, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new 0 (castDeriv (hu K₁) u₁) (castDeriv (hu K₂) u₂))⟩
  · obtain ⟨Δ', hΔ', hΞ⟩ := split_singleton_rightAbove hX₂
    let C_inv := C_out.compose
      (.addOuter (Δ_o + Δ' + NestedSequent.singleton A) (Context.box 0 C_in))
    have hd1_eq : C_inv.fill (P + Δ_r) = C.fill (NestedSequent.singleton A + Δ) := by
      simp only [C_inv, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    rcases happly_inv C_inv Δ_r hd1_eq with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    let C_pre := fun K ↦
      (C_out.addInner Δ_o).addInner (Δ' + NestedSequent.box (C_in.fill (K + Δ_r)))
    have hw_cast : ∀ K, (C_pre K).fill (NestedSequent.singleton A + 0) = C_inv.fill (K + Δ_r) := by
      intro K
      simp only [C_pre, C_inv, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add, add_zero]; congr 1; ac_rfl
    have hprem : ∀ K, C_r.fill (K + Δ_r) =
        (C_pre K).fill (NestedSequent.singleton A.neg + 0) := by
      intro K
      simp only [C_pre, hC₁, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
    obtain ⟨u₁⟩ := ih₁ (C_pre K₁) 0 (castDeriv (hw_cast K₁) w₁) (by simpa using hw₁) (hprem K₁)
    obtain ⟨u₂⟩ := ih₂ (C_pre K₂) 0 (castDeriv (hw_cast K₂) w₂) (by simpa using hw₂) (hprem K₂)
    let C_new := C_out.compose (.addOuter (Δ_o + Δ') (Context.box 0 C_in))
    have hu : ∀ K, C_new.fill (K + Δ_r) = (C_pre K).fill 0 := by
      intro K
      simp only [C_new, C_pre, Context.fill_compose, Context.fill_addOuter, Context.fill_box,
        Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    have hconcl : C.fill Δ = C_new.fill (P + Δ_r) := by
      simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
        zero_add]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new Δ_r (castDeriv (hu K₁) u₁) (castDeriv (hu K₂) u₂))⟩
  · let C_inv := B_ctx.leftContext (NestedSequent.singleton A + Δ)
    have hd1_eq : C_inv.fill (P + Δ_r) = C.fill (NestedSequent.singleton A + Δ) := by
      rw [hB₂, BiContext.fill_leftContext]
    rcases happly_inv C_inv Δ_r hd1_eq with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    let C_pre := fun K ↦ B_ctx.rightContext (K + Δ_r)
    have hw_cast : ∀ K, (C_pre K).fill (NestedSequent.singleton A + Δ) = C_inv.fill (K + Δ_r) := by
      intro K; simp only [C_pre, C_inv, BiContext.fill_rightContext, BiContext.fill_leftContext]
    have hprem : ∀ K, C_r.fill (K + Δ_r) =
        (C_pre K).fill (NestedSequent.singleton A.neg + Δ) := by
      intro K; simp only [C_pre, hB₁, BiContext.fill_rightContext]
    obtain ⟨u₁⟩ := ih₁ (C_pre K₁) Δ (castDeriv (hw_cast K₁) w₁) (by simpa using hw₁) (hprem K₁)
    obtain ⟨u₂⟩ := ih₂ (C_pre K₂) Δ (castDeriv (hw_cast K₂) w₂) (by simpa using hw₂) (hprem K₂)
    let C_new := B_ctx.leftContext Δ
    have hu : ∀ K, C_new.fill (K + Δ_r) = (C_pre K).fill Δ := by
      intro K; simp only [C_new, C_pre, BiContext.fill_leftContext, BiContext.fill_rightContext]
    have hconcl : C.fill Δ = C_new.fill (P + Δ_r) := by
      simp only [C_new, hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (mk C_new Δ_r (castDeriv (hu K₁) u₁) (castDeriv (hu K₂) u₂))⟩

private inductive ChainBoxWkShift (F : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last : NestedSequent Atm)
    (C_in : Context Atm) (X Y : NestedSequent Atm) : Prop
  | root :
      C_in = .hole 0 →
      X = (Context.chain Δs).fill (NestedSequent.box Δ_last) →
      ChainBoxWkShift F Δs Δ_last C_in X Y
  | outer (Δ_out : NestedSequent Atm) :
      C_in.fill Y = (Context.chain Δs).fill (NestedSequent.box Δ_last) + Δ_out →
      ChainBoxWkShift F Δs Δ_last C_in X Y
  | inner (Δs' : List (NestedSequent Atm)) (Δ_last' : NestedSequent Atm) (C_pre : Context Atm) :
      Δs'.length = Δs.length →
      C_pre.fill X =
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F + Δ_last)) →
      C_pre.fill Y =
        (Context.chain Δs').fill (NestedSequent.box (NestedSequent.singleton F + Δ_last')) →
      C_in.fill Y = (Context.chain Δs').fill (NestedSequent.box Δ_last') →
      (∀ Z : NestedSequent Atm, ∃ (C_wk : Context Atm) (Δ_wk : NestedSequent Atm),
        C_in.fill Z = C_wk.fill Δ_wk ∧
        C_pre.fill Z = C_wk.fill (Δ_wk + NestedSequent.singleton F)) →
      ChainBoxWkShift F Δs Δ_last C_in X Y
  | swallow (Δs_pre : List (NestedSequent Atm)) (Δ_mid : NestedSequent Atm)
      (Δs_tail : List (NestedSequent Atm)) (Γ₁ X' : NestedSequent Atm) :
      Δs = Δs_pre ++ (Δ_mid :: Δs_tail) →
      Δ_mid = Γ₁ + X' →
      X = X' + (Context.chain Δs_tail).fill (NestedSequent.box Δ_last) →
      C_in.fill Y = (Context.chain Δs_pre).fill (NestedSequent.box (Γ₁ + Y)) →
      (∀ Z : NestedSequent Atm,
        C_in.fill Z = (Context.chain Δs_pre).fill (NestedSequent.box (Γ₁ + Z))) →
      ChainBoxWkShift F Δs Δ_last C_in X Y

private theorem chain_box_wk_shift (F : Formula Atm)
    (Δs : List (NestedSequent Atm)) (Δ_last : NestedSequent Atm)
    (C_in : Context Atm) (X Y : NestedSequent Atm)
    (h : (Context.chain Δs).fill (NestedSequent.box Δ_last) = C_in.fill X) :
    ChainBoxWkShift F Δs Δ_last C_in X Y := by
  induction Δs generalizing C_in with
  | nil =>
    simp only [Context.fill_chain_nil] at h ⊢
    cases C_in with
    | hole Ξ =>
      simp only [Context.fill_hole] at h ⊢
      have hm : Δ_last ∈ Ξ.boxes + X.boxes := by
        have hb := congrArg NestedSequent.boxes h
        simp only [NestedSequent.boxes_box, NestedSequent.boxes_add] at hb
        have hmem : Δ_last ∈ ({Δ_last} : Multiset (NestedSequent Atm)) := by simp
        rwa [hb] at hmem
      rcases Multiset.mem_add.mp hm with hΞ | hX
      · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_boxes_iff.mp hΞ
        refine .outer (Ξ' + Y) ?_
        simp only [Context.fill_hole, Context.fill_chain_nil, hΞ']
        ac_rfl
      · obtain ⟨X', hX'⟩ := NestedSequent.mem_boxes_iff.mp hX
        have h0 : Ξ + X' = 0 := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box Δ_last)
          calc
            (Ξ + X') + NestedSequent.box Δ_last = Ξ + (NestedSequent.box Δ_last + X') := by ac_rfl
            _ = Ξ + X := by rw [← hX']
            _ = NestedSequent.box Δ_last := h.symm
            _ = 0 + NestedSequent.box Δ_last := by rw [zero_add]
        rcases NestedSequent.add_eq_zero_iff.mp h0 with ⟨hΞ0, hX'0⟩
        exact .root (by rw [hΞ0]) (by simp [hX', hX'0])
    | box Ξ C_last =>
      simp only [Context.fill_box] at h ⊢
      have h' : NestedSequent.box Δ_last + 0 = NestedSequent.box (C_last.fill X) + Ξ := by
        simpa [add_comm] using h
      rcases NestedSequent.box_add_eq_box_add h' with ⟨hΔ, hΞ0⟩ | ⟨Γ, h0, _⟩
      · subst hΞ0
        refine .inner [] (C_last.fill Y)
          (.box 0 (C_last.addOuter (NestedSequent.singleton F)))
          rfl (by simp [hΔ]) (by simp) (by simp) ?_
        intro Z
        refine ⟨.box 0 (.hole 0), C_last.fill Z, by simp, ?_⟩
        simp only [Context.fill_box, Context.fill_hole, Context.fill_addOuter, zero_add]
        congr 1; ac_rfl
      · exfalso
        exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
  | cons Δ₀ Δs ih =>
    simp only [Context.fill_chain_cons] at h ⊢
    cases C_in with
    | hole Ξ =>
      simp only [Context.fill_hole] at h ⊢
      let M := Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)
      change NestedSequent.box M = Ξ + X at h
      have hm : M ∈ Ξ.boxes + X.boxes := by
        have hb := congrArg NestedSequent.boxes h
        simp only [NestedSequent.boxes_box, NestedSequent.boxes_add] at hb
        have hmem : M ∈ ({M} : Multiset (NestedSequent Atm)) := by simp
        rwa [hb] at hmem
      rcases Multiset.mem_add.mp hm with hΞ | hX
      · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_boxes_iff.mp hΞ
        refine .outer (Ξ' + Y) ?_
        simp only [Context.fill_hole, Context.fill_chain_cons, hΞ', M]
        ac_rfl
      · obtain ⟨X', hX'⟩ := NestedSequent.mem_boxes_iff.mp hX
        have h0 : Ξ + X' = 0 := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
          calc
            (Ξ + X') + NestedSequent.box M = Ξ + (NestedSequent.box M + X') := by ac_rfl
            _ = Ξ + X := by rw [← hX']
            _ = NestedSequent.box M := h.symm
            _ = 0 + NestedSequent.box M := by rw [zero_add]
        rcases NestedSequent.add_eq_zero_iff.mp h0 with ⟨hΞ0, hX'0⟩
        exact .root (by rw [hΞ0])
          (by rw [hX', hX'0, add_zero]; simp only [Context.fill_chain_cons, M])
    | box Ξ C_in' =>
      simp only [Context.fill_box] at h ⊢
      have h' : NestedSequent.box (Δ₀ + (Context.chain Δs).fill (NestedSequent.box Δ_last)) + 0 =
          NestedSequent.box (C_in'.fill X) + Ξ := by
        simpa [add_comm] using h
      rcases NestedSequent.box_add_eq_box_add h' with ⟨hin, hΞ0⟩ | ⟨Γ, h0, _⟩
      · subst hΞ0
        let B_tail := (Context.chain Δs).fill (NestedSequent.box Δ_last)
        rcases chain_box_eq Δs Δ_last with ⟨M_tail, hM_tail⟩
        cases C_in' with
        | hole Γ₁ =>
          simp only [Context.fill_hole] at hin
          have hm : M_tail ∈ Γ₁.boxes + X.boxes := by
            have hb := congrArg NestedSequent.boxes hin
            simp only [NestedSequent.boxes_add, hM_tail, NestedSequent.boxes_box] at hb
            have hmem : M_tail ∈ Δ₀.boxes + {M_tail} := by simp
            rwa [hb] at hmem
          rcases Multiset.mem_add.mp hm with hΓ₁ | hX
          · obtain ⟨Γ₁', hΓ₁'⟩ := NestedSequent.mem_boxes_iff.mp hΓ₁
            have hΔ₀ : Δ₀ = Γ₁' + X := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M_tail)
              calc
                Δ₀ + NestedSequent.box M_tail = Δ₀ + B_tail := by
                  dsimp only [B_tail]; rw [hM_tail]
                _ = Γ₁ + X := hin
                _ = (NestedSequent.box M_tail + Γ₁') + X := by rw [hΓ₁']
                _ = (Γ₁' + X) + NestedSequent.box M_tail := by ac_rfl
            refine .inner ((Γ₁' + Y) :: Δs) Δ_last
              (.box 0 (.hole (Γ₁' + (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F + Δ_last)))))
              rfl ?_ ?_ ?_ ?_
            · simp only [Context.fill_box, Context.fill_hole, Context.fill_chain_cons, zero_add]
              congr 1
              calc
                Γ₁' + (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F + Δ_last)) + X
                  = (Γ₁' + X) + (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F + Δ_last)) := by ac_rfl
                _ = Δ₀ + (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F + Δ_last)) := by rw [hΔ₀]
            · simp only [Context.fill_box, Context.fill_hole, Context.fill_chain_cons, zero_add]
              congr 1; ac_rfl
            · simp only [Context.fill_box, Context.fill_hole, Context.fill_chain_cons, zero_add,
                hΓ₁', hM_tail]
              congr 1; ac_rfl
            · intro Z
              refine ⟨.box 0 ((Context.addOuter (Γ₁' + Z))
                  ((Context.chain Δs).compose (Context.box 0 (.hole 0)))), Δ_last, ?_, ?_⟩
              · simp only [Context.fill_box, Context.fill_hole, Context.fill_compose,
                  Context.fill_addOuter, zero_add, hΓ₁', hM_tail]; congr 1; ac_rfl
              · simp only [Context.fill_box, Context.fill_hole, Context.fill_compose,
                  Context.fill_addOuter, zero_add]; congr 1; ac_rfl
          · obtain ⟨X', hX'⟩ := NestedSequent.mem_boxes_iff.mp hX
            have hΔ₀ : Δ₀ = Γ₁ + X' := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M_tail)
              calc
                Δ₀ + NestedSequent.box M_tail = Δ₀ + B_tail := by
                  dsimp only [B_tail]; rw [hM_tail]
                _ = Γ₁ + X := hin
                _ = Γ₁ + (NestedSequent.box M_tail + X') := by rw [hX']
                _ = (Γ₁ + X') + NestedSequent.box M_tail := by ac_rfl
            refine .swallow [] Δ₀ Δs Γ₁ X' rfl hΔ₀ ?_ (by simp) (fun Z ↦ by simp)
            rw [hX', hM_tail, add_comm]
        | box Γ₁ C_sub =>
          simp only [Context.fill_box] at hin
          have hm : C_sub.fill X ∈ Δ₀.boxes + B_tail.boxes := by
            have hb := congrArg NestedSequent.boxes hin
            simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
            have hmem : C_sub.fill X ∈ Γ₁.boxes + {C_sub.fill X} := by simp
            rwa [← hb] at hmem
          rcases Multiset.mem_add.mp hm with hΔ₀ | hB
          · obtain ⟨Δ₀', hΔ₀'⟩ := NestedSequent.mem_boxes_iff.mp hΔ₀
            have hΓ₁ : Γ₁ = Δ₀' + B_tail := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_sub.fill X))
              calc
                Γ₁ + NestedSequent.box (C_sub.fill X) = Δ₀ + B_tail := hin.symm
                _ = (NestedSequent.box (C_sub.fill X) + Δ₀') + B_tail := by rw [hΔ₀']
                _ = (Δ₀' + B_tail) + NestedSequent.box (C_sub.fill X) := by ac_rfl
            let Δ₀_new := Δ₀' + NestedSequent.box (C_sub.fill Y)
            refine .inner (Δ₀_new :: Δs) Δ_last
              (.box 0 (.box (Δ₀' + (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F + Δ_last))) C_sub))
              rfl ?_ ?_ ?_ ?_
            · simp only [Context.fill_box, Context.fill_chain_cons, zero_add, hΔ₀']
              congr 1; ac_rfl
            · simp only [Δ₀_new, Context.fill_box, Context.fill_chain_cons, zero_add]
              congr 1; ac_rfl
            · simp only [Δ₀_new, B_tail, Context.fill_box, Context.fill_chain_cons, zero_add, hΓ₁]
              congr 1; ac_rfl
            · intro Z
              refine ⟨.box 0 ((Context.addOuter (Δ₀' + NestedSequent.box (C_sub.fill Z)))
                  ((Context.chain Δs).compose (Context.box 0 (.hole 0)))), Δ_last, ?_, ?_⟩
              · simp only [Context.fill_box, Context.fill_compose, Context.fill_addOuter,
                  Context.fill_hole, zero_add, hΓ₁, B_tail]; congr 1; ac_rfl
              · simp only [Context.fill_box, Context.fill_compose, Context.fill_addOuter,
                  Context.fill_hole, zero_add]; congr 1; ac_rfl
          · have hB_eq : B_tail = NestedSequent.box (C_sub.fill X) := by
              dsimp only [B_tail] at hB ⊢
              rw [hM_tail, NestedSequent.boxes_box, Multiset.mem_singleton] at hB
              rw [hM_tail, hB]
            have hΓ₁ : Γ₁ = Δ₀ := by
              apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_sub.fill X))
              calc
                Γ₁ + NestedSequent.box (C_sub.fill X) = Δ₀ + B_tail := hin.symm
                _ = Δ₀ + NestedSequent.box (C_sub.fill X) := by rw [hB_eq]
            rcases ih (.box 0 C_sub) (by simpa using hB_eq) with
              ⟨hroot, _⟩ |
              ⟨Δ_out, h_out⟩ |
              ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY, hwkZ⟩ |
              ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY, hZ⟩
            · cases hroot
            · have h_out' : NestedSequent.box (C_sub.fill Y) + 0 =
                  NestedSequent.box M_tail + Δ_out := by
                simpa [hM_tail] using h_out
              rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨Γ, h0, _⟩
              · subst hΔout0
                refine .outer 0 ?_
                simp only [Context.fill_box, Context.fill_chain_cons, zero_add, add_zero, hΓ₁,
                  hsub, hM_tail]
              · exfalso
                exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
            · refine .inner (Δ₀ :: Δs') Δ_last' (.box 0 (C_pre_sub.addOuter Δ₀))
                (by simp [hlen']) ?_ ?_ ?_ ?_
              · simp only [Context.fill_box, Context.fill_addOuter, Context.fill_chain_cons,
                  zero_add, hpreX]
              · simp only [Context.fill_box, Context.fill_addOuter, Context.fill_chain_cons,
                  zero_add, hpreY]
              · simp only [Context.fill_box, Context.fill_chain_cons, zero_add, hΓ₁]
                have hinY' : NestedSequent.box (C_sub.fill Y) =
                    (Context.chain Δs').fill (NestedSequent.box Δ_last') := by
                  simpa using hinY
                rw [hinY']
              · intro Z
                obtain ⟨C_wk_sub, Δ_wk_sub, hwk1, hwk2⟩ := hwkZ Z
                refine ⟨.box 0 (C_wk_sub.addOuter Δ₀), Δ_wk_sub, ?_, ?_⟩
                · simp only [Context.fill_box, Context.fill_addOuter, zero_add, hΓ₁]
                  have hwk1' : NestedSequent.box (C_sub.fill Z) = C_wk_sub.fill Δ_wk_sub := by
                    simpa using hwk1
                  rw [hwk1']
                · simp only [Context.fill_box, Context.fill_addOuter, zero_add, hwk2]
            · refine .swallow (Δ₀ :: Δs_pre) Δ_mid Δs_t Γ₁_i X'_i
                (by simp [hΔs_eq]) hΔ_mid hX_i ?_ ?_
              · simp only [Context.fill_box, Context.fill_chain_cons, zero_add] at hinY ⊢
                rw [hΓ₁, hinY]
              · intro Z
                have hZZ := hZ Z
                simp only [Context.fill_box, Context.fill_chain_cons, zero_add] at hZZ ⊢
                rw [hΓ₁, hZZ]
      · exfalso
        exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1

private theorem cut_right_chain_dia_step {X : Set ℕ} (_hX : ∀ k ∈ X, 1 < k) {r : ℕ}
    {n k_off : ℕ}
    {A : Formula Atm} (hA_size : A.size ≤ r + 1)
    (B : Formula Atm) (C_r : Context Atm) (Δs : List (NestedSequent Atm))
    (Δ_last Ξ_r : NestedSequent Atm) (hlen : Δs.length + k_off = n)
    (h_struc : ∀ (C_s : Context Atm) (Δ_n_s Δ_box Δ_side : NestedSequent Atm)
      (d_s : Deriv (completion X) ∅ (some r)
        (C_s.fill (NestedSequent.box Δ_box +
          (Context.chain Δs).fill (NestedSequent.box Δ_n_s) + Δ_side))),
      ∃ d_s' : Deriv (completion X) ∅ (some r)
        (C_s.fill ((Context.chain Δs).fill (NestedSequent.box (Δ_n_s + Δ_box)) + Δ_side)),
        d_s'.cutRank ≤ d_s.cutRank)
    {C : Context Atm} {Δ : NestedSequent Atm}
    (d₁ : Deriv (completion X) ∅ (some r) (C.fill (NestedSequent.singleton A + Δ)))
    (d₂_prem : Deriv (completion X) ∅ (some r) (C_r.fill (NestedSequent.singleton (.dia B) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r)))
    (ih : ∀ (C' : Context Atm) (Δ' : NestedSequent Atm)
      (d₁' : Deriv (completion X) ∅ (some r) (C'.fill (NestedSequent.singleton A + Δ'))),
      d₁'.height ≤ d₁.height →
      C_r.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r) =
        C'.fill (NestedSequent.singleton A.neg + Δ') →
      Nonempty (Deriv (completion X) ∅ (some r) (C'.fill Δ')))
    (mk : ∀ (C_new : Context Atm) (Δs_new : List (NestedSequent Atm))
      (Δ_last_new Ξ_new : NestedSequent Atm),
      Δs_new.length + k_off = n →
      Deriv (completion X) ∅ (some r) (C_new.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs_new).fill
          (NestedSequent.box (NestedSequent.singleton B + Δ_last_new)) + Ξ_new)) →
      Deriv (completion X) ∅ (some r) (C_new.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)))
    (hΓ₂ : C_r.fill (NestedSequent.singleton (.dia B) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
      C.fill (NestedSequent.singleton A.neg + Δ)) :
    Nonempty (Deriv (completion X) ∅ (some r) (C.fill Δ)) := by
  let B_chain := (Context.chain Δs).fill (NestedSequent.box Δ_last)
  obtain ⟨M_chain, hM_chain⟩ := chain_box_eq Δs Δ_last
  have hB_M : B_chain = NestedSequent.box M_chain := hM_chain
  have hwrap : ∀ (C_new : Context Atm) (Δs_new : List (NestedSequent Atm))
      (Δ_last_new Ξ_new : NestedSequent Atm) (hlen' : Δs_new.length + k_off = n)
      (C_ih : Context Atm) (Δ_ih : NestedSequent Atm)
      {S_w : NestedSequent Atm} (d_w : Deriv (completion X) ∅ (some r) S_w)
      (hd_w_h : d_w.height ≤ d₁.height)
      (hd_w_eq : C_ih.fill (NestedSequent.singleton A + Δ_ih) = S_w)
      (hprem_eq : C_r.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r) =
        C_ih.fill (NestedSequent.singleton A.neg + Δ_ih))
      (hu_eq : C_new.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs_new).fill
          (NestedSequent.box (NestedSequent.singleton B + Δ_last_new)) + Ξ_new) =
        C_ih.fill Δ_ih)
      (hconcl : C.fill Δ = C_new.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)),
      Nonempty (Deriv (completion X) ∅ (some r) (C.fill Δ)) := by
    intro C_new Δs_new Δ_last_new Ξ_new hlen' C_ih Δ_ih _ d_w hd_w_h hd_w_eq hprem_eq hu_eq hconcl
    obtain ⟨u⟩ := ih C_ih Δ_ih (castDeriv hd_w_eq d_w) (by simpa using hd_w_h) hprem_eq
    exact ⟨castDeriv hconcl (mk C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hu_eq u))⟩
  rcases Context.overlap C_r C
    (NestedSequent.singleton (.dia B) + B_chain + Ξ_r)
    (NestedSequent.singleton A.neg + Δ) hΓ₂ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · by_cases hAB : A.neg = .dia B
    · have hA_eq : A = .box B.neg := by
        have h := congrArg Formula.neg hAB
        simpa using h
      have hB_size : B.size ≤ r := by
        rw [hA_eq, Formula.size_box, Formula.size_neg] at hA_size
        omega
      have hrest_box : Δ₁ + (B_chain + Ξ_r) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia B))
        calc
          NestedSequent.singleton (.dia B) + (Δ₁ + (B_chain + Ξ_r)) =
              Δ₁ + (NestedSequent.singleton (.dia B) + B_chain + Ξ_r) := by ac_rfl
          _ = Δ₂ + (NestedSequent.singleton A.neg + Δ) := hnode
          _ = NestedSequent.singleton (.dia B) + (Δ₂ + Δ) := by rw [hAB]; ac_rfl
      have hd1_box : (C₀.addInner (Δ₂ + Δ)).fill (NestedSequent.singleton (.box B.neg) + 0) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [hC₂, hA_eq, Context.fill_addInner, add_zero]; congr 1; ac_rfl
      obtain ⟨pi1_inv, _, _⟩ := box_inv_admissible (castDeriv hd1_box d₁)
      have h_struc_in : C₀.fill (NestedSequent.box (NestedSequent.singleton B.neg) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + (Δ₁ + Ξ_r)) =
          (C₀.addInner (Δ₂ + Δ)).fill
            (NestedSequent.box (NestedSequent.singleton B.neg) + 0) := by
        simp only [Context.fill_addInner, add_zero, ← hrest_box]
        congr 1; dsimp only [B_chain]; ac_rfl
      obtain ⟨pi3, _⟩ := h_struc C₀ Δ_last (NestedSequent.singleton B.neg) (Δ₁ + Ξ_r)
        (castDeriv h_struc_in pi1_inv)
      let C_wk := C₀.compose (.addOuter (Δ₁ + Ξ_r + NestedSequent.singleton A)
        ((Context.chain Δs).compose (Context.box 0 (.hole 0))))
      have hd1_wk : C.fill (NestedSequent.singleton A + Δ) = C_wk.fill Δ_last := by
        simp only [C_wk, hC₂, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_hole, zero_add]
        congr 1
        calc
          Δ₂ + (NestedSequent.singleton A + Δ) =
              (Δ₂ + Δ) + NestedSequent.singleton A := by ac_rfl
          _ = (Δ₁ + (B_chain + Ξ_r)) + NestedSequent.singleton A := by rw [← hrest_box]
          _ = Δ₁ + Ξ_r + NestedSequent.singleton A +
              (Context.chain Δs).fill (NestedSequent.box Δ_last) := by
            dsimp only [B_chain]; ac_rfl
      obtain ⟨pi1_wk, hpi1_wk_h, _⟩ :=
        wk_admissible d₁.height d₁ le_rfl C_wk Δ_last (NestedSequent.singleton B) hd1_wk
      let Δ_cut4 := (Context.chain Δs).fill
        (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + (Δ₁ + Ξ_r)
      have h_pi1_wk_cast : (C₀.addInner Δ_cut4).fill (NestedSequent.singleton A + 0) =
          C_wk.fill (Δ_last + NestedSequent.singleton B) := by
        simp only [C_wk, Δ_cut4, Context.fill_addInner, Context.fill_compose,
          Context.fill_addOuter, Context.fill_box, Context.fill_hole, zero_add, add_zero]
        congr 1; ac_rfl
      have h_d2_prem_cast : C_r.fill (NestedSequent.singleton (.dia B) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r) =
          (C₀.addInner Δ_cut4).fill (NestedSequent.singleton A.neg + 0) := by
        simp only [hC₁, hAB, Δ_cut4, Context.fill_addInner, add_zero]; congr 1; ac_rfl
      obtain ⟨pi4⟩ := ih (C₀.addInner Δ_cut4) 0 (castDeriv h_pi1_wk_cast pi1_wk)
        (by simpa using hpi1_wk_h) h_d2_prem_cast
      let C_sub := C₀.compose (.addOuter (Δ₁ + Ξ_r)
        ((Context.chain Δs).compose (Context.box 0 (.hole 0))))
      have h_pi4_sub : C_sub.fill (NestedSequent.singleton B + Δ_last) =
          (C₀.addInner Δ_cut4).fill 0 := by
        simp only [C_sub, Δ_cut4, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_hole, Context.fill_addInner, zero_add, add_zero]
        congr 1; ac_rfl
      have h_pi3_sub : C_sub.fill (NestedSequent.singleton B.neg + Δ_last) =
          C₀.fill ((Context.chain Δs).fill
            (NestedSequent.box (Δ_last + NestedSequent.singleton B.neg)) + (Δ₁ + Ξ_r)) := by
        simp only [C_sub, Context.fill_compose, Context.fill_addOuter, Context.fill_box,
          Context.fill_hole, zero_add]; congr 1; ac_rfl
      have hbound_B : ∀ r' : ℕ, (some r : Option ℕ) = some r' → B.size ≤ r' := by
        intro r' hr'; injection hr' with hr'; subst hr'; exact hB_size
      have d_cut_B := Deriv.cut C_sub B Δ_last hbound_B
        (castDeriv h_pi4_sub pi4) (castDeriv h_pi3_sub pi3)
      have hconcl : C.fill Δ = C_sub.fill Δ_last := by
        simp only [C_sub, hC₂, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_hole, zero_add]
        congr 1
        calc
          Δ₂ + Δ = Δ₁ + (B_chain + Ξ_r) := hrest_box.symm
          _ = Δ₁ + Ξ_r + (Context.chain Δs).fill (NestedSequent.box Δ_last) := by
            dsimp only [B_chain]; ac_rfl
      exact ⟨castDeriv hconcl d_cut_B⟩
    · have hP_not : A.neg ∉ (NestedSequent.singleton (.dia B) + B_chain).formulas := by
        simp [hB_M, hAB]
      have hnode' : Δ₁ + ((NestedSequent.singleton (.dia B) + B_chain) + Ξ_r) =
          Δ₂ + (NestedSequent.singleton A.neg + Δ) := hnode
      obtain ⟨Γ_rest, hA_split, hrest⟩ := split_formula_of_disj hP_not hnode'
      have hd1_eq : (C₀.addInner (Γ_rest + NestedSequent.singleton A)).fill
          (NestedSequent.singleton (.dia B) +
            (Context.chain Δs).fill (NestedSequent.box Δ_last) + 0) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Γ_rest + NestedSequent.singleton A +
              (NestedSequent.singleton (.dia B) +
                (Context.chain Δs).fill (NestedSequent.box Δ_last)) =
              (Γ_rest + (NestedSequent.singleton (.dia B) + B_chain)) +
                NestedSequent.singleton A := by dsimp only [B_chain]; ac_rfl
          _ = (Δ₂ + Δ) + NestedSequent.singleton A := by rw [hrest]
          _ = Δ₂ + (NestedSequent.singleton A + Δ) := by ac_rfl
      obtain ⟨w₁, hw₁, _⟩ := diak_inv_admissible (castDeriv hd1_eq d₁)
      simp only [height_castDeriv] at hw₁
      let Δ_prem := NestedSequent.singleton (.dia B) +
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last))
      refine hwrap (C₀.addInner Γ_rest) Δs Δ_last 0 hlen
        (C₀.addInner (Γ_rest + Δ_prem)) 0 w₁ hw₁ ?_ ?_ ?_ ?_
      · simp only [Context.fill_addInner, add_zero]; dsimp only [Δ_prem]; congr 1; ac_rfl
      · simp only [hC₁, Δ_prem, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₁ + (NestedSequent.singleton (.dia B) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r) =
              (Δ₁ + Ξ_r) + Δ_prem := by dsimp only [Δ_prem]; ac_rfl
          _ = (NestedSequent.singleton A.neg + Γ_rest) + Δ_prem := by rw [hA_split]
          _ = Γ_rest + Δ_prem + NestedSequent.singleton A.neg := by ac_rfl
      · simp only [Context.fill_addInner, add_zero]; dsimp only [Δ_prem]
      · simp only [hC₂, Context.fill_addInner, add_zero, ← hrest]; dsimp only [B_chain]
  · have hX₁' : NestedSequent.singleton (.dia B) + (B_chain + Ξ_r) =
        Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ)) := by
      calc
        NestedSequent.singleton (.dia B) + (B_chain + Ξ_r) =
            NestedSequent.singleton (.dia B) + B_chain + Ξ_r := by ac_rfl
        _ = Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ)) := hX₁
    have hdia_mem : Formula.dia B ∈ Ξ.formulas := by
      have hf := congrArg NestedSequent.formulas hX₁'
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
        NestedSequent.formulas_box, add_zero] at hf
      have hm : Formula.dia B ∈ ({Formula.dia B} + (B_chain.formulas + Ξ_r.formulas) :
          Multiset (Formula Atm)) := by simp
      rwa [hf] at hm
    obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp hdia_mem
    have hrest : B_chain + Ξ_r = Ξ' +
        NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia B))
      calc
        NestedSequent.singleton (.dia B) + (B_chain + Ξ_r) =
            Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ)) := hX₁'
        _ = NestedSequent.singleton (.dia B) +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ))) := by
          rw [hΞ']; ac_rfl
    have hm : C_in.fill (NestedSequent.singleton A.neg + Δ) ∈
        ({M_chain} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hrest
      simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
      have hmem : C_in.fill (NestedSequent.singleton A.neg + Δ) ∈
          Ξ'.boxes + {C_in.fill (NestedSequent.singleton A.neg + Δ)} := by simp
      rwa [← hb] at hmem
    rcases Multiset.mem_add.mp hm with hbox | hΞr
    · rw [Multiset.mem_singleton] at hbox
      have hB_eq : B_chain = (Context.box 0 C_in).fill (NestedSequent.singleton A.neg + Δ) := by
        simp only [Context.fill_box, zero_add]; rw [hB_M, hbox]
      have hΞr' : Ξ_r = Ξ' := by
        apply NestedSequent.add_left_cancel (Δ := B_chain)
        calc
          B_chain + Ξ_r = Ξ' + NestedSequent.box
              (C_in.fill (NestedSequent.singleton A.neg + Δ)) := hrest
          _ = B_chain + Ξ' := by rw [hB_M, hbox]; ac_rfl
      rcases chain_box_wk_shift B Δs Δ_last (Context.box 0 C_in)
        (NestedSequent.singleton A.neg + Δ) Δ hB_eq with
        ⟨hroot, _⟩ |
        ⟨Δ_out, h_out⟩ |
        ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY, hwkZ⟩ |
        ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY, hZ⟩
      · cases hroot
      · have h_out' : NestedSequent.box (C_in.fill Δ) + 0 =
            NestedSequent.box M_chain + Δ_out := by
          simpa [B_chain, hM_chain] using h_out
        rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨_, h0, _⟩
        · subst hΔout0
          have hconcl : C.fill Δ = C_r.fill (NestedSequent.singleton (.dia B) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) := by
            rw [hC₁, hC₂, hΞ', hΞr', hM_chain, hsub]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl (mk C_r Δs Δ_last Ξ_r hlen d₂_prem)⟩
        · exfalso
          exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
      · obtain ⟨C_wk_sub, Δ_wk_sub, hwk1, hwk2⟩ := hwkZ (NestedSequent.singleton A + Δ)
        let C_wk := C_out.compose (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia B)) C_wk_sub)
        have hd1_wk : C.fill (NestedSequent.singleton A + Δ) = C_wk.fill Δ_wk_sub := by
          have hwk1' : NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ)) =
              C_wk_sub.fill Δ_wk_sub := by
            simpa using hwk1
          simp only [C_wk, hC₂, hΞ', Context.fill_compose, Context.fill_addOuter, hwk1']
          congr 1; ac_rfl
        obtain ⟨w₁, hw₁, _⟩ :=
          wk_admissible d₁.height d₁ le_rfl C_wk Δ_wk_sub (NestedSequent.singleton B) hd1_wk
        let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia B)) C_pre_sub)
        refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs' Δ_last' 0 (by omega)
          C_pre Δ w₁ hw₁ ?_ ?_ ?_ ?_
        · simp only [C_pre, C_wk, Context.fill_compose, Context.fill_addOuter, hwk2]
        · simp only [C_pre, hC₁, hΞr', hpreX, Context.fill_compose, Context.fill_addOuter]
          congr 1; ac_rfl
        · simp only [C_pre, hpreY, Context.fill_compose, Context.fill_addOuter,
            Context.fill_addInner, add_zero]; congr 1; ac_rfl
        · have hinY' : NestedSequent.box (C_in.fill Δ) =
              (Context.chain Δs').fill (NestedSequent.box Δ_last') := by
            simpa using hinY
          simp only [hC₂, hΞ', hinY', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · obtain ⟨M_t, hM_t⟩ := chain_box_eq Δs_t Δ_last
        obtain ⟨M_tp, hM_tp⟩ := chain_box_eq Δs_t (NestedSequent.singleton B + Δ_last)
        have hX_i' : NestedSequent.singleton A.neg + Δ = X'_i + NestedSequent.box M_t := by
          simpa [hM_t] using hX_i
        have hZ_A : NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ)) =
            (Context.chain Δs_pre).fill
              (NestedSequent.box (Γ₁_i + (NestedSequent.singleton A + Δ))) := by
          simpa using hZ (NestedSequent.singleton A + Δ)
        have hinY' : NestedSequent.box (C_in.fill Δ) =
            (Context.chain Δs_pre).fill (NestedSequent.box (Γ₁_i + Δ)) := by
          simpa using hinY
        obtain ⟨Δ', hΔ', hX'_eq⟩ := split_singleton_rightAbove hX_i'
        have hd1_eq : C.fill (NestedSequent.singleton A + Δ) =
            (C_out.addInner (Δ_o + Ξ')).fill (NestedSequent.singleton (.dia B) +
              (Context.chain (Δs_pre ++ (Γ₁_i + NestedSequent.singleton A + Δ') :: Δs_t)).fill
                (NestedSequent.box Δ_last) + 0) := by
          simp only [hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
            Context.fill_addInner, add_zero]
          rw [hZ_A, hΔ', ← hM_t]; congr 1; ac_rfl
        obtain ⟨w₁, hw₁, _⟩ := diak_inv_admissible (castDeriv hd1_eq.symm d₁)
        simp only [height_castDeriv] at hw₁
        let Δ_prem := Δ' + NestedSequent.box M_tp
        let C_pre := C_out.compose (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia B))
          ((Context.chain Δs_pre).compose (Context.box 0 (.hole Γ₁_i))))
        let Δs_new := Δs_pre ++ ((Γ₁_i + Δ') :: Δs_t)
        refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs_new Δ_last 0
          (by rw [← hlen, hΔs_eq]; simp [Δs_new]) C_pre Δ_prem w₁ hw₁ ?_ ?_ ?_ ?_
        · simp only [C_pre, Δ_prem, fill_chain_append, Context.fill_chain_cons,
            Context.fill_compose, Context.fill_addOuter, Context.fill_box, Context.fill_hole,
            Context.fill_addInner, zero_add, add_zero, hM_tp]; congr 1; ac_rfl
        · simp only [C_pre, Δ_prem, hC₁, hΞr', hΔs_eq, hΔ_mid, hX'_eq, fill_chain_append,
            Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter, Context.fill_box,
            Context.fill_hole, zero_add, hM_tp]; congr 1; ac_rfl
        · simp only [C_pre, Δs_new, Δ_prem, fill_chain_append, Context.fill_chain_cons,
            Context.fill_compose, Context.fill_addOuter, Context.fill_box, Context.fill_hole,
            Context.fill_addInner, zero_add, add_zero, hM_tp]; congr 1; ac_rfl
        · simp only [Δs_new, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
            Context.fill_addInner, add_zero]
          rw [hinY', hΔ', ← hM_t]; congr 1; ac_rfl
    · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_boxes_iff.mp hΞr
      have hΞ'_eq : Ξ' = B_chain + Ξ_r' := cancel_box_left_c hrest hΞ_r'
      let C_d1 := C_out.addInner
        (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ)))
      have hd1_eq : C_d1.fill (NestedSequent.singleton (.dia B) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + 0) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [C_d1, hC₂, hΞ', hΞ'_eq, Context.fill_addInner, add_zero]
        congr 1; dsimp only [B_chain]; ac_rfl
      obtain ⟨w₁, hw₁, _⟩ := diak_inv_admissible (castDeriv hd1_eq d₁)
      simp only [height_castDeriv] at hw₁
      let Δ_prem_chain := (Context.chain Δs).fill
        (NestedSequent.box (NestedSequent.singleton B + Δ_last))
      let C_pre := C_out.compose
        (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia B) + Δ_prem_chain)
          (Context.box 0 C_in))
      let C_new := C_out.addInner (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill Δ))
      refine hwrap C_new Δs Δ_last 0 hlen C_pre Δ w₁ hw₁ ?_ ?_ ?_ ?_
      · simp only [C_pre, C_d1, Δ_prem_chain, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      · simp only [C_pre, Δ_prem_chain, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_pre, C_new, Δ_prem_chain, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΞ', hΞ'_eq, B_chain, Context.fill_addInner, add_zero]
        congr 1; ac_rfl
  · obtain ⟨Δ', hΔ', hΞ⟩ := split_singleton_rightAbove hX₂
    let C_d1 := C_out.compose
      (.addOuter (Δ_o + Δ' + NestedSequent.singleton A) (Context.box 0 C_in))
    have hd1_eq : C_d1.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
        C.fill (NestedSequent.singleton A + Δ) := by
      simp only [C_d1, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; dsimp only [B_chain]; ac_rfl
    obtain ⟨w₁, hw₁, _⟩ := diak_inv_admissible (castDeriv hd1_eq d₁)
    simp only [height_castDeriv] at hw₁
    let Δ_prem := NestedSequent.singleton (.dia B) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r
    let C_pre := (C_out.addInner Δ_o).addInner (Δ' + NestedSequent.box (C_in.fill Δ_prem))
    let C_new := C_out.compose (.addOuter (Δ_o + Δ') (Context.box 0 C_in))
    refine hwrap C_new Δs Δ_last Ξ_r hlen C_pre 0 w₁ hw₁ ?_ ?_ ?_ ?_
    · simp only [C_pre, C_d1, Δ_prem, Context.fill_addInner, Context.fill_compose,
        Context.fill_addOuter, Context.fill_box, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_pre, Δ_prem, hC₁, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
    · simp only [C_new, C_pre, Δ_prem, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; dsimp only [B_chain]; ac_rfl
  · let C_d1 := B_ctx.leftContext (NestedSequent.singleton A + Δ)
    have hd1_eq : C_d1.fill (NestedSequent.singleton (.dia B) +
        (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
        C.fill (NestedSequent.singleton A + Δ) := by
      simp only [C_d1, hB₂, BiContext.fill_leftContext]; congr 1
    obtain ⟨w₁, hw₁, _⟩ := diak_inv_admissible (castDeriv hd1_eq d₁)
    simp only [height_castDeriv] at hw₁
    let Δ_prem := NestedSequent.singleton (.dia B) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton B + Δ_last)) + Ξ_r
    let C_pre := B_ctx.rightContext Δ_prem
    let C_new := B_ctx.leftContext Δ
    refine hwrap C_new Δs Δ_last Ξ_r hlen C_pre Δ w₁ hw₁ ?_ ?_ ?_ ?_
    · simp only [C_pre, C_d1, Δ_prem, BiContext.fill_rightContext, BiContext.fill_leftContext]
    · simp only [C_pre, Δ_prem, hB₁, BiContext.fill_rightContext]
    · simp only [C_new, C_pre, Δ_prem, BiContext.fill_leftContext, BiContext.fill_rightContext]
    · simp only [C_new, hB₂, BiContext.fill_leftContext]; congr 1

/-! ### Single-Cut Elimination (`cut_single_reduce`) -/

private theorem cut_single_reduce_aux {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) (r : ℕ) :
    ∀ (k : ℕ) (A : Formula Atm)
      (_hnot_dia : ∀ B, A ≠ .dia B)
      (_hA_size : A.size ≤ r + 1)
      (C : Context Atm) (Δ S₂ : NestedSequent Atm)
      (_d₁ : Deriv (completion X) ∅ (some r) (C.fill (NestedSequent.singleton A + Δ)))
      (d₂ : Deriv (completion X) ∅ (some r) S₂),
      S₂ = C.fill (NestedSequent.singleton A.neg + Δ) →
      d₂.height ≤ k →
      Nonempty (Deriv (completion X) ∅ (some r) (C.fill Δ))
  | k, A, hnot_dia, hA_size, C, Δ, S₂, d₁, d₂, hS₂, hk => by
    have ih_k : ∀ {C' : Context Atm} {Δ' S₁ S₂' : NestedSequent Atm}
        (d₁' : Deriv (completion X) ∅ (some r) S₁)
        (d₂' : Deriv (completion X) ∅ (some r) S₂'),
        d₂'.height < k →
        S₁ = C'.fill (NestedSequent.singleton A + Δ') →
        S₂' = C'.fill (NestedSequent.singleton A.neg + Δ') →
        Nonempty (Deriv (completion X) ∅ (some r) (C'.fill Δ')) := by
      intro C' Δ' _ _ d₁' d₂' hlt h1 h2
      cases k with
      | zero => omega
      | succ k' =>
        exact cut_single_reduce_aux hX r k' A hnot_dia hA_size C' Δ' _
          (castDeriv h1.symm d₁') d₂' h2 (by omega)
    match d₂ with
    | .id C_id p Δ_id =>
      exact cut_id_right_step d₁ C_id p Δ_id hS₂
    | .or C_r B D Δ_r d₂_prem =>
      have hk' : d₂_prem.height < k := by
        simp only [Deriv.height_or] at hk; omega
      refine cut_right_boxfree_step (K₁ := NestedSequent.singleton B + NestedSequent.singleton D)
        (K₂ := NestedSequent.singleton B + NestedSequent.singleton D)
        (NestedSequent.singleton (.or B D)) (by simp)
        (fun d ↦ by
          obtain ⟨d', hh, _⟩ := or_inv_admissible d
          exact ⟨d', hh⟩)
        (fun d ↦ by
          obtain ⟨d', hh, _⟩ := or_inv_admissible d
          exact ⟨d', hh⟩)
        C_r Δ_r d₁ ?_
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_prem hk' rfl hprem)
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_prem hk' rfl hprem)
        (fun C_new Δ_new d_new _ ↦ .or C_new B D Δ_new d_new)
        hS₂
      intro C₀ Δ₁ Δ₂ hC₁ hC₂ hnode hA_mem
      have hA_neg : A.neg = .or B D := by simpa using hA_mem
      have hA : A = .and B.neg D.neg := by
        have h := congrArg Formula.neg hA_neg
        simpa using h
      have hB_size : B.size ≤ r := by
        rw [hA, Formula.size_and, Formula.size_neg, Formula.size_neg] at hA_size; omega
      have hD_size : D.size ≤ r := by
        rw [hA, Formula.size_and, Formula.size_neg, Formula.size_neg] at hA_size; omega
      have hrest : Δ₁ + Δ_r = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.or B D))
        calc
          NestedSequent.singleton (.or B D) + (Δ₁ + Δ_r) =
              Δ₁ + (NestedSequent.singleton (.or B D) + Δ_r) := by ac_rfl
          _ = Δ₂ + (NestedSequent.singleton A.neg + Δ) := hnode
          _ = NestedSequent.singleton (.or B D) + (Δ₂ + Δ) := by rw [hA_neg]; ac_rfl
      have hd1_eq : (C₀.addInner (Δ₁ + Δ_r)).fill (NestedSequent.singleton (.and B.neg D.neg) + 0) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [hC₂, hA, Context.fill_addInner, add_zero, hrest]; congr 1; ac_rfl
      obtain ⟨w_B, _, _⟩ := and_inv_left_admissible (castDeriv hd1_eq d₁)
      obtain ⟨w_D, _, _⟩ := and_inv_right_admissible (castDeriv hd1_eq d₁)
      obtain ⟨w_BD, _, _⟩ := wk_admissible w_B.height w_B le_rfl
        (C₀.addInner (Δ₁ + Δ_r)) (NestedSequent.singleton B.neg) (NestedSequent.singleton D)
        (by simp)
      have h_p1 : (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D)).fill
          (NestedSequent.singleton B.neg + 0) =
          (C₀.addInner (Δ₁ + Δ_r)).fill
            (NestedSequent.singleton B.neg + NestedSequent.singleton D) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have h_p2 : (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D)).fill
          (NestedSequent.singleton B.neg.neg + 0) =
          C_r.fill (NestedSequent.singleton B + NestedSequent.singleton D + Δ_r) := by
        simp only [Formula.neg_neg, hC₁, Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hbound_B : ∀ r' : ℕ, (some r : Option ℕ) = some r' → B.neg.size ≤ r' := by
        intro r' hr'; injection hr' with hr'; subst hr'; simp [hB_size]
      have d_cutB := Deriv.cut (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D)) B.neg 0
        hbound_B (castDeriv h_p1 w_BD) (castDeriv h_p2 d₂_prem)
      have h_d1 : (C₀.addInner (Δ₁ + Δ_r)).fill (NestedSequent.singleton D + 0) =
          (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D)).fill 0 := by
        simp only [Context.fill_addInner, add_zero]
      have hbound_D : ∀ r' : ℕ, (some r : Option ℕ) = some r' → D.size ≤ r' := by
        intro r' hr'; injection hr' with hr'; subst hr'; exact hD_size
      have d_cutD := Deriv.cut (C₀.addInner (Δ₁ + Δ_r)) D 0 hbound_D
        (castDeriv h_d1 d_cutB) w_D
      have hconcl : C.fill Δ = (C₀.addInner (Δ₁ + Δ_r)).fill 0 := by
        simp only [hC₂, Context.fill_addInner, add_zero, hrest]
      exact ⟨castDeriv hconcl d_cutD⟩
    | .and C_r B D Δ_r d₂_B d₂_D =>
      have hkB : d₂_B.height < k := by
        simp only [Deriv.height_and] at hk; omega
      have hkD : d₂_D.height < k := by
        simp only [Deriv.height_and] at hk; omega
      refine cut_right_boxfree_step (K₁ := NestedSequent.singleton B)
        (K₂ := NestedSequent.singleton D)
        (NestedSequent.singleton (.and B D)) (by simp)
        (fun d ↦ by
          obtain ⟨d', hh, _⟩ := and_inv_left_admissible d
          exact ⟨d', hh⟩)
        (fun d ↦ by
          obtain ⟨d', hh, _⟩ := and_inv_right_admissible d
          exact ⟨d', hh⟩)
        C_r Δ_r d₁ ?_
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_B hkB rfl hprem)
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_D hkD rfl hprem)
        (fun C_new Δ_new d_1 d_2 ↦ .and C_new B D Δ_new d_1 d_2)
        hS₂
      intro C₀ Δ₁ Δ₂ hC₁ hC₂ hnode hA_mem
      have hA_neg : A.neg = .and B D := by simpa using hA_mem
      have hA : A = .or B.neg D.neg := by
        have h := congrArg Formula.neg hA_neg
        simpa using h
      have hB_size : B.size ≤ r := by
        rw [hA, Formula.size_or, Formula.size_neg, Formula.size_neg] at hA_size; omega
      have hD_size : D.size ≤ r := by
        rw [hA, Formula.size_or, Formula.size_neg, Formula.size_neg] at hA_size; omega
      have hrest : Δ₁ + Δ_r = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.and B D))
        calc
          NestedSequent.singleton (.and B D) + (Δ₁ + Δ_r) =
              Δ₁ + (NestedSequent.singleton (.and B D) + Δ_r) := by ac_rfl
          _ = Δ₂ + (NestedSequent.singleton A.neg + Δ) := hnode
          _ = NestedSequent.singleton (.and B D) + (Δ₂ + Δ) := by rw [hA_neg]; ac_rfl
      have hd1_eq : (C₀.addInner (Δ₁ + Δ_r)).fill (NestedSequent.singleton (.or B.neg D.neg) + 0) =
          C.fill (NestedSequent.singleton A + Δ) := by
        simp only [hC₂, hA, Context.fill_addInner, add_zero, hrest]; congr 1; ac_rfl
      obtain ⟨w_BD, _, _⟩ := or_inv_admissible (castDeriv hd1_eq d₁)
      obtain ⟨d₂_B_wk, _, _⟩ := wk_admissible d₂_B.height d₂_B le_rfl
        (C₀.addInner (Δ₁ + Δ_r)) (NestedSequent.singleton B) (NestedSequent.singleton D.neg)
        (by simp [hC₁]; congr 1; ac_rfl)
      have h_p1 : (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D.neg)).fill
          (NestedSequent.singleton B + 0) =
          (C₀.addInner (Δ₁ + Δ_r)).fill
            (NestedSequent.singleton B + NestedSequent.singleton D.neg) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have h_p2 : (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D.neg)).fill
          (NestedSequent.singleton B.neg + 0) =
          (C₀.addInner (Δ₁ + Δ_r)).fill
            (NestedSequent.singleton B.neg + NestedSequent.singleton D.neg + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hbound_B : ∀ r' : ℕ, (some r : Option ℕ) = some r' → B.size ≤ r' := by
        intro r' hr'; injection hr' with hr'; subst hr'; exact hB_size
      have d_cutB := Deriv.cut (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D.neg)) B 0
        hbound_B (castDeriv h_p1 d₂_B_wk) (castDeriv h_p2 w_BD)
      have h_d1 : (C₀.addInner (Δ₁ + Δ_r)).fill (NestedSequent.singleton D + 0) =
          C_r.fill (NestedSequent.singleton D + Δ_r) := by
        simp only [hC₁, Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have h_d2 : (C₀.addInner (Δ₁ + Δ_r)).fill (NestedSequent.singleton D.neg + 0) =
          (C₀.addInner (Δ₁ + Δ_r + NestedSequent.singleton D.neg)).fill 0 := by
        simp only [Context.fill_addInner, add_zero]
      have hbound_D : ∀ r' : ℕ, (some r : Option ℕ) = some r' → D.size ≤ r' := by
        intro r' hr'; injection hr' with hr'; subst hr'; exact hD_size
      have d_cutD := Deriv.cut (C₀.addInner (Δ₁ + Δ_r)) D 0 hbound_D
        (castDeriv h_d1 d₂_D) (castDeriv h_d2 d_cutB)
      have hconcl : C.fill Δ = (C₀.addInner (Δ₁ + Δ_r)).fill 0 := by
        simp only [hC₂, Context.fill_addInner, add_zero, hrest]
      exact ⟨castDeriv hconcl d_cutD⟩
    | .box C_r B Δ_r d₂_prem =>
      have hk' : d₂_prem.height < k := by
        simp only [Deriv.height_box] at hk; omega
      refine cut_right_boxfree_step (K₁ := NestedSequent.box (NestedSequent.singleton B))
        (K₂ := NestedSequent.box (NestedSequent.singleton B))
        (NestedSequent.singleton (.box B)) (by simp)
        (fun d ↦ by
          obtain ⟨d', hh, _⟩ := box_inv_admissible d
          exact ⟨d', hh⟩)
        (fun d ↦ by
          obtain ⟨d', hh, _⟩ := box_inv_admissible d
          exact ⟨d', hh⟩)
        C_r Δ_r d₁
        (fun _ _ _ _ _ _ hA_mem ↦ by
          have hA_neg : A.neg = .box B := by simpa using hA_mem
          have hA_dia : A = .dia B.neg := by
            have h := congrArg Formula.neg hA_neg
            simpa using h
          exact absurd hA_dia (hnot_dia B.neg))
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_prem hk' rfl hprem)
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_prem hk' rfl hprem)
        (fun C_new Δ_new d_new _ ↦ .box C_new B Δ_new d_new)
        hS₂
    | .dia C_r B Δ_r Ξ_r d₂_prem =>
      have hk' : d₂_prem.height < k := by
        simp only [Deriv.height_dia] at hk; omega
      have hd2' : C_r.fill (NestedSequent.singleton (.dia B) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C.fill (NestedSequent.singleton A.neg + Δ) := by
        simpa using hS₂
      refine cut_right_chain_dia_step (k_off := 0) hX hA_size B C_r [] Δ_r Ξ_r rfl ?_ d₁
        (by simpa using d₂_prem) (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_prem hk' rfl (by
          simpa using hprem))
        (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦ by
          have hnil : Δs_new = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          have h1 : C_new.fill (NestedSequent.singleton (.dia B) +
              (Context.chain ([] : List (NestedSequent Atm))).fill
                (NestedSequent.box Δ_last_new) + Ξ_new) =
              C_new.fill (NestedSequent.singleton (.dia B) + NestedSequent.box Δ_last_new +
                Ξ_new) := by simp
          have h2 : C_new.fill (NestedSequent.singleton (.dia B) +
              NestedSequent.box (NestedSequent.singleton B + Δ_last_new) + Ξ_new) =
              C_new.fill (NestedSequent.singleton (.dia B) +
                (Context.chain ([] : List (NestedSequent Atm))).fill
                  (NestedSequent.box (NestedSequent.singleton B + Δ_last_new)) + Ξ_new) := by
            simp
          exact castDeriv h1 (.dia C_new B Δ_last_new Ξ_new (castDeriv h2 d_new)))
        hd2'
      intro C_s Δ_n_s Δ_box Δ_side d_s
      have h1 : C_s.fill (NestedSequent.box Δ_box +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_n_s) +
            Δ_side) =
          C_s.fill (NestedSequent.box Δ_n_s + NestedSequent.box Δ_box + Δ_side) := by
        simp only [Context.fill_chain_nil]; congr 1; ac_rfl
      obtain ⟨d_s', _, hr_s⟩ :=
        medial_admissible d_s.height d_s le_rfl C_s Δ_n_s Δ_box Δ_side h1
      exact ⟨castDeriv (by simp) d_s', by simpa using hr_s⟩
    | .diak hn C_r B Δs Δ_last Ξ_r hlen d₂_prem =>
      have hk' : d₂_prem.height < k := by
        simp only [Deriv.height_diak] at hk; omega
      exact cut_right_chain_dia_step (k_off := 1) hX hA_size B C_r Δs Δ_last Ξ_r hlen
        (fun C_s Δ_n_s Δ_box Δ_side d_s ↦ prop_strucadm hX hn hlen d_s)
        d₁ d₂_prem
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_prem hk' rfl hprem)
        (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
          .diak hn C_new B Δs_new Δ_last_new Ξ_new hlen' d_new)
        hS₂
    | .dia4 hn4 _ _ _ _ _ _ _ =>
      exact absurd hn4 (Set.notMem_empty _)
    | .cut C_r E Δ_r hbound d₂_L d₂_R =>
      have hkL : d₂_L.height < k := by
        simp only [Deriv.height_cut] at hk; omega
      have hkR : d₂_R.height < k := by
        simp only [Deriv.height_cut] at hk; omega
      refine cut_right_boxfree_step (K₁ := NestedSequent.singleton E)
        (K₂ := NestedSequent.singleton E.neg) (0 : NestedSequent Atm) (by simp)
        (fun {C_i Δ_i} d ↦ by
          have h0 : C_i.fill Δ_i = C_i.fill (0 + Δ_i) := by simp
          obtain ⟨d', hh, _⟩ := cut_inv_left_admissible E (castDeriv h0 d)
          exact ⟨d', by simpa using hh⟩)
        (fun {C_i Δ_i} d ↦ by
          have h0 : C_i.fill Δ_i = C_i.fill (0 + Δ_i) := by simp
          obtain ⟨d', hh, _⟩ := cut_inv_right_admissible E (castDeriv h0 d)
          exact ⟨d', by simpa using hh⟩)
        C_r Δ_r d₁
        (fun _ _ _ _ _ _ hA_mem ↦ by simp at hA_mem)
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_L hkL rfl hprem)
        (fun C' Δ' d₁' _ hprem ↦ ih_k d₁' d₂_R hkR rfl hprem)
        (fun C_new Δ_new d_1 d_2 ↦ castDeriv (by simp) (.cut C_new E Δ_new hbound d_1 d_2))
        (by simpa using hS₂)

private theorem cut_single_reduce {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) (r : ℕ)
    (A : Formula Atm) (hA_size : A.size ≤ r + 1)
    (C : Context Atm) (Δ : NestedSequent Atm)
    (d₁ : Deriv (completion X) ∅ (some r) (C.fill (NestedSequent.singleton A + Δ)))
    (d₂ : Deriv (completion X) ∅ (some r) (C.fill (NestedSequent.singleton A.neg + Δ))) :
    Nonempty (Deriv (completion X) ∅ (some r) (C.fill Δ)) := by
  by_cases hdia : ∃ B, A = .dia B
  · obtain ⟨B, rfl⟩ := hdia
    have hd₂' : Deriv (completion X) ∅ (some r)
        (C.fill (NestedSequent.singleton (Formula.dia B).neg + Δ)) := d₂
    have hd₁' : Deriv (completion X) ∅ (some r)
        (C.fill (NestedSequent.singleton (Formula.dia B).neg.neg + Δ)) := by
      simpa using d₁
    exact cut_single_reduce_aux hX r hd₁'.height (Formula.dia B).neg
      (fun B' h ↦ by cases h) (by simpa using hA_size) C Δ _ hd₂' hd₁' rfl le_rfl
  · exact cut_single_reduce_aux hX r d₂.height A (fun B h ↦ hdia ⟨B, h⟩) hA_size C Δ _
      d₁ d₂ rfl le_rfl

/-! ### Lemma 1, Theorem 2, Corollary 1 -/

/-- **Lemma 1** (`\label{lem:cutred}`, `main.tex:737-851`):
for any `X ⊆ { n : ℕ | n > 1 }` and `r : ℕ`, if `nK + ◇_{k \hat{X}} + cut_{r+1} ⊢ Γ`, then
`nK + ◇_{k \hat{X}} + cut_r ⊢ Γ`. -/
theorem lem_cutred {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) (r : ℕ) {Γ : NestedSequent Atm}
    (h : NKCutSizeProves (completion X) (r + 1) Γ) :
    NKCutSizeProves (completion X) r Γ := by
  rcases h with ⟨d⟩
  induction d with
  | id C p Δ => exact ⟨.id C p Δ⟩
  | or C A B Δ _ ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.or C A B Δ d'⟩
  | and C A B Δ _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁
    obtain ⟨d₂'⟩ := ih₂
    exact ⟨.and C A B Δ d₁' d₂'⟩
  | box C A Δ _ ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.box C A Δ d'⟩
  | dia C A Δ Ξ _ ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.dia C A Δ Ξ d'⟩
  | diak hn C A Δs Δ_last Ξ hlen _ ih =>
    obtain ⟨d'⟩ := ih
    exact ⟨.diak hn C A Δs Δ_last Ξ hlen d'⟩
  | dia4 hn4 _ _ _ _ _ _ _ => exact absurd hn4 (Set.notMem_empty _)
  | cut C A Δ hbound _ _ ih₁ ih₂ =>
    obtain ⟨d₁'⟩ := ih₁
    obtain ⟨d₂'⟩ := ih₂
    exact cut_single_reduce hX r A (hbound (r + 1) rfl) C Δ d₁' d₂'

/-- **Theorem 2** (`\label{thm:cutelim}`, `main.tex:853-860`):
for any `X ⊆ { n : ℕ | n > 1 }` and nested sequent `Γ`, if
`nK + ◇_{k \hat{X}} + cut ⊢ Γ`, then `nK + ◇_{k \hat{X}} ⊢ Γ`. -/
theorem thm_cutelim {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {Γ : NestedSequent Atm}
    (h : NKCutProves (completion X) Γ) :
    NKProves (completion X) Γ := by
  rcases h with ⟨d⟩
  obtain ⟨d', _⟩ := d.toBoundedMaxCutSize
  have hstep : ∀ r : ℕ, NKCutSizeProves (completion X) r Γ →
      NKProves (completion X) Γ := by
    intro r hr
    induction r with
    | zero => exact hr
    | succ r ih => exact ih (lem_cutred hX r hr)
  exact hstep d.maxCutSize ⟨d'⟩

/-- **Corollary 1** (`\label{cor:firstresult}`, `main.tex:865-871`):
for any `X ⊆ { n : ℕ | n > 1 }` and formula `A`, if `K + 4^X ⊢ A`, then
`nK + ◇_{k \hat{X}} ⊢ A`. -/
theorem cor_firstresult {X : Set ℕ} (hX : ∀ k ∈ X, 1 < k) {A : Formula Atm}
    (h : HilbertProves X A) :
    NKProves (completion X) (NestedSequent.singleton A) := by
  obtain ⟨d⟩ := thm_cutcompleteness hX h
  obtain ⟨d', _⟩ := d.monoRules (subset_completion X) Set.Subset.rfl
  exact thm_cutelim hX ⟨d'⟩

end CutElimination

end

end Papers.arxiv_2406_09300
