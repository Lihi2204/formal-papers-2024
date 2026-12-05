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

public import Papers.arxiv_2406_09300.Medial

/-!
# Contraction Admissibility and Proposition 1

This module proves height- and cut-rank-preserving admissibility of formula contraction and full
nested sequent contraction (`cont_formula_admissible`, `cont_admissible`) and packages all parts
of **Proposition 1** (`\label{prop:invadm}`, lines 291–451) of Sonia Marin and Paaras Padhiar,
*"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`).

## Main declarations

- `cont_formula_admissible`: height- and cut-rank-preserving formula contraction
  `Γ { F, F, Δ } / Γ { F, Δ }`.
- `cont_admissible`: height- and cut-rank-preserving nested sequent contraction
  `Γ { Ξ, Ξ, Δ } / Γ { Ξ, Δ }`.
- `prop_invadm`: bundled **Proposition 1**.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, lines 280–451):
  - Figure 4 (lines 280–289): `cont`.
  - Proposition 1 (`\label{prop:invadm}`, lines 291–451): `cont_admissible`, `prop_invadm`.
-/

namespace Papers.arxiv_2406_09300

universe u

public section

section Contraction

variable {Atm : Type u}

/-! ### Multiset Helpers for Formula Contraction -/

private theorem split_dup_formula_of_disj {P Δ₁ Δ_r Δ₂ Δ : NestedSequent Atm} {F : Formula Atm}
    (hP : F ∉ P.formulas)
    (h : Δ₁ + (P + Δ_r) = Δ₂ + (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) :
    ∃ Γ_rest : NestedSequent Atm,
      Δ₁ + Δ_r = NestedSequent.singleton F + NestedSequent.singleton F + Γ_rest ∧
      Γ_rest + P = Δ₂ + Δ := by
  have hm₁ : F ∈ (Δ₁ + Δ_r).formulas := by
    have hf := congrArg NestedSequent.formulas h
    simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
    have h0 : F ∈ Δ₂.formulas + ({F} + {F} + Δ.formulas) := by simp
    rw [← hf] at h0
    simp only [NestedSequent.formulas_add, Multiset.mem_add] at h0 ⊢
    tauto
  obtain ⟨Δ₁_r, hΔ₁_r⟩ := NestedSequent.mem_formulas_iff.mp hm₁
  have hrest₁ : Δ₁_r + P = Δ₂ + (NestedSequent.singleton F + Δ) := by
    apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
    calc
      NestedSequent.singleton F + (Δ₁_r + P) = Δ₁ + (P + Δ_r) := by
        have h1 : Δ₁ + (P + Δ_r) = (Δ₁ + Δ_r) + P := by ac_rfl
        rw [h1, hΔ₁_r]; ac_rfl
      _ = Δ₂ + (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := h
      _ = NestedSequent.singleton F + (Δ₂ + (NestedSequent.singleton F + Δ)) := by ac_rfl
  have hm₂ : F ∈ Δ₁_r.formulas := by
    have hf := congrArg NestedSequent.formulas hrest₁
    simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
    have h0 : F ∈ Δ₂.formulas + ({F} + Δ.formulas) := by simp
    rw [← hf] at h0
    simp only [Multiset.mem_add] at h0
    exact h0.resolve_right hP
  obtain ⟨Γ_rest, hΓ_rest⟩ := NestedSequent.mem_formulas_iff.mp hm₂
  refine ⟨Γ_rest, by rw [hΔ₁_r, hΓ_rest]; ac_rfl, ?_⟩
  apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
  calc
    NestedSequent.singleton F + (Γ_rest + P) = Δ₁_r + P := by rw [hΓ_rest]; ac_rfl
    _ = Δ₂ + (NestedSequent.singleton F + Δ) := hrest₁
    _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl

private theorem split_dup_formula_of_eq {G F : Formula Atm} {Δ₁ Δ_r Δ₂ Δ : NestedSequent Atm}
    (hGF : G = F)
    (h : Δ₁ + (NestedSequent.singleton G + Δ_r) =
      Δ₂ + (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) :
    ∃ Γ_rest : NestedSequent Atm,
      Δ₁ + Δ_r = NestedSequent.singleton F + Γ_rest ∧
      Γ_rest = Δ₂ + Δ := by
  subst hGF
  have hrest₁ : Δ₁ + Δ_r = Δ₂ + (NestedSequent.singleton G + Δ) := by
    apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton G)
    calc
      NestedSequent.singleton G + (Δ₁ + Δ_r) = Δ₁ + (NestedSequent.singleton G + Δ_r) := by ac_rfl
      _ = Δ₂ + (NestedSequent.singleton G + NestedSequent.singleton G + Δ) := h
      _ = NestedSequent.singleton G + (Δ₂ + (NestedSequent.singleton G + Δ)) := by ac_rfl
  exact ⟨Δ₂ + Δ, by rw [hrest₁]; ac_rfl, rfl⟩

private theorem mem_boxes_of_dup_rightAbove {F : Formula Atm} {Δ Ξ M : NestedSequent Atm}
    (h : NestedSequent.singleton F + NestedSequent.singleton F + Δ = Ξ + NestedSequent.box M) :
    ∃ Δ' : NestedSequent Atm,
      Δ = NestedSequent.box M + Δ' ∧
      Ξ = NestedSequent.singleton F + NestedSequent.singleton F + Δ' := by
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
    Ξ + NestedSequent.box M =
        NestedSequent.singleton F + NestedSequent.singleton F + Δ := h.symm
    _ = NestedSequent.singleton F + NestedSequent.singleton F +
        (NestedSequent.box M + Δ') := by rw [hΔ']
    _ = (NestedSequent.singleton F + NestedSequent.singleton F + Δ') +
        NestedSequent.box M := by ac_rfl

private theorem mem_boxes_of_eq_box_add' {P Δ_r Ξ M : NestedSequent Atm}
    (hP : P.boxes = 0) (h : P + Δ_r = Ξ + NestedSequent.box M) :
    M ∈ Δ_r.boxes := by
  have hb := congrArg NestedSequent.boxes h
  simp only [NestedSequent.boxes_add, hP, zero_add, NestedSequent.boxes_box] at hb
  have hm : M ∈ Ξ.boxes + {M} := by simp
  rwa [← hb] at hm

private theorem cancel_box_left' {P Δ_r Δ_r' Ξ M : NestedSequent Atm}
    (hX₁ : P + Δ_r = Ξ + NestedSequent.box M)
    (hΔ_r' : Δ_r = NestedSequent.box M + Δ_r') :
    Ξ = P + Δ_r' := by
  apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
  calc
    Ξ + NestedSequent.box M = P + Δ_r := hX₁.symm
    _ = P + (NestedSequent.box M + Δ_r') := by rw [hΔ_r']
    _ = (P + Δ_r') + NestedSequent.box M := by ac_rfl

/-! ### Step Lemmas for Formula Contraction -/

private theorem cont_id_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C_id : Context Atm) (p : Atm) (Δ_id : NestedSequent Atm)
    (C : Context Atm) (F : Formula Atm) (Δ : NestedSequent Atm)
    (hΓ : C_id.fill (NestedSequent.singleton (.var p) +
      NestedSequent.singleton (.negVar p) + Δ_id) =
      C.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
      d'.height ≤ 0 ∧ d'.cutRank ≤ 0 := by
  let P := NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p)
  have hP_box : P.boxes = 0 := by simp [P]
  rcases Context.overlap C_id C (P + Δ_id)
    (NestedSequent.singleton F + NestedSequent.singleton F + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, _, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, _, hC₂⟩ |
    ⟨B_ctx, _, hB₂⟩
  · have hmem_var : Formula.var p ∈ (Δ₂ + (NestedSequent.singleton F + Δ)).formulas := by
      have hf := congrArg NestedSequent.formulas hnode
      simp only [P, NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
      have h0 : Formula.var p ∈
          Δ₁.formulas + (({Formula.var p} + {Formula.negVar p}) + Δ_id.formulas) := by simp
      rw [hf] at h0
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at h0 ⊢
      tauto
    obtain ⟨Γ₁, hΓ₁⟩ := NestedSequent.mem_formulas_iff.mp hmem_var
    have hmem_neg : Formula.negVar p ∈ Γ₁.formulas := by
      have h0 : Formula.negVar p ∈ (Δ₂ + (NestedSequent.singleton F + Δ)).formulas := by
        have hf := congrArg NestedSequent.formulas hnode
        simp only [P, NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
        have hm : Formula.negVar p ∈
            Δ₁.formulas + (({Formula.var p} + {Formula.negVar p}) + Δ_id.formulas) := by simp
        rw [hf] at hm
        simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
          Multiset.mem_add, Multiset.mem_singleton] at hm ⊢
        tauto
      rw [hΓ₁, NestedSequent.formulas_add, NestedSequent.formulas_singleton,
        Multiset.mem_add, Multiset.mem_singleton] at h0
      exact h0.resolve_left (by simp)
    obtain ⟨Γ₂, hΓ₂⟩ := NestedSequent.mem_formulas_iff.mp hmem_neg
    have hconcl : C.fill (NestedSequent.singleton F + Δ) = C₀.fill (P + Γ₂) := by
      rw [hC₂, hΓ₁, hΓ₂]; congr 1; dsimp only [P]; ac_rfl
    exact ⟨castDeriv hconcl (.id C₀ p Γ₂), by simp, by simp⟩
  · have hm := mem_boxes_of_eq_box_add' hP_box hX₁
    obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_id' := cancel_box_left' hX₁ hΔ_id'
    have hconcl : C.fill (NestedSequent.singleton F + Δ) = C_id.fill
        (P + (Δ_id' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))) := by
      rw [hC₂, hC₁, hΞ]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl
        (.id C_id p (Δ_id' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))),
      by simp, by simp⟩
  · obtain ⟨Δ', hΔ', _⟩ := mem_boxes_of_dup_rightAbove hX₂
    let C_new := C_out.compose
      (.addOuter (Δ_o + Δ' + NestedSequent.singleton F) (Context.box 0 C_in))
    have hconcl : C.fill (NestedSequent.singleton F + Δ) = C_new.fill (P + Δ_id) := by
      simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp, by simp⟩
  · have hconcl : C.fill (NestedSequent.singleton F + Δ) =
        (B_ctx.leftContext (NestedSequent.singleton F + Δ)).fill (P + Δ_id) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (.id (B_ctx.leftContext (NestedSequent.singleton F + Δ)) p Δ_id),
      by simp, by simp⟩

private theorem cont_boxfree_two_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (P K₁ K₂ : NestedSequent Atm) (hP_box : P.boxes = 0)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {h_ih r₁ r₂ r_out : ℕ}
    (ih₁ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
      C_r.fill (K₁ + Δ_r) =
        C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r₁)
    (ih₂ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
      C_r.fill (K₂ + Δ_r) =
        C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r₂)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules F4rules b (C_new.fill (K₁ + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (K₂ + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (P + Δ_new)))
    (hmk_h : ∀ C_new Δ_new d₁ d₂,
      (mk C_new Δ_new d₁ d₂).height ≤ 1 + max d₁.height d₂.height)
    (hmk_r : ∀ C_new Δ_new d₁ d₂,
      d₁.cutRank ≤ r₁ → d₂.cutRank ≤ r₂ → (mk C_new Δ_new d₁ d₂).cutRank ≤ r_out)
    (C : Context Atm) (F : Formula Atm) (Δ : NestedSequent Atm)
    (h_same_node : ∀ (C₀ : Context Atm) (Δ₁ Δ₂ : NestedSequent Atm),
      (∀ Y, C_r.fill Y = C₀.fill (Δ₁ + Y)) →
      (∀ W, C.fill W = C₀.fill (Δ₂ + W)) →
      Δ₁ + (P + Δ_r) =
        Δ₂ + (NestedSequent.singleton F + NestedSequent.singleton F + Δ) →
      ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
        d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_out)
    (hΓ : C_r.fill (P + Δ_r) =
      C.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_out := by
  have hwrap : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm)
      {S₁ S₂ : NestedSequent Atm}
      (d₁' : Deriv Krules F4rules b S₁) (d₂' : Deriv Krules F4rules b S₂)
      (hh₁ : d₁'.height ≤ h_ih) (hr₁ : d₁'.cutRank ≤ r₁)
      (hh₂ : d₂'.height ≤ h_ih) (hr₂ : d₂'.cutRank ≤ r₂)
      (hp₁ : S₁ = C_new.fill (K₁ + Δ_new)) (hp₂ : S₂ = C_new.fill (K₂ + Δ_new))
      (hconcl : C.fill (NestedSequent.singleton F + Δ) = C_new.fill (P + Δ_new)),
      ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
        d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_out := by
    intro C_new Δ_new _ _ d₁' d₂' hh₁ hr₁ hh₂ hr₂ hp₁ hp₂ hconcl
    refine ⟨castDeriv hconcl
        (mk C_new Δ_new (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')), ?_, ?_⟩
    · have h1 := hmk_h C_new Δ_new (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')
      simp only [height_castDeriv] at h1 ⊢; omega
    · have h2 := hmk_r C_new Δ_new (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')
        (by simpa using hr₁) (by simpa using hr₂)
      simpa using h2
  rcases Context.overlap C_r C (P + Δ_r)
    (NestedSequent.singleton F + NestedSequent.singleton F + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · exact h_same_node C₀ Δ₁ Δ₂ hC₁ hC₂ hnode
  · have hm := mem_boxes_of_eq_box_add' hP_box hX₁
    obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_r' := cancel_box_left' hX₁ hΔ_r'
    let C_pre := fun K ↦ C_out.compose (.addOuter (Δ_o + Δ_r' + K) (Context.box 0 C_in))
    have hprem : ∀ K, C_r.fill (K + Δ_r) =
        (C_pre K).fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
      intro K
      simp only [C_pre, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C_pre K₁) F Δ (hprem K₁)
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C_pre K₂) F Δ (hprem K₂)
    let C_new := C_out.addInner
      (Δ_o + Δ_r' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))
    refine hwrap C_new 0 d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
    · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_new, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
  · obtain ⟨Δ', hΔ', hΞ⟩ := mem_boxes_of_dup_rightAbove hX₂
    have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_out.addInner Δ_o).fill
        (NestedSequent.singleton F + NestedSequent.singleton F +
          (Δ' + NestedSequent.box (C_in.fill (K + Δ_r)))) := by
      intro K; simp only [hC₁, hΞ, Context.fill_addInner]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C_out.addInner Δ_o) F _ (hprem K₁)
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C_out.addInner Δ_o) F _ (hprem K₂)
    let C_new := C_out.compose
      (.addOuter (Δ_o + Δ' + NestedSequent.singleton F) (Context.box 0 C_in))
    refine hwrap C_new Δ_r d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
    · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    · simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
  · have hprem : ∀ K, C_r.fill (K + Δ_r) = (B_ctx.rightContext (K + Δ_r)).fill
        (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
      intro K; rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (B_ctx.rightContext (K₁ + Δ_r)) F Δ (hprem K₁)
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (B_ctx.rightContext (K₂ + Δ_r)) F Δ (hprem K₂)
    refine hwrap (B_ctx.leftContext (NestedSequent.singleton F + Δ)) Δ_r
      d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [hB₂, BiContext.fill_leftContext]

private theorem cont_boxfree_same_node_disj {Krules F4rules : Set ℕ} {b : Option ℕ}
    (P K₁ K₂ : NestedSequent Atm) (C_r C C₀ : Context Atm)
    (Δ_r Δ₁ Δ₂ Δ : NestedSequent Atm) (F : Formula Atm)
    {h_ih r₁ r₂ r_out : ℕ}
    (ih₁ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
      C_r.fill (K₁ + Δ_r) =
        C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r₁)
    (ih₂ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
      C_r.fill (K₂ + Δ_r) =
        C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r₂)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules F4rules b (C_new.fill (K₁ + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (K₂ + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (P + Δ_new)))
    (hmk_h : ∀ C_new Δ_new d₁ d₂,
      (mk C_new Δ_new d₁ d₂).height ≤ 1 + max d₁.height d₂.height)
    (hmk_r : ∀ C_new Δ_new d₁ d₂,
      d₁.cutRank ≤ r₁ → d₂.cutRank ≤ r₂ → (mk C_new Δ_new d₁ d₂).cutRank ≤ r_out)
    (hF_not : F ∉ P.formulas)
    (hC₁ : ∀ Y, C_r.fill Y = C₀.fill (Δ₁ + Y))
    (hC₂ : ∀ W, C.fill W = C₀.fill (Δ₂ + W))
    (hnode : Δ₁ + (P + Δ_r) =
      Δ₂ + (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_out := by
  obtain ⟨Γ_rest, hdup, hrest⟩ := split_dup_formula_of_disj hF_not hnode
  have hprem : ∀ K, C_r.fill (K + Δ_r) = (C₀.addInner Γ_rest).fill
      (NestedSequent.singleton F + NestedSequent.singleton F + K) := by
    intro K; rw [hC₁, Context.fill_addInner]; congr 1
    calc
      Δ₁ + (K + Δ_r) = (Δ₁ + Δ_r) + K := by ac_rfl
      _ = (NestedSequent.singleton F + NestedSequent.singleton F + Γ_rest) + K := by rw [hdup]
      _ = Γ_rest + (NestedSequent.singleton F + NestedSequent.singleton F + K) := by ac_rfl
  obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C₀.addInner Γ_rest) F K₁ (hprem K₁)
  obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C₀.addInner Γ_rest) F K₂ (hprem K₂)
  let C_new := C₀.addInner (Γ_rest + NestedSequent.singleton F)
  have hp₁ : (C₀.addInner Γ_rest).fill (NestedSequent.singleton F + K₁) =
      C_new.fill (K₁ + 0) := by
    simp only [C_new, Context.fill_addInner, add_zero]; congr 1; ac_rfl
  have hp₂ : (C₀.addInner Γ_rest).fill (NestedSequent.singleton F + K₂) =
      C_new.fill (K₂ + 0) := by
    simp only [C_new, Context.fill_addInner, add_zero]; congr 1; ac_rfl
  have hconcl : C.fill (NestedSequent.singleton F + Δ) = C_new.fill (P + 0) := by
    simp only [C_new, hC₂, Context.fill_addInner, add_zero]; congr 1
    calc
      Δ₂ + (NestedSequent.singleton F + Δ) =
          (Δ₂ + Δ) + NestedSequent.singleton F := by ac_rfl
      _ = (Γ_rest + P) + NestedSequent.singleton F := by rw [← hrest]
      _ = Γ_rest + NestedSequent.singleton F + P := by ac_rfl
  refine ⟨castDeriv hconcl
      (mk C_new 0 (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')), ?_, ?_⟩
  · have h1 := hmk_h C_new 0 (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')
    simp only [height_castDeriv] at h1 ⊢; omega
  · have h2 := hmk_r C_new 0 (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')
      (by simpa using hr₁) (by simpa using hr₂)
    simpa using h2

private theorem cont_chain_dia_step {Krules F4rules : Set ℕ} {b : Option ℕ} {n k_off : ℕ}
    (A F_inner : Formula Atm) (C_r : Context Atm) (Δs : List (NestedSequent Atm))
    (Δ_last Ξ_r : NestedSequent Atm) (hlen : Δs.length + k_off = n)
    {h_ih r_ih : ℕ}
    (d_orig : Deriv Krules F4rules b (C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r)))
    (hd_orig_h : d_orig.height ≤ 1 + h_ih) (hd_orig_r : d_orig.cutRank ≤ r_ih)
    (ih : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
      C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r_ih)
    (mk : ∀ (C_new : Context Atm) (Δs_new : List (NestedSequent Atm))
      (Δ_last_new Ξ_new : NestedSequent Atm),
      Δs_new.length + k_off = n →
      Deriv Krules F4rules b (C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs_new).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last_new)) + Ξ_new)) →
      Deriv Krules F4rules b (C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)))
    (hmk_h : ∀ C_new Δs_new Δ_last_new Ξ_new hlen' d_new,
      (mk C_new Δs_new Δ_last_new Ξ_new hlen' d_new).height ≤ 1 + d_new.height)
    (hmk_r : ∀ C_new Δs_new Δ_last_new Ξ_new hlen' d_new,
      (mk C_new Δs_new Δ_last_new Ξ_new hlen' d_new).cutRank ≤ d_new.cutRank)
    (C : Context Atm) (F : Formula Atm) (Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
      C.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
  let B_chain := (Context.chain Δs).fill (NestedSequent.box Δ_last)
  obtain ⟨M_chain, hM_chain⟩ := chain_box_eq Δs Δ_last
  have hB_M : B_chain = NestedSequent.box M_chain := hM_chain
  have hwrap : ∀ (C_new : Context Atm) (Δs_new : List (NestedSequent Atm))
      (Δ_last_new Ξ_new : NestedSequent Atm) (hlen' : Δs_new.length + k_off = n)
      {S_prem : NestedSequent Atm} (d₁' : Deriv Krules F4rules b S_prem)
      (hh₁ : d₁'.height ≤ h_ih) (hr₁ : d₁'.cutRank ≤ r_ih)
      (hp : S_prem = C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs_new).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last_new)) + Ξ_new))
      (hconcl : C.fill (NestedSequent.singleton F + Δ) =
        C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)),
      ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
        d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
    intro C_new Δs_new Δ_last_new Ξ_new hlen' _ d₁' hh₁ hr₁ hp hconcl
    refine ⟨castDeriv hconcl
        (mk C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')), ?_, ?_⟩
    · have h1 := hmk_h C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')
      simp only [height_castDeriv] at h1 ⊢; omega
    · have h2 := hmk_r C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')
      simp only [cutRank_castDeriv] at h2 ⊢; omega
  rcases Context.overlap C_r C
    (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)
    (NestedSequent.singleton F + NestedSequent.singleton F + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · by_cases hFA : F = .dia A
    · subst hFA
      have hnode' : Δ₁ + (NestedSequent.singleton (.dia A) + (B_chain + Ξ_r)) =
          Δ₂ + (NestedSequent.singleton (.dia A) + NestedSequent.singleton (.dia A) + Δ) := by
        simpa [add_assoc] using hnode
      obtain ⟨Γ_rest, hdup, hrest⟩ := split_dup_formula_of_eq rfl hnode'
      have hm_dia : Formula.dia A ∈ (Δ₁ + Ξ_r).formulas := by
        have hf := congrArg NestedSequent.formulas hdup
        simp only [NestedSequent.formulas_add, hB_M, NestedSequent.formulas_box,
          NestedSequent.formulas_singleton, zero_add] at hf
        have h0 : Formula.dia A ∈ ({Formula.dia A} + Γ_rest.formulas : Multiset (Formula Atm)) := by
          simp
        rw [← hf] at h0
        simp only [NestedSequent.formulas_add, Multiset.mem_add] at h0 ⊢
        tauto
      obtain ⟨Γ_s, hΓ_s⟩ := NestedSequent.mem_formulas_iff.mp hm_dia
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C₀.addInner (Γ_s + (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))).fill
            (NestedSequent.singleton (.dia A) + NestedSequent.singleton (.dia A) + 0) := by
        rw [hC₁, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₁ + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
              (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
          _ = (NestedSequent.singleton (.dia A) + Γ_s) + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by rw [hΓ_s]
          _ = Γ_s + (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) +
              (NestedSequent.singleton (.dia A) + NestedSequent.singleton (.dia A)) := by ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih _ (.dia A) 0 hprem
      have hBΓ : B_chain + Γ_s = Γ_rest := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
        calc
          NestedSequent.singleton (.dia A) + (B_chain + Γ_s) =
              Δ₁ + (B_chain + Ξ_r) := by
            have h1 : Δ₁ + (B_chain + Ξ_r) = (Δ₁ + Ξ_r) + B_chain := by ac_rfl
            rw [h1, hΓ_s]; ac_rfl
          _ = NestedSequent.singleton (.dia A) + Γ_rest := hdup
      refine hwrap (C₀.addInner Γ_s) Δs Δ_last 0 hlen d₁' hh₁ hr₁ ?_ ?_
      · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₂ + (NestedSequent.singleton (.dia A) + Δ) =
              (Δ₂ + Δ) + NestedSequent.singleton (.dia A) := by ac_rfl
          _ = Γ_rest + NestedSequent.singleton (.dia A) := by rw [← hrest]
          _ = (B_chain + Γ_s) + NestedSequent.singleton (.dia A) := by rw [← hBΓ]
          _ = Γ_s + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last)) := by
            dsimp only [B_chain]; ac_rfl
    · have hP : F ∉ (NestedSequent.singleton (.dia A) + B_chain).formulas := by
        simp [hB_M, hFA]
      have hnode' : Δ₁ + ((NestedSequent.singleton (.dia A) + B_chain) + Ξ_r) =
          Δ₂ + (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := hnode
      obtain ⟨Γ_rest, hdup, hrest⟩ := split_dup_formula_of_disj hP hnode'
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C₀.addInner (Γ_rest + NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))).fill
            (NestedSequent.singleton F + NestedSequent.singleton F + 0) := by
        rw [hC₁, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₁ + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
              (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
          _ = (NestedSequent.singleton F + NestedSequent.singleton F + Γ_rest) +
              NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by rw [hdup]
          _ = Γ_rest + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) +
              (NestedSequent.singleton F + NestedSequent.singleton F) := by ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih _ F 0 hprem
      refine hwrap (C₀.addInner (Γ_rest + NestedSequent.singleton F)) Δs Δ_last 0 hlen
        d₁' hh₁ hr₁ ?_ ?_
      · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₂ + (NestedSequent.singleton F + Δ) = (Δ₂ + Δ) + NestedSequent.singleton F := by ac_rfl
          _ = (Γ_rest + (NestedSequent.singleton (.dia A) + B_chain)) +
              NestedSequent.singleton F := by rw [← hrest]
          _ = Γ_rest + NestedSequent.singleton F + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last)) := by dsimp only [B_chain]; ac_rfl
  · have hX₁' : NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
        Ξ + NestedSequent.box
          (C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) := by
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            NestedSequent.singleton (.dia A) + B_chain + Ξ_r := by ac_rfl
        _ = Ξ + NestedSequent.box
            (C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) := hX₁
    have hdia_mem : Formula.dia A ∈ Ξ.formulas := by
      have hf := congrArg NestedSequent.formulas hX₁'
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
        NestedSequent.formulas_box, add_zero] at hf
      have hm : Formula.dia A ∈ ({Formula.dia A} + (B_chain.formulas + Ξ_r.formulas) :
          Multiset (Formula Atm)) := by simp
      rwa [hf] at hm
    obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp hdia_mem
    have hrest : B_chain + Ξ_r = Ξ' +
        NestedSequent.box
          (C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            Ξ + NestedSequent.box
              (C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) := hX₁'
        _ = NestedSequent.singleton (.dia A) + (Ξ' + NestedSequent.box
              (C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ))) := by
          rw [hΞ']; ac_rfl
    have hm : C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) ∈
        ({M_chain} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hrest
      simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
      have hmem : C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) ∈
          Ξ'.boxes +
            {C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)} := by simp
      rwa [← hb] at hmem
    rcases Multiset.mem_add.mp hm with hbox | hΞr
    · rw [Multiset.mem_singleton] at hbox
      have hB_eq : B_chain = (Context.box 0 C_in).fill
          (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
        simp only [Context.fill_box, zero_add]; rw [hB_M, hbox]
      have hΞr' : Ξ_r = Ξ' := by
        apply NestedSequent.add_left_cancel (Δ := B_chain)
        calc
          B_chain + Ξ_r = Ξ' + NestedSequent.box
              (C_in.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ)) := hrest
          _ = B_chain + Ξ' := by rw [hB_M, hbox]; ac_rfl
      rcases chain_box_shift F_inner Δs Δ_last (Context.box 0 C_in)
        (NestedSequent.singleton F + NestedSequent.singleton F + Δ)
        (NestedSequent.singleton F + Δ) hB_eq with
        ⟨hroot, _⟩ |
        ⟨Δ_out, h_out⟩ |
        ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY⟩ |
        ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY⟩
      · cases hroot
      · have h_out' : NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) + 0 =
            NestedSequent.box M_chain + Δ_out := by
          simpa [B_chain, hM_chain] using h_out
        rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨_, h0, _⟩
        · subst hΔout0
          have hconcl : C.fill (NestedSequent.singleton F + Δ) = C_r.fill
              (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) := by
            rw [hC₁, hC₂, hΞ', hΞr', hM_chain, hsub]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl d_orig,
            by simp only [height_castDeriv]; exact hd_orig_h,
            by simp only [cutRank_castDeriv]; exact hd_orig_r⟩
        · exfalso
          exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
      · let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A)) C_pre_sub)
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            C_pre.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
          simp only [C_pre, hC₁, hΞr', hpreX, Context.fill_compose, Context.fill_addOuter]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre F Δ hprem
        refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs' Δ_last' 0 (by omega) d₁' hh₁ hr₁ ?_ ?_
        · simp only [C_pre, hpreY, Context.fill_compose, Context.fill_addOuter,
            Context.fill_addInner, add_zero]; congr 1; ac_rfl
        · have hinY' : NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) =
              (Context.chain Δs').fill (NestedSequent.box Δ_last') := by simpa using hinY
          simp only [hC₂, hΞ', hinY', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · obtain ⟨M_t, hM_t⟩ := chain_box_eq Δs_t Δ_last
        have hX_i' : NestedSequent.singleton F + NestedSequent.singleton F + Δ =
            X'_i + NestedSequent.box M_t := by simpa [hM_t] using hX_i
        obtain ⟨Δ', hΔ', hX'_eq⟩ := mem_boxes_of_dup_rightAbove hX_i'
        let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
            ((Context.chain Δs_pre).compose (Context.box 0 (.hole Γ₁_i))))
        let Δ_prem := Δ' + (Context.chain Δs_t).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            C_pre.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ_prem) := by
          simp only [C_pre, Δ_prem, hC₁, hΞr', hΔs_eq, hΔ_mid, hX'_eq, fill_chain_append,
            Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_hole, zero_add]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre F Δ_prem hprem
        let Δs_new := Δs_pre ++ ((Γ₁_i + Δ' + NestedSequent.singleton F) :: Δs_t)
        refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs_new Δ_last 0
          (by rw [← hlen, hΔs_eq]; simp [Δs_new]) d₁' hh₁ hr₁ ?_ ?_
        · simp only [C_pre, Δs_new, Δ_prem, fill_chain_append, Context.fill_chain_cons,
            Context.fill_compose, Context.fill_addOuter, Context.fill_box, Context.fill_hole,
            Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        · have hinY' : NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) =
              (Context.chain Δs_pre).fill
                (NestedSequent.box (Γ₁_i + (NestedSequent.singleton F + Δ))) := by
            simpa using hinY
          simp only [Δs_new, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
            Context.fill_addInner, add_zero]
          rw [hinY', hΔ', ← hM_t]; congr 1; ac_rfl
    · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_boxes_iff.mp hΞr
      have hΞ'_eq : Ξ' = B_chain + Ξ_r' := cancel_box_left' hrest hΞ_r'
      let C_pre := C_out.compose
        (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))
          (Context.box 0 C_in))
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          C_pre.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
        simp only [C_pre, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre F Δ hprem
      let C_new := C_out.addInner
        (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))
      refine hwrap C_new Δs Δ_last 0 hlen d₁' hh₁ hr₁ ?_ ?_
      · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΞ', hΞ'_eq, B_chain, Context.fill_addInner, add_zero]
        congr 1; ac_rfl
  · obtain ⟨Δ', hΔ', hΞ⟩ := mem_boxes_of_dup_rightAbove hX₂
    have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        (C_out.addInner Δ_o).fill (NestedSequent.singleton F + NestedSequent.singleton F +
          (Δ' + NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)))) := by
      simp only [hC₁, hΞ, Context.fill_addInner]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner Δ_o) F _ hprem
    let C_new := C_out.compose
      (.addOuter (Δ_o + Δ' + NestedSequent.singleton F) (Context.box 0 C_in))
    refine hwrap C_new Δs Δ_last Ξ_r hlen d₁' hh₁ hr₁ ?_ ?_
    · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    · simp only [C_new, hC₂, hΔ', B_chain, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
  · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)).fill
          (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih _ F Δ hprem
    refine hwrap (B_ctx.leftContext (NestedSequent.singleton F + Δ)) Δs Δ_last Ξ_r hlen
      d₁' hh₁ hr₁ ?_ ?_
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [hB₂, BiContext.fill_leftContext]

/-! ### Height- and Cut-Rank-Preserving Formula & Nested Contraction -/

/-- Height- and cut-rank-preserving admissibility of formula contraction:
from `Γ { F, F, Δ }` derive `Γ { F, Δ }`. -/
theorem cont_formula_admissible {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (h : ℕ) {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b Γ),
      d.height ≤ h →
      ∀ (C : Context Atm) (F : Formula Atm) (Δ : NestedSequent Atm),
        Γ = C.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) →
        ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton F + Δ)),
          d'.height ≤ h ∧ d'.cutRank ≤ d.cutRank
  | 0, _, .id C_id p Δ_id, _, C, F, Δ, hΓ => cont_id_step C_id p Δ_id C F Δ hΓ
  | 0, _, .or _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .and _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .box _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .dia _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .diak _ _ _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .dia4 _ _ _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | 0, _, .cut _ _ _ _ _ _, hd, _, _, _, _ => by simp at hd
  | h + 1, _, .id C_id p Δ_id, _, C, F, Δ, hΓ => by
      rcases cont_id_step C_id p Δ_id C F Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, hr⟩
  | h + 1, _, .or C_r A B Δ_r d₁, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_or] at hd
      let P := NestedSequent.singleton (.or A B)
      let K := NestedSequent.singleton A + NestedSequent.singleton B
      have ih : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
          C_r.fill (K + Δ_r) =
          C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
          ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
            d'.height ≤ h ∧ d'.cutRank ≤ d₁.cutRank :=
        fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' h'
      rcases cont_boxfree_two_step P K K (by simp [P]) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₁.cutRank) (r_out := d₁.cutRank)
          ih ih (fun C_new Δ_new d_new _ ↦ .or C_new A B Δ_new d_new)
          (fun _ _ _ _ ↦ by simp)
          (fun _ _ _ _ h1 _ ↦ by simpa using h1)
          C F Δ (fun C₀ Δ₁ Δ₂ hC₁ hC₂ hnode ↦ by
            by_cases hF : F = .or A B
            · subst hF
              obtain ⟨Γ_rest, hdup, hrest⟩ := split_dup_formula_of_eq rfl hnode
              have hprem : (C₀.addInner (Γ_rest + K)).fill
                  (NestedSequent.singleton (.or A B) + 0) = C_r.fill (K + Δ_r) := by
                simp only [hC₁, Context.fill_addInner, add_zero]; congr 1
                calc
                  Γ_rest + K + NestedSequent.singleton (.or A B) =
                      (NestedSequent.singleton (.or A B) + Γ_rest) + K := by ac_rfl
                  _ = (Δ₁ + Δ_r) + K := by rw [← hdup]
                  _ = Δ₁ + (K + Δ_r) := by ac_rfl
              obtain ⟨d_inv, hh_inv, hr_inv⟩ := or_inv_admissible (castDeriv hprem d₁)
              simp only [height_castDeriv, cutRank_castDeriv] at hh_inv hr_inv
              have hA : (C₀.addInner (Γ_rest + K)).fill (K + 0) =
                  (C₀.addInner (Γ_rest + NestedSequent.singleton B +
                    NestedSequent.singleton B)).fill
                    (NestedSequent.singleton A + NestedSequent.singleton A + 0) := by
                simp only [K, Context.fill_addInner, add_zero]; congr 1; ac_rfl
              obtain ⟨d_cA, hh_cA, hr_cA⟩ :=
                cont_formula_admissible h d_inv (by omega) _ A 0 hA
              have hB : (C₀.addInner (Γ_rest + NestedSequent.singleton B +
                  NestedSequent.singleton B)).fill (NestedSequent.singleton A + 0) =
                  (C₀.addInner (Γ_rest + NestedSequent.singleton A)).fill
                    (NestedSequent.singleton B + NestedSequent.singleton B + 0) := by
                simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
              obtain ⟨d_cB, hh_cB, hr_cB⟩ :=
                cont_formula_admissible h d_cA hh_cA _ B 0 hB
              have hp : (C₀.addInner (Γ_rest + NestedSequent.singleton A)).fill
                  (NestedSequent.singleton B + 0) =
                  (C₀.addInner Γ_rest).fill (K + 0) := by
                simp only [K, Context.fill_addInner, add_zero]; congr 1; ac_rfl
              have hconcl : C.fill (NestedSequent.singleton (.or A B) + Δ) =
                  (C₀.addInner Γ_rest).fill (P + 0) := by
                simp only [P, hC₂, hrest, Context.fill_addInner, add_zero]; congr 1; ac_rfl
              exact ⟨castDeriv hconcl (.or (C₀.addInner Γ_rest) A B 0 (castDeriv hp.symm d_cB)),
                by simp; omega, by simp; omega⟩
            · exact cont_boxfree_same_node_disj P K K C_r C C₀ Δ_r Δ₁ Δ₂ Δ F
                ih ih (fun C_new Δ_new d_new _ ↦ .or C_new A B Δ_new d_new)
                (fun _ _ _ _ ↦ by simp)
                (fun _ _ _ _ h1 _ ↦ by simpa using h1)
                (by simp [P, hF]) hC₁ hC₂ hnode)
          hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .and C_r A B Δ_r d₁ d₂, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_and] at hd
      let P := NestedSequent.singleton (.and A B)
      let K₁ := NestedSequent.singleton A
      let K₂ := NestedSequent.singleton B
      have ih₁ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
          C_r.fill (K₁ + Δ_r) =
          C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
          ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
            d'.height ≤ h ∧ d'.cutRank ≤ d₁.cutRank :=
        fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' h'
      have ih₂ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
          C_r.fill (K₂ + Δ_r) =
          C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
          ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
            d'.height ≤ h ∧ d'.cutRank ≤ d₂.cutRank :=
        fun C' F' Δ' h' ↦ cont_formula_admissible h d₂ (by omega) C' F' Δ' h'
      rcases cont_boxfree_two_step P K₁ K₂ (by simp [P]) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₂.cutRank) (r_out := max d₁.cutRank d₂.cutRank)
          ih₁ ih₂ (fun C_new Δ_new d₁' d₂' ↦ .and C_new A B Δ_new d₁' d₂')
          (fun _ _ _ _ ↦ le_rfl)
          (fun _ _ _ _ h1 h2 ↦ by simp; omega)
          C F Δ (fun C₀ Δ₁ Δ₂ hC₁ hC₂ hnode ↦ by
            by_cases hF : F = .and A B
            · subst hF
              obtain ⟨Γ_rest, hdup, hrest⟩ := split_dup_formula_of_eq rfl hnode
              have hprem₁ : (C₀.addInner (Γ_rest + K₁)).fill
                  (NestedSequent.singleton (.and A B) + 0) = C_r.fill (K₁ + Δ_r) := by
                simp only [hC₁, Context.fill_addInner, add_zero]; congr 1
                calc
                  Γ_rest + K₁ + NestedSequent.singleton (.and A B) =
                      (NestedSequent.singleton (.and A B) + Γ_rest) + K₁ := by ac_rfl
                  _ = (Δ₁ + Δ_r) + K₁ := by rw [← hdup]
                  _ = Δ₁ + (K₁ + Δ_r) := by ac_rfl
              have hprem₂ : (C₀.addInner (Γ_rest + K₂)).fill
                  (NestedSequent.singleton (.and A B) + 0) = C_r.fill (K₂ + Δ_r) := by
                simp only [hC₁, Context.fill_addInner, add_zero]; congr 1
                calc
                  Γ_rest + K₂ + NestedSequent.singleton (.and A B) =
                      (NestedSequent.singleton (.and A B) + Γ_rest) + K₂ := by ac_rfl
                  _ = (Δ₁ + Δ_r) + K₂ := by rw [← hdup]
                  _ = Δ₁ + (K₂ + Δ_r) := by ac_rfl
              obtain ⟨d₁_inv, hh₁_inv, hr₁_inv⟩ := and_inv_left_admissible (castDeriv hprem₁ d₁)
              obtain ⟨d₂_inv, hh₂_inv, hr₂_inv⟩ := and_inv_right_admissible (castDeriv hprem₂ d₂)
              simp only [height_castDeriv, cutRank_castDeriv] at hh₁_inv hr₁_inv hh₂_inv hr₂_inv
              have hA : (C₀.addInner (Γ_rest + K₁)).fill (K₁ + 0) =
                  (C₀.addInner Γ_rest).fill (K₁ + K₁ + 0) := by
                simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
              have hB : (C₀.addInner (Γ_rest + K₂)).fill (K₂ + 0) =
                  (C₀.addInner Γ_rest).fill (K₂ + K₂ + 0) := by
                simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
              obtain ⟨d₁_c, hh₁_c, hr₁_c⟩ :=
                cont_formula_admissible h d₁_inv (by omega) (C₀.addInner Γ_rest) A 0 hA
              obtain ⟨d₂_c, hh₂_c, hr₂_c⟩ :=
                cont_formula_admissible h d₂_inv (by omega) (C₀.addInner Γ_rest) B 0 hB
              have hconcl : C.fill (NestedSequent.singleton (.and A B) + Δ) =
                  (C₀.addInner Γ_rest).fill (P + 0) := by
                simp only [P, hC₂, hrest, Context.fill_addInner, add_zero]; congr 1; ac_rfl
              exact ⟨castDeriv hconcl (.and (C₀.addInner Γ_rest) A B 0 d₁_c d₂_c),
                by simp; omega, by simp; omega⟩
            · exact cont_boxfree_same_node_disj P K₁ K₂ C_r C C₀ Δ_r Δ₁ Δ₂ Δ F
                ih₁ ih₂ (fun C_new Δ_new d₁' d₂' ↦ .and C_new A B Δ_new d₁' d₂')
                (fun _ _ _ _ ↦ le_rfl)
                (fun _ _ _ _ h1 h2 ↦ by simp; omega)
                (by simp [P, hF]) hC₁ hC₂ hnode)
          hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .box C_r A Δ_r d₁, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_box] at hd
      let P := NestedSequent.singleton (.box A)
      let K := NestedSequent.box (NestedSequent.singleton A)
      have ih : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
          C_r.fill (K + Δ_r) =
          C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
          ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
            d'.height ≤ h ∧ d'.cutRank ≤ d₁.cutRank :=
        fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' h'
      rcases cont_boxfree_two_step P K K (by simp [P]) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₁.cutRank) (r_out := d₁.cutRank)
          ih ih (fun C_new Δ_new d_new _ ↦ .box C_new A Δ_new d_new)
          (fun _ _ _ _ ↦ by simp)
          (fun _ _ _ _ h1 _ ↦ by simpa using h1)
          C F Δ (fun C₀ Δ₁ Δ₂ hC₁ hC₂ hnode ↦ by
            by_cases hF : F = .box A
            · subst hF
              obtain ⟨Γ_rest, hdup, hrest⟩ := split_dup_formula_of_eq rfl hnode
              have hprem : (C₀.addInner (Γ_rest + K)).fill
                  (NestedSequent.singleton (.box A) + 0) = C_r.fill (K + Δ_r) := by
                simp only [hC₁, Context.fill_addInner, add_zero]; congr 1
                calc
                  Γ_rest + K + NestedSequent.singleton (.box A) =
                      (NestedSequent.singleton (.box A) + Γ_rest) + K := by ac_rfl
                  _ = (Δ₁ + Δ_r) + K := by rw [← hdup]
                  _ = Δ₁ + (K + Δ_r) := by ac_rfl
              obtain ⟨d_inv, hh_inv, hr_inv⟩ := box_inv_admissible (castDeriv hprem d₁)
              simp only [height_castDeriv, cutRank_castDeriv] at hh_inv hr_inv
              have hmed : (C₀.addInner (Γ_rest + K)).fill (K + 0) =
                  (C₀.addInner Γ_rest).fill
                    (NestedSequent.box (NestedSequent.singleton A) +
                      NestedSequent.box (NestedSequent.singleton A) + 0) := by
                simp only [K, Context.fill_addInner, add_zero]; congr 1; ac_rfl
              obtain ⟨d_m, hh_m, hr_m⟩ :=
                medial_admissible h d_inv (by omega) (C₀.addInner Γ_rest)
                  (NestedSequent.singleton A) (NestedSequent.singleton A) 0 hmed
              let C_in := (C₀.addInner Γ_rest).compose (Context.box 0 (.hole 0))
              have hA : (C₀.addInner Γ_rest).fill
                  (NestedSequent.box (NestedSequent.singleton A + NestedSequent.singleton A) + 0) =
                  C_in.fill (NestedSequent.singleton A + NestedSequent.singleton A + 0) := by
                simp only [C_in, Context.fill_compose, Context.fill_box, Context.fill_hole,
                  zero_add, add_zero]
              obtain ⟨d_c, hh_c, hr_c⟩ :=
                cont_formula_admissible h d_m hh_m C_in A 0 hA
              have hp : C_in.fill (NestedSequent.singleton A + 0) =
                  (C₀.addInner Γ_rest).fill (K + 0) := by
                simp only [C_in, K, Context.fill_compose, Context.fill_box, Context.fill_hole,
                  zero_add, add_zero]
              have hconcl : C.fill (NestedSequent.singleton (.box A) + Δ) =
                  (C₀.addInner Γ_rest).fill (P + 0) := by
                simp only [P, hC₂, hrest, Context.fill_addInner, add_zero]; congr 1; ac_rfl
              exact ⟨castDeriv hconcl (.box (C₀.addInner Γ_rest) A 0 (castDeriv hp.symm d_c)),
                by simp; omega, by simp; omega⟩
            · exact cont_boxfree_same_node_disj P K K C_r C C₀ Δ_r Δ₁ Δ₂ Δ F
                ih ih (fun C_new Δ_new d_new _ ↦ .box C_new A Δ_new d_new)
                (fun _ _ _ _ ↦ by simp)
                (fun _ _ _ _ h1 _ ↦ by simpa using h1)
                (by simp [P, hF]) hC₁ hC₂ hnode)
          hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .dia C_r A Δ_r Ξ_r d₁, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_dia] at hd
      have hΓ' : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
        simpa using hΓ
      have h_eq_d : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C_r.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by simp
      rcases cont_chain_dia_step (k_off := 0) A A C_r [] Δ_r Ξ_r rfl
          (castDeriv h_eq_d (.dia C_r A Δ_r Ξ_r d₁)) (by simp; omega) (by simp)
          (fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' (by simpa using h'))
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦ by
            have hnil : Δs_new = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil
            have h1 : C_new.fill (NestedSequent.singleton (.dia A) +
                (Context.chain ([] : List (NestedSequent Atm))).fill
                  (NestedSequent.box Δ_last_new) + Ξ_new) =
                C_new.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_last_new +
                  Ξ_new) := by simp
            have h2 : C_new.fill (NestedSequent.singleton (.dia A) +
                NestedSequent.box (NestedSequent.singleton A + Δ_last_new) + Ξ_new) =
                C_new.fill (NestedSequent.singleton (.dia A) +
                  (Context.chain ([] : List (NestedSequent Atm))).fill
                    (NestedSequent.box (NestedSequent.singleton A + Δ_last_new)) + Ξ_new) := by simp
            exact castDeriv h1 (.dia C_new A Δ_last_new Ξ_new (castDeriv h2 d_new)))
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦ by
            have hnil : Δs_new = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; simp)
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦ by
            have hnil : Δs_new = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; simp)
          C F Δ hΓ' with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .diak hn C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_diak] at hd
      rcases cont_chain_dia_step (k_off := 1) A A C_r Δs Δ_last Ξ_r hlen
          (.diak hn C_r A Δs Δ_last Ξ_r hlen d₁) (by simp; omega) (by simp)
          (fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .diak hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C F Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_dia4] at hd
      rcases cont_chain_dia_step (k_off := 2) A (.dia A) C_r Δs Δ_last Ξ_r hlen
          (.dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁) (by simp; omega) (by simp)
          (fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .dia4 hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C F Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .cut C_r A Δ_r hbound d₁ d₂, hd, C, F, Δ, hΓ => by
      simp only [Deriv.height_cut] at hd
      have hΓ' : C_r.fill (0 + Δ_r) =
          C.fill (NestedSequent.singleton F + NestedSequent.singleton F + Δ) := by
        simpa using hΓ
      have ih₁ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
          C_r.fill (NestedSequent.singleton A + Δ_r) =
          C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
          ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
            d'.height ≤ h ∧ d'.cutRank ≤ d₁.cutRank :=
        fun C' F' Δ' h' ↦ cont_formula_admissible h d₁ (by omega) C' F' Δ' h'
      have ih₂ : ∀ (C' : Context Atm) (F' : Formula Atm) (Δ' : NestedSequent Atm),
          C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
          C'.fill (NestedSequent.singleton F' + NestedSequent.singleton F' + Δ') →
          ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.singleton F' + Δ')),
            d'.height ≤ h ∧ d'.cutRank ≤ d₂.cutRank :=
        fun C' F' Δ' h' ↦ cont_formula_admissible h d₂ (by omega) C' F' Δ' h'
      rcases cont_boxfree_two_step (0 : NestedSequent Atm)
          (NestedSequent.singleton A) (NestedSequent.singleton A.neg) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₂.cutRank)
          (r_out := max A.degree (max d₁.cutRank d₂.cutRank))
          ih₁ ih₂
          (fun C_new Δ_new d₁' d₂' ↦
            castDeriv (by simp) (.cut C_new A Δ_new hbound d₁' d₂'))
          (fun _ _ _ _ ↦ by simp)
          (fun _ _ _ _ h1 h2 ↦ by simp; omega)
          C F Δ (fun C₀ Δ₁ Δ₂ hC₁ hC₂ hnode ↦
            cont_boxfree_same_node_disj (0 : NestedSequent Atm)
              (NestedSequent.singleton A) (NestedSequent.singleton A.neg)
              C_r C C₀ Δ_r Δ₁ Δ₂ Δ F ih₁ ih₂
              (fun C_new Δ_new d₁' d₂' ↦
                castDeriv (by simp) (.cut C_new A Δ_new hbound d₁' d₂'))
              (fun _ _ _ _ ↦ by simp)
              (fun _ _ _ _ h1 h2 ↦ by simp; omega)
              (by simp) hC₁ hC₂ hnode)
          hΓ' with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩

/-- Height- and cut-rank-preserving admissibility of full nested sequent contraction (`cont`,
Figure 4, Proposition 1): from `Γ { Ξ, Ξ, Δ }` derive `Γ { Ξ, Δ }`. -/
theorem cont_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    (Ξ : NestedSequent Atm) :
    ∀ {h : ℕ} {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b Γ),
      d.height ≤ h →
      ∀ (C : Context Atm) (Δ : NestedSequent Atm),
        Γ = C.fill (Ξ + Ξ + Δ) →
        ∃ d' : Deriv Krules F4rules b (C.fill (Ξ + Δ)),
          d'.height ≤ h ∧ d'.cutRank ≤ d.cutRank := by
  induction Ξ using NestedSequent.induction with
  | hzero =>
    intro h Γ d hd C Δ hΓ
    have hconcl : C.fill (0 + Δ) = Γ := by simpa using hΓ.symm
    exact ⟨castDeriv hconcl d, by simpa using hd, by simp⟩
  | hsingleton A Ξ' ih =>
    intro h Γ d hd C Δ hΓ
    have h1 : Γ = C.fill (NestedSequent.singleton A + NestedSequent.singleton A +
        (Ξ' + Ξ' + Δ)) := by
      rw [hΓ]; congr 1; ac_rfl
    obtain ⟨d₁, hh₁, hr₁⟩ := cont_formula_admissible h d hd C A (Ξ' + Ξ' + Δ) h1
    have h2 : C.fill (NestedSequent.singleton A + (Ξ' + Ξ' + Δ)) =
        C.fill (Ξ' + Ξ' + (NestedSequent.singleton A + Δ)) := by
      congr 1; ac_rfl
    obtain ⟨d₂, hh₂, hr₂⟩ := ih d₁ hh₁ C (NestedSequent.singleton A + Δ) h2
    have hconcl : C.fill (NestedSequent.singleton A + Ξ' + Δ) =
        C.fill (Ξ' + (NestedSequent.singleton A + Δ)) := by
      congr 1; ac_rfl
    exact ⟨castDeriv hconcl d₂, by simpa using hh₂, by simpa using hr₂.trans hr₁⟩
  | hbox B_seq Ξ' ihB ihΞ' =>
    intro h Γ d hd C Δ hΓ
    have h1 : Γ = C.fill (NestedSequent.box B_seq + NestedSequent.box B_seq + (Ξ' + Ξ' + Δ)) := by
      rw [hΓ]; congr 1; ac_rfl
    obtain ⟨d₁, hh₁, hr₁⟩ := medial_admissible h d hd C B_seq B_seq (Ξ' + Ξ' + Δ) h1
    let C_in := C.compose (Context.box (Ξ' + Ξ' + Δ) (.hole 0))
    have h2 : C.fill (NestedSequent.box (B_seq + B_seq) + (Ξ' + Ξ' + Δ)) =
        C_in.fill (B_seq + B_seq + 0) := by
      simp only [C_in, Context.fill_compose, Context.fill_box, Context.fill_hole, add_zero]
      congr 1; ac_rfl
    obtain ⟨d₂, hh₂, hr₂⟩ := ihB d₁ hh₁ C_in 0 h2
    have h3 : C_in.fill (B_seq + 0) = C.fill (Ξ' + Ξ' + (NestedSequent.box B_seq + Δ)) := by
      simp only [C_in, Context.fill_compose, Context.fill_box, Context.fill_hole, add_zero]
      congr 1; ac_rfl
    obtain ⟨d₃, hh₃, hr₃⟩ := ihΞ' d₂ hh₂ C (NestedSequent.box B_seq + Δ) h3
    have hconcl : C.fill (NestedSequent.box B_seq + Ξ' + Δ) =
        C.fill (Ξ' + (NestedSequent.box B_seq + Δ)) := by
      congr 1; ac_rfl
    exact ⟨castDeriv hconcl d₃, by simpa using hh₃,
      by simpa using hr₃.trans (hr₂.trans hr₁)⟩

/-! ### Proposition 1 (`\label{prop:invadm}`, lines 291–451) -/

/-- **Proposition 1** (`\label{prop:invadm}`, `main.tex:291-451`):
for any `X ⊆ { n : ℕ | n > 1 }`:
1. `gid` is admissible in `nK + ◇_{k X}`;
2. all inverse rules of `nK + ◇_{k X} + cut`, weakening `wk`, and nested contraction `cont` are
   height- and cut-rank-preserving admissible in `nK + ◇_{k X} + cut`. -/
theorem prop_invadm {X : Set ℕ} (_hX : ∀ n ∈ X, 1 < n) :
    (∀ (A : Formula Atm) (C : Context Atm) (Δ : NestedSequent Atm),
      NKProves X (C.fill (NestedSequent.singleton A + NestedSequent.singleton A.neg + Δ))) ∧
    (∀ (b : Option ℕ),
      (∀ (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm)
        (d : Deriv X ∅ b (C.fill (NestedSequent.singleton (.or A B) + Δ))),
        ∃ d' : Deriv X ∅ b
          (C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank) ∧
      (∀ (C : Context Atm) (A B : Formula Atm) (Δ : NestedSequent Atm)
        (d : Deriv X ∅ b (C.fill (NestedSequent.singleton (.and A B) + Δ))),
        (∃ d₁ : Deriv X ∅ b (C.fill (NestedSequent.singleton A + Δ)),
          d₁.height ≤ d.height ∧ d₁.cutRank ≤ d.cutRank) ∧
        (∃ d₂ : Deriv X ∅ b (C.fill (NestedSequent.singleton B + Δ)),
          d₂.height ≤ d.height ∧ d₂.cutRank ≤ d.cutRank)) ∧
      (∀ (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
        (d : Deriv X ∅ b (C.fill (NestedSequent.singleton (.box A) + Δ))),
        ∃ d' : Deriv X ∅ b (C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank) ∧
      (∀ (C : Context Atm) (A : Formula Atm) (Δ Ξ : NestedSequent Atm)
        (d : Deriv X ∅ b (C.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ + Ξ))),
        ∃ d' : Deriv X ∅ b (C.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank) ∧
      (∀ (C : Context Atm) (A : Formula Atm) (Δs : List (NestedSequent Atm))
        (Δ_last Ξ : NestedSequent Atm)
        (d : Deriv X ∅ b (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ))),
        ∃ d' : Deriv X ∅ b (C.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank) ∧
      (∀ (C : Context Atm) (A : Formula Atm) (Δ : NestedSequent Atm)
        (d : Deriv X ∅ b (C.fill Δ)),
        (∃ d₁ : Deriv X ∅ b (C.fill (NestedSequent.singleton A + Δ)),
          d₁.height ≤ d.height ∧ d₁.cutRank ≤ d.cutRank) ∧
        (∃ d₂ : Deriv X ∅ b (C.fill (NestedSequent.singleton A.neg + Δ)),
          d₂.height ≤ d.height ∧ d₂.cutRank ≤ d.cutRank)) ∧
      (∀ (C : Context Atm) (Δ Ξ : NestedSequent Atm) (d : Deriv X ∅ b (C.fill Δ)),
        ∃ d' : Deriv X ∅ b (C.fill (Δ + Ξ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank) ∧
      (∀ (C : Context Atm) (Ξ Δ : NestedSequent Atm) (d : Deriv X ∅ b (C.fill (Ξ + Ξ + Δ))),
        ∃ d' : Deriv X ∅ b (C.fill (Ξ + Δ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank)) := by
  refine ⟨fun A C Δ ↦ gid_admissible A.size A C Δ le_rfl, fun b ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ d; exact or_inv_admissible d
  · intro _ _ _ _ d; exact ⟨and_inv_left_admissible d, and_inv_right_admissible d⟩
  · intro _ _ _ d; exact box_inv_admissible d
  · intro _ _ _ _ d; exact dia_inv_admissible d
  · intro _ _ _ _ _ d; exact diak_inv_admissible d
  · intro _ A _ d; exact ⟨cut_inv_left_admissible A d, cut_inv_right_admissible A d⟩
  · intro C Δ Ξ d; exact wk_admissible d.height d le_rfl C Δ Ξ rfl
  · intro C Ξ Δ d; exact cont_admissible Ξ d le_rfl C Δ rfl

end Contraction

end

end Papers.arxiv_2406_09300
