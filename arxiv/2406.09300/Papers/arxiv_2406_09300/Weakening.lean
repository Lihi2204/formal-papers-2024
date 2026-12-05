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

public import Papers.arxiv_2406_09300.Calculus

/-!
# Height- and Cut-Rank-Preserving Weakening Admissibility

This module formalizes the `wk` admissibility component of **Proposition 1**
(`\label{prop:invadm}`, lines 295, 365–372) of Sonia Marin and Paaras Padhiar,
*"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`):

- `wk_admissible`: if `Γ { X }` has a derivation of height `≤ h` and cut-rank `r`, then
  `Γ { X, Δ }` has a derivation of height `≤ h` and cut-rank `≤ r` in the same system.

## Main declarations

- `wk_admissible` (Proposition 1, Part 2).

## Source correspondence

- `main.tex` (`\label{prop:invadm}`, lines 295, 365–372).
-/

namespace Papers.arxiv_2406_09300

universe u

@[expose] public section

section Weakening

variable {Atm : Type u}

/-- Transports a derivation tree along an equality of conclusion nested sequents. -/
def castDeriv {Krules F4rules : Set ℕ} {b : Option ℕ}
    {Γ₁ Γ₂ : NestedSequent Atm} (h : Γ₁ = Γ₂) (d : Deriv Krules F4rules b Γ₂) :
    Deriv Krules F4rules b Γ₁ :=
  h ▸ d

@[simp] theorem height_castDeriv {Krules F4rules : Set ℕ} {b : Option ℕ}
    {Γ₁ Γ₂ : NestedSequent Atm} (h : Γ₁ = Γ₂) (d : Deriv Krules F4rules b Γ₂) :
    (castDeriv h d).height = d.height := by
  subst h; rfl

@[simp] theorem cutRank_castDeriv {Krules F4rules : Set ℕ} {b : Option ℕ}
    {Γ₁ Γ₂ : NestedSequent Atm} (h : Γ₁ = Γ₂) (d : Deriv Krules F4rules b Γ₂) :
    (castDeriv h d).cutRank = d.cutRank := by
  subst h; rfl

@[simp] theorem maxCutSize_castDeriv {Krules F4rules : Set ℕ} {b : Option ℕ}
    {Γ₁ Γ₂ : NestedSequent Atm} (h : Γ₁ = Γ₂) (d : Deriv Krules F4rules b Γ₂) :
    (castDeriv h d).maxCutSize = d.maxCutSize := by
  subst h; rfl

private theorem mem_formulas_of_singleton_add {F : Formula Atm} {Δ₁ Δ₂ X : NestedSequent Atm}
    (h : Δ₁ + (NestedSequent.singleton F + Δ₂) = X) :
    F ∈ X.formulas := by
  have hf := congrArg NestedSequent.formulas h
  simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
  rw [← hf]
  simp

private theorem mem_formulas_of_box_add {F : Formula Atm} {Δ₁ Ξ X : NestedSequent Atm}
    {C_in : Context Atm}
    (h : NestedSequent.singleton F + Δ₁ = Ξ + NestedSequent.box (C_in.fill X)) :
    F ∈ Ξ.formulas := by
  have hf := congrArg NestedSequent.formulas h
  simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
    NestedSequent.formulas_box, add_zero] at hf
  rw [← hf]
  simp

private theorem wk_id_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C_id : Context Atm) (p : Atm) (Δ_id : NestedSequent Atm)
    (C : Context Atm) (X Δ : NestedSequent Atm)
    (hΓ : C_id.fill (NestedSequent.singleton (.var p) +
      NestedSequent.singleton (.negVar p) + Δ_id) = C.fill X) :
    ∃ d' : Deriv Krules F4rules b (C.fill (X + Δ)), d'.height ≤ 0 ∧ d'.cutRank ≤ 0 := by
  rcases Context.overlap C_id C
    (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id) X hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B, _, hB₂⟩
  · have hconcl : C.fill (X + Δ) =
        C_id.fill (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) +
          (Δ_id + Δ)) := by
      rw [hC₂, hC₁]
      congr 1
      calc
        Δ₂ + (X + Δ) = (Δ₂ + X) + Δ := by ac_rfl
        _ = (Δ₁ + (NestedSequent.singleton (.var p) +
            NestedSequent.singleton (.negVar p) + Δ_id)) + Δ := by rw [← hnode]
        _ = Δ₁ + (NestedSequent.singleton (.var p) +
            NestedSequent.singleton (.negVar p) + (Δ_id + Δ)) := by ac_rfl
    exact ⟨castDeriv hconcl (.id C_id p (Δ_id + Δ)),
      by simp, by simp⟩
  · have hm : C_in.fill X ∈ Δ_id.boxes := by
      have hb := congrArg NestedSequent.boxes hX₁
      simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, zero_add,
        NestedSequent.boxes_box] at hb
      have hmem : C_in.fill X ∈ Ξ.boxes + {C_in.fill X} := by simp
      rwa [← hb] at hmem
    obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ =
        NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id' := by
      apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_in.fill X))
      calc
        Ξ + NestedSequent.box (C_in.fill X) =
            NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id :=
          hX₁.symm
        _ = NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) +
            (NestedSequent.box (C_in.fill X) + Δ_id') := by rw [hΔ_id']
        _ = (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id') +
            NestedSequent.box (C_in.fill X) := by ac_rfl
    have hconcl : C.fill (X + Δ) =
        C_id.fill (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) +
          (Δ_id' + NestedSequent.box (C_in.fill (X + Δ)))) := by
      rw [hC₂, hC₁, hΞ]
      congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_id p (Δ_id' + NestedSequent.box (C_in.fill (X + Δ)))),
      by simp, by simp⟩
  · let C_new := C_out.compose (.addOuter (Δ_o + Ξ + Δ) (.box 0 C_in))
    have hconcl : C.fill (X + Δ) = C_new.fill
        (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id) := by
      simp only [C_new, hC₂, hX₂, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]
      congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_new p Δ_id),
      by simp, by simp⟩
  · have hconcl : C.fill (X + Δ) =
        (B.leftContext (X + Δ)).fill
          (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (.id (B.leftContext (X + Δ)) p Δ_id),
      by simp, by simp⟩

private theorem wk_singleton_one_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (F : Formula Atm) (K_prem : NestedSequent Atm)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {h_ih : ℕ} {r_ih : ℕ}
    (ih : ∀ (C' : Context Atm) (X' Δ' : NestedSequent Atm),
      C_r.fill (K_prem + Δ_r) = C'.fill X' →
      ∃ d' : Deriv Krules F4rules b (C'.fill (X' + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r_ih)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules F4rules b (C_new.fill (K_prem + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (NestedSequent.singleton F + Δ_new)))
    (hmk_h : ∀ C_new Δ_new d_new, (mk C_new Δ_new d_new).height ≤ 1 + d_new.height)
    (hmk_r : ∀ C_new Δ_new d_new, (mk C_new Δ_new d_new).cutRank ≤ d_new.cutRank)
    (C : Context Atm) (X Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton F + Δ_r) = C.fill X) :
    ∃ d' : Deriv Krules F4rules b (C.fill (X + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
  rcases Context.overlap C_r C (NestedSequent.singleton F + Δ_r) X hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · have hmem : F ∈ Δ₂.formulas + X.formulas := by
      rw [← NestedSequent.formulas_add]
      exact mem_formulas_of_singleton_add hnode
    rcases Multiset.mem_add.mp hmem with hΔ₂ | hX
    · obtain ⟨Δ₂', hΔ₂'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₂
      have hrest : Δ₁ + Δ_r = Δ₂' + X := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
        calc
          NestedSequent.singleton F + (Δ₁ + Δ_r) =
              Δ₁ + (NestedSequent.singleton F + Δ_r) := by ac_rfl
          _ = Δ₂ + X := hnode
          _ = (NestedSequent.singleton F + Δ₂') + X := by rw [hΔ₂']
          _ = NestedSequent.singleton F + (Δ₂' + X) := by ac_rfl
      have hprem : C_r.fill (K_prem + Δ_r) =
          (C₀.addInner (Δ₂' + K_prem)).fill X := by
        rw [hC₁, Context.fill_addInner]; congr 1
        calc
          Δ₁ + (K_prem + Δ_r) = (Δ₁ + Δ_r) + K_prem := by ac_rfl
          _ = (Δ₂' + X) + K_prem := by rw [hrest]
          _ = Δ₂' + K_prem + X := by ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner (Δ₂' + K_prem)) X Δ hprem
      have hp : (C₀.addInner (Δ₂' + K_prem)).fill (X + Δ) =
          (C₀.addInner (Δ₂' + X + Δ)).fill (K_prem + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) =
          (C₀.addInner (Δ₂' + X + Δ)).fill (NestedSequent.singleton F + 0) := by
        simp only [hC₂, hΔ₂', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (mk (C₀.addInner (Δ₂' + X + Δ)) 0 (castDeriv hp.symm d₁')),
        by
          have h1 := hmk_h (C₀.addInner (Δ₂' + X + Δ)) 0 (castDeriv hp.symm d₁')
          simp only [height_castDeriv] at h1 ⊢; omega,
        by
          have h2 := hmk_r (C₀.addInner (Δ₂' + X + Δ)) 0 (castDeriv hp.symm d₁')
          simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
    · obtain ⟨X', hX'⟩ := NestedSequent.mem_formulas_iff.mp hX
      have hrest : Δ₁ + Δ_r = Δ₂ + X' := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
        calc
          NestedSequent.singleton F + (Δ₁ + Δ_r) =
              Δ₁ + (NestedSequent.singleton F + Δ_r) := by ac_rfl
          _ = Δ₂ + X := hnode
          _ = Δ₂ + (NestedSequent.singleton F + X') := by rw [hX']
          _ = NestedSequent.singleton F + (Δ₂ + X') := by ac_rfl
      have hprem : C_r.fill (K_prem + Δ_r) =
          (C₀.addInner (Δ₂ + K_prem)).fill X' := by
        rw [hC₁, Context.fill_addInner]; congr 1
        calc
          Δ₁ + (K_prem + Δ_r) = (Δ₁ + Δ_r) + K_prem := by ac_rfl
          _ = (Δ₂ + X') + K_prem := by rw [hrest]
          _ = Δ₂ + K_prem + X' := by ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner (Δ₂ + K_prem)) X' Δ hprem
      have hp : (C₀.addInner (Δ₂ + K_prem)).fill (X' + Δ) =
          (C₀.addInner (Δ₂ + X' + Δ)).fill (K_prem + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) =
          (C₀.addInner (Δ₂ + X' + Δ)).fill (NestedSequent.singleton F + 0) := by
        simp only [hC₂, hX', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (mk (C₀.addInner (Δ₂ + X' + Δ)) 0 (castDeriv hp.symm d₁')),
        by
          have h1 := hmk_h (C₀.addInner (Δ₂ + X' + Δ)) 0 (castDeriv hp.symm d₁')
          simp only [height_castDeriv] at h1 ⊢; omega,
        by
          have h2 := hmk_r (C₀.addInner (Δ₂ + X' + Δ)) 0 (castDeriv hp.symm d₁')
          simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add hX₁)
    have hΔr : Δ_r = Ξ' + NestedSequent.box (C_in.fill X) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
      calc
        NestedSequent.singleton F + Δ_r = Ξ + NestedSequent.box (C_in.fill X) := hX₁
        _ = (NestedSequent.singleton F + Ξ') + NestedSequent.box (C_in.fill X) := by rw [hΞ']
        _ = NestedSequent.singleton F + (Ξ' + NestedSequent.box (C_in.fill X)) := by ac_rfl
    let C_pre := C_out.compose (.addOuter (Δ_o + Ξ' + K_prem) (.box 0 C_in))
    have hprem : C_r.fill (K_prem + Δ_r) = C_pre.fill X := by
      simp only [C_pre, hC₁, hΔr, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X Δ hprem
    let C_new := C_out.addInner (Δ_o + Ξ' + NestedSequent.box (C_in.fill (X + Δ)))
    have hp : C_pre.fill (X + Δ) = C_new.fill (K_prem + 0) := by
      simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton F + 0) := by
      simp only [C_new, hC₂, hΞ', Context.fill_addInner, add_zero]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new 0 (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h C_new 0 (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r C_new 0 (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hprem : C_r.fill (K_prem + Δ_r) =
        (C_out.addInner (Δ_o + Ξ)).fill
          (NestedSequent.box (C_in.fill (K_prem + Δ_r))) := by
      simp only [hC₁, Context.fill_addInner]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner (Δ_o + Ξ))
      (NestedSequent.box (C_in.fill (K_prem + Δ_r))) Δ hprem
    let C_new := C_out.compose (.addOuter (Δ_o + Ξ + Δ) (.box 0 C_in))
    have hp : (C_out.addInner (Δ_o + Ξ)).fill
        (NestedSequent.box (C_in.fill (K_prem + Δ_r)) + Δ) =
        C_new.fill (K_prem + Δ_r) := by
      simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton F + Δ_r) := by
      simp only [C_new, hC₂, hX₂, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new Δ_r (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h C_new Δ_r (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r C_new Δ_r (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hprem : C_r.fill (K_prem + Δ_r) =
        (B_ctx.rightContext (K_prem + Δ_r)).fill X := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih (B_ctx.rightContext (K_prem + Δ_r)) X Δ hprem
    have hp : (B_ctx.rightContext (K_prem + Δ_r)).fill (X + Δ) =
        (B_ctx.leftContext (X + Δ)).fill (K_prem + Δ_r) := by
      rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    have hconcl : C.fill (X + Δ) =
        (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton F + Δ_r) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (mk (B_ctx.leftContext (X + Δ)) Δ_r (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h (B_ctx.leftContext (X + Δ)) Δ_r (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r (B_ctx.leftContext (X + Δ)) Δ_r (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩

private theorem wk_chain_dia_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    {n k_off : ℕ} (A F_inner : Formula Atm)
    (C_r : Context Atm) (Δs : List (NestedSequent Atm)) (Δ_last Ξ_r : NestedSequent Atm)
    (hlen : Δs.length + k_off = n)
    {h_ih : ℕ} {r_ih : ℕ}
    (ih : ∀ (C' : Context Atm) (X' Δ' : NestedSequent Atm),
      C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) +
        Ξ_r) = C'.fill X' →
      ∃ d' : Deriv Krules F4rules b (C'.fill (X' + Δ')),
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
    (C : Context Atm) (X Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) = C.fill X) :
    ∃ d' : Deriv Krules F4rules b (C.fill (X + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
  let B_chain := (Context.chain Δs).fill (NestedSequent.box Δ_last)
  obtain ⟨M_chain, hM_chain⟩ := chain_box_eq Δs Δ_last
  have hB_M : B_chain = NestedSequent.box M_chain := hM_chain
  rcases Context.overlap C_r C (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) X hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · have hnode' : Δ₁ + (NestedSequent.singleton (.dia A) + (B_chain + Ξ_r)) = Δ₂ + X := by
      calc
        Δ₁ + (NestedSequent.singleton (.dia A) + (B_chain + Ξ_r)) =
            Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by ac_rfl
        _ = Δ₂ + X := hnode
    have hmem : Formula.dia A ∈ Δ₂.formulas + X.formulas := by
      rw [← NestedSequent.formulas_add]
      exact mem_formulas_of_singleton_add hnode'
    rcases Multiset.mem_add.mp hmem with hΔ₂ | hX
    · obtain ⟨Δ₂', hΔ₂'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₂
      have hrest : Δ₁ + (B_chain + Ξ_r) = Δ₂' + X := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
        calc
          NestedSequent.singleton (.dia A) + (Δ₁ + (B_chain + Ξ_r)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by ac_rfl
          _ = Δ₂ + X := hnode
          _ = (NestedSequent.singleton (.dia A) + Δ₂') + X := by rw [hΔ₂']
          _ = NestedSequent.singleton (.dia A) + (Δ₂' + X) := by ac_rfl
      have hm : M_chain ∈ Δ₂'.boxes + X.boxes := by
        have hb := congrArg NestedSequent.boxes hrest
        simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
        have hmem' : M_chain ∈ Δ₁.boxes + ({M_chain} + Ξ_r.boxes) := by simp
        rwa [hb] at hmem'
      rcases Multiset.mem_add.mp hm with hΔ₂b | hXb
      · obtain ⟨Δ₂'', hΔ₂''⟩ := NestedSequent.mem_boxes_iff.mp hΔ₂b
        have hrest₂ : Δ₁ + Ξ_r = Δ₂'' + X := by
          apply NestedSequent.add_left_cancel (Δ := B_chain)
          calc
            B_chain + (Δ₁ + Ξ_r) = Δ₁ + (B_chain + Ξ_r) := by ac_rfl
            _ = Δ₂' + X := hrest
            _ = (B_chain + Δ₂'') + X := by rw [hB_M, hΔ₂'']
            _ = B_chain + (Δ₂'' + X) := by ac_rfl
        let K_pre := Δ₂'' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            (C₀.addInner K_pre).fill X := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
                (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
            _ = (Δ₂'' + X) + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by
                  rw [hrest₂]
            _ = K_pre + X := by simp only [K_pre]; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner K_pre) X Δ hprem
        have hp : (C₀.addInner K_pre).fill (X + Δ) =
            (C₀.addInner (Δ₂'' + X + Δ)).fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
          simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) =
            (C₀.addInner (Δ₂'' + X + Δ)).fill
              (NestedSequent.singleton (.dia A) + B_chain + 0) := by
          simp only [hC₂, hΔ₂', hΔ₂'', ← hB_M, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (mk (C₀.addInner (Δ₂'' + X + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h (C₀.addInner (Δ₂'' + X + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r (C₀.addInner (Δ₂'' + X + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
      · obtain ⟨X'', hX''⟩ := NestedSequent.mem_boxes_iff.mp hXb
        have hrest₂ : Δ₁ + Ξ_r = Δ₂' + X'' := by
          apply NestedSequent.add_left_cancel (Δ := B_chain)
          calc
            B_chain + (Δ₁ + Ξ_r) = Δ₁ + (B_chain + Ξ_r) := by ac_rfl
            _ = Δ₂' + X := hrest
            _ = Δ₂' + (B_chain + X'') := by rw [hB_M, hX'']
            _ = B_chain + (Δ₂' + X'') := by ac_rfl
        let K_pre := Δ₂' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            (C₀.addInner K_pre).fill X'' := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
                (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
            _ = (Δ₂' + X'') + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by
                  rw [hrest₂]
            _ = K_pre + X'' := by simp only [K_pre]; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner K_pre) X'' Δ hprem
        have hp : (C₀.addInner K_pre).fill (X'' + Δ) =
            (C₀.addInner (Δ₂' + X'' + Δ)).fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
          simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) =
            (C₀.addInner (Δ₂' + X'' + Δ)).fill
              (NestedSequent.singleton (.dia A) + B_chain + 0) := by
          simp only [hC₂, hΔ₂', hX'', ← hB_M, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (mk (C₀.addInner (Δ₂' + X'' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h (C₀.addInner (Δ₂' + X'' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r (C₀.addInner (Δ₂' + X'' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
    · obtain ⟨X', hX'⟩ := NestedSequent.mem_formulas_iff.mp hX
      have hrest : Δ₁ + (B_chain + Ξ_r) = Δ₂ + X' := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
        calc
          NestedSequent.singleton (.dia A) + (Δ₁ + (B_chain + Ξ_r)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by ac_rfl
          _ = Δ₂ + X := hnode
          _ = Δ₂ + (NestedSequent.singleton (.dia A) + X') := by rw [hX']
          _ = NestedSequent.singleton (.dia A) + (Δ₂ + X') := by ac_rfl
      have hm : M_chain ∈ Δ₂.boxes + X'.boxes := by
        have hb := congrArg NestedSequent.boxes hrest
        simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
        have hmem' : M_chain ∈ Δ₁.boxes + ({M_chain} + Ξ_r.boxes) := by simp
        rwa [hb] at hmem'
      rcases Multiset.mem_add.mp hm with hΔ₂b | hXb
      · obtain ⟨Δ₂'', hΔ₂''⟩ := NestedSequent.mem_boxes_iff.mp hΔ₂b
        have hrest₂ : Δ₁ + Ξ_r = Δ₂'' + X' := by
          apply NestedSequent.add_left_cancel (Δ := B_chain)
          calc
            B_chain + (Δ₁ + Ξ_r) = Δ₁ + (B_chain + Ξ_r) := by ac_rfl
            _ = Δ₂ + X' := hrest
            _ = (B_chain + Δ₂'') + X' := by rw [hB_M, hΔ₂'']
            _ = B_chain + (Δ₂'' + X') := by ac_rfl
        let K_pre := Δ₂'' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            (C₀.addInner K_pre).fill X' := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
                (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
            _ = (Δ₂'' + X') + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by
                  rw [hrest₂]
            _ = K_pre + X' := by simp only [K_pre]; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner K_pre) X' Δ hprem
        have hp : (C₀.addInner K_pre).fill (X' + Δ) =
            (C₀.addInner (Δ₂'' + X' + Δ)).fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
          simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) =
            (C₀.addInner (Δ₂'' + X' + Δ)).fill
              (NestedSequent.singleton (.dia A) + B_chain + 0) := by
          simp only [hC₂, hX', hΔ₂'', ← hB_M, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (mk (C₀.addInner (Δ₂'' + X' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h (C₀.addInner (Δ₂'' + X' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r (C₀.addInner (Δ₂'' + X' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
      · obtain ⟨X'', hX''⟩ := NestedSequent.mem_boxes_iff.mp hXb
        have hrest₂ : Δ₁ + Ξ_r = Δ₂ + X'' := by
          apply NestedSequent.add_left_cancel (Δ := B_chain)
          calc
            B_chain + (Δ₁ + Ξ_r) = Δ₁ + (B_chain + Ξ_r) := by ac_rfl
            _ = Δ₂ + X' := hrest
            _ = Δ₂ + (B_chain + X'') := by rw [hB_M, hX'']
            _ = B_chain + (Δ₂ + X'') := by ac_rfl
        let K_pre := Δ₂ + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            (C₀.addInner K_pre).fill X'' := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
                (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
            _ = (Δ₂ + X'') + NestedSequent.singleton (.dia A) +
                  (Context.chain Δs).fill
                    (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by
                  rw [hrest₂]
            _ = K_pre + X'' := by simp only [K_pre]; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner K_pre) X'' Δ hprem
        have hp : (C₀.addInner K_pre).fill (X'' + Δ) =
            (C₀.addInner (Δ₂ + X'' + Δ)).fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
          simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) =
            (C₀.addInner (Δ₂ + X'' + Δ)).fill
              (NestedSequent.singleton (.dia A) + B_chain + 0) := by
          simp only [hC₂, hX', hX'', ← hB_M, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (mk (C₀.addInner (Δ₂ + X'' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h (C₀.addInner (Δ₂ + X'' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r (C₀.addInner (Δ₂ + X'' + Δ)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hX₁' : NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
        Ξ + NestedSequent.box (C_in.fill X) := by
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            NestedSequent.singleton (.dia A) + B_chain + Ξ_r := by ac_rfl
        _ = Ξ + NestedSequent.box (C_in.fill X) := hX₁
    obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add hX₁')
    have hrest : B_chain + Ξ_r = Ξ' + NestedSequent.box (C_in.fill X) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            Ξ + NestedSequent.box (C_in.fill X) := hX₁'
        _ = (NestedSequent.singleton (.dia A) + Ξ') + NestedSequent.box (C_in.fill X) := by
          rw [hΞ']
        _ = NestedSequent.singleton (.dia A) + (Ξ' + NestedSequent.box (C_in.fill X)) := by
          ac_rfl
    have hm : C_in.fill X ∈ ({M_chain} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hrest
      simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
      have hmem : C_in.fill X ∈ Ξ'.boxes + {C_in.fill X} := by simp
      rwa [← hb] at hmem
    rcases Multiset.mem_add.mp hm with hbox | hΞr
    · rw [Multiset.mem_singleton] at hbox
      have hB_eq : B_chain = (Context.box 0 C_in).fill X := by
        simp only [Context.fill_box, zero_add]
        rw [hB_M, hbox]
      have hΞr' : Ξ_r = Ξ' := by
        apply NestedSequent.add_left_cancel (Δ := B_chain)
        calc
          B_chain + Ξ_r = Ξ' + NestedSequent.box (C_in.fill X) := hrest
          _ = B_chain + Ξ' := by rw [hB_M, hbox]; ac_rfl
      rcases chain_box_shift F_inner Δs Δ_last (Context.box 0 C_in) X (X + Δ) hB_eq with
        ⟨hroot, _⟩ |
        ⟨Δ_out, h_out⟩ |
        ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY⟩ |
        ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY⟩
      · cases hroot
      · have h_out' : NestedSequent.box (C_in.fill (X + Δ)) + 0 =
            NestedSequent.box M_chain + Δ_out := by
          simpa [B_chain, hM_chain] using h_out
        rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨Γ, h0, _⟩
        · subst hΔout0
          have hconcl : C.fill (X + Δ) = C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) := by
            rw [hC₁, hC₂, hΞ', hΞr', hM_chain, hsub]
            congr 1; ac_rfl
          have hprem_id : C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
              C_r.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) := rfl
          obtain ⟨d₁_copy, hh₁, hr₁⟩ := ih C_r _ 0 hprem_id
          have hp0 : C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r + 0) =
              C_r.fill (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) := by
            rw [add_zero]
          exact ⟨castDeriv hconcl (mk C_r Δs Δ_last Ξ_r hlen (castDeriv hp0.symm d₁_copy)),
            by
              have h1 := hmk_h C_r Δs Δ_last Ξ_r hlen (castDeriv hp0.symm d₁_copy)
              simp only [height_castDeriv] at h1 ⊢; omega,
            by
              have h2 := hmk_r C_r Δs Δ_last Ξ_r hlen (castDeriv hp0.symm d₁_copy)
              simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
        · exfalso
          exact NestedSequent.box_ne_zero _ (NestedSequent.add_eq_zero_iff.mp h0.symm).1
      · let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A)) C_pre_sub)
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            C_pre.fill X := by
          simp only [C_pre, hC₁, hΞr', hpreX, Context.fill_compose, Context.fill_addOuter]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X Δ hprem
        let C_new := C_out.addInner (Δ_o + Ξ')
        have hp : C_pre.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs').fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last')) + 0) := by
          simp only [C_pre, C_new, hpreY, Context.fill_compose, Context.fill_addOuter,
            Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs').fill (NestedSequent.box Δ_last') + 0) := by
          have hinY' : NestedSequent.box (C_in.fill (X + Δ)) =
              (Context.chain Δs').fill (NestedSequent.box Δ_last') := by
            simpa using hinY
          simp only [C_new, hC₂, hΞ', hinY', Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (mk C_new Δs' Δ_last' 0 (by omega) (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h C_new Δs' Δ_last' 0 (by omega) (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r C_new Δs' Δ_last' 0 (by omega) (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
      · let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
            ((Context.chain Δs_pre).compose (Context.box 0 (.hole Γ₁_i))))
        let X_prem := X'_i + (Context.chain Δs_t).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            C_pre.fill X_prem := by
          simp only [C_pre, X_prem, hC₁, hΞr', hΔs_eq, hΔ_mid, fill_chain_append,
            Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_hole, zero_add]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X_prem Δ hprem
        let C_new := C_out.addInner (Δ_o + Ξ')
        let Δs_new := Δs_pre ++ ((Δ_mid + Δ) :: Δs_t)
        have hlen_new : Δs_new.length + k_off = n := by
          rw [← hlen, hΔs_eq]
          simp [Δs_new]
        have hp : C_pre.fill (X_prem + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs_new).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
          simp only [C_pre, C_new, Δs_new, X_prem, hΔ_mid, fill_chain_append,
            Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_hole, Context.fill_addInner, zero_add, add_zero]
          congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs_new).fill (NestedSequent.box Δ_last) + 0) := by
          have hinY' : NestedSequent.box (C_in.fill (X + Δ)) =
              (Context.chain Δs_pre).fill (NestedSequent.box (Γ₁_i + (X + Δ))) := by
            simpa using hinY
          simp only [C_new, Δs_new, hC₂, hΞ', hΔ_mid, fill_chain_append,
            Context.fill_chain_cons, Context.fill_addInner, add_zero]
          rw [hinY', hX_i]
          congr 1
          have hassoc : Γ₁_i + (X'_i +
              (Context.chain Δs_t).fill (NestedSequent.box Δ_last) + Δ) =
              Γ₁_i + X'_i + Δ + (Context.chain Δs_t).fill (NestedSequent.box Δ_last) := by ac_rfl
          rw [hassoc]; ac_rfl
        exact ⟨castDeriv hconcl
            (mk C_new Δs_new Δ_last 0 hlen_new (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h C_new Δs_new Δ_last 0 hlen_new (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r C_new Δs_new Δ_last 0 hlen_new (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
    · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_boxes_iff.mp hΞr
      have hΞ'_eq : Ξ' = B_chain + Ξ_r' := by
        apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_in.fill X))
        calc
          Ξ' + NestedSequent.box (C_in.fill X) = B_chain + Ξ_r := hrest.symm
          _ = B_chain + (NestedSequent.box (C_in.fill X) + Ξ_r') := by rw [hΞ_r']
          _ = (B_chain + Ξ_r') + NestedSequent.box (C_in.fill X) := by ac_rfl
      let C_pre := C_out.compose (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))
        (.box 0 C_in))
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          C_pre.fill X := by
        simp only [C_pre, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X Δ hprem
      let C_new := C_out.addInner (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill (X + Δ)))
      have hp : C_pre.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
        simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = C_new.fill
          (NestedSequent.singleton (.dia A) + B_chain + 0) := by
        simp only [C_new, hC₂, hΞ', hΞ'_eq, Context.fill_addInner, add_zero]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (mk C_new Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
        by
          have h1 := hmk_h C_new Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [height_castDeriv] at h1 ⊢; omega,
        by
          have h2 := hmk_r C_new Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        (C_out.addInner (Δ_o + Ξ)).fill (NestedSequent.box (C_in.fill
          (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r))) := by
      simp only [hC₁, Context.fill_addInner]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner (Δ_o + Ξ))
      (NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r))) Δ hprem
    let C_new := C_out.compose (.addOuter (Δ_o + Ξ + Δ) (.box 0 C_in))
    have hp : (C_out.addInner (Δ_o + Ξ)).fill (NestedSequent.box (C_in.fill
        (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)) + Δ) =
        C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) := by
      simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    have hconcl : C.fill (X + Δ) = C_new.fill
        (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
      simp only [C_new, hC₂, hX₂, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h C_new Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r C_new Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)).fill X := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih
      (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)) X Δ hprem
    have hp : (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)).fill (X + Δ) =
        (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) := by
      rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    have hconcl : C.fill (X + Δ) = (B_ctx.leftContext (X + Δ)).fill
        (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl
        (mk (B_ctx.leftContext (X + Δ)) Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h (B_ctx.leftContext (X + Δ)) Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r (B_ctx.leftContext (X + Δ)) Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩

/-- **Proposition 1 (Part 2)** (`prop:invadm`, `main.tex:295, 365-372`): weakening `wk` is height-
and cut-rank-preserving admissible in `nK + ◇_{k X}` (and in every `Deriv Krules F4rules b`). -/
theorem wk_admissible {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (h : ℕ) {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b Γ),
      d.height ≤ h →
      ∀ (C : Context Atm) (X Δ : NestedSequent Atm),
        Γ = C.fill X →
        ∃ d' : Deriv Krules F4rules b (C.fill (X + Δ)),
          d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank
  | _, _, .id C_id p Δ_id, _, C, X, Δ, hΓ => wk_id_step C_id p Δ_id C X Δ hΓ
  | 0, _, .or _ _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | 0, _, .and _ _ _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | 0, _, .box _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | 0, _, .dia _ _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | 0, _, .diak _ _ _ _ _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | 0, _, .dia4 _ _ _ _ _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | 0, _, .cut _ _ _ _ _ _, hd, _, _, _, _ => by simp [Deriv.height] at hd
  | h + 1, _, .or C_r A B Δ_r d₁, hd, C, X, Δ, hΓ => by
    simp only [Deriv.height] at hd ⊢
    exact wk_singleton_one_step (.or A B) (NestedSequent.singleton A + NestedSequent.singleton B)
      C_r Δ_r (fun C' X' Δ' h' ↦ wk_admissible h d₁ (by omega) C' X' Δ' h')
      (fun C_new Δ_new d_new ↦ .or C_new A B Δ_new d_new)
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) C X Δ hΓ
  | h + 1, _, .box C_r A Δ_r d₁, hd, C, X, Δ, hΓ => by
    simp only [Deriv.height] at hd ⊢
    exact wk_singleton_one_step (.box A) (NestedSequent.box (NestedSequent.singleton A))
      C_r Δ_r (fun C' X' Δ' h' ↦ wk_admissible h d₁ (by omega) C' X' Δ' h')
      (fun C_new Δ_new d_new ↦ .box C_new A Δ_new d_new)
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) C X Δ hΓ
  | h + 1, _, .and C_r A B Δ_r d₁ d₂, hd, C, X, Δ, hΓ => by
    simp only [Deriv.height] at hd
    have hd₁ : d₁.height ≤ h := by omega
    have hd₂ : d₂.height ≤ h := by omega
    rcases Context.overlap C_r C (NestedSequent.singleton (.and A B) + Δ_r) X hΓ with
      ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
      ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
      ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
      ⟨B_ctx, hB₁, hB₂⟩
    · have hmem : Formula.and A B ∈ Δ₂.formulas + X.formulas := by
        rw [← NestedSequent.formulas_add]
        exact mem_formulas_of_singleton_add hnode
      rcases Multiset.mem_add.mp hmem with hΔ₂ | hX
      · obtain ⟨Δ₂', hΔ₂'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₂
        have hrest : Δ₁ + Δ_r = Δ₂' + X := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.and A B))
          calc
            NestedSequent.singleton (.and A B) + (Δ₁ + Δ_r) =
                Δ₁ + (NestedSequent.singleton (.and A B) + Δ_r) := by ac_rfl
            _ = Δ₂ + X := hnode
            _ = (NestedSequent.singleton (.and A B) + Δ₂') + X := by rw [hΔ₂']
            _ = NestedSequent.singleton (.and A B) + (Δ₂' + X) := by ac_rfl
        have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
            (C₀.addInner (Δ₂' + NestedSequent.singleton A)).fill X := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton A + Δ_r) =
                (Δ₁ + Δ_r) + NestedSequent.singleton A := by ac_rfl
            _ = (Δ₂' + X) + NestedSequent.singleton A := by rw [hrest]
            _ = Δ₂' + NestedSequent.singleton A + X := by ac_rfl
        have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
            (C₀.addInner (Δ₂' + NestedSequent.singleton B)).fill X := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton B + Δ_r) =
                (Δ₁ + Δ_r) + NestedSequent.singleton B := by ac_rfl
            _ = (Δ₂' + X) + NestedSequent.singleton B := by rw [hrest]
            _ = Δ₂' + NestedSequent.singleton B + X := by ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ :=
          wk_admissible h d₁ hd₁ (C₀.addInner (Δ₂' + NestedSequent.singleton A)) X Δ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ :=
          wk_admissible h d₂ hd₂ (C₀.addInner (Δ₂' + NestedSequent.singleton B)) X Δ hprem₂
        have hp₁ : (C₀.addInner (Δ₂' + NestedSequent.singleton A)).fill (X + Δ) =
            (C₀.addInner (Δ₂' + X + Δ)).fill (NestedSequent.singleton A + 0) := by
          simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hp₂ : (C₀.addInner (Δ₂' + NestedSequent.singleton B)).fill (X + Δ) =
            (C₀.addInner (Δ₂' + X + Δ)).fill (NestedSequent.singleton B + 0) := by
          simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) =
            (C₀.addInner (Δ₂' + X + Δ)).fill (NestedSequent.singleton (.and A B) + 0) := by
          simp only [hC₂, hΔ₂', Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (.and (C₀.addInner (Δ₂' + X + Δ)) A B 0 (castDeriv hp₁.symm d₁')
              (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
      · obtain ⟨X', hX'⟩ := NestedSequent.mem_formulas_iff.mp hX
        have hrest : Δ₁ + Δ_r = Δ₂ + X' := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.and A B))
          calc
            NestedSequent.singleton (.and A B) + (Δ₁ + Δ_r) =
                Δ₁ + (NestedSequent.singleton (.and A B) + Δ_r) := by ac_rfl
            _ = Δ₂ + X := hnode
            _ = Δ₂ + (NestedSequent.singleton (.and A B) + X') := by rw [hX']
            _ = NestedSequent.singleton (.and A B) + (Δ₂ + X') := by ac_rfl
        have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
            (C₀.addInner (Δ₂ + NestedSequent.singleton A)).fill X' := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton A + Δ_r) =
                (Δ₁ + Δ_r) + NestedSequent.singleton A := by ac_rfl
            _ = (Δ₂ + X') + NestedSequent.singleton A := by rw [hrest]
            _ = Δ₂ + NestedSequent.singleton A + X' := by ac_rfl
        have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
            (C₀.addInner (Δ₂ + NestedSequent.singleton B)).fill X' := by
          rw [hC₁, Context.fill_addInner]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton B + Δ_r) =
                (Δ₁ + Δ_r) + NestedSequent.singleton B := by ac_rfl
            _ = (Δ₂ + X') + NestedSequent.singleton B := by rw [hrest]
            _ = Δ₂ + NestedSequent.singleton B + X' := by ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ :=
          wk_admissible h d₁ hd₁ (C₀.addInner (Δ₂ + NestedSequent.singleton A)) X' Δ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ :=
          wk_admissible h d₂ hd₂ (C₀.addInner (Δ₂ + NestedSequent.singleton B)) X' Δ hprem₂
        have hp₁ : (C₀.addInner (Δ₂ + NestedSequent.singleton A)).fill (X' + Δ) =
            (C₀.addInner (Δ₂ + X' + Δ)).fill (NestedSequent.singleton A + 0) := by
          simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hp₂ : (C₀.addInner (Δ₂ + NestedSequent.singleton B)).fill (X' + Δ) =
            (C₀.addInner (Δ₂ + X' + Δ)).fill (NestedSequent.singleton B + 0) := by
          simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) =
            (C₀.addInner (Δ₂ + X' + Δ)).fill (NestedSequent.singleton (.and A B) + 0) := by
          simp only [hC₂, hX', Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (.and (C₀.addInner (Δ₂ + X' + Δ)) A B 0 (castDeriv hp₁.symm d₁')
              (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
    · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add hX₁)
      have hΔr : Δ_r = Ξ' + NestedSequent.box (C_in.fill X) := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.and A B))
        calc
          NestedSequent.singleton (.and A B) + Δ_r = Ξ + NestedSequent.box (C_in.fill X) := hX₁
          _ = (NestedSequent.singleton (.and A B) + Ξ') + NestedSequent.box (C_in.fill X) := by
            rw [hΞ']
          _ = NestedSequent.singleton (.and A B) + (Ξ' + NestedSequent.box (C_in.fill X)) := by
            ac_rfl
      let C_pre₁ := C_out.compose (.addOuter (Δ_o + Ξ' + NestedSequent.singleton A) (.box 0 C_in))
      let C_pre₂ := C_out.compose (.addOuter (Δ_o + Ξ' + NestedSequent.singleton B) (.box 0 C_in))
      have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) = C_pre₁.fill X := by
        simp only [C_pre₁, hC₁, hΔr, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) = C_pre₂.fill X := by
        simp only [C_pre₂, hC₁, hΔr, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ C_pre₁ X Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ := wk_admissible h d₂ hd₂ C_pre₂ X Δ hprem₂
      let C_new := C_out.addInner (Δ_o + Ξ' + NestedSequent.box (C_in.fill (X + Δ)))
      have hp₁ : C_pre₁.fill (X + Δ) = C_new.fill (NestedSequent.singleton A + 0) := by
        simp only [C_pre₁, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      have hp₂ : C_pre₂.fill (X + Δ) = C_new.fill (NestedSequent.singleton B + 0) := by
        simp only [C_pre₂, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.and A B) + 0) := by
        simp only [C_new, hC₂, hΞ', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.and C_new A B 0 (castDeriv hp₁.symm d₁')
              (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩
    · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
          (C_out.addInner (Δ_o + Ξ)).fill
            (NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r))) := by
        simp only [hC₁, Context.fill_addInner]
      have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
          (C_out.addInner (Δ_o + Ξ)).fill
            (NestedSequent.box (C_in.fill (NestedSequent.singleton B + Δ_r))) := by
        simp only [hC₁, Context.fill_addInner]
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C_out.addInner (Δ_o + Ξ))
        (NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r))) Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ := wk_admissible h d₂ hd₂ (C_out.addInner (Δ_o + Ξ))
        (NestedSequent.box (C_in.fill (NestedSequent.singleton B + Δ_r))) Δ hprem₂
      let C_new := C_out.compose (.addOuter (Δ_o + Ξ + Δ) (.box 0 C_in))
      have hp₁ : (C_out.addInner (Δ_o + Ξ)).fill
          (NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r)) + Δ) =
          C_new.fill (NestedSequent.singleton A + Δ_r) := by
        simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hp₂ : (C_out.addInner (Δ_o + Ξ)).fill
          (NestedSequent.box (C_in.fill (NestedSequent.singleton B + Δ_r)) + Δ) =
          C_new.fill (NestedSequent.singleton B + Δ_r) := by
        simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.and A B) + Δ_r) := by
        simp only [C_new, hC₂, hX₂, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.and C_new A B Δ_r (castDeriv hp₁.symm d₁')
              (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩
    · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
          (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill X := by
        rw [hB₁, BiContext.fill_rightContext]
      have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
          (B_ctx.rightContext (NestedSequent.singleton B + Δ_r)).fill X := by
        rw [hB₁, BiContext.fill_rightContext]
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁
        (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)) X Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ := wk_admissible h d₂ hd₂
        (B_ctx.rightContext (NestedSequent.singleton B + Δ_r)) X Δ hprem₂
      have hp₁ : (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill (X + Δ) =
          (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton A + Δ_r) := by
        rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
      have hp₂ : (B_ctx.rightContext (NestedSequent.singleton B + Δ_r)).fill (X + Δ) =
          (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton B + Δ_r) := by
        rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
      have hconcl : C.fill (X + Δ) =
          (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton (.and A B) + Δ_r) := by
        rw [hB₂, BiContext.fill_leftContext]
      exact ⟨castDeriv hconcl
          (.and (B_ctx.leftContext (X + Δ)) A B Δ_r (castDeriv hp₁.symm d₁')
              (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩
  | h + 1, _, .dia C_r A Δ_r Ξ_r d₁, hd, C, X, Δ, hΓ => by
    change 1 + d₁.height ≤ h + 1 at hd
    have hd₁ : d₁.height ≤ h := by omega
    rcases Context.overlap C_r C
      (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) X hΓ with
      ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
      ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
      ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
      ⟨B_ctx, hB₁, hB₂⟩
    · have hnode' : Δ₁ + (NestedSequent.singleton (.dia A) +
          (NestedSequent.box Δ_r + Ξ_r)) = Δ₂ + X := by
        calc
          Δ₁ + (NestedSequent.singleton (.dia A) + (NestedSequent.box Δ_r + Ξ_r)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
          _ = Δ₂ + X := hnode
      have hmem : Formula.dia A ∈ Δ₂.formulas + X.formulas := by
        rw [← NestedSequent.formulas_add]
        exact mem_formulas_of_singleton_add hnode'
      rcases Multiset.mem_add.mp hmem with hΔ₂ | hX
      · obtain ⟨Δ₂', hΔ₂'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₂
        have hrest : Δ₁ + (NestedSequent.box Δ_r + Ξ_r) = Δ₂' + X := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
          calc
            NestedSequent.singleton (.dia A) + (Δ₁ + (NestedSequent.box Δ_r + Ξ_r)) =
                Δ₁ + (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
            _ = Δ₂ + X := hnode
            _ = (NestedSequent.singleton (.dia A) + Δ₂') + X := by rw [hΔ₂']
            _ = NestedSequent.singleton (.dia A) + (Δ₂' + X) := by ac_rfl
        have hm : Δ_r ∈ Δ₂'.boxes + X.boxes := by
          have hb := congrArg NestedSequent.boxes hrest
          simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
          have hmem' : Δ_r ∈ Δ₁.boxes + ({Δ_r} + Ξ_r.boxes) := by simp
          rwa [hb] at hmem'
        rcases Multiset.mem_add.mp hm with hΔ₂b | hXb
        · obtain ⟨Δ₂'', hΔ₂''⟩ := NestedSequent.mem_boxes_iff.mp hΔ₂b
          have hrest₂ : Δ₁ + Ξ_r = Δ₂'' + X := by
            apply NestedSequent.add_left_cancel (Δ := NestedSequent.box Δ_r)
            calc
              NestedSequent.box Δ_r + (Δ₁ + Ξ_r) = Δ₁ + (NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
              _ = Δ₂' + X := hrest
              _ = (NestedSequent.box Δ_r + Δ₂'') + X := by rw [hΔ₂'']
              _ = NestedSequent.box Δ_r + (Δ₂'' + X) := by ac_rfl
          let K_pre := Δ₂'' + NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r)
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
              (C₀.addInner K_pre).fill X := by
            rw [hC₁, Context.fill_addInner]; congr 1
            calc
              Δ₁ + (NestedSequent.singleton (.dia A) +
                  NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
                  (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by ac_rfl
              _ = (Δ₂'' + X) + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by rw [hrest₂]
              _ = K_pre + X := by simp only [K_pre]; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C₀.addInner K_pre) X Δ hprem
          have hp : (C₀.addInner K_pre).fill (X + Δ) =
              (C₀.addInner (Δ₂'' + X + Δ)).fill (NestedSequent.singleton (.dia A) +
                NestedSequent.box (NestedSequent.singleton A + Δ_r) + 0) := by
            simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
          have hconcl : C.fill (X + Δ) =
              (C₀.addInner (Δ₂'' + X + Δ)).fill
                (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + 0) := by
            simp only [hC₂, hΔ₂', hΔ₂'', Context.fill_addInner, add_zero]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
              (.dia (C₀.addInner (Δ₂'' + X + Δ)) A Δ_r 0 (castDeriv hp.symm d₁')),
            by simp; omega,
            by simpa using hr₁⟩
        · obtain ⟨X'', hX''⟩ := NestedSequent.mem_boxes_iff.mp hXb
          have hrest₂ : Δ₁ + Ξ_r = Δ₂' + X'' := by
            apply NestedSequent.add_left_cancel (Δ := NestedSequent.box Δ_r)
            calc
              NestedSequent.box Δ_r + (Δ₁ + Ξ_r) = Δ₁ + (NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
              _ = Δ₂' + X := hrest
              _ = Δ₂' + (NestedSequent.box Δ_r + X'') := by rw [hX'']
              _ = NestedSequent.box Δ_r + (Δ₂' + X'') := by ac_rfl
          let K_pre := Δ₂' + NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r)
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
              (C₀.addInner K_pre).fill X'' := by
            rw [hC₁, Context.fill_addInner]; congr 1
            calc
              Δ₁ + (NestedSequent.singleton (.dia A) +
                  NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
                  (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by ac_rfl
              _ = (Δ₂' + X'') + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by rw [hrest₂]
              _ = K_pre + X'' := by simp only [K_pre]; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C₀.addInner K_pre) X'' Δ hprem
          have hp : (C₀.addInner K_pre).fill (X'' + Δ) =
              (C₀.addInner (Δ₂' + X'' + Δ)).fill (NestedSequent.singleton (.dia A) +
                NestedSequent.box (NestedSequent.singleton A + Δ_r) + 0) := by
            simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
          have hconcl : C.fill (X + Δ) =
              (C₀.addInner (Δ₂' + X'' + Δ)).fill
                (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + 0) := by
            simp only [hC₂, hΔ₂', hX'', Context.fill_addInner, add_zero]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
              (.dia (C₀.addInner (Δ₂' + X'' + Δ)) A Δ_r 0 (castDeriv hp.symm d₁')),
            by simp; omega,
            by simpa using hr₁⟩
      · obtain ⟨X', hX'⟩ := NestedSequent.mem_formulas_iff.mp hX
        have hrest : Δ₁ + (NestedSequent.box Δ_r + Ξ_r) = Δ₂ + X' := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
          calc
            NestedSequent.singleton (.dia A) + (Δ₁ + (NestedSequent.box Δ_r + Ξ_r)) =
                Δ₁ + (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
            _ = Δ₂ + X := hnode
            _ = Δ₂ + (NestedSequent.singleton (.dia A) + X') := by rw [hX']
            _ = NestedSequent.singleton (.dia A) + (Δ₂ + X') := by ac_rfl
        have hm : Δ_r ∈ Δ₂.boxes + X'.boxes := by
          have hb := congrArg NestedSequent.boxes hrest
          simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
          have hmem' : Δ_r ∈ Δ₁.boxes + ({Δ_r} + Ξ_r.boxes) := by simp
          rwa [hb] at hmem'
        rcases Multiset.mem_add.mp hm with hΔ₂b | hXb
        · obtain ⟨Δ₂'', hΔ₂''⟩ := NestedSequent.mem_boxes_iff.mp hΔ₂b
          have hrest₂ : Δ₁ + Ξ_r = Δ₂'' + X' := by
            apply NestedSequent.add_left_cancel (Δ := NestedSequent.box Δ_r)
            calc
              NestedSequent.box Δ_r + (Δ₁ + Ξ_r) = Δ₁ + (NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
              _ = Δ₂ + X' := hrest
              _ = (NestedSequent.box Δ_r + Δ₂'') + X' := by rw [hΔ₂'']
              _ = NestedSequent.box Δ_r + (Δ₂'' + X') := by ac_rfl
          let K_pre := Δ₂'' + NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r)
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
              (C₀.addInner K_pre).fill X' := by
            rw [hC₁, Context.fill_addInner]; congr 1
            calc
              Δ₁ + (NestedSequent.singleton (.dia A) +
                  NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
                  (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by ac_rfl
              _ = (Δ₂'' + X') + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by rw [hrest₂]
              _ = K_pre + X' := by simp only [K_pre]; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C₀.addInner K_pre) X' Δ hprem
          have hp : (C₀.addInner K_pre).fill (X' + Δ) =
              (C₀.addInner (Δ₂'' + X' + Δ)).fill (NestedSequent.singleton (.dia A) +
                NestedSequent.box (NestedSequent.singleton A + Δ_r) + 0) := by
            simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
          have hconcl : C.fill (X + Δ) =
              (C₀.addInner (Δ₂'' + X' + Δ)).fill
                (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + 0) := by
            simp only [hC₂, hX', hΔ₂'', Context.fill_addInner, add_zero]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
              (.dia (C₀.addInner (Δ₂'' + X' + Δ)) A Δ_r 0 (castDeriv hp.symm d₁')),
            by simp; omega,
            by simpa using hr₁⟩
        · obtain ⟨X'', hX''⟩ := NestedSequent.mem_boxes_iff.mp hXb
          have hrest₂ : Δ₁ + Ξ_r = Δ₂ + X'' := by
            apply NestedSequent.add_left_cancel (Δ := NestedSequent.box Δ_r)
            calc
              NestedSequent.box Δ_r + (Δ₁ + Ξ_r) = Δ₁ + (NestedSequent.box Δ_r + Ξ_r) := by ac_rfl
              _ = Δ₂ + X' := hrest
              _ = Δ₂ + (NestedSequent.box Δ_r + X'') := by rw [hX'']
              _ = NestedSequent.box Δ_r + (Δ₂ + X'') := by ac_rfl
          let K_pre := Δ₂ + NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r)
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
              (C₀.addInner K_pre).fill X'' := by
            rw [hC₁, Context.fill_addInner]; congr 1
            calc
              Δ₁ + (NestedSequent.singleton (.dia A) +
                  NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
                  (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by ac_rfl
              _ = (Δ₂ + X'') + NestedSequent.singleton (.dia A) +
                    NestedSequent.box (NestedSequent.singleton A + Δ_r) := by rw [hrest₂]
              _ = K_pre + X'' := by simp only [K_pre]; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C₀.addInner K_pre) X'' Δ hprem
          have hp : (C₀.addInner K_pre).fill (X'' + Δ) =
              (C₀.addInner (Δ₂ + X'' + Δ)).fill (NestedSequent.singleton (.dia A) +
                NestedSequent.box (NestedSequent.singleton A + Δ_r) + 0) := by
            simp only [K_pre, Context.fill_addInner, add_zero]; congr 1; ac_rfl
          have hconcl : C.fill (X + Δ) =
              (C₀.addInner (Δ₂ + X'' + Δ)).fill
                (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + 0) := by
            simp only [hC₂, hX', hX'', Context.fill_addInner, add_zero]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
              (.dia (C₀.addInner (Δ₂ + X'' + Δ)) A Δ_r 0 (castDeriv hp.symm d₁')),
            by simp; omega,
            by simpa using hr₁⟩
    · have hX₁' : NestedSequent.singleton (.dia A) + (NestedSequent.box Δ_r + Ξ_r) =
          Ξ + NestedSequent.box (C_in.fill X) := by
        calc
          NestedSequent.singleton (.dia A) + (NestedSequent.box Δ_r + Ξ_r) =
              NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r := by ac_rfl
          _ = Ξ + NestedSequent.box (C_in.fill X) := hX₁
      obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add hX₁')
      have hrest : NestedSequent.box Δ_r + Ξ_r = Ξ' + NestedSequent.box (C_in.fill X) := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
        calc
          NestedSequent.singleton (.dia A) + (NestedSequent.box Δ_r + Ξ_r) =
              Ξ + NestedSequent.box (C_in.fill X) := hX₁'
          _ = (NestedSequent.singleton (.dia A) + Ξ') + NestedSequent.box (C_in.fill X) := by
            rw [hΞ']
          _ = NestedSequent.singleton (.dia A) + (Ξ' + NestedSequent.box (C_in.fill X)) := by
            ac_rfl
      have hm : C_in.fill X ∈ ({Δ_r} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
        have hb := congrArg NestedSequent.boxes hrest
        simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
        have hmem : C_in.fill X ∈ Ξ'.boxes + {C_in.fill X} := by simp
        rwa [← hb] at hmem
      rcases Multiset.mem_add.mp hm with hbox | hΞr
      · rw [Multiset.mem_singleton] at hbox
        have hΞr' : Ξ_r = Ξ' := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.box Δ_r)
          calc
            NestedSequent.box Δ_r + Ξ_r = Ξ' + NestedSequent.box (C_in.fill X) := hrest
            _ = NestedSequent.box Δ_r + Ξ' := by rw [hbox]; ac_rfl
        let C_pre := C_out.compose (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
          (.box 0 (C_in.addOuter (NestedSequent.singleton A))))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) = C_pre.fill X := by
          simp only [C_pre, hC₁, hΞr', ← hbox, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ C_pre X Δ hprem
        let C_new := C_out.addInner (Δ_o + Ξ')
        have hp : C_pre.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + C_in.fill (X + Δ)) + 0) := by
          simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (C_in.fill (X + Δ)) + 0) := by
          simp only [C_new, hC₂, hΞ', Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl (.dia C_new A (C_in.fill (X + Δ)) 0 (castDeriv hp.symm d₁')),
          by simp; omega,
          by simpa using hr₁⟩
      · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_boxes_iff.mp hΞr
        have hΞ'_eq : Ξ' = NestedSequent.box Δ_r + Ξ_r' := by
          apply NestedSequent.add_right_cancel (Δ := NestedSequent.box (C_in.fill X))
          calc
            Ξ' + NestedSequent.box (C_in.fill X) = NestedSequent.box Δ_r + Ξ_r := hrest.symm
            _ = NestedSequent.box Δ_r + (NestedSequent.box (C_in.fill X) + Ξ_r') := by
              rw [hΞ_r']
            _ = (NestedSequent.box Δ_r + Ξ_r') + NestedSequent.box (C_in.fill X) := by ac_rfl
        let C_pre := C_out.compose (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ_r)) (.box 0 C_in))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) = C_pre.fill X := by
          simp only [C_pre, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ C_pre X Δ hprem
        let C_new := C_out.addInner (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill (X + Δ)))
        have hp : C_pre.fill (X + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + 0) := by
          simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (X + Δ) = C_new.fill
            (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + 0) := by
          simp only [C_new, hC₂, hΞ', hΞ'_eq, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl (.dia C_new A Δ_r 0 (castDeriv hp.symm d₁')),
          by simp; omega,
          by simpa using hr₁⟩
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
          (C_out.addInner (Δ_o + Ξ)).fill (NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) +
              NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r))) := by
        simp only [hC₁, Context.fill_addInner]
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C_out.addInner (Δ_o + Ξ))
        (NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r))) Δ hprem
      let C_new := C_out.compose (.addOuter (Δ_o + Ξ + Δ) (.box 0 C_in))
      have hp : (C_out.addInner (Δ_o + Ξ)).fill (NestedSequent.box (C_in.fill
          (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r)) + Δ) =
          C_new.fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) := by
        simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = C_new.fill
          (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by
        simp only [C_new, hC₂, hX₂, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.dia C_new A Δ_r Ξ_r (castDeriv hp.symm d₁')),
        by simp; omega,
        by simpa using hr₁⟩
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) =
          (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r)).fill X := by
        rw [hB₁, BiContext.fill_rightContext]
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁
        (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r)) X Δ hprem
      have hp : (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
          NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r)).fill (X + Δ) =
          (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton (.dia A) +
            NestedSequent.box (NestedSequent.singleton A + Δ_r) + Ξ_r) := by
        rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
      have hconcl : C.fill (X + Δ) = (B_ctx.leftContext (X + Δ)).fill
          (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by
        rw [hB₂, BiContext.fill_leftContext]
      exact ⟨castDeriv hconcl (.dia (B_ctx.leftContext (X + Δ)) A Δ_r Ξ_r (castDeriv hp.symm d₁')),
        by simp; omega,
        by simpa using hr₁⟩
  | h + 1, _, .diak hn C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, X, Δ, hΓ => by
    change 1 + d₁.height ≤ h + 1 at hd
    exact wk_chain_dia_step (k_off := 1) A A C_r Δs Δ_last Ξ_r hlen
      (fun C' X' Δ' h' ↦ wk_admissible h d₁ (by omega) C' X' Δ' h')
      (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
        .diak hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
      (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C X Δ hΓ
  | h + 1, _, .dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, X, Δ, hΓ => by
    change 1 + d₁.height ≤ h + 1 at hd
    exact wk_chain_dia_step (k_off := 2) A (.dia A) C_r Δs Δ_last Ξ_r hlen
      (fun C' X' Δ' h' ↦ wk_admissible h d₁ (by omega) C' X' Δ' h')
      (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
        .dia4 hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
      (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C X Δ hΓ
  | h + 1, _, .cut C_r A Δ_r hbound d₁ d₂, hd, C, X, Δ, hΓ => by
    change 1 + max d₁.height d₂.height ≤ h + 1 at hd
    have hd₁ : d₁.height ≤ h := by omega
    have hd₂ : d₂.height ≤ h := by omega
    rcases Context.overlap C_r C Δ_r X hΓ with
      ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
      ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
      ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
      ⟨B_ctx, hB₁, hB₂⟩
    · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
          (C₀.addInner (Δ₂ + NestedSequent.singleton A)).fill X := by
        rw [hC₁, Context.fill_addInner]; congr 1
        calc
          Δ₁ + (NestedSequent.singleton A + Δ_r) =
              (Δ₁ + Δ_r) + NestedSequent.singleton A := by ac_rfl
          _ = (Δ₂ + X) + NestedSequent.singleton A := by rw [hnode]
          _ = Δ₂ + NestedSequent.singleton A + X := by ac_rfl
      have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
          (C₀.addInner (Δ₂ + NestedSequent.singleton A.neg)).fill X := by
        rw [hC₁, Context.fill_addInner]; congr 1
        calc
          Δ₁ + (NestedSequent.singleton A.neg + Δ_r) =
              (Δ₁ + Δ_r) + NestedSequent.singleton A.neg := by ac_rfl
          _ = (Δ₂ + X) + NestedSequent.singleton A.neg := by rw [hnode]
          _ = Δ₂ + NestedSequent.singleton A.neg + X := by ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ :=
        wk_admissible h d₁ hd₁ (C₀.addInner (Δ₂ + NestedSequent.singleton A)) X Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ :=
        wk_admissible h d₂ hd₂ (C₀.addInner (Δ₂ + NestedSequent.singleton A.neg)) X Δ hprem₂
      have hp₁ : (C₀.addInner (Δ₂ + NestedSequent.singleton A)).fill (X + Δ) =
          (C₀.addInner (Δ₂ + X + Δ)).fill (NestedSequent.singleton A + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hp₂ : (C₀.addInner (Δ₂ + NestedSequent.singleton A.neg)).fill (X + Δ) =
          (C₀.addInner (Δ₂ + X + Δ)).fill (NestedSequent.singleton A.neg + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = (C₀.addInner (Δ₂ + X + Δ)).fill 0 := by
        simp only [hC₂, Context.fill_addInner, add_zero]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl
          (.cut (C₀.addInner (Δ₂ + X + Δ)) A 0 hbound
            (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩
    · let C_pre₁ := C_out.compose
        (.addOuter (Δ_o + Ξ + NestedSequent.singleton A) (.box 0 C_in))
      let C_pre₂ := C_out.compose
        (.addOuter (Δ_o + Ξ + NestedSequent.singleton A.neg) (.box 0 C_in))
      have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) = C_pre₁.fill X := by
        simp only [C_pre₁, hC₁, hX₁, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) = C_pre₂.fill X := by
        simp only [C_pre₂, hC₁, hX₁, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ C_pre₁ X Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ := wk_admissible h d₂ hd₂ C_pre₂ X Δ hprem₂
      let C_new := C_out.addInner (Δ_o + Ξ + NestedSequent.box (C_in.fill (X + Δ)))
      have hp₁ : C_pre₁.fill (X + Δ) = C_new.fill (NestedSequent.singleton A + 0) := by
        simp only [C_pre₁, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      have hp₂ : C_pre₂.fill (X + Δ) = C_new.fill (NestedSequent.singleton A.neg + 0) := by
        simp only [C_pre₂, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = C_new.fill 0 := by
        simp only [C_new, hC₂, Context.fill_addInner, add_zero]
      exact ⟨castDeriv hconcl
          (.cut C_new A 0 hbound (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩
    · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
          (C_out.addInner (Δ_o + Ξ)).fill
            (NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r))) := by
        simp only [hC₁, Context.fill_addInner]
      have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
          (C_out.addInner (Δ_o + Ξ)).fill
            (NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ_r))) := by
        simp only [hC₁, Context.fill_addInner]
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁ (C_out.addInner (Δ_o + Ξ))
        (NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r))) Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ := wk_admissible h d₂ hd₂ (C_out.addInner (Δ_o + Ξ))
        (NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ_r))) Δ hprem₂
      let C_new := C_out.compose (.addOuter (Δ_o + Ξ + Δ) (.box 0 C_in))
      have hp₁ : (C_out.addInner (Δ_o + Ξ)).fill
          (NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r)) + Δ) =
          C_new.fill (NestedSequent.singleton A + Δ_r) := by
        simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hp₂ : (C_out.addInner (Δ_o + Ξ)).fill
          (NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ_r)) + Δ) =
          C_new.fill (NestedSequent.singleton A.neg + Δ_r) := by
        simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      have hconcl : C.fill (X + Δ) = C_new.fill Δ_r := by
        simp only [C_new, hC₂, hX₂, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl
          (.cut C_new A Δ_r hbound (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩
    · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
          (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill X := by
        rw [hB₁, BiContext.fill_rightContext]
      have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
          (B_ctx.rightContext (NestedSequent.singleton A.neg + Δ_r)).fill X := by
        rw [hB₁, BiContext.fill_rightContext]
      obtain ⟨d₁', hh₁, hr₁⟩ := wk_admissible h d₁ hd₁
        (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)) X Δ hprem₁
      obtain ⟨d₂', hh₂, hr₂⟩ := wk_admissible h d₂ hd₂
        (B_ctx.rightContext (NestedSequent.singleton A.neg + Δ_r)) X Δ hprem₂
      have hp₁ : (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill (X + Δ) =
          (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton A + Δ_r) := by
        rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
      have hp₂ : (B_ctx.rightContext (NestedSequent.singleton A.neg + Δ_r)).fill (X + Δ) =
          (B_ctx.leftContext (X + Δ)).fill (NestedSequent.singleton A.neg + Δ_r) := by
        rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
      have hconcl : C.fill (X + Δ) = (B_ctx.leftContext (X + Δ)).fill Δ_r := by
        rw [hB₂, BiContext.fill_leftContext]
      exact ⟨castDeriv hconcl
          (.cut (B_ctx.leftContext (X + Δ)) A Δ_r hbound
            (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
        by simp; omega,
        by simp; omega⟩

end Weakening

end

end Papers.arxiv_2406_09300
