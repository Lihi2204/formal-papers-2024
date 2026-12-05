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

public import Papers.arxiv_2406_09300.Weakening

/-!
# Height- and Cut-Rank-Preserving Inversion Admissibility

This module formalizes the inverse-rule admissibility components of **Proposition 1**
(`\label{prop:invadm}`, lines 260–451) of Sonia Marin and Paaras Padhiar, *"Nested Sequents for
Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`):

- Height- and cut-rank-preserving admissibility of the inverse rules `∨⁻¹`, `∧⁻¹₁`, `∧⁻¹₂`,
  `□⁻¹`, `◇⁻¹`, `◇⁻¹_{k j}`, `◇⁻¹_{4 j}`, and `cut⁻¹₁`/`cut⁻¹₂` (`or_inv_admissible`,
  `and_inv_left_admissible`, `and_inv_right_admissible`, `box_inv_admissible`,
  `dia_inv_admissible`, `diak_inv_admissible`, `dia4_inv_admissible`,
  `cut_inv_left_admissible`, `cut_inv_right_admissible`).

## Main declarations

- `or_inv_admissible`, `and_inv_left_admissible`, `and_inv_right_admissible`,
  `box_inv_admissible`, `dia_inv_admissible`, `diak_inv_admissible`, `dia4_inv_admissible`,
  `cut_inv_left_admissible`, `cut_inv_right_admissible`.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, lines 260–451):
  - Figures 3–4 (lines 260–289): inverse rules for `nK`.
  - Proposition 1 (`\label{prop:invadm}`, lines 291–451): inverse-rule admissibility.
-/

namespace Papers.arxiv_2406_09300

universe u

@[expose] public section

section InversionAndContraction

variable {Atm : Type u}

private theorem mem_formulas_of_box_add' {F : Formula Atm} {Δ₁ Ξ X : NestedSequent Atm}
    {C_in : Context Atm}
    (h : NestedSequent.singleton F + Δ₁ = Ξ + NestedSequent.box (C_in.fill X)) :
    F ∈ Ξ.formulas := by
  have hf := congrArg NestedSequent.formulas h
  simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
    NestedSequent.formulas_box, add_zero] at hf
  rw [← hf]
  simp

private theorem mem_boxes_of_singleton_add_box {G : Formula Atm} {Δ_r Ξ M : NestedSequent Atm}
    (h : NestedSequent.singleton G + Δ_r = Ξ + NestedSequent.box M) :
    M ∈ Δ_r.boxes := by
  have hb := congrArg NestedSequent.boxes h
  simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, zero_add,
    NestedSequent.boxes_box] at hb
  have hmem : M ∈ Ξ.boxes + {M} := by simp
  rwa [← hb] at hmem

private theorem mem_boxes_of_pair_add_box {A B : Formula Atm} {Δ_r Ξ M : NestedSequent Atm}
    (h : NestedSequent.singleton A + NestedSequent.singleton B + Δ_r = Ξ + NestedSequent.box M) :
    M ∈ Δ_r.boxes := by
  have hb := congrArg NestedSequent.boxes h
  simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, zero_add,
    NestedSequent.boxes_box] at hb
  have hmem : M ∈ Ξ.boxes + {M} := by simp
  rwa [← hb] at hmem

private theorem inv_id_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (F : Formula Atm) (hF_not_lit : ∀ p : Atm, F ≠ .var p ∧ F ≠ .negVar p)
    (Y : NestedSequent Atm)
    (C_id : Context Atm) (p : Atm) (Δ_id : NestedSequent Atm)
    (C : Context Atm) (Δ : NestedSequent Atm)
    (hΓ : C_id.fill (NestedSequent.singleton (.var p) +
      NestedSequent.singleton (.negVar p) + Δ_id) =
      C.fill (NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)), d'.height ≤ 0 ∧ d'.cutRank ≤ 0 := by
  rcases Context.overlap C_id C
    (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id)
    (NestedSequent.singleton F + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, _, hB₂⟩
  · have hmem : F ∈ Δ₁.formulas + Δ_id.formulas := by
      have hf := congrArg NestedSequent.formulas hnode
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
      have hm : F ∈ Δ₂.formulas + ({F} + Δ.formulas) := by simp
      rw [← hf] at hm
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
      rcases hm with h1 | ((rfl | rfl) | h2)
      · exact Multiset.mem_add.mpr (Or.inl h1)
      · exact False.elim ((hF_not_lit p).1 rfl)
      · exact False.elim ((hF_not_lit p).2 rfl)
      · exact Multiset.mem_add.mpr (Or.inr h2)
    rcases Multiset.mem_add.mp hmem with hΔ₁ | hΔid
    · obtain ⟨Δ₁', hΔ₁'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₁
      have hrest : Δ₁' + (NestedSequent.singleton (.var p) +
          NestedSequent.singleton (.negVar p) + Δ_id) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
        calc
          NestedSequent.singleton F + (Δ₁' + (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.negVar p) + Δ_id)) =
              Δ₁ + (NestedSequent.singleton (.var p) +
                NestedSequent.singleton (.negVar p) + Δ_id) := by
            rw [hΔ₁']; ac_rfl
          _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
          _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
      have hconcl : C.fill (Y + Δ) = (C₀.addInner (Δ₁' + Y)).fill
          (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id) := by
        rw [hC₂, Context.fill_addInner]
        congr 1
        calc
          Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
          _ = (Δ₁' + (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.negVar p) + Δ_id)) + Y := by rw [← hrest]
          _ = Δ₁' + Y + (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.negVar p) + Δ_id) := by ac_rfl
      exact ⟨castDeriv hconcl (.id (C₀.addInner (Δ₁' + Y)) p Δ_id), by simp, by simp⟩
    · obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_formulas_iff.mp hΔid
      have hrest : Δ₁ + (NestedSequent.singleton (.var p) +
          NestedSequent.singleton (.negVar p) + Δ_id') = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
        calc
          NestedSequent.singleton F + (Δ₁ + (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.negVar p) + Δ_id')) =
              Δ₁ + (NestedSequent.singleton (.var p) +
                NestedSequent.singleton (.negVar p) + Δ_id) := by
            rw [hΔ_id']; ac_rfl
          _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
          _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
      have hconcl : C.fill (Y + Δ) = C_id.fill
          (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) +
            (Δ_id' + Y)) := by
        rw [hC₂, hC₁]
        congr 1
        calc
          Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
          _ = (Δ₁ + (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.negVar p) + Δ_id')) + Y := by rw [← hrest]
          _ = Δ₁ + (NestedSequent.singleton (.var p) +
              NestedSequent.singleton (.negVar p) + (Δ_id' + Y)) := by ac_rfl
      exact ⟨castDeriv hconcl (.id C_id p (Δ_id' + Y)), by simp, by simp⟩
  · have hm : C_in.fill (NestedSequent.singleton F + Δ) ∈ Δ_id.boxes :=
      mem_boxes_of_pair_add_box hX₁
    obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ =
        NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id' := by
      apply NestedSequent.add_right_cancel
        (Δ := NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))
      calc
        Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) =
            NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id :=
          hX₁.symm
        _ = NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) +
            (NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) + Δ_id') := by
          rw [hΔ_id']
        _ = (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id') +
            NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := by ac_rfl
    have hconcl : C.fill (Y + Δ) =
        C_id.fill (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) +
          (Δ_id' + NestedSequent.box (C_in.fill (Y + Δ)))) := by
      rw [hC₂, hC₁, hΞ]
      congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_id p (Δ_id' + NestedSequent.box (C_in.fill (Y + Δ)))),
      by simp, by simp⟩
  · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add' hX₂)
    have hΔ : Δ = Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton (.var p) +
        NestedSequent.singleton (.negVar p) + Δ_id)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
      calc
        NestedSequent.singleton F + Δ = Ξ + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id)) :=
          hX₂
        _ = (NestedSequent.singleton F + Ξ') + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id)) := by
          rw [hΞ']
        _ = NestedSequent.singleton F + (Ξ' + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id))) := by
          ac_rfl
    let C_new := C_out.compose (.addOuter (Δ_o + Ξ' + Y) (Context.box 0 C_in))
    have hconcl : C.fill (Y + Δ) = C_new.fill
        (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id) := by
      simp only [C_new, hC₂, hΔ, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]
      congr 1; ac_rfl
    exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp, by simp⟩
  · have hconcl : C.fill (Y + Δ) = (B_ctx.leftContext (Y + Δ)).fill
        (NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p) + Δ_id) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (.id (B_ctx.leftContext (Y + Δ)) p Δ_id), by simp, by simp⟩

private theorem inv_singleton_one_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (F : Formula Atm) (Y : NestedSequent Atm)
    (G : Formula Atm) (K_prem : NestedSequent Atm)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {h_ih : ℕ} {r_ih : ℕ}
    (ih : ∀ (C' : Context Atm) (Δ' : NestedSequent Atm),
      C_r.fill (K_prem + Δ_r) = C'.fill (NestedSequent.singleton F + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (Y + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r_ih)
    (mk_principal : ∀ (C' : Context Atm) (Δ' : NestedSequent Atm),
      G = F →
      C_r.fill (Y + Δ_r) = C'.fill (Y + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (Y + Δ')),
        d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules F4rules b (C_new.fill (K_prem + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (NestedSequent.singleton G + Δ_new)))
    (hmk_h : ∀ C_new Δ_new d_new, (mk C_new Δ_new d_new).height ≤ 1 + d_new.height)
    (hmk_r : ∀ C_new Δ_new d_new, (mk C_new Δ_new d_new).cutRank ≤ d_new.cutRank)
    (C : Context Atm) (Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton G + Δ_r) = C.fill (NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
  rcases Context.overlap C_r C
    (NestedSequent.singleton G + Δ_r) (NestedSequent.singleton F + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · have hnode' : NestedSequent.singleton G + (Δ₁ + Δ_r) =
        NestedSequent.singleton F + (Δ₂ + Δ) := by
      calc
        NestedSequent.singleton G + (Δ₁ + Δ_r) =
            Δ₁ + (NestedSequent.singleton G + Δ_r) := by ac_rfl
        _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
        _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
    rcases NestedSequent.singleton_add_eq_singleton_add hnode' with
      ⟨rfl, hrest⟩ | ⟨Γ_mid, hleft, hright⟩
    · have hp : C_r.fill (Y + Δ_r) = C.fill (Y + Δ) := by
        rw [hC₁, hC₂]
        congr 1
        calc
          Δ₁ + (Y + Δ_r) = (Δ₁ + Δ_r) + Y := by ac_rfl
          _ = (Δ₂ + Δ) + Y := by rw [hrest]
          _ = Δ₂ + (Y + Δ) := by ac_rfl
      exact mk_principal C Δ rfl hp
    · have hmem : F ∈ Δ₁.formulas + Δ_r.formulas := by
        have hf := congrArg NestedSequent.formulas hleft
        simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
        have hm : F ∈ ({F} + Γ_mid.formulas : Multiset (Formula Atm)) := by simp
        rwa [← hf] at hm
      rcases Multiset.mem_add.mp hmem with hΔ₁ | hΔr
      · obtain ⟨Δ₁', hΔ₁'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₁
        have hΓ_mid : Γ_mid = Δ₁' + Δ_r := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
          calc
            NestedSequent.singleton F + Γ_mid = Δ₁ + Δ_r := hleft.symm
            _ = NestedSequent.singleton F + (Δ₁' + Δ_r) := by rw [hΔ₁']; ac_rfl
        have hprem : C_r.fill (K_prem + Δ_r) = (C₀.addInner Δ₁').fill
            (NestedSequent.singleton F + (K_prem + Δ_r)) := by
          rw [hC₁, hΔ₁', Context.fill_addInner]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner Δ₁') (K_prem + Δ_r) hprem
        have hp : (C₀.addInner Δ₁').fill (Y + (K_prem + Δ_r)) =
            (C₀.addInner (Y + Γ_mid)).fill (K_prem + 0) := by
          simp only [Context.fill_addInner, hΓ_mid, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) =
            (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton G + 0) := by
          simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
          calc
            Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
            _ = (NestedSequent.singleton G + Γ_mid) + Y := by rw [hright]
            _ = Y + Γ_mid + (NestedSequent.singleton G + 0) := by simp only [add_zero]; ac_rfl
        exact ⟨castDeriv hconcl (mk (C₀.addInner (Y + Γ_mid)) 0 (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h (C₀.addInner (Y + Γ_mid)) 0 (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r (C₀.addInner (Y + Γ_mid)) 0 (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
      · obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_formulas_iff.mp hΔr
        have hΓ_mid : Γ_mid = Δ₁ + Δ_r' := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
          calc
            NestedSequent.singleton F + Γ_mid = Δ₁ + Δ_r := hleft.symm
            _ = NestedSequent.singleton F + (Δ₁ + Δ_r') := by rw [hΔ_r']; ac_rfl
        have hprem : C_r.fill (K_prem + Δ_r) = (C₀.addInner Δ₁).fill
            (NestedSequent.singleton F + (K_prem + Δ_r')) := by
          rw [hC₁, hΔ_r', Context.fill_addInner]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner Δ₁) (K_prem + Δ_r') hprem
        have hp : (C₀.addInner Δ₁).fill (Y + (K_prem + Δ_r')) =
            (C₀.addInner (Y + Γ_mid)).fill (K_prem + 0) := by
          simp only [Context.fill_addInner, hΓ_mid, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) =
            (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton G + 0) := by
          simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
          calc
            Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
            _ = (NestedSequent.singleton G + Γ_mid) + Y := by rw [hright]
            _ = Y + Γ_mid + (NestedSequent.singleton G + 0) := by simp only [add_zero]; ac_rfl
        exact ⟨castDeriv hconcl (mk (C₀.addInner (Y + Γ_mid)) 0 (castDeriv hp.symm d₁')),
          by
            have h1 := hmk_h (C₀.addInner (Y + Γ_mid)) 0 (castDeriv hp.symm d₁')
            simp only [height_castDeriv] at h1 ⊢; omega,
          by
            have h2 := hmk_r (C₀.addInner (Y + Γ_mid)) 0 (castDeriv hp.symm d₁')
            simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hm : C_in.fill (NestedSequent.singleton F + Δ) ∈ Δ_r.boxes :=
      mem_boxes_of_singleton_add_box hX₁
    obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = NestedSequent.singleton G + Δ_r' := by
      apply NestedSequent.add_right_cancel
        (Δ := NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))
      calc
        Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) =
            NestedSequent.singleton G + Δ_r := hX₁.symm
        _ = NestedSequent.singleton G +
            (NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) + Δ_r') := by
          rw [hΔ_r']
        _ = (NestedSequent.singleton G + Δ_r') +
            NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := by ac_rfl
    let C_pre := C_out.compose (.addOuter (Δ_o + Δ_r' + K_prem) (Context.box 0 C_in))
    have hprem : C_r.fill (K_prem + Δ_r) = C_pre.fill (NestedSequent.singleton F + Δ) := by
      simp only [C_pre, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre Δ hprem
    let C_new := C_out.addInner (Δ_o + Δ_r' + NestedSequent.box (C_in.fill (Y + Δ)))
    have hp : C_pre.fill (Y + Δ) = C_new.fill (K_prem + 0) := by
      simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton G + 0) := by
      simp only [C_new, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new 0 (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h C_new 0 (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r C_new 0 (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add' hX₂)
    have hΔ : Δ = Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton G + Δ_r)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
      calc
        NestedSequent.singleton F + Δ =
            Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton G + Δ_r)) := hX₂
        _ = (NestedSequent.singleton F + Ξ') +
            NestedSequent.box (C_in.fill (NestedSequent.singleton G + Δ_r)) := by rw [hΞ']
        _ = NestedSequent.singleton F +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton G + Δ_r))) := by ac_rfl
    have hprem : C_r.fill (K_prem + Δ_r) = (C_out.addInner Δ_o).fill
        (NestedSequent.singleton F + (Ξ' + NestedSequent.box (C_in.fill (K_prem + Δ_r)))) := by
      simp only [hC₁, hΞ', Context.fill_addInner]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ :=
      ih (C_out.addInner Δ_o) (Ξ' + NestedSequent.box (C_in.fill (K_prem + Δ_r))) hprem
    let C_new := C_out.compose (.addOuter (Δ_o + Ξ' + Y) (Context.box 0 C_in))
    have hp : (C_out.addInner Δ_o).fill
        (Y + (Ξ' + NestedSequent.box (C_in.fill (K_prem + Δ_r)))) =
        C_new.fill (K_prem + Δ_r) := by
      simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton G + Δ_r) := by
      simp only [C_new, hC₂, hΔ, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl (mk C_new Δ_r (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h C_new Δ_r (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r C_new Δ_r (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hprem : C_r.fill (K_prem + Δ_r) =
        (B_ctx.rightContext (K_prem + Δ_r)).fill (NestedSequent.singleton F + Δ) := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih (B_ctx.rightContext (K_prem + Δ_r)) Δ hprem
    have hp : (B_ctx.rightContext (K_prem + Δ_r)).fill (Y + Δ) =
        (B_ctx.leftContext (Y + Δ)).fill (K_prem + Δ_r) := by
      rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    have hconcl : C.fill (Y + Δ) =
        (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton G + Δ_r) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (mk (B_ctx.leftContext (Y + Δ)) Δ_r (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h (B_ctx.leftContext (Y + Δ)) Δ_r (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r (B_ctx.leftContext (Y + Δ)) Δ_r (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩

private theorem inv_chain_dia_step {Krules F4rules : Set ℕ} {b : Option ℕ} {n k_off : ℕ}
    (F : Formula Atm) (hF_not_dia : ∀ A : Formula Atm, F ≠ .dia A) (Y : NestedSequent Atm)
    (A F_inner : Formula Atm) (C_r : Context Atm) (Δs : List (NestedSequent Atm))
    (Δ_last Ξ_r : NestedSequent Atm) (hlen : Δs.length + k_off = n)
    {h_ih : ℕ} {r_ih : ℕ}
    (d_orig : Deriv Krules F4rules b (C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r)))
    (hd_orig_h : d_orig.height ≤ 1 + h_ih) (hd_orig_r : d_orig.cutRank ≤ r_ih)
    (ih : ∀ (C' : Context Atm) (Δ' : NestedSequent Atm),
      C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        C'.fill (NestedSequent.singleton F + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (Y + Δ')),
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
    (C : Context Atm) (Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
      C.fill (NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
  let B_chain := (Context.chain Δs).fill (NestedSequent.box Δ_last)
  obtain ⟨M_chain, hM_chain⟩ := chain_box_eq Δs Δ_last
  have hB_M : B_chain = NestedSequent.box M_chain := hM_chain
  rcases Context.overlap C_r C
    (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) (NestedSequent.singleton F + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · have hmem : F ∈ Δ₁.formulas + Ξ_r.formulas := by
      have hf := congrArg NestedSequent.formulas hnode
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton, hB_M,
        NestedSequent.formulas_box, add_zero] at hf
      have hm : F ∈ Δ₂.formulas + ({F} + Δ.formulas) := by simp
      rw [← hf] at hm
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
      rcases hm with h1 | (rfl | h2)
      · exact Multiset.mem_add.mpr (Or.inl h1)
      · exact False.elim (hF_not_dia A rfl)
      · exact Multiset.mem_add.mpr (Or.inr h2)
    rcases Multiset.mem_add.mp hmem with hΔ₁ | hΞr
    · obtain ⟨Δ₁', hΔ₁'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₁
      have hrest : Δ₁' + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
        calc
          NestedSequent.singleton F +
              (Δ₁' + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by rw [hΔ₁']; ac_rfl
          _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
          _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C₀.addInner Δ₁').fill (NestedSequent.singleton F +
            (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)) := by
        rw [hC₁, hΔ₁', Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner Δ₁') _ hprem
      have hp : (C₀.addInner Δ₁').fill (Y + (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)) =
          (C₀.addInner (Δ₁' + Y + Ξ_r)).fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (Y + Δ) = (C₀.addInner (Δ₁' + Y + Ξ_r)).fill
          (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill (NestedSequent.box Δ_last) + 0) := by
        simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
          _ = (Δ₁' + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)) + Y := by rw [← hrest]
          _ = Δ₁' + Y + Ξ_r + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last)) := by dsimp only [B_chain]; ac_rfl
      exact ⟨castDeriv hconcl
          (mk (C₀.addInner (Δ₁' + Y + Ξ_r)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
        by
          have h1 := hmk_h (C₀.addInner (Δ₁' + Y + Ξ_r)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [height_castDeriv] at h1 ⊢; omega,
        by
          have h2 := hmk_r (C₀.addInner (Δ₁' + Y + Ξ_r)) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
    · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_formulas_iff.mp hΞr
      have hrest : Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r') = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
        calc
          NestedSequent.singleton F +
              (Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r')) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by rw [hΞ_r']; ac_rfl
          _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
          _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C₀.addInner Δ₁).fill (NestedSequent.singleton F +
            (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r')) := by
        rw [hC₁, hΞ_r', Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C₀.addInner Δ₁) _ hprem
      have hp : (C₀.addInner Δ₁).fill (Y + (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r')) =
          (C₀.addInner (Δ₁ + Y + Ξ_r')).fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
        simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (Y + Δ) = (C₀.addInner (Δ₁ + Y + Ξ_r')).fill
          (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill (NestedSequent.box Δ_last) + 0) := by
        simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
        calc
          Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
          _ = (Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r')) + Y := by rw [← hrest]
          _ = Δ₁ + Y + Ξ_r' + (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last)) := by dsimp only [B_chain]; ac_rfl
      exact ⟨castDeriv hconcl
          (mk (C₀.addInner (Δ₁ + Y + Ξ_r')) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
        by
          have h1 := hmk_h (C₀.addInner (Δ₁ + Y + Ξ_r')) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [height_castDeriv] at h1 ⊢; omega,
        by
          have h2 := hmk_r (C₀.addInner (Δ₁ + Y + Ξ_r')) Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · have hX₁' : NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
        Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := by
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            NestedSequent.singleton (.dia A) + B_chain + Ξ_r := by ac_rfl
        _ = Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := hX₁
    obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add' hX₁')
    have hrest : B_chain + Ξ_r = Ξ' +
        NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := hX₁'
        _ = NestedSequent.singleton (.dia A) +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ))) := by
          rw [hΞ']; ac_rfl
    have hm : C_in.fill (NestedSequent.singleton F + Δ) ∈
        ({M_chain} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hrest
      simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
      have hmem : C_in.fill (NestedSequent.singleton F + Δ) ∈
          Ξ'.boxes + {C_in.fill (NestedSequent.singleton F + Δ)} := by simp
      rwa [← hb] at hmem
    rcases Multiset.mem_add.mp hm with hbox | hΞr
    · rw [Multiset.mem_singleton] at hbox
      have hB_eq : B_chain = (Context.box 0 C_in).fill (NestedSequent.singleton F + Δ) := by
        simp only [Context.fill_box, zero_add]
        rw [hB_M, hbox]
      have hΞr' : Ξ_r = Ξ' := by
        apply NestedSequent.add_left_cancel (Δ := B_chain)
        calc
          B_chain + Ξ_r =
              Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := hrest
          _ = B_chain + Ξ' := by rw [hB_M, hbox]; ac_rfl
      rcases chain_box_shift F_inner Δs Δ_last (Context.box 0 C_in)
        (NestedSequent.singleton F + Δ) (Y + Δ) hB_eq with
        ⟨hroot, _⟩ |
        ⟨Δ_out, h_out⟩ |
        ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY⟩ |
        ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY⟩
      · cases hroot
      · have h_out' : NestedSequent.box (C_in.fill (Y + Δ)) + 0 =
            NestedSequent.box M_chain + Δ_out := by
          simpa [B_chain, hM_chain] using h_out
        rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨Γ, h0, _⟩
        · subst hΔout0
          have hconcl : C.fill (Y + Δ) = C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) := by
            rw [hC₁, hC₂, hΞ', hΞr', hM_chain, hsub]
            congr 1; ac_rfl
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
            C_pre.fill (NestedSequent.singleton F + Δ) := by
          simp only [C_pre, hC₁, hΞr', hpreX, Context.fill_compose, Context.fill_addOuter]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre Δ hprem
        let C_new := C_out.addInner (Δ_o + Ξ')
        have hp : C_pre.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs').fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last')) + 0) := by
          simp only [C_pre, C_new, hpreY, Context.fill_compose, Context.fill_addOuter,
            Context.fill_addInner, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs').fill (NestedSequent.box Δ_last') + 0) := by
          have hinY' : NestedSequent.box (C_in.fill (Y + Δ)) =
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
      · obtain ⟨M_t, hM_t⟩ := chain_box_eq Δs_t Δ_last
        have hF_Xi : F ∈ X'_i.formulas := by
          have hf := congrArg NestedSequent.formulas hX_i
          simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton, hM_t,
            NestedSequent.formulas_box, add_zero] at hf
          have hm : F ∈ ({F} + Δ.formulas : Multiset (Formula Atm)) := by simp
          rwa [hf] at hm
        obtain ⟨X''_i, hX''_i⟩ := NestedSequent.mem_formulas_iff.mp hF_Xi
        have hΔ_eq : Δ = X''_i + (Context.chain Δs_t).fill (NestedSequent.box Δ_last) := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
          calc
            NestedSequent.singleton F + Δ =
                X'_i + (Context.chain Δs_t).fill (NestedSequent.box Δ_last) := hX_i
            _ = NestedSequent.singleton F +
                (X''_i + (Context.chain Δs_t).fill (NestedSequent.box Δ_last)) := by
              rw [hX''_i]; ac_rfl
        let C_pre := C_out.compose
          (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
            ((Context.chain Δs_pre).compose (Context.box 0 (.hole Γ₁_i))))
        let X_prem := X''_i + (Context.chain Δs_t).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            C_pre.fill (NestedSequent.singleton F + X_prem) := by
          simp only [C_pre, X_prem, hC₁, hΞr', hΔs_eq, hΔ_mid, hX''_i, fill_chain_append,
            Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_hole, zero_add]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X_prem hprem
        let C_new := C_out.addInner (Δ_o + Ξ')
        let Δs_new := Δs_pre ++ ((Γ₁_i + X''_i + Y) :: Δs_t)
        have hlen_new : Δs_new.length + k_off = n := by
          rw [← hlen, hΔs_eq]
          simp [Δs_new]
        have hp : C_pre.fill (Y + X_prem) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs_new).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
          simp only [C_pre, C_new, Δs_new, X_prem, fill_chain_append,
            Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_hole, Context.fill_addInner, zero_add, add_zero]
          congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs_new).fill (NestedSequent.box Δ_last) + 0) := by
          have hinY' : NestedSequent.box (C_in.fill (Y + Δ)) =
              (Context.chain Δs_pre).fill (NestedSequent.box (Γ₁_i + (Y + Δ))) := by
            simpa using hinY
          simp only [C_new, Δs_new, hC₂, hΞ', fill_chain_append,
            Context.fill_chain_cons, Context.fill_addInner, add_zero]
          rw [hinY', hΔ_eq]
          congr 1; ac_rfl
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
        apply NestedSequent.add_right_cancel
          (Δ := NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))
        calc
          Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) =
              B_chain + Ξ_r := hrest.symm
          _ = B_chain +
              (NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) + Ξ_r') := by
            rw [hΞ_r']
          _ = (B_chain + Ξ_r') +
              NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := by ac_rfl
      let C_pre := C_out.compose
        (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))
          (Context.box 0 C_in))
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          C_pre.fill (NestedSequent.singleton F + Δ) := by
        simp only [C_pre, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre Δ hprem
      let C_new := C_out.addInner (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill (Y + Δ)))
      have hp : C_pre.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + 0) := by
        simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box Δ_last) + 0) := by
        simp only [C_new, hC₂, hΞ', hΞ'_eq, B_chain, Context.fill_addInner, add_zero]
        congr 1; ac_rfl
      exact ⟨castDeriv hconcl (mk C_new Δs Δ_last 0 hlen (castDeriv hp.symm d₁')),
        by
          have h1 := hmk_h C_new Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [height_castDeriv] at h1 ⊢; omega,
        by
          have h2 := hmk_r C_new Δs Δ_last 0 hlen (castDeriv hp.symm d₁')
          simp only [cutRank_castDeriv] at h2 ⊢; omega⟩
  · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add' hX₂)
    have hΔ : Δ = Ξ' + NestedSequent.box (C_in.fill
        (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
      calc
        NestedSequent.singleton F + Δ = Ξ + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)) := hX₂
        _ = (NestedSequent.singleton F + Ξ') + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)) := by rw [hΞ']
        _ = NestedSequent.singleton F + (Ξ' + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) + B_chain + Ξ_r))) := by ac_rfl
    have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        (C_out.addInner Δ_o).fill (NestedSequent.singleton F + (Ξ' +
          NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)))) := by
      simp only [hC₁, hΞ', Context.fill_addInner]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner Δ_o) _ hprem
    let C_new := C_out.compose (.addOuter (Δ_o + Ξ' + Y) (Context.box 0 C_in))
    have hp : (C_out.addInner Δ_o).fill (Y + (Ξ' +
        NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)))) =
        C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) := by
      simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) := by
      simp only [C_new, hC₂, hΔ, B_chain, Context.fill_compose, Context.fill_addOuter,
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
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)).fill
          (NestedSequent.singleton F + Δ) := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih _ Δ hprem
    have hp : (B_ctx.rightContext (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)).fill (Y + Δ) =
        (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) := by
      rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    have hconcl : C.fill (Y + Δ) = (B_ctx.leftContext (Y + Δ)).fill
        (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl
        (mk (B_ctx.leftContext (Y + Δ)) Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')),
      by
        have h1 := hmk_h (B_ctx.leftContext (Y + Δ)) Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')
        simp only [height_castDeriv] at h1 ⊢; omega,
      by
        have h2 := hmk_r (B_ctx.leftContext (Y + Δ)) Δs Δ_last Ξ_r hlen (castDeriv hp.symm d₁')
        simp only [cutRank_castDeriv] at h2 ⊢; omega⟩

private theorem inv_singleton_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    (F : Formula Atm) (Y : NestedSequent Atm)
    (hF_not_lit : ∀ p : Atm, F ≠ .var p ∧ F ≠ .negVar p)
    (hF_not_dia : ∀ A : Formula Atm, F ≠ .dia A)
    (mk_or : ∀ (C_r : Context Atm) (A B : Formula Atm) (Δ_r : NestedSequent Atm)
      (d₁ : Deriv Krules F4rules b
        (C_r.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ_r)))
      (C : Context Atm) (Δ : NestedSequent Atm),
      Formula.or A B = F →
      C_r.fill (Y + Δ_r) = C.fill (Y + Δ) →
      ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)),
        d'.height ≤ 1 + d₁.height ∧ d'.cutRank ≤ d₁.cutRank)
    (mk_and : ∀ (C_r : Context Atm) (A B : Formula Atm) (Δ_r : NestedSequent Atm)
      (d₁ : Deriv Krules F4rules b (C_r.fill (NestedSequent.singleton A + Δ_r)))
      (d₂ : Deriv Krules F4rules b (C_r.fill (NestedSequent.singleton B + Δ_r)))
      (C : Context Atm) (Δ : NestedSequent Atm),
      Formula.and A B = F →
      C_r.fill (Y + Δ_r) = C.fill (Y + Δ) →
      ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)),
        d'.height ≤ 1 + max d₁.height d₂.height ∧
        d'.cutRank ≤ max d₁.cutRank d₂.cutRank)
    (mk_box : ∀ (C_r : Context Atm) (A : Formula Atm) (Δ_r : NestedSequent Atm)
      (d₁ : Deriv Krules F4rules b
        (C_r.fill (NestedSequent.box (NestedSequent.singleton A) + Δ_r)))
      (C : Context Atm) (Δ : NestedSequent Atm),
      Formula.box A = F →
      C_r.fill (Y + Δ_r) = C.fill (Y + Δ) →
      ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)),
        d'.height ≤ 1 + d₁.height ∧ d'.cutRank ≤ d₁.cutRank)
    (h : ℕ) {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b Γ) (hd : d.height ≤ h)
    (C : Context Atm) (Δ : NestedSequent Atm)
    (hΓ : Γ = C.fill (NestedSequent.singleton F + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (Y + Δ)),
      d'.height ≤ h ∧ d'.cutRank ≤ d.cutRank := by
  induction h generalizing Γ C Δ with
  | zero =>
    cases d with
    | id C_id p Δ_id =>
      exact inv_id_step F hF_not_lit Y C_id p Δ_id C Δ hΓ
    | or _ _ _ _ _ | and _ _ _ _ _ _ | box _ _ _ _ | dia _ _ _ _ _
    | diak _ _ _ _ _ _ _ _ | dia4 _ _ _ _ _ _ _ _ | cut _ _ _ _ _ _ =>
      simp at hd
  | succ h ih =>
    cases d with
    | id C_id p Δ_id =>
      rcases inv_id_step F hF_not_lit Y C_id p Δ_id C Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, hr⟩
    | or C_r A B Δ_r d₁ =>
      simp only [Deriv.height_or] at hd
      rcases inv_singleton_one_step F Y (.or A B)
          (NestedSequent.singleton A + NestedSequent.singleton B) C_r Δ_r
          (fun C' Δ' h' ↦ ih d₁ (by omega) C' Δ' h')
          (fun C' Δ' heq hp ↦ by
            rcases mk_or C_r A B Δ_r d₁ C' Δ' heq hp with ⟨d', hh, hr⟩
            exact ⟨d', by omega, hr⟩)
          (fun C_new Δ_new d_new ↦ .or C_new A B Δ_new d_new)
          (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) C Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
    | box C_r A Δ_r d₁ =>
      simp only [Deriv.height_box] at hd
      rcases inv_singleton_one_step F Y (.box A)
          (NestedSequent.box (NestedSequent.singleton A)) C_r Δ_r
          (fun C' Δ' h' ↦ ih d₁ (by omega) C' Δ' h')
          (fun C' Δ' heq hp ↦ by
            rcases mk_box C_r A Δ_r d₁ C' Δ' heq hp with ⟨d', hh, hr⟩
            exact ⟨d', by omega, hr⟩)
          (fun C_new Δ_new d_new ↦ .box C_new A Δ_new d_new)
          (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) C Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
    | and C_r A B Δ_r d₁ d₂ =>
      simp only [Deriv.height_and] at hd
      have hd₁ : d₁.height ≤ h := by omega
      have hd₂ : d₂.height ≤ h := by omega
      rcases Context.overlap C_r C
        (NestedSequent.singleton (.and A B) + Δ_r) (NestedSequent.singleton F + Δ) hΓ with
        ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
        ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
        ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
        ⟨B_ctx, hB₁, hB₂⟩
      · have hnode' : NestedSequent.singleton (.and A B) + (Δ₁ + Δ_r) =
            NestedSequent.singleton F + (Δ₂ + Δ) := by
          calc
            NestedSequent.singleton (.and A B) + (Δ₁ + Δ_r) =
                Δ₁ + (NestedSequent.singleton (.and A B) + Δ_r) := by ac_rfl
            _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
            _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
        rcases NestedSequent.singleton_add_eq_singleton_add hnode' with
          ⟨heq, hrest⟩ | ⟨Γ_mid, hleft, hright⟩
        · have hp : C_r.fill (Y + Δ_r) = C.fill (Y + Δ) := by
            rw [hC₁, hC₂]; congr 1
            calc
              Δ₁ + (Y + Δ_r) = (Δ₁ + Δ_r) + Y := by ac_rfl
              _ = (Δ₂ + Δ) + Y := by rw [hrest]
              _ = Δ₂ + (Y + Δ) := by ac_rfl
          rcases mk_and C_r A B Δ_r d₁ d₂ C Δ heq hp with ⟨d', hh, hr⟩
          exact ⟨d', by omega, by simpa using hr⟩
        · have hmem : F ∈ Δ₁.formulas + Δ_r.formulas := by
            have hf := congrArg NestedSequent.formulas hleft
            simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
            have hm : F ∈ ({F} + Γ_mid.formulas : Multiset (Formula Atm)) := by simp
            rwa [← hf] at hm
          rcases Multiset.mem_add.mp hmem with hΔ₁ | hΔr
          · obtain ⟨Δ₁', hΔ₁'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₁
            have hΓ_mid : Γ_mid = Δ₁' + Δ_r := by
              apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
              calc
                NestedSequent.singleton F + Γ_mid = Δ₁ + Δ_r := hleft.symm
                _ = NestedSequent.singleton F + (Δ₁' + Δ_r) := by rw [hΔ₁']; ac_rfl
            have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
                (C₀.addInner Δ₁').fill
                  (NestedSequent.singleton F + (NestedSequent.singleton A + Δ_r)) := by
              rw [hC₁, hΔ₁', Context.fill_addInner]; congr 1; ac_rfl
            have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
                (C₀.addInner Δ₁').fill
                  (NestedSequent.singleton F + (NestedSequent.singleton B + Δ_r)) := by
              rw [hC₁, hΔ₁', Context.fill_addInner]; congr 1; ac_rfl
            obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ (C₀.addInner Δ₁') _ hprem₁
            obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ (C₀.addInner Δ₁') _ hprem₂
            have hp₁ : (C₀.addInner Δ₁').fill (Y + (NestedSequent.singleton A + Δ_r)) =
                (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton A + 0) := by
              simp only [Context.fill_addInner, hΓ_mid, add_zero]; congr 1; ac_rfl
            have hp₂ : (C₀.addInner Δ₁').fill (Y + (NestedSequent.singleton B + Δ_r)) =
                (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton B + 0) := by
              simp only [Context.fill_addInner, hΓ_mid, add_zero]; congr 1; ac_rfl
            have hconcl : C.fill (Y + Δ) =
                (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton (.and A B) + 0) := by
              simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
              calc
                Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
                _ = (NestedSequent.singleton (.and A B) + Γ_mid) + Y := by rw [hright]
                _ = Y + Γ_mid + (NestedSequent.singleton (.and A B) + 0) := by
                  simp only [add_zero]; ac_rfl
            exact ⟨castDeriv hconcl
                (.and (C₀.addInner (Y + Γ_mid)) A B 0 (castDeriv hp₁.symm d₁')
                  (castDeriv hp₂.symm d₂')),
              by simp; omega,
              by simp; omega⟩
          · obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_formulas_iff.mp hΔr
            have hΓ_mid : Γ_mid = Δ₁ + Δ_r' := by
              apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
              calc
                NestedSequent.singleton F + Γ_mid = Δ₁ + Δ_r := hleft.symm
                _ = NestedSequent.singleton F + (Δ₁ + Δ_r') := by rw [hΔ_r']; ac_rfl
            have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
                (C₀.addInner Δ₁).fill
                  (NestedSequent.singleton F + (NestedSequent.singleton A + Δ_r')) := by
              rw [hC₁, hΔ_r', Context.fill_addInner]; congr 1; ac_rfl
            have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
                (C₀.addInner Δ₁).fill
                  (NestedSequent.singleton F + (NestedSequent.singleton B + Δ_r')) := by
              rw [hC₁, hΔ_r', Context.fill_addInner]; congr 1; ac_rfl
            obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ (C₀.addInner Δ₁) _ hprem₁
            obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ (C₀.addInner Δ₁) _ hprem₂
            have hp₁ : (C₀.addInner Δ₁).fill (Y + (NestedSequent.singleton A + Δ_r')) =
                (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton A + 0) := by
              simp only [Context.fill_addInner, hΓ_mid, add_zero]; congr 1; ac_rfl
            have hp₂ : (C₀.addInner Δ₁).fill (Y + (NestedSequent.singleton B + Δ_r')) =
                (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton B + 0) := by
              simp only [Context.fill_addInner, hΓ_mid, add_zero]; congr 1; ac_rfl
            have hconcl : C.fill (Y + Δ) =
                (C₀.addInner (Y + Γ_mid)).fill (NestedSequent.singleton (.and A B) + 0) := by
              simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
              calc
                Δ₂ + (Y + Δ) = (Δ₂ + Δ) + Y := by ac_rfl
                _ = (NestedSequent.singleton (.and A B) + Γ_mid) + Y := by rw [hright]
                _ = Y + Γ_mid + (NestedSequent.singleton (.and A B) + 0) := by
                  simp only [add_zero]; ac_rfl
            exact ⟨castDeriv hconcl
                (.and (C₀.addInner (Y + Γ_mid)) A B 0 (castDeriv hp₁.symm d₁')
                  (castDeriv hp₂.symm d₂')),
              by simp; omega,
              by simp; omega⟩
      · have hm : C_in.fill (NestedSequent.singleton F + Δ) ∈ Δ_r.boxes :=
          mem_boxes_of_singleton_add_box hX₁
        obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_boxes_iff.mp hm
        have hΞ : Ξ = NestedSequent.singleton (.and A B) + Δ_r' := by
          apply NestedSequent.add_right_cancel
            (Δ := NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)))
          calc
            Ξ + NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) =
                NestedSequent.singleton (.and A B) + Δ_r := hX₁.symm
            _ = NestedSequent.singleton (.and A B) +
                (NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) + Δ_r') := by
              rw [hΔ_r']
            _ = (NestedSequent.singleton (.and A B) + Δ_r') +
                NestedSequent.box (C_in.fill (NestedSequent.singleton F + Δ)) := by ac_rfl
        let C_pre₁ := C_out.compose
          (.addOuter (Δ_o + Δ_r' + NestedSequent.singleton A) (Context.box 0 C_in))
        let C_pre₂ := C_out.compose
          (.addOuter (Δ_o + Δ_r' + NestedSequent.singleton B) (Context.box 0 C_in))
        have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
            C_pre₁.fill (NestedSequent.singleton F + Δ) := by
          simp only [C_pre₁, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
            C_pre₂.fill (NestedSequent.singleton F + Δ) := by
          simp only [C_pre₂, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ C_pre₁ Δ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ C_pre₂ Δ hprem₂
        let C_new := C_out.addInner (Δ_o + Δ_r' + NestedSequent.box (C_in.fill (Y + Δ)))
        have hp₁ : C_pre₁.fill (Y + Δ) = C_new.fill (NestedSequent.singleton A + 0) := by
          simp only [C_pre₁, C_new, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        have hp₂ : C_pre₂.fill (Y + Δ) = C_new.fill (NestedSequent.singleton B + 0) := by
          simp only [C_pre₂, C_new, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.and A B) + 0) := by
          simp only [C_new, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (.and C_new A B 0 (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
      · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add' hX₂)
        have hΔ : Δ =
            Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton (.and A B) + Δ_r)) := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
          calc
            NestedSequent.singleton F + Δ = Ξ + NestedSequent.box (C_in.fill
                (NestedSequent.singleton (.and A B) + Δ_r)) := hX₂
            _ = (NestedSequent.singleton F + Ξ') + NestedSequent.box (C_in.fill
                (NestedSequent.singleton (.and A B) + Δ_r)) := by rw [hΞ']
            _ = NestedSequent.singleton F + (Ξ' + NestedSequent.box (C_in.fill
                (NestedSequent.singleton (.and A B) + Δ_r))) := by ac_rfl
        have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) = (C_out.addInner Δ_o).fill
            (NestedSequent.singleton F +
              (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r)))) := by
          simp only [hC₁, hΞ', Context.fill_addInner]; congr 1; ac_rfl
        have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) = (C_out.addInner Δ_o).fill
            (NestedSequent.singleton F +
              (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton B + Δ_r)))) := by
          simp only [hC₁, hΞ', Context.fill_addInner]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ (C_out.addInner Δ_o) _ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ (C_out.addInner Δ_o) _ hprem₂
        let C_new := C_out.compose (.addOuter (Δ_o + Ξ' + Y) (Context.box 0 C_in))
        have hp₁ : (C_out.addInner Δ_o).fill (Y +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r)))) =
            C_new.fill (NestedSequent.singleton A + Δ_r) := by
          simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        have hp₂ : (C_out.addInner Δ_o).fill (Y +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton B + Δ_r)))) =
            C_new.fill (NestedSequent.singleton B + Δ_r) := by
          simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) = C_new.fill (NestedSequent.singleton (.and A B) + Δ_r) := by
          simp only [C_new, hC₂, hΔ, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (.and C_new A B Δ_r (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
      · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
            (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill
              (NestedSequent.singleton F + Δ) := by
          rw [hB₁, BiContext.fill_rightContext]
        have hprem₂ : C_r.fill (NestedSequent.singleton B + Δ_r) =
            (B_ctx.rightContext (NestedSequent.singleton B + Δ_r)).fill
              (NestedSequent.singleton F + Δ) := by
          rw [hB₁, BiContext.fill_rightContext]
        obtain ⟨d₁', hh₁, hr₁⟩ :=
          ih d₁ hd₁ (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)) Δ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ :=
          ih d₂ hd₂ (B_ctx.rightContext (NestedSequent.singleton B + Δ_r)) Δ hprem₂
        have hp₁ : (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill (Y + Δ) =
            (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton A + Δ_r) := by
          rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
        have hp₂ : (B_ctx.rightContext (NestedSequent.singleton B + Δ_r)).fill (Y + Δ) =
            (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton B + Δ_r) := by
          rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
        have hconcl : C.fill (Y + Δ) =
            (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton (.and A B) + Δ_r) := by
          rw [hB₂, BiContext.fill_leftContext]
        exact ⟨castDeriv hconcl
            (.and (B_ctx.leftContext (Y + Δ)) A B Δ_r (castDeriv hp₁.symm d₁')
              (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
    | dia C_r A Δ_r Ξ_r d₁ =>
      simp only [Deriv.height_dia] at hd
      have hΓ' : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C.fill (NestedSequent.singleton F + Δ) := by
        simpa using hΓ
      have h_eq_d : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C_r.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by simp
      rcases inv_chain_dia_step (k_off := 0) F hF_not_dia Y A A C_r [] Δ_r Ξ_r rfl
          (castDeriv h_eq_d (.dia C_r A Δ_r Ξ_r d₁)) (by simp; omega) (by simp)
          (fun C' Δ' h' ↦ ih d₁ (by omega) C' Δ' (by simpa using h'))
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
          C Δ hΓ' with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
    | diak hn C_r A Δs Δ_last Ξ_r hlen d₁ =>
      simp only [Deriv.height_diak] at hd
      rcases inv_chain_dia_step (k_off := 1) F hF_not_dia Y A A C_r Δs Δ_last Ξ_r hlen
          (.diak hn C_r A Δs Δ_last Ξ_r hlen d₁) (by simp; omega) (by simp)
          (fun C' Δ' h' ↦ ih d₁ (by omega) C' Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .diak hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
    | dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁ =>
      simp only [Deriv.height_dia4] at hd
      rcases inv_chain_dia_step (k_off := 2) F hF_not_dia Y A (.dia A) C_r Δs Δ_last Ξ_r hlen
          (.dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁) (by simp; omega) (by simp)
          (fun C' Δ' h' ↦ ih d₁ (by omega) C' Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .dia4 hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
    | cut C_r A Δ_r hbound d₁ d₂ =>
      simp only [Deriv.height_cut] at hd
      have hd₁ : d₁.height ≤ h := by omega
      have hd₂ : d₂.height ≤ h := by omega
      rcases Context.overlap C_r C Δ_r (NestedSequent.singleton F + Δ) hΓ with
        ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
        ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
        ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
        ⟨B_ctx, hB₁, hB₂⟩
      · have hmem : F ∈ Δ₁.formulas + Δ_r.formulas := by
          have hf := congrArg NestedSequent.formulas hnode
          simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton] at hf
          have hm : F ∈ Δ₂.formulas + ({F} + Δ.formulas) := by simp
          rwa [← hf] at hm
        rcases Multiset.mem_add.mp hmem with hΔ₁ | hΔr
        · obtain ⟨Δ₁', hΔ₁'⟩ := NestedSequent.mem_formulas_iff.mp hΔ₁
          have hrest : Δ₁' + Δ_r = Δ₂ + Δ := by
            apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
            calc
              NestedSequent.singleton F + (Δ₁' + Δ_r) = Δ₁ + Δ_r := by rw [hΔ₁']; ac_rfl
              _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
              _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
          have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
              (C₀.addInner Δ₁').fill
                (NestedSequent.singleton F + (NestedSequent.singleton A + Δ_r)) := by
            rw [hC₁, hΔ₁', Context.fill_addInner]; congr 1; ac_rfl
          have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
              (C₀.addInner Δ₁').fill
                (NestedSequent.singleton F + (NestedSequent.singleton A.neg + Δ_r)) := by
            rw [hC₁, hΔ₁', Context.fill_addInner]; congr 1; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ (C₀.addInner Δ₁') _ hprem₁
          obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ (C₀.addInner Δ₁') _ hprem₂
          have hp₁ : (C₀.addInner Δ₁').fill (Y + (NestedSequent.singleton A + Δ_r)) =
              (C₀.addInner (Δ₂ + Y + Δ)).fill (NestedSequent.singleton A + 0) := by
            simp only [Context.fill_addInner, add_zero]; congr 1
            calc
              Δ₁' + (Y + (NestedSequent.singleton A + Δ_r)) =
                  (Δ₁' + Δ_r) + Y + NestedSequent.singleton A := by ac_rfl
              _ = (Δ₂ + Δ) + Y + NestedSequent.singleton A := by rw [hrest]
              _ = Δ₂ + Y + Δ + NestedSequent.singleton A := by ac_rfl
          have hp₂ : (C₀.addInner Δ₁').fill (Y + (NestedSequent.singleton A.neg + Δ_r)) =
              (C₀.addInner (Δ₂ + Y + Δ)).fill (NestedSequent.singleton A.neg + 0) := by
            simp only [Context.fill_addInner, add_zero]; congr 1
            calc
              Δ₁' + (Y + (NestedSequent.singleton A.neg + Δ_r)) =
                  (Δ₁' + Δ_r) + Y + NestedSequent.singleton A.neg := by ac_rfl
              _ = (Δ₂ + Δ) + Y + NestedSequent.singleton A.neg := by rw [hrest]
              _ = Δ₂ + Y + Δ + NestedSequent.singleton A.neg := by ac_rfl
          have hconcl : C.fill (Y + Δ) = (C₀.addInner (Δ₂ + Y + Δ)).fill 0 := by
            simp only [hC₂, Context.fill_addInner, add_zero]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
              (.cut (C₀.addInner (Δ₂ + Y + Δ)) A 0 hbound
                (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
            by simp; omega,
            by simp; omega⟩
        · obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_formulas_iff.mp hΔr
          have hrest : Δ₁ + Δ_r' = Δ₂ + Δ := by
            apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
            calc
              NestedSequent.singleton F + (Δ₁ + Δ_r') = Δ₁ + Δ_r := by rw [hΔ_r']; ac_rfl
              _ = Δ₂ + (NestedSequent.singleton F + Δ) := hnode
              _ = NestedSequent.singleton F + (Δ₂ + Δ) := by ac_rfl
          have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
              (C₀.addInner Δ₁).fill
                (NestedSequent.singleton F + (NestedSequent.singleton A + Δ_r')) := by
            rw [hC₁, hΔ_r', Context.fill_addInner]; congr 1; ac_rfl
          have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
              (C₀.addInner Δ₁).fill
                (NestedSequent.singleton F + (NestedSequent.singleton A.neg + Δ_r')) := by
            rw [hC₁, hΔ_r', Context.fill_addInner]; congr 1; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ (C₀.addInner Δ₁) _ hprem₁
          obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ (C₀.addInner Δ₁) _ hprem₂
          have hp₁ : (C₀.addInner Δ₁).fill (Y + (NestedSequent.singleton A + Δ_r')) =
              (C₀.addInner (Δ₂ + Y + Δ)).fill (NestedSequent.singleton A + 0) := by
            simp only [Context.fill_addInner, add_zero]; congr 1
            calc
              Δ₁ + (Y + (NestedSequent.singleton A + Δ_r')) =
                  (Δ₁ + Δ_r') + Y + NestedSequent.singleton A := by ac_rfl
              _ = (Δ₂ + Δ) + Y + NestedSequent.singleton A := by rw [hrest]
              _ = Δ₂ + Y + Δ + NestedSequent.singleton A := by ac_rfl
          have hp₂ : (C₀.addInner Δ₁).fill (Y + (NestedSequent.singleton A.neg + Δ_r')) =
              (C₀.addInner (Δ₂ + Y + Δ)).fill (NestedSequent.singleton A.neg + 0) := by
            simp only [Context.fill_addInner, add_zero]; congr 1
            calc
              Δ₁ + (Y + (NestedSequent.singleton A.neg + Δ_r')) =
                  (Δ₁ + Δ_r') + Y + NestedSequent.singleton A.neg := by ac_rfl
              _ = (Δ₂ + Δ) + Y + NestedSequent.singleton A.neg := by rw [hrest]
              _ = Δ₂ + Y + Δ + NestedSequent.singleton A.neg := by ac_rfl
          have hconcl : C.fill (Y + Δ) = (C₀.addInner (Δ₂ + Y + Δ)).fill 0 := by
            simp only [hC₂, Context.fill_addInner, add_zero]; congr 1; ac_rfl
          exact ⟨castDeriv hconcl
              (.cut (C₀.addInner (Δ₂ + Y + Δ)) A 0 hbound
                (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
            by simp; omega,
            by simp; omega⟩
      · let C_pre₁ := C_out.compose
          (.addOuter (Δ_o + Ξ + NestedSequent.singleton A) (Context.box 0 C_in))
        let C_pre₂ := C_out.compose
          (.addOuter (Δ_o + Ξ + NestedSequent.singleton A.neg) (Context.box 0 C_in))
        have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
            C_pre₁.fill (NestedSequent.singleton F + Δ) := by
          simp only [C_pre₁, hC₁, hX₁, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
            C_pre₂.fill (NestedSequent.singleton F + Δ) := by
          simp only [C_pre₂, hC₁, hX₁, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ C_pre₁ Δ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ C_pre₂ Δ hprem₂
        let C_new := C_out.addInner (Δ_o + Ξ + NestedSequent.box (C_in.fill (Y + Δ)))
        have hp₁ : C_pre₁.fill (Y + Δ) = C_new.fill (NestedSequent.singleton A + 0) := by
          simp only [C_pre₁, C_new, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        have hp₂ : C_pre₂.fill (Y + Δ) = C_new.fill (NestedSequent.singleton A.neg + 0) := by
          simp only [C_pre₂, C_new, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) = C_new.fill 0 := by
          simp only [C_new, hC₂, Context.fill_addInner, add_zero]
        exact ⟨castDeriv hconcl
            (.cut C_new A 0 hbound (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
      · obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp (mem_formulas_of_box_add' hX₂)
        have hΔ : Δ = Ξ' + NestedSequent.box (C_in.fill Δ_r) := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton F)
          calc
            NestedSequent.singleton F + Δ = Ξ + NestedSequent.box (C_in.fill Δ_r) := hX₂
            _ = (NestedSequent.singleton F + Ξ') + NestedSequent.box (C_in.fill Δ_r) := by
              rw [hΞ']
            _ = NestedSequent.singleton F + (Ξ' + NestedSequent.box (C_in.fill Δ_r)) := by
              ac_rfl
        have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) = (C_out.addInner Δ_o).fill
            (NestedSequent.singleton F +
              (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r)))) := by
          simp only [hC₁, hΞ', Context.fill_addInner]; congr 1; ac_rfl
        have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
            (C_out.addInner Δ_o).fill (NestedSequent.singleton F +
              (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ_r)))) := by
          simp only [hC₁, hΞ', Context.fill_addInner]; congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih d₁ hd₁ (C_out.addInner Δ_o) _ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ := ih d₂ hd₂ (C_out.addInner Δ_o) _ hprem₂
        let C_new := C_out.compose (.addOuter (Δ_o + Ξ' + Y) (Context.box 0 C_in))
        have hp₁ : (C_out.addInner Δ_o).fill (Y +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A + Δ_r)))) =
            C_new.fill (NestedSequent.singleton A + Δ_r) := by
          simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        have hp₂ : (C_out.addInner Δ_o).fill (Y +
            (Ξ' + NestedSequent.box (C_in.fill (NestedSequent.singleton A.neg + Δ_r)))) =
            C_new.fill (NestedSequent.singleton A.neg + Δ_r) := by
          simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        have hconcl : C.fill (Y + Δ) = C_new.fill Δ_r := by
          simp only [C_new, hC₂, hΔ, Context.fill_compose, Context.fill_addOuter,
            Context.fill_box, zero_add]; congr 1; ac_rfl
        exact ⟨castDeriv hconcl
            (.cut C_new A Δ_r hbound (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩
      · have hprem₁ : C_r.fill (NestedSequent.singleton A + Δ_r) =
            (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill
              (NestedSequent.singleton F + Δ) := by
          rw [hB₁, BiContext.fill_rightContext]
        have hprem₂ : C_r.fill (NestedSequent.singleton A.neg + Δ_r) =
            (B_ctx.rightContext (NestedSequent.singleton A.neg + Δ_r)).fill
              (NestedSequent.singleton F + Δ) := by
          rw [hB₁, BiContext.fill_rightContext]
        obtain ⟨d₁', hh₁, hr₁⟩ :=
          ih d₁ hd₁ (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)) Δ hprem₁
        obtain ⟨d₂', hh₂, hr₂⟩ :=
          ih d₂ hd₂ (B_ctx.rightContext (NestedSequent.singleton A.neg + Δ_r)) Δ hprem₂
        have hp₁ : (B_ctx.rightContext (NestedSequent.singleton A + Δ_r)).fill (Y + Δ) =
            (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton A + Δ_r) := by
          rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
        have hp₂ : (B_ctx.rightContext (NestedSequent.singleton A.neg + Δ_r)).fill (Y + Δ) =
            (B_ctx.leftContext (Y + Δ)).fill (NestedSequent.singleton A.neg + Δ_r) := by
          rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
        have hconcl : C.fill (Y + Δ) = (B_ctx.leftContext (Y + Δ)).fill Δ_r := by
          rw [hB₂, BiContext.fill_leftContext]
        exact ⟨castDeriv hconcl
            (.cut (B_ctx.leftContext (Y + Δ)) A Δ_r hbound
              (castDeriv hp₁.symm d₁') (castDeriv hp₂.symm d₂')),
          by simp; omega,
          by simp; omega⟩

/-! ### Height- and Cut-Rank-Preserving Admissibility of Inverse Rules (Proposition 1) -/

/-- Height- and cut-rank-preserving admissibility of `∨⁻¹` (Proposition 1). -/
theorem or_inv_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A B : Formula Atm} {Δ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.or A B) + Δ))) :
    ∃ d' : Deriv Krules F4rules b
      (C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  have h := inv_singleton_admissible (.or A B)
    (NestedSequent.singleton A + NestedSequent.singleton B)
    (fun _ ↦ ⟨by simp, by simp⟩) (fun _ ↦ by simp)
    (fun _ _ _ _ d₁ _ _ heq hp ↦ by
      cases heq
      exact ⟨castDeriv hp.symm d₁, by simp, by simp⟩)
    (fun _ _ _ _ _ _ _ _ heq _ ↦ by cases heq)
    (fun _ _ _ _ _ _ heq _ ↦ by cases heq)
    d.height d le_rfl C Δ rfl
  rcases h with ⟨d', hh, hr⟩
  have hconcl : C.fill (NestedSequent.singleton A + NestedSequent.singleton B + Δ) =
      C.fill ((NestedSequent.singleton A + NestedSequent.singleton B) + Δ) := rfl
  exact ⟨castDeriv hconcl d', by simpa using hh, by simpa using hr⟩

/-- Height- and cut-rank-preserving admissibility of `∧⁻¹₁` (Proposition 1). -/
theorem and_inv_left_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A B : Formula Atm} {Δ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.and A B) + Δ))) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  inv_singleton_admissible (.and A B) (NestedSequent.singleton A)
    (fun _ ↦ ⟨by simp, by simp⟩) (fun _ ↦ by simp)
    (fun _ _ _ _ _ _ _ heq _ ↦ by cases heq)
    (fun _ _ _ _ d₁ _ _ _ heq hp ↦ by
      cases heq
      exact ⟨castDeriv hp.symm d₁, by simp; omega, by simp⟩)
    (fun _ _ _ _ _ _ heq _ ↦ by cases heq)
    d.height d le_rfl C Δ rfl

/-- Height- and cut-rank-preserving admissibility of `∧⁻¹₂` (Proposition 1). -/
theorem and_inv_right_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A B : Formula Atm} {Δ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.and A B) + Δ))) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton B + Δ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  inv_singleton_admissible (.and A B) (NestedSequent.singleton B)
    (fun _ ↦ ⟨by simp, by simp⟩) (fun _ ↦ by simp)
    (fun _ _ _ _ _ _ _ heq _ ↦ by cases heq)
    (fun _ _ _ _ _ d₂ _ _ heq hp ↦ by
      cases heq
      exact ⟨castDeriv hp.symm d₂, by simp; omega, by simp⟩)
    (fun _ _ _ _ _ _ heq _ ↦ by cases heq)
    d.height d le_rfl C Δ rfl

/-- Height- and cut-rank-preserving admissibility of `□⁻¹` (Proposition 1). -/
theorem box_inv_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A : Formula Atm} {Δ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.box A) + Δ))) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (NestedSequent.singleton A) + Δ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  inv_singleton_admissible (.box A) (NestedSequent.box (NestedSequent.singleton A))
    (fun _ ↦ ⟨by simp, by simp⟩) (fun _ ↦ by simp)
    (fun _ _ _ _ _ _ _ heq _ ↦ by cases heq)
    (fun _ _ _ _ _ _ _ _ heq _ ↦ by cases heq)
    (fun _ _ _ d₁ _ _ heq hp ↦ by
      cases heq
      exact ⟨castDeriv hp.symm d₁, by simp, by simp⟩)
    d.height d le_rfl C Δ rfl

/-- Height- and cut-rank-preserving admissibility of `◇⁻¹` via `wk` (Proposition 1). -/
theorem dia_inv_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A : Formula Atm} {Δ Ξ : NestedSequent Atm}
    (d : Deriv Krules F4rules b
      (C.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ + Ξ))) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  let C' := C.compose (.addOuter (NestedSequent.singleton (.dia A) + Ξ) (Context.box 0 (.hole 0)))
  have hΓ : C.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ + Ξ) = C'.fill Δ := by
    simp only [C', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
      Context.fill_hole, zero_add]; congr 1; ac_rfl
  obtain ⟨d', hh, hr⟩ := wk_admissible d.height d le_rfl C' Δ (NestedSequent.singleton A) hΓ
  have hconcl : C.fill (NestedSequent.singleton (.dia A) +
      NestedSequent.box (NestedSequent.singleton A + Δ) + Ξ) =
      C'.fill (Δ + NestedSequent.singleton A) := by
    simp only [C', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
      Context.fill_hole, zero_add]; congr 1; ac_rfl
  exact ⟨castDeriv hconcl d', by simpa using hh, by simpa using hr⟩

/-- Height- and cut-rank-preserving admissibility of `◇⁻¹_{k j}` via `wk` (Proposition 1). -/
theorem diak_inv_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A : Formula Atm} {Δs : List (NestedSequent Atm)}
    {Δ_last Ξ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ))) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  let C' := C.compose (.addOuter (NestedSequent.singleton (.dia A) + Ξ)
    ((Context.chain Δs).compose (Context.box 0 (.hole 0))))
  have hΓ : C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ) = C'.fill Δ_last := by
    simp only [C', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
      Context.fill_hole, zero_add]; congr 1; ac_rfl
  obtain ⟨d', hh, hr⟩ := wk_admissible d.height d le_rfl C' Δ_last (NestedSequent.singleton A) hΓ
  have hconcl : C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton A + Δ_last)) + Ξ) =
      C'.fill (Δ_last + NestedSequent.singleton A) := by
    simp only [C', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
      Context.fill_hole, zero_add]; congr 1; ac_rfl
  exact ⟨castDeriv hconcl d', by simpa using hh, by simpa using hr⟩

/-- Height- and cut-rank-preserving admissibility of `◇⁻¹_{4 j}` via `wk` (Proposition 1). -/
theorem dia4_inv_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} {A : Formula Atm} {Δs : List (NestedSequent Atm)}
    {Δ_last Ξ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ))) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
        Ξ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  let C' := C.compose (.addOuter (NestedSequent.singleton (.dia A) + Ξ)
    ((Context.chain Δs).compose (Context.box 0 (.hole 0))))
  have hΓ : C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ) = C'.fill Δ_last := by
    simp only [C', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
      Context.fill_hole, zero_add]; congr 1; ac_rfl
  obtain ⟨d', hh, hr⟩ :=
    wk_admissible d.height d le_rfl C' Δ_last (NestedSequent.singleton (.dia A)) hΓ
  have hconcl : C.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton (.dia A) + Δ_last)) +
        Ξ) =
      C'.fill (Δ_last + NestedSequent.singleton (.dia A)) := by
    simp only [C', Context.fill_compose, Context.fill_addOuter, Context.fill_box,
      Context.fill_hole, zero_add]; congr 1; ac_rfl
  exact ⟨castDeriv hconcl d', by simpa using hh, by simpa using hr⟩

/-- Height- and cut-rank-preserving admissibility of the left `cut` inverse via `wk`. -/
theorem cut_inv_left_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} (A : Formula Atm) {Δ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A + Δ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank := by
  obtain ⟨d', hh, hr⟩ := wk_admissible d.height d le_rfl C Δ (NestedSequent.singleton A) rfl
  have hconcl : C.fill (NestedSequent.singleton A + Δ) =
      C.fill (Δ + NestedSequent.singleton A) := by
    congr 1; ac_rfl
  exact ⟨castDeriv hconcl d', by simpa using hh, by simpa using hr⟩

/-- Height- and cut-rank-preserving admissibility of the right `cut` inverse via `wk`. -/
theorem cut_inv_right_admissible {Krules F4rules : Set ℕ} {b : Option ℕ}
    {C : Context Atm} (A : Formula Atm) {Δ : NestedSequent Atm}
    (d : Deriv Krules F4rules b (C.fill Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.singleton A.neg + Δ)),
      d'.height ≤ d.height ∧ d'.cutRank ≤ d.cutRank :=
  cut_inv_left_admissible A.neg d

end InversionAndContraction

end

end Papers.arxiv_2406_09300

