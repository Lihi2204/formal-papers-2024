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

public import Papers.arxiv_2406_09300.Inversion

/-!
# Height- and Cut-Rank-Preserving Medial Admissibility

This module proves height- and cut-rank-preserving admissibility of modal box merging (`medial`),
i.e., from a derivation of `Γ { [X₁], [X₂], Δ }` one obtains a derivation of `Γ { [X₁, X₂], Δ }`
of at most the same height and cut-rank. This structural step supports the induction for nested
contraction (`cont`) in **Proposition 1** (`\label{prop:invadm}`, lines 291–451) of Sonia Marin
and Paaras Padhiar, *"Nested Sequents for Quasi-transitive Modal Logics"* (`arXiv:2406.09300v1`).

## Main declarations

- `medial_admissible`: height- and cut-rank-preserving admissibility of modal merging
  `Γ { [X₁], [X₂], Δ } / Γ { [X₁, X₂], Δ }`.

## Source correspondence

- `main.tex` (`\label{sec:prelim}`, Proposition 1, lines 291–451):
  structural box-merging step required for nested contraction `cont`.
-/

namespace Papers.arxiv_2406_09300

universe u

public section

section MedialAdmissibility

variable {Atm : Type u}

/-! ### Helper Lemmas on Box-Multiset Decomposition -/

private theorem mem_boxes_of_eq_box_add {P Δ_r Ξ M : NestedSequent Atm}
    (hP : P.boxes = 0) (h : P + Δ_r = Ξ + NestedSequent.box M) :
    M ∈ Δ_r.boxes := by
  have hb := congrArg NestedSequent.boxes h
  simp only [NestedSequent.boxes_add, hP, zero_add, NestedSequent.boxes_box] at hb
  have hm : M ∈ Ξ.boxes + {M} := by simp
  rwa [← hb] at hm

private theorem split_box_free_two_boxes {P Δ₁ Δ_r Δ₂ X₁ X₂ Δ : NestedSequent Atm}
    (hP : P.boxes = 0)
    (h : Δ₁ + (P + Δ_r) = Δ₂ + (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) :
    ∃ Γ_rest : NestedSequent Atm,
      Δ₁ + Δ_r = NestedSequent.box X₁ + NestedSequent.box X₂ + Γ_rest ∧
      Γ_rest + P = Δ₂ + Δ := by
  have hm₁ : X₁ ∈ (Δ₁ + Δ_r).boxes := by
    have hb := congrArg NestedSequent.boxes h
    simp only [NestedSequent.boxes_add, hP, zero_add, NestedSequent.boxes_box] at hb
    have hm : X₁ ∈ Δ₂.boxes + ({X₁} + {X₂} + Δ.boxes) := by simp
    rw [NestedSequent.boxes_add]
    rwa [← hb] at hm
  obtain ⟨Δ₁_r, hΔ₁_r⟩ := NestedSequent.mem_boxes_iff.mp hm₁
  have hrest₁ : Δ₁_r + P = Δ₂ + (NestedSequent.box X₂ + Δ) := by
    apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₁)
    calc
      NestedSequent.box X₁ + (Δ₁_r + P) = Δ₁ + (P + Δ_r) := by
        have h1 : Δ₁ + (P + Δ_r) = (Δ₁ + Δ_r) + P := by ac_rfl
        rw [h1, hΔ₁_r]; ac_rfl
      _ = Δ₂ + (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := h
      _ = NestedSequent.box X₁ + (Δ₂ + (NestedSequent.box X₂ + Δ)) := by ac_rfl
  have hm₂ : X₂ ∈ Δ₁_r.boxes := by
    have hb := congrArg NestedSequent.boxes hrest₁
    simp only [NestedSequent.boxes_add, hP, add_zero, NestedSequent.boxes_box] at hb
    have hm : X₂ ∈ Δ₂.boxes + ({X₂} + Δ.boxes) := by simp
    rwa [← hb] at hm
  obtain ⟨Γ_rest, hΓ_rest⟩ := NestedSequent.mem_boxes_iff.mp hm₂
  refine ⟨Γ_rest, by rw [hΔ₁_r, hΓ_rest]; ac_rfl, ?_⟩
  apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₂)
  calc
    NestedSequent.box X₂ + (Γ_rest + P) = Δ₁_r + P := by rw [hΓ_rest]; ac_rfl
    _ = Δ₂ + (NestedSequent.box X₂ + Δ) := hrest₁
    _ = NestedSequent.box X₂ + (Δ₂ + Δ) := by ac_rfl

private theorem split_two_boxes_rightAbove {M X₁ X₂ Ξ Δ : NestedSequent Atm}
    (h : NestedSequent.box X₁ + NestedSequent.box X₂ + Δ = Ξ + NestedSequent.box M) :
    (M = X₁ ∧ ∃ Ξ', Ξ = NestedSequent.box X₂ + Ξ' ∧ Δ = Ξ') ∨
    (M = X₂ ∧ ∃ Ξ', Ξ = NestedSequent.box X₁ + Ξ' ∧ Δ = Ξ') ∨
    (∃ Δ', Δ = NestedSequent.box M + Δ' ∧
      Ξ = NestedSequent.box X₁ + NestedSequent.box X₂ + Δ') := by
  have hm : M ∈ ({X₁} + {X₂} + Δ.boxes : Multiset (NestedSequent Atm)) := by
    have hb := congrArg NestedSequent.boxes h
    simp only [NestedSequent.boxes_add, NestedSequent.boxes_box] at hb
    have hm0 : M ∈ Ξ.boxes + {M} := by simp
    rwa [← hb] at hm0
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
  rcases hm with (rfl | rfl) | hΔ
  · left
    have hrest : NestedSequent.box X₂ + Δ = Ξ := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.box M)
      calc
        NestedSequent.box M + (NestedSequent.box X₂ + Δ) =
            NestedSequent.box M + NestedSequent.box X₂ + Δ := by ac_rfl
        _ = Ξ + NestedSequent.box M := h
        _ = NestedSequent.box M + Ξ := by ac_rfl
    exact ⟨rfl, Δ, hrest.symm, rfl⟩
  · right; left
    have hrest : NestedSequent.box X₁ + Δ = Ξ := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.box M)
      calc
        NestedSequent.box M + (NestedSequent.box X₁ + Δ) =
            NestedSequent.box X₁ + NestedSequent.box M + Δ := by ac_rfl
        _ = Ξ + NestedSequent.box M := h
        _ = NestedSequent.box M + Ξ := by ac_rfl
    exact ⟨rfl, Δ, hrest.symm, rfl⟩
  · right; right
    obtain ⟨Δ', hΔ'⟩ := NestedSequent.mem_boxes_iff.mp hΔ
    refine ⟨Δ', hΔ', ?_⟩
    apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
    calc
      Ξ + NestedSequent.box M = NestedSequent.box X₁ + NestedSequent.box X₂ + Δ := h.symm
      _ = NestedSequent.box X₁ + NestedSequent.box X₂ + (NestedSequent.box M + Δ') := by rw [hΔ']
      _ = (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ') + NestedSequent.box M := by ac_rfl

private theorem cancel_box_left {P Δ_r Δ_r' Ξ M : NestedSequent Atm}
    (hX₁ : P + Δ_r = Ξ + NestedSequent.box M)
    (hΔ_r' : Δ_r = NestedSequent.box M + Δ_r') :
    Ξ = P + Δ_r' := by
  apply NestedSequent.add_right_cancel (Δ := NestedSequent.box M)
  calc
    Ξ + NestedSequent.box M = P + Δ_r := hX₁.symm
    _ = P + (NestedSequent.box M + Δ_r') := by rw [hΔ_r']
    _ = (P + Δ_r') + NestedSequent.box M := by ac_rfl

/-! ### Step Lemmas for Modal Merging (`medial`) -/

private theorem medial_id_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (C_id : Context Atm) (p : Atm) (Δ_id : NestedSequent Atm)
    (C : Context Atm) (X₁ X₂ Δ : NestedSequent Atm)
    (hΓ : C_id.fill (NestedSequent.singleton (.var p) +
      NestedSequent.singleton (.negVar p) + Δ_id) =
      C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
      d'.height ≤ 0 ∧ d'.cutRank ≤ 0 := by
  let P := NestedSequent.singleton (.var p) + NestedSequent.singleton (.negVar p)
  have hP : P.boxes = 0 := by simp [P]
  rcases Context.overlap C_id C (P + Δ_id)
    (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, _, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, _, hC₂⟩ |
    ⟨B_ctx, _, hB₂⟩
  · obtain ⟨Γ_rest, _, hrest⟩ := split_box_free_two_boxes hP hnode
    have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) =
        (C₀.addInner (Γ_rest + NestedSequent.box (X₁ + X₂))).fill (P + 0) := by
      simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
      calc
        Δ₂ + (NestedSequent.box (X₁ + X₂) + Δ) =
            (Δ₂ + Δ) + NestedSequent.box (X₁ + X₂) := by ac_rfl
        _ = (Γ_rest + P) + NestedSequent.box (X₁ + X₂) := by rw [← hrest]
        _ = Γ_rest + NestedSequent.box (X₁ + X₂) + P := by ac_rfl
    exact ⟨castDeriv hconcl (.id (C₀.addInner (Γ_rest + NestedSequent.box (X₁ + X₂))) p 0),
      by simp, by simp⟩
  · have hm := mem_boxes_of_eq_box_add hP hX₁
    obtain ⟨Δ_id', hΔ_id'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_id' := cancel_box_left hX₁ hΔ_id'
    have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) = C_id.fill
        (P + (Δ_id' + NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)))) := by
      rw [hC₂, hC₁, hΞ]; congr 1; ac_rfl
    exact ⟨castDeriv hconcl
        (.id C_id p (Δ_id' + NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)))),
      by simp, by simp⟩
  · rcases split_two_boxes_rightAbove hX₂ with
      ⟨hM, Ξ', _, _⟩ | ⟨hM, Ξ', _, _⟩ | ⟨Δ', hΔ', _⟩
    · let C_new := C_out.compose (.addOuter (Δ_o + Δ) (Context.box 0 (C_in.addOuter X₂)))
      have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) = C_new.fill (P + Δ_id) := by
        simp only [C_new, hC₂, ← hM, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp, by simp⟩
    · let C_new := C_out.compose (.addOuter (Δ_o + Δ) (Context.box 0 (C_in.addOuter X₁)))
      have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) = C_new.fill (P + Δ_id) := by
        simp only [C_new, hC₂, ← hM, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp, by simp⟩
    · let C_new := C_out.compose
        (.addOuter (Δ_o + Δ' + NestedSequent.box (X₁ + X₂)) (Context.box 0 C_in))
      have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) = C_new.fill (P + Δ_id) := by
        simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      exact ⟨castDeriv hconcl (.id C_new p Δ_id), by simp, by simp⟩
  · have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) =
        (B_ctx.leftContext (NestedSequent.box (X₁ + X₂) + Δ)).fill (P + Δ_id) := by
      rw [hB₂, BiContext.fill_leftContext]
    exact ⟨castDeriv hconcl (.id (B_ctx.leftContext (NestedSequent.box (X₁ + X₂) + Δ)) p Δ_id),
      by simp, by simp⟩

private theorem medial_boxfree_two_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (P K₁ K₂ : NestedSequent Atm) (hP : P.boxes = 0)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {h_ih r₁ r₂ r_out : ℕ}
    (ih₁ : ∀ (C' : Context Atm) (Y₁ Y₂ Δ' : NestedSequent Atm),
      C_r.fill (K₁ + Δ_r) =
        C'.fill (NestedSequent.box Y₁ + NestedSequent.box Y₂ + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.box (Y₁ + Y₂) + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r₁)
    (ih₂ : ∀ (C' : Context Atm) (Y₁ Y₂ Δ' : NestedSequent Atm),
      C_r.fill (K₂ + Δ_r) =
        C'.fill (NestedSequent.box Y₁ + NestedSequent.box Y₂ + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.box (Y₁ + Y₂) + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r₂)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules F4rules b (C_new.fill (K₁ + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (K₂ + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (P + Δ_new)))
    (hmk_h : ∀ C_new Δ_new d₁ d₂,
      (mk C_new Δ_new d₁ d₂).height ≤ 1 + max d₁.height d₂.height)
    (hmk_r : ∀ C_new Δ_new d₁ d₂,
      d₁.cutRank ≤ r₁ → d₂.cutRank ≤ r₂ → (mk C_new Δ_new d₁ d₂).cutRank ≤ r_out)
    (C : Context Atm) (X₁ X₂ Δ : NestedSequent Atm)
    (hΓ : C_r.fill (P + Δ_r) =
      C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_out := by
  have hwrap : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm)
      {S₁ S₂ : NestedSequent Atm}
      (d₁' : Deriv Krules F4rules b S₁) (d₂' : Deriv Krules F4rules b S₂)
      (hh₁ : d₁'.height ≤ h_ih) (hr₁ : d₁'.cutRank ≤ r₁)
      (hh₂ : d₂'.height ≤ h_ih) (hr₂ : d₂'.cutRank ≤ r₂)
      (hp₁ : S₁ = C_new.fill (K₁ + Δ_new)) (hp₂ : S₂ = C_new.fill (K₂ + Δ_new))
      (hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) = C_new.fill (P + Δ_new)),
      ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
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
    (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · obtain ⟨Γ_rest, hboxes, hrest⟩ := split_box_free_two_boxes hP hnode
    have hprem : ∀ K, C_r.fill (K + Δ_r) = (C₀.addInner Γ_rest).fill
        (NestedSequent.box X₁ + NestedSequent.box X₂ + K) := by
      intro K; rw [hC₁, Context.fill_addInner]; congr 1
      calc
        Δ₁ + (K + Δ_r) = (Δ₁ + Δ_r) + K := by ac_rfl
        _ = (NestedSequent.box X₁ + NestedSequent.box X₂ + Γ_rest) + K := by rw [hboxes]
        _ = Γ_rest + (NestedSequent.box X₁ + NestedSequent.box X₂ + K) := by ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C₀.addInner Γ_rest) X₁ X₂ K₁ (hprem K₁)
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C₀.addInner Γ_rest) X₁ X₂ K₂ (hprem K₂)
    refine hwrap (C₀.addInner (Γ_rest + NestedSequent.box (X₁ + X₂))) 0
      d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
    · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
    · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
    · simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
      calc
        Δ₂ + (NestedSequent.box (X₁ + X₂) + Δ) =
            (Δ₂ + Δ) + NestedSequent.box (X₁ + X₂) := by ac_rfl
        _ = (Γ_rest + P) + NestedSequent.box (X₁ + X₂) := by rw [← hrest]
        _ = Γ_rest + NestedSequent.box (X₁ + X₂) + P := by ac_rfl
  · have hm := mem_boxes_of_eq_box_add hP hX₁
    obtain ⟨Δ_r', hΔ_r'⟩ := NestedSequent.mem_boxes_iff.mp hm
    have hΞ : Ξ = P + Δ_r' := cancel_box_left hX₁ hΔ_r'
    let C_pre := fun K ↦ C_out.compose (.addOuter (Δ_o + Δ_r' + K) (Context.box 0 C_in))
    have hprem : ∀ K, C_r.fill (K + Δ_r) =
        (C_pre K).fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
      intro K
      simp only [C_pre, hC₁, hΔ_r', Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, zero_add]; congr 1; ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C_pre K₁) X₁ X₂ Δ (hprem K₁)
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C_pre K₂) X₁ X₂ Δ (hprem K₂)
    let C_new := C_out.addInner
      (Δ_o + Δ_r' + NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)))
    refine hwrap C_new 0 d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
    · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
        Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
    · simp only [C_new, hC₂, hΞ, Context.fill_addInner, add_zero]; congr 1; ac_rfl
  · rcases split_two_boxes_rightAbove hX₂ with
      ⟨hM, Ξ', hΞ', hΔ⟩ | ⟨hM, Ξ', hΞ', hΔ⟩ | ⟨Δ', hΔ', hΞ⟩
    · have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_out.addInner Δ_o).fill
          (NestedSequent.box (C_in.fill (K + Δ_r)) + NestedSequent.box X₂ + Δ) := by
        intro K; simp only [hC₁, hΞ', hΔ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C_out.addInner Δ_o) _ X₂ Δ (hprem K₁)
      obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C_out.addInner Δ_o) _ X₂ Δ (hprem K₂)
      let C_new := C_out.compose (.addOuter (Δ_o + Δ) (Context.box 0 (C_in.addOuter X₂)))
      refine hwrap C_new Δ_r d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, ← hM, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
    · have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_out.addInner Δ_o).fill
          (NestedSequent.box X₁ + NestedSequent.box (C_in.fill (K + Δ_r)) + Δ) := by
        intro K; simp only [hC₁, hΞ', hΔ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C_out.addInner Δ_o) X₁ _ Δ (hprem K₁)
      obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C_out.addInner Δ_o) X₁ _ Δ (hprem K₂)
      let C_new := C_out.compose (.addOuter (Δ_o + Δ) (Context.box 0 (C_in.addOuter X₁)))
      refine hwrap C_new Δ_r d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, ← hM, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
    · have hprem : ∀ K, C_r.fill (K + Δ_r) = (C_out.addInner Δ_o).fill
          (NestedSequent.box X₁ + NestedSequent.box X₂ +
            (Δ' + NestedSequent.box (C_in.fill (K + Δ_r)))) := by
        intro K; simp only [hC₁, hΞ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (C_out.addInner Δ_o) X₁ X₂ _ (hprem K₁)
      obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (C_out.addInner Δ_o) X₁ X₂ _ (hprem K₂)
      let C_new := C_out.compose
        (.addOuter (Δ_o + Δ' + NestedSequent.box (X₁ + X₂)) (Context.box 0 C_in))
      refine hwrap C_new Δ_r d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΔ', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
  · have hprem : ∀ K, C_r.fill (K + Δ_r) = (B_ctx.rightContext (K + Δ_r)).fill
        (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
      intro K; rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih₁ (B_ctx.rightContext (K₁ + Δ_r)) X₁ X₂ Δ (hprem K₁)
    obtain ⟨d₂', hh₂, hr₂⟩ := ih₂ (B_ctx.rightContext (K₂ + Δ_r)) X₁ X₂ Δ (hprem K₂)
    refine hwrap (B_ctx.leftContext (NestedSequent.box (X₁ + X₂) + Δ)) Δ_r
      d₁' d₂' hh₁ hr₁ hh₂ hr₂ ?_ ?_ ?_
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [hB₂, BiContext.fill_leftContext]

private theorem medial_boxfree_one_step {Krules F4rules : Set ℕ} {b : Option ℕ}
    (P K_prem : NestedSequent Atm) (hP : P.boxes = 0)
    (C_r : Context Atm) (Δ_r : NestedSequent Atm)
    {h_ih r_ih : ℕ}
    (ih : ∀ (C' : Context Atm) (Y₁ Y₂ Δ' : NestedSequent Atm),
      C_r.fill (K_prem + Δ_r) =
        C'.fill (NestedSequent.box Y₁ + NestedSequent.box Y₂ + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.box (Y₁ + Y₂) + Δ')),
        d'.height ≤ h_ih ∧ d'.cutRank ≤ r_ih)
    (mk : ∀ (C_new : Context Atm) (Δ_new : NestedSequent Atm),
      Deriv Krules F4rules b (C_new.fill (K_prem + Δ_new)) →
      Deriv Krules F4rules b (C_new.fill (P + Δ_new)))
    (hmk_h : ∀ C_new Δ_new d_new, (mk C_new Δ_new d_new).height ≤ 1 + d_new.height)
    (hmk_r : ∀ C_new Δ_new d_new, (mk C_new Δ_new d_new).cutRank ≤ d_new.cutRank)
    (C : Context Atm) (X₁ X₂ Δ : NestedSequent Atm)
    (hΓ : C_r.fill (P + Δ_r) =
      C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
      d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih :=
  medial_boxfree_two_step P K_prem K_prem hP C_r Δ_r (r₁ := r_ih) (r₂ := r_ih) (r_out := r_ih)
    ih ih (fun C_new Δ_new d₁ _ ↦ mk C_new Δ_new d₁)
    (fun C_new Δ_new d₁ d₂ ↦ le_trans (hmk_h C_new Δ_new d₁) (by omega))
    (fun C_new Δ_new d₁ _ h1 _ ↦ le_trans (hmk_r C_new Δ_new d₁) h1)
    C X₁ X₂ Δ hΓ

private theorem medial_chain_dia_step {Krules F4rules : Set ℕ} {b : Option ℕ} {n k_off : ℕ}
    (A F_inner : Formula Atm) (C_r : Context Atm) (Δs : List (NestedSequent Atm))
    (Δ_last Ξ_r : NestedSequent Atm) (hlen : Δs.length + k_off = n)
    {h_ih r_ih : ℕ}
    (d_orig : Deriv Krules F4rules b (C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r)))
    (hd_orig_h : d_orig.height ≤ 1 + h_ih) (hd_orig_r : d_orig.cutRank ≤ r_ih)
    (ih : ∀ (C' : Context Atm) (Y₁ Y₂ Δ' : NestedSequent Atm),
      C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        C'.fill (NestedSequent.box Y₁ + NestedSequent.box Y₂ + Δ') →
      ∃ d' : Deriv Krules F4rules b (C'.fill (NestedSequent.box (Y₁ + Y₂) + Δ')),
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
    (C : Context Atm) (X₁ X₂ Δ : NestedSequent Atm)
    (hΓ : C_r.fill (NestedSequent.singleton (.dia A) +
      (Context.chain Δs).fill (NestedSequent.box Δ_last) + Ξ_r) =
      C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) :
    ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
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
      (hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) =
        C_new.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs_new).fill (NestedSequent.box Δ_last_new) + Ξ_new)),
      ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
        d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
    intro C_new Δs_new Δ_last_new Ξ_new hlen' _ d₁' hh₁ hr₁ hp hconcl
    refine ⟨castDeriv hconcl
        (mk C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')), ?_, ?_⟩
    · have h1 := hmk_h C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')
      simp only [height_castDeriv] at h1 ⊢; omega
    · have h2 := hmk_r C_new Δs_new Δ_last_new Ξ_new hlen' (castDeriv hp.symm d₁')
      simp only [cutRank_castDeriv] at h2 ⊢; omega
  have hmerge_chain_side : ∀ (C₀ : Context Atm) (Δ₁ Δ₂ Γ_s Z : NestedSequent Atm)
      (hC₁ : ∀ Y, C_r.fill Y = C₀.fill (Δ₁ + Y))
      (hC₂ : ∀ W, C.fill W = C₀.fill (Δ₂ + W))
      (hside_eq : Δ₁ + Ξ_r = NestedSequent.box Z + Γ_s)
      (hnode_eq : Γ_s + NestedSequent.singleton (.dia A) = Δ₂ + Δ)
      (hXZ : M_chain + Z = X₁ + X₂),
      ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
        d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
    intro C₀ Δ₁ Δ₂ Γ_s Z hC₁ hC₂ hside_eq hnode_eq hXZ
    obtain ⟨M_prem, hM_prem⟩ := chain_box_eq Δs (NestedSequent.singleton F_inner + Δ_last)
    have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
        (Context.chain Δs).fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
        (C₀.addInner (Γ_s + NestedSequent.singleton (.dia A))).fill
          (NestedSequent.box M_prem + NestedSequent.box Z + 0) := by
      rw [hC₁, Context.fill_addInner, hM_prem, add_zero]; congr 1
      calc
        Δ₁ + (NestedSequent.singleton (.dia A) + NestedSequent.box M_prem + Ξ_r) =
            (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) + NestedSequent.box M_prem := by ac_rfl
        _ = (NestedSequent.box Z + Γ_s) + NestedSequent.singleton (.dia A) +
            NestedSequent.box M_prem := by rw [hside_eq]
        _ = Γ_s + NestedSequent.singleton (.dia A) +
            (NestedSequent.box M_prem + NestedSequent.box Z) := by ac_rfl
    obtain ⟨d₁', hh₁, hr₁⟩ :=
      ih (C₀.addInner (Γ_s + NestedSequent.singleton (.dia A))) M_prem Z 0 hprem
    cases Δs with
    | nil =>
      have hM1 : M_chain = Δ_last := NestedSequent.box_inj.mp (by simpa using hM_chain.symm)
      have hM2 : M_prem = NestedSequent.singleton F_inner + Δ_last :=
        NestedSequent.box_inj.mp (by simpa using hM_prem.symm)
      refine hwrap (C₀.addInner Γ_s) [] (Δ_last + Z) 0 hlen d₁' hh₁ hr₁ ?_ ?_
      · simp only [Context.fill_addInner, Context.fill_chain_nil, hM2, add_zero]; congr 1; ac_rfl
      · simp only [hC₂, Context.fill_addInner, Context.fill_chain_nil, add_zero]; congr 1
        calc
          Δ₂ + (NestedSequent.box (X₁ + X₂) + Δ) =
              (Δ₂ + Δ) + NestedSequent.box (X₁ + X₂) := by ac_rfl
          _ = (Γ_s + NestedSequent.singleton (.dia A)) + NestedSequent.box (M_chain + Z) := by
            rw [← hnode_eq, ← hXZ]
          _ = Γ_s + (NestedSequent.singleton (.dia A) + NestedSequent.box (Δ_last + Z)) := by
            rw [hM1]; ac_rfl
    | cons Δ₀ Δs' =>
      have hM1 : M_chain = Δ₀ + (Context.chain Δs').fill (NestedSequent.box Δ_last) :=
        NestedSequent.box_inj.mp (by simpa using hM_chain.symm)
      have hM2 : M_prem = Δ₀ + (Context.chain Δs').fill
          (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) :=
        NestedSequent.box_inj.mp (by simpa using hM_prem.symm)
      refine hwrap (C₀.addInner Γ_s) ((Δ₀ + Z) :: Δs') Δ_last 0 (by simpa using hlen)
        d₁' hh₁ hr₁ ?_ ?_
      · simp only [Context.fill_addInner, Context.fill_chain_cons, hM2, add_zero]; congr 1; ac_rfl
      · simp only [hC₂, Context.fill_addInner, Context.fill_chain_cons, add_zero]; congr 1
        calc
          Δ₂ + (NestedSequent.box (X₁ + X₂) + Δ) =
              (Δ₂ + Δ) + NestedSequent.box (X₁ + X₂) := by ac_rfl
          _ = (Γ_s + NestedSequent.singleton (.dia A)) + NestedSequent.box (M_chain + Z) := by
            rw [← hnode_eq, ← hXZ]
          _ = Γ_s + (NestedSequent.singleton (.dia A) + NestedSequent.box (Δ₀ + Z +
                (Context.chain Δs').fill (NestedSequent.box Δ_last))) := by
            rw [hM1]; ac_rfl
  rcases Context.overlap C_r C
    (NestedSequent.singleton (.dia A) + B_chain + Ξ_r)
    (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) hΓ with
    ⟨C₀, Δ₁, Δ₂, hC₁, hC₂, hnode⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₁, hC₁, hC₂⟩ |
    ⟨C_out, Δ_o, Ξ, C_in, hX₂, hC₁, hC₂⟩ |
    ⟨B_ctx, hB₁, hB₂⟩
  · have hhm₁ : X₁ ∈ ({M_chain} + (Δ₁ + Ξ_r).boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hnode
      simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, zero_add, hB_M,
        NestedSequent.boxes_box] at hb
      have hm : X₁ ∈ Δ₂.boxes + ({X₁} + {X₂} + Δ.boxes) := by simp
      rw [← hb] at hm
      simp only [NestedSequent.boxes_add, Multiset.mem_add, Multiset.mem_singleton] at hm ⊢
      tauto
    rcases Multiset.mem_add.mp hhm₁ with hM1 | hS1
    · rw [Multiset.mem_singleton] at hM1
      have hrest₁ : Δ₁ + Ξ_r + NestedSequent.singleton (.dia A) =
          Δ₂ + (NestedSequent.box X₂ + Δ) := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₁)
        calc
          NestedSequent.box X₁ + (Δ₁ + Ξ_r + NestedSequent.singleton (.dia A)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
            rw [hB_M, hM1]; ac_rfl
          _ = Δ₂ + (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := hnode
          _ = NestedSequent.box X₁ + (Δ₂ + (NestedSequent.box X₂ + Δ)) := by ac_rfl
      have hm₂ : X₂ ∈ (Δ₁ + Ξ_r).boxes := by
        have hb := congrArg NestedSequent.boxes hrest₁
        simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, add_zero,
          NestedSequent.boxes_box] at hb
        have hm : X₂ ∈ Δ₂.boxes + ({X₂} + Δ.boxes) := by simp
        rw [NestedSequent.boxes_add]
        rwa [← hb] at hm
      obtain ⟨Γ_s, hΓ_s⟩ := NestedSequent.mem_boxes_iff.mp hm₂
      have hnode_eq : Γ_s + NestedSequent.singleton (.dia A) = Δ₂ + Δ := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₂)
        calc
          NestedSequent.box X₂ + (Γ_s + NestedSequent.singleton (.dia A)) =
              Δ₁ + Ξ_r + NestedSequent.singleton (.dia A) := by rw [hΓ_s]; ac_rfl
          _ = Δ₂ + (NestedSequent.box X₂ + Δ) := hrest₁
          _ = NestedSequent.box X₂ + (Δ₂ + Δ) := by ac_rfl
      exact hmerge_chain_side C₀ Δ₁ Δ₂ Γ_s X₂ hC₁ hC₂ hΓ_s hnode_eq (by rw [hM1])
    · obtain ⟨Γ_a, hΓ_a⟩ := NestedSequent.mem_boxes_iff.mp hS1
      have hrest₁ : B_chain + Γ_a + NestedSequent.singleton (.dia A) =
          Δ₂ + (NestedSequent.box X₂ + Δ) := by
        apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₁)
        calc
          NestedSequent.box X₁ + (B_chain + Γ_a + NestedSequent.singleton (.dia A)) =
              Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) := by
            have h1 : Δ₁ + (NestedSequent.singleton (.dia A) + B_chain + Ξ_r) =
                (Δ₁ + Ξ_r) + B_chain + NestedSequent.singleton (.dia A) := by ac_rfl
            rw [h1, hΓ_a]; ac_rfl
          _ = Δ₂ + (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := hnode
          _ = NestedSequent.box X₁ + (Δ₂ + (NestedSequent.box X₂ + Δ)) := by ac_rfl
      have hhm₂ : X₂ ∈ ({M_chain} + Γ_a.boxes : Multiset (NestedSequent Atm)) := by
        have hb := congrArg NestedSequent.boxes hrest₁
        simp only [NestedSequent.boxes_add, NestedSequent.boxes_singleton, add_zero, hB_M,
          NestedSequent.boxes_box] at hb
        have hm : X₂ ∈ Δ₂.boxes + ({X₂} + Δ.boxes) := by simp
        rwa [← hb] at hm
      rcases Multiset.mem_add.mp hhm₂ with hM2 | hS2
      · rw [Multiset.mem_singleton] at hM2
        have hnode_eq : Γ_a + NestedSequent.singleton (.dia A) = Δ₂ + Δ := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₂)
          calc
            NestedSequent.box X₂ + (Γ_a + NestedSequent.singleton (.dia A)) =
                B_chain + Γ_a + NestedSequent.singleton (.dia A) := by rw [hB_M, hM2]; ac_rfl
            _ = Δ₂ + (NestedSequent.box X₂ + Δ) := hrest₁
            _ = NestedSequent.box X₂ + (Δ₂ + Δ) := by ac_rfl
        exact hmerge_chain_side C₀ Δ₁ Δ₂ Γ_a X₁ hC₁ hC₂ hΓ_a hnode_eq (by rw [hM2, add_comm])
      · obtain ⟨Γ_s, hΓ_s⟩ := NestedSequent.mem_boxes_iff.mp hS2
        have hboxes : Δ₁ + Ξ_r = NestedSequent.box X₁ + NestedSequent.box X₂ + Γ_s := by
          rw [hΓ_a, hΓ_s]; ac_rfl
        have hrest₂ : B_chain + Γ_s + NestedSequent.singleton (.dia A) = Δ₂ + Δ := by
          apply NestedSequent.add_left_cancel (Δ := NestedSequent.box X₂)
          calc
            NestedSequent.box X₂ + (B_chain + Γ_s + NestedSequent.singleton (.dia A)) =
                B_chain + Γ_a + NestedSequent.singleton (.dia A) := by rw [hΓ_s]; ac_rfl
            _ = Δ₂ + (NestedSequent.box X₂ + Δ) := hrest₁
            _ = NestedSequent.box X₂ + (Δ₂ + Δ) := by ac_rfl
        have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
            (Context.chain Δs).fill
              (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
            (C₀.addInner (Γ_s + NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))).fill
              (NestedSequent.box X₁ + NestedSequent.box X₂ + 0) := by
          rw [hC₁, Context.fill_addInner, add_zero]; congr 1
          calc
            Δ₁ + (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
                (Δ₁ + Ξ_r) + NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by ac_rfl
            _ = (NestedSequent.box X₁ + NestedSequent.box X₂ + Γ_s) +
                NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) := by rw [hboxes]
            _ = Γ_s + NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill
                  (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) +
                (NestedSequent.box X₁ + NestedSequent.box X₂) := by ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih _ X₁ X₂ 0 hprem
        refine hwrap (C₀.addInner (Γ_s + NestedSequent.box (X₁ + X₂))) Δs Δ_last 0 hlen
          d₁' hh₁ hr₁ ?_ ?_
        · simp only [Context.fill_addInner, add_zero]; congr 1; ac_rfl
        · simp only [hC₂, Context.fill_addInner, add_zero]; congr 1
          calc
            Δ₂ + (NestedSequent.box (X₁ + X₂) + Δ) =
                (Δ₂ + Δ) + NestedSequent.box (X₁ + X₂) := by ac_rfl
            _ = (B_chain + Γ_s + NestedSequent.singleton (.dia A)) +
                NestedSequent.box (X₁ + X₂) := by rw [← hrest₂]
            _ = Γ_s + NestedSequent.box (X₁ + X₂) + (NestedSequent.singleton (.dia A) +
                (Context.chain Δs).fill (NestedSequent.box Δ_last)) := by
              dsimp only [B_chain]; ac_rfl
  · have hX₁' : NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
        Ξ + NestedSequent.box (C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) := by
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            NestedSequent.singleton (.dia A) + B_chain + Ξ_r := by ac_rfl
        _ = Ξ + NestedSequent.box
            (C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) := hX₁
    have hdia_mem : Formula.dia A ∈ Ξ.formulas := by
      have hf := congrArg NestedSequent.formulas hX₁'
      simp only [NestedSequent.formulas_add, NestedSequent.formulas_singleton,
        NestedSequent.formulas_box, add_zero] at hf
      have hm : Formula.dia A ∈ ({Formula.dia A} + (B_chain.formulas + Ξ_r.formulas) :
          Multiset (Formula Atm)) := by simp
      rwa [hf] at hm
    obtain ⟨Ξ', hΞ'⟩ := NestedSequent.mem_formulas_iff.mp hdia_mem
    have hrest : B_chain + Ξ_r = Ξ' +
        NestedSequent.box (C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) := by
      apply NestedSequent.add_left_cancel (Δ := NestedSequent.singleton (.dia A))
      calc
        NestedSequent.singleton (.dia A) + (B_chain + Ξ_r) =
            Ξ + NestedSequent.box
              (C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) := hX₁'
        _ = NestedSequent.singleton (.dia A) + (Ξ' + NestedSequent.box
              (C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ))) := by rw [hΞ']; ac_rfl
    have hm : C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) ∈
        ({M_chain} + Ξ_r.boxes : Multiset (NestedSequent Atm)) := by
      have hb := congrArg NestedSequent.boxes hrest
      simp only [NestedSequent.boxes_add, hB_M, NestedSequent.boxes_box] at hb
      have hmem : C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) ∈
          Ξ'.boxes + {C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)} := by simp
      rwa [← hb] at hmem
    rcases Multiset.mem_add.mp hm with hbox | hΞr
    · rw [Multiset.mem_singleton] at hbox
      have hB_eq : B_chain = (Context.box 0 C_in).fill
          (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
        simp only [Context.fill_box, zero_add]; rw [hB_M, hbox]
      have hΞr' : Ξ_r = Ξ' := by
        apply NestedSequent.add_left_cancel (Δ := B_chain)
        calc
          B_chain + Ξ_r = Ξ' + NestedSequent.box
              (C_in.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)) := hrest
          _ = B_chain + Ξ' := by rw [hB_M, hbox]; ac_rfl
      rcases chain_box_shift F_inner Δs Δ_last (Context.box 0 C_in)
        (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ)
        (NestedSequent.box (X₁ + X₂) + Δ) hB_eq with
        ⟨hroot, _⟩ |
        ⟨Δ_out, h_out⟩ |
        ⟨Δs', Δ_last', C_pre_sub, hlen', hpreX, hpreY, hinY⟩ |
        ⟨Δs_pre, Δ_mid, Δs_t, Γ₁_i, X'_i, hΔs_eq, hΔ_mid, hX_i, hinY⟩
      · cases hroot
      · have h_out' : NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)) + 0 =
            NestedSequent.box M_chain + Δ_out := by
          simpa [B_chain, hM_chain] using h_out
        rcases NestedSequent.box_add_eq_box_add h_out' with ⟨hsub, hΔout0⟩ | ⟨_, h0, _⟩
        · subst hΔout0
          have hconcl : C.fill (NestedSequent.box (X₁ + X₂) + Δ) = C_r.fill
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
            C_pre.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
          simp only [C_pre, hC₁, hΞr', hpreX, Context.fill_compose, Context.fill_addOuter]
          congr 1; ac_rfl
        obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X₁ X₂ Δ hprem
        refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs' Δ_last' 0 (by omega) d₁' hh₁ hr₁ ?_ ?_
        · simp only [C_pre, hpreY, Context.fill_compose, Context.fill_addOuter,
            Context.fill_addInner, add_zero]; congr 1; ac_rfl
        · have hinY' : NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)) =
              (Context.chain Δs').fill (NestedSequent.box Δ_last') := by simpa using hinY
          simp only [hC₂, hΞ', hinY', Context.fill_addInner, add_zero]; congr 1; ac_rfl
      · obtain ⟨M_t, hM_t⟩ := chain_box_eq Δs_t Δ_last
        obtain ⟨M_tp, hM_tp⟩ := chain_box_eq Δs_t (NestedSequent.singleton F_inner + Δ_last)
        have hX_i' : NestedSequent.box X₁ + NestedSequent.box X₂ + Δ =
            X'_i + NestedSequent.box M_t := by
          simpa [hM_t] using hX_i
        have hswallow_merge : ∀ (Z X'_rem : NestedSequent Atm)
            (hX'_eq : X'_i = NestedSequent.box Z + X'_rem)
            (hΔ_eq : Δ = X'_rem) (hMZ : M_t + Z = X₁ + X₂),
            ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
              d'.height ≤ 1 + h_ih ∧ d'.cutRank ≤ r_ih := by
          intro Z X'_rem hX'_eq hΔ_eq hMZ
          let C_pre := C_out.compose
            (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
              ((Context.chain Δs_pre).compose (Context.box 0 (.hole (Γ₁_i + X'_rem)))))
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
              C_pre.fill (NestedSequent.box M_tp + NestedSequent.box Z + 0) := by
            simp only [C_pre, hC₁, hΞr', hΔs_eq, hΔ_mid, hX'_eq, fill_chain_append,
              Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
              Context.fill_box, Context.fill_hole, hM_tp, zero_add, add_zero]
            congr 1; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre M_tp Z 0 hprem
          let C_new := C_out.addInner (Δ_o + Ξ')
          have hinY' : NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)) =
              (Context.chain Δs_pre).fill
                (NestedSequent.box (Γ₁_i + (NestedSequent.box (X₁ + X₂) + Δ))) := by
            simpa using hinY
          cases Δs_t with
          | nil =>
            have hMt1 : M_t = Δ_last := NestedSequent.box_inj.mp (by simpa using hM_t.symm)
            have hMt2 : M_tp = NestedSequent.singleton F_inner + Δ_last :=
              NestedSequent.box_inj.mp (by simpa using hM_tp.symm)
            let Δs_new := Δs_pre ++ [Γ₁_i + X'_rem]
            refine hwrap C_new Δs_new (Δ_last + Z) 0 (by rw [← hlen, hΔs_eq]; simp [Δs_new])
              d₁' hh₁ hr₁ ?_ ?_
            · simp only [C_pre, C_new, Δs_new, hMt2, fill_chain_append,
                Context.fill_chain_cons, Context.fill_chain_nil, Context.fill_compose,
                Context.fill_addOuter, Context.fill_box, Context.fill_hole, Context.fill_addInner,
                zero_add, add_zero]; congr 1; ac_rfl
            · simp only [C_new, Δs_new, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
                Context.fill_chain_nil, Context.fill_addInner, add_zero]
              rw [hinY', hΔ_eq, ← hMZ, hMt1]; congr 1; ac_rfl
          | cons Δ_t0 Δs_t' =>
            have hMt1 : M_t = Δ_t0 + (Context.chain Δs_t').fill (NestedSequent.box Δ_last) :=
              NestedSequent.box_inj.mp (by simpa using hM_t.symm)
            have hMt2 : M_tp = Δ_t0 + (Context.chain Δs_t').fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) :=
              NestedSequent.box_inj.mp (by simpa using hM_tp.symm)
            let Δs_new := Δs_pre ++ ((Γ₁_i + X'_rem) :: (Δ_t0 + Z) :: Δs_t')
            refine hwrap C_new Δs_new Δ_last 0 (by rw [← hlen, hΔs_eq]; simp [Δs_new])
              d₁' hh₁ hr₁ ?_ ?_
            · simp only [C_pre, C_new, Δs_new, hMt2, fill_chain_append,
                Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
                Context.fill_box, Context.fill_hole, Context.fill_addInner,
                zero_add, add_zero]; congr 1; ac_rfl
            · simp only [C_new, Δs_new, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
                Context.fill_addInner, add_zero]
              rw [hinY', hΔ_eq, ← hMZ, hMt1]; congr 1; ac_rfl
        rcases split_two_boxes_rightAbove hX_i' with
          ⟨hM1, X'_rem, hX'_eq, hΔ_eq⟩ | ⟨hM2, X'_rem, hX'_eq, hΔ_eq⟩ | ⟨Δ', hΔ', hX'_eq⟩
        · exact hswallow_merge X₂ X'_rem hX'_eq hΔ_eq (by rw [hM1])
        · exact hswallow_merge X₁ X'_rem hX'_eq hΔ_eq (by rw [hM2, add_comm])
        · let C_pre := C_out.compose
            (.addOuter (Δ_o + Ξ' + NestedSequent.singleton (.dia A))
              ((Context.chain Δs_pre).compose (Context.box 0 (.hole Γ₁_i))))
          let Δ_prem := Δ' + (Context.chain Δs_t).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last))
          have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
              C_pre.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ_prem) := by
            simp only [C_pre, Δ_prem, hC₁, hΞr', hΔs_eq, hΔ_mid, hX'_eq, fill_chain_append,
              Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
              Context.fill_box, Context.fill_hole, zero_add]; congr 1; ac_rfl
          obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X₁ X₂ Δ_prem hprem
          let Δs_new := Δs_pre ++ ((Γ₁_i + Δ' + NestedSequent.box (X₁ + X₂)) :: Δs_t)
          refine hwrap (C_out.addInner (Δ_o + Ξ')) Δs_new Δ_last 0
            (by rw [← hlen, hΔs_eq]; simp [Δs_new]) d₁' hh₁ hr₁ ?_ ?_
          · simp only [C_pre, Δs_new, Δ_prem, fill_chain_append,
              Context.fill_chain_cons, Context.fill_compose, Context.fill_addOuter,
              Context.fill_box, Context.fill_hole, Context.fill_addInner,
              zero_add, add_zero]; congr 1; ac_rfl
          · have hinY' : NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)) =
                (Context.chain Δs_pre).fill
                  (NestedSequent.box (Γ₁_i + (NestedSequent.box (X₁ + X₂) + Δ))) := by
              simpa using hinY
            simp only [Δs_new, hC₂, hΞ', fill_chain_append, Context.fill_chain_cons,
              Context.fill_addInner, add_zero]
            rw [hinY', hΔ', ← hM_t]; congr 1; ac_rfl
    · obtain ⟨Ξ_r', hΞ_r'⟩ := NestedSequent.mem_boxes_iff.mp hΞr
      have hΞ'_eq : Ξ' = B_chain + Ξ_r' := cancel_box_left hrest hΞ_r'
      let C_pre := C_out.compose
        (.addOuter (Δ_o + Ξ_r' + NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)))
          (Context.box 0 C_in))
      have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          C_pre.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
        simp only [C_pre, hC₁, hΞ_r', Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih C_pre X₁ X₂ Δ hprem
      let C_new := C_out.addInner
        (Δ_o + Ξ_r' + NestedSequent.box (C_in.fill (NestedSequent.box (X₁ + X₂) + Δ)))
      refine hwrap C_new Δs Δ_last 0 hlen d₁' hh₁ hr₁ ?_ ?_
      · simp only [C_pre, C_new, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, Context.fill_addInner, zero_add, add_zero]; congr 1; ac_rfl
      · simp only [C_new, hC₂, hΞ', hΞ'_eq, B_chain, Context.fill_addInner, add_zero]
        congr 1; ac_rfl
  · rcases split_two_boxes_rightAbove hX₂ with
      ⟨hM, Ξ', hΞ', hΔ⟩ | ⟨hM, Ξ', hΞ', hΔ⟩ | ⟨Δ', hΔ', hΞ⟩
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C_out.addInner Δ_o).fill (NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)) +
            NestedSequent.box X₂ + Δ) := by
        simp only [hC₁, hΞ', hΔ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner Δ_o) _ X₂ Δ hprem
      let C_new := C_out.compose (.addOuter (Δ_o + Δ) (Context.box 0 (C_in.addOuter X₂)))
      refine hwrap C_new Δs Δ_last Ξ_r hlen d₁' hh₁ hr₁ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, ← hM, B_chain, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C_out.addInner Δ_o).fill (NestedSequent.box X₁ + NestedSequent.box (C_in.fill
            (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)) + Δ) := by
        simp only [hC₁, hΞ', hΔ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner Δ_o) X₁ _ Δ hprem
      let C_new := C_out.compose (.addOuter (Δ_o + Δ) (Context.box 0 (C_in.addOuter X₁)))
      refine hwrap C_new Δs Δ_last Ξ_r hlen d₁' hh₁ hr₁ ?_ ?_
      · simp only [C_new, Context.fill_addInner, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
      · simp only [C_new, hC₂, ← hM, B_chain, Context.fill_compose, Context.fill_addOuter,
          Context.fill_box, zero_add]; congr 1; ac_rfl
    · have hprem : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain Δs).fill
            (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r) =
          (C_out.addInner Δ_o).fill (NestedSequent.box X₁ + NestedSequent.box X₂ +
            (Δ' + NestedSequent.box (C_in.fill (NestedSequent.singleton (.dia A) +
              (Context.chain Δs).fill
                (NestedSequent.box (NestedSequent.singleton F_inner + Δ_last)) + Ξ_r)))) := by
        simp only [hC₁, hΞ, Context.fill_addInner]; congr 1; ac_rfl
      obtain ⟨d₁', hh₁, hr₁⟩ := ih (C_out.addInner Δ_o) X₁ X₂ _ hprem
      let C_new := C_out.compose
        (.addOuter (Δ_o + Δ' + NestedSequent.box (X₁ + X₂)) (Context.box 0 C_in))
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
          (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
      rw [hB₁, BiContext.fill_rightContext]
    obtain ⟨d₁', hh₁, hr₁⟩ := ih _ X₁ X₂ Δ hprem
    refine hwrap (B_ctx.leftContext (NestedSequent.box (X₁ + X₂) + Δ)) Δs Δ_last Ξ_r hlen
      d₁' hh₁ hr₁ ?_ ?_
    · rw [BiContext.fill_rightContext, BiContext.fill_leftContext]
    · rw [hB₂, BiContext.fill_leftContext]

/-! ### Main Medial Admissibility Theorem -/

/-- Height- and cut-rank-preserving admissibility of modal merging (`medial`):
from `Γ { [X₁], [X₂], Δ }` derive `Γ { [X₁, X₂], Δ }`. -/
theorem medial_admissible {Krules F4rules : Set ℕ} {b : Option ℕ} :
    ∀ (h : ℕ) {Γ : NestedSequent Atm} (d : Deriv Krules F4rules b Γ),
      d.height ≤ h →
      ∀ (C : Context Atm) (X₁ X₂ Δ : NestedSequent Atm),
        Γ = C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) →
        ∃ d' : Deriv Krules F4rules b (C.fill (NestedSequent.box (X₁ + X₂) + Δ)),
          d'.height ≤ h ∧ d'.cutRank ≤ d.cutRank
  | 0, _, .id C_id p Δ_id, _, C, X₁, X₂, Δ, hΓ =>
      medial_id_step C_id p Δ_id C X₁ X₂ Δ hΓ
  | 0, _, .or _ _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | 0, _, .and _ _ _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | 0, _, .box _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | 0, _, .dia _ _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | 0, _, .diak _ _ _ _ _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | 0, _, .dia4 _ _ _ _ _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | 0, _, .cut _ _ _ _ _ _, hd, _, _, _, _, _ => by simp at hd
  | h + 1, _, .id C_id p Δ_id, _, C, X₁, X₂, Δ, hΓ => by
      rcases medial_id_step C_id p Δ_id C X₁ X₂ Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, hr⟩
  | h + 1, _, .or C_r A B Δ_r d₁, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_or] at hd
      rcases medial_boxfree_one_step (NestedSequent.singleton (.or A B))
          (NestedSequent.singleton A + NestedSequent.singleton B) (by simp) C_r Δ_r
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C_new Δ_new d_new ↦ .or C_new A B Δ_new d_new)
          (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) C X₁ X₂ Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .box C_r A Δ_r d₁, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_box] at hd
      rcases medial_boxfree_one_step (NestedSequent.singleton (.box A))
          (NestedSequent.box (NestedSequent.singleton A)) (by simp) C_r Δ_r
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C_new Δ_new d_new ↦ .box C_new A Δ_new d_new)
          (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) C X₁ X₂ Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .and C_r A B Δ_r d₁ d₂, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_and] at hd
      rcases medial_boxfree_two_step (NestedSequent.singleton (.and A B))
          (NestedSequent.singleton A) (NestedSequent.singleton B) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₂.cutRank) (r_out := max d₁.cutRank d₂.cutRank)
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₂ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C_new Δ_new d₁' d₂' ↦ .and C_new A B Δ_new d₁' d₂')
          (fun _ _ _ _ ↦ le_rfl)
          (fun _ _ _ _ h1 h2 ↦ by simp; omega)
          C X₁ X₂ Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .dia C_r A Δ_r Ξ_r d₁, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_dia] at hd
      have hΓ' : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
        simpa using hΓ
      have h_eq_d : C_r.fill (NestedSequent.singleton (.dia A) +
          (Context.chain ([] : List (NestedSequent Atm))).fill (NestedSequent.box Δ_r) + Ξ_r) =
          C_r.fill (NestedSequent.singleton (.dia A) + NestedSequent.box Δ_r + Ξ_r) := by simp
      rcases medial_chain_dia_step (k_off := 0) A A C_r [] Δ_r Ξ_r rfl
          (castDeriv h_eq_d (.dia C_r A Δ_r Ξ_r d₁)) (by simp; omega) (by simp)
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' (by simpa using h'))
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
          C X₁ X₂ Δ hΓ' with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .diak hn C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_diak] at hd
      rcases medial_chain_dia_step (k_off := 1) A A C_r Δs Δ_last Ξ_r hlen
          (.diak hn C_r A Δs Δ_last Ξ_r hlen d₁) (by simp; omega) (by simp)
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .diak hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C X₁ X₂ Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_dia4] at hd
      rcases medial_chain_dia_step (k_off := 2) A (.dia A) C_r Δs Δ_last Ξ_r hlen
          (.dia4 hn C_r A Δs Δ_last Ξ_r hlen d₁) (by simp; omega) (by simp)
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C_new Δs_new Δ_last_new Ξ_new hlen' d_new ↦
            .dia4 hn C_new A Δs_new Δ_last_new Ξ_new hlen' d_new)
          (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ ↦ le_rfl) C X₁ X₂ Δ hΓ with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩
  | h + 1, _, .cut C_r A Δ_r hbound d₁ d₂, hd, C, X₁, X₂, Δ, hΓ => by
      simp only [Deriv.height_cut] at hd
      have hΓ' : C_r.fill (0 + Δ_r) =
          C.fill (NestedSequent.box X₁ + NestedSequent.box X₂ + Δ) := by
        simpa using hΓ
      rcases medial_boxfree_two_step (0 : NestedSequent Atm)
          (NestedSequent.singleton A) (NestedSequent.singleton A.neg) (by simp) C_r Δ_r
          (r₁ := d₁.cutRank) (r₂ := d₂.cutRank)
          (r_out := max A.degree (max d₁.cutRank d₂.cutRank))
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₁ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C' Y₁ Y₂ Δ' h' ↦ medial_admissible h d₂ (by omega) C' Y₁ Y₂ Δ' h')
          (fun C_new Δ_new d₁' d₂' ↦
            castDeriv (by simp) (.cut C_new A Δ_new hbound d₁' d₂'))
          (fun _ _ _ _ ↦ by simp)
          (fun _ _ _ _ h1 h2 ↦ by simp; omega)
          C X₁ X₂ Δ hΓ' with ⟨d', hh, hr⟩
      exact ⟨d', by omega, by simpa using hr⟩

end MedialAdmissibility

end

end Papers.arxiv_2406_09300
