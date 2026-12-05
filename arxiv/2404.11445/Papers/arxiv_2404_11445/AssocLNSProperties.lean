module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Olarte, Elaine Pimentel,
   "Multi-modalities and non-commutativity/associativity in functorial linear logic: a case
   study", arXiv:2404.11445, https://arxiv.org/abs/2404.11445. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11445.AssocLNS

/-! # Preorder Characterization and Modal Independence in Associative `LNS_Σ`

This module proves unprovability, non-canonicity, and modal/substructural independence theorems
for the associative multi-modal linear nested sequent calculus `AssocLNSProof` from
Carlos Olarte and Elaine Pimentel, *"Multi-modalities and non-commutativity/associativity in
functorial linear logic: a case study"* (`arXiv:2404.11445`).

## Main results

- `assocLNS_bang_atom_iff` and `assocLNS_non_canonical`: for atomic `p`, `!ᵇ p ⇒ !ᵃ p` is
  derivable in associative `LNS_Σ` iff `a ≤ b` (`main.tex:454-462`).
- `assocLNS_not_T_of_not_mem`: dereliction `!ⁱ p ⇒ p` fails when `T ∉ f(i)` (`main.tex:475-506`).
- `assocLNS_not_4_of_not_mem`: persistence `!ⁱ p ⇒ !ⁱ !ⁱ p` fails when `4 ∉ f(i)`
  (`main.tex:475-506`).
- `assocLNS_not_E_of_not_mem`: exchange `!ⁱ a, b ⇒ b ⊗ !ⁱ a` fails when `E ∉ f(i)`
  (`main.tex:484, 683`).
-/

public section

namespace Papers.arxiv_2404_11445

universe u v

private def OnlyAtomOrBang {I : Type u} {Atom : Type v} (b : I) (p : Atom)
    (Γ : List (Formula I Atom)) : Prop :=
  ∀ F ∈ Γ, F = .atom p ∨ F = .bang b (.atom p)

private lemma onlyAtomOrBang_append_iff {I : Type u} {Atom : Type v} {b : I} {p : Atom}
    {Γ₁ Γ₂ : List (Formula I Atom)} :
    OnlyAtomOrBang b p (Γ₁ ++ Γ₂) ↔ OnlyAtomOrBang b p Γ₁ ∧ OnlyAtomOrBang b p Γ₂ := by
  constructor
  · intro h
    exact ⟨fun F hF ↦ h F (List.mem_append_left _ hF),
      fun F hF ↦ h F (List.mem_append_right _ hF)⟩
  · rintro ⟨h₁, h₂⟩ F hF
    rcases List.mem_append.mp hF with hF | hF
    · exact h₁ F hF
    · exact h₂ F hF

/-- Reusable refutation principle for `AssocLNSProof`: if an invariant `Inv` keeps every
single-component antecedent in atoms/bangs and every succedent in atoms/bangs/tensors, and is
preserved bottom-up across the active rules, then no sequent satisfying `Inv` is provable. -/
private lemma assocLNS_no_of_inv {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} (Inv : AssocLNS I Atom → Prop)
    (hLhs : ∀ Γ G, Inv (.single ⟨Γ, G⟩) →
      ∀ F ∈ Γ, (∃ x, F = .atom x) ∨ (∃ j A, F = .bang j A))
    (hRhs : ∀ Γ F, Inv (.single ⟨Γ, some F⟩) →
      (∃ x, F = .atom x) ∨ (∃ j A, F = .bang j A) ∨ (∃ A B, F = .tensor A B))
    (hInit : ∀ A, Inv (.single ⟨[A], some A⟩) → False)
    (hTensorR : ∀ Γ₁ Γ₂ A B, Inv (.single ⟨Γ₁ ++ Γ₂, some (.tensor A B)⟩) →
      Inv (.single ⟨Γ₁, some A⟩) ∨ Inv (.single ⟨Γ₂, some B⟩))
    (hC : ∀ Γ₁ Δ Γ₂ G, List.AllHasFunctorialAxiom sig .C Δ →
      Inv (.single ⟨Γ₁ ++ Δ ++ Γ₂, G⟩) → Inv (.single ⟨Γ₁ ++ Δ ++ Δ ++ Γ₂, G⟩))
    (hW : ∀ Γ₁ Δ Γ₂ G, List.AllHasFunctorialAxiom sig .W Δ →
      Inv (.single ⟨Γ₁ ++ Δ ++ Γ₂, G⟩) → Inv (.single ⟨Γ₁ ++ Γ₂, G⟩))
    (hE : ∀ Γ₁ Δ₁ Δ₂ Γ₂ G,
      (List.AllHasFunctorialAxiom sig .E Δ₁ ∨ List.AllHasFunctorialAxiom sig .E Δ₂) →
      Inv (.single ⟨Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂, G⟩) → Inv (.single ⟨Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂, G⟩))
    (hBangR : ∀ Γ i F, Inv (.single ⟨Γ, some (.bang i F)⟩) →
      Inv (.nest ⟨Γ, none⟩ (.unfinished, i) (.single ⟨[], some F⟩)))
    (hBangK : ∀ Γ Δ i j F G H, j ∈ upset i →
      Inv (.nest ⟨Γ ++ [.bang j F], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)) →
      Inv (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨F :: Δ, H⟩)))
    (hBang4 : ∀ Γ Δ i j F G H, j ∈ sig.upsetFour i →
      Inv (.nest ⟨Γ ++ [.bang j F], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)) →
      Inv (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨.bang j F :: Δ, H⟩)))
    (hRel : ∀ Δ i G H, (G = none ∨ H = none) →
      Inv (.nest ⟨[], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)) →
      Inv (.single ⟨Δ, H⟩))
    (hBangD : ∀ Γ i F G, FunctorialAxiom.D ∈ sig.axioms i →
      Inv (.single ⟨Γ ++ [.bang i F], G⟩) →
      Inv (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨[F], none⟩)))
    (hBangT : ∀ Γ₁ Γ₂ i F G, FunctorialAxiom.T ∈ sig.axioms i →
      Inv (.single ⟨Γ₁ ++ [.bang i F] ++ Γ₂, G⟩) →
      Inv (.single ⟨Γ₁ ++ [F] ++ Γ₂, G⟩)) :
    ∀ {G : AssocLNS I Atom}, AssocLNSProof sig G → Inv G → False := by
  intro G hproof
  induction hproof with
  | init A => exact hInit A
  | oneR =>
    intro hinv
    rcases hRhs _ _ hinv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @oneL Γ₁ Γ₂ rhs _ _ =>
    intro hinv
    rcases hLhs _ _ hinv .one (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | zeroL Γ₁ Γ₂ rhs =>
    intro hinv
    rcases hLhs _ _ hinv .zero (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @tensorL Γ₁ Γ₂ A B rhs _ _ =>
    intro hinv
    rcases hLhs _ _ hinv (.tensor A B) (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @tensorR Γ₁ Γ₂ A B _ _ ih₁ ih₂ =>
    intro hinv
    rcases hTensorR Γ₁ Γ₂ A B hinv with h1 | h2
    · exact ih₁ h1
    · exact ih₂ h2
  | @limpR Γ A B _ _ =>
    intro hinv
    rcases hRhs _ _ hinv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @limpL Γ₁ Δ Γ₂ A B rhs _ _ _ _ =>
    intro hinv
    rcases hLhs _ _ hinv (.limp A B) (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @blaR Γ A B _ _ =>
    intro hinv
    rcases hRhs _ _ hinv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @blaL Γ₁ Δ Γ₂ A B rhs _ _ _ _ =>
    intro hinv
    rcases hLhs _ _ hinv (.bla B A) (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @withL1 Γ₁ Γ₂ A B rhs _ _ =>
    intro hinv
    rcases hLhs _ _ hinv (.with A B) (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @withL2 Γ₁ Γ₂ A B rhs _ _ =>
    intro hinv
    rcases hLhs _ _ hinv (.with A B) (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @withR Γ A B _ _ _ _ =>
    intro hinv
    rcases hRhs _ _ hinv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @oplusL Γ₁ Γ₂ A B rhs _ _ _ _ =>
    intro hinv
    rcases hLhs _ _ hinv (.oplus A B) (by simp) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @oplusR1 Γ A B _ _ =>
    intro hinv
    rcases hRhs _ _ hinv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @oplusR2 Γ A B _ _ =>
    intro hinv
    rcases hRhs _ _ hinv with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | @contraction Γ₁ Δ Γ₂ rhs hCx _ ih => exact fun h ↦ ih (hC Γ₁ Δ Γ₂ rhs hCx h)
  | @weakening Γ₁ Δ Γ₂ rhs hWx _ ih => exact fun h ↦ ih (hW Γ₁ Δ Γ₂ rhs hWx h)
  | @exchange1 Γ₁ Δ₁ Δ₂ Γ₂ rhs hEx _ ih => exact fun h ↦ ih (hE Γ₁ Δ₁ Δ₂ Γ₂ rhs (Or.inl hEx) h)
  | @exchange2 Γ₁ Δ₁ Δ₂ Γ₂ rhs hEx _ ih => exact fun h ↦ ih (hE Γ₁ Δ₁ Δ₂ Γ₂ rhs (Or.inr hEx) h)
  | @bangR Γ i F _ ih => exact fun h ↦ ih (hBangR Γ i F h)
  | @bangK Γ Δ i j F G H hj _ ih => exact fun h ↦ ih (hBangK Γ Δ i j F G H hj h)
  | @bang4 Γ Δ i j F G H hj _ ih => exact fun h ↦ ih (hBang4 Γ Δ i j F G H hj h)
  | @release Δ i G H hempty _ ih => exact fun h ↦ ih (hRel Δ i G H hempty h)
  | @bangD Γ i F rhs hDx _ ih => exact fun h ↦ ih (hBangD Γ i F rhs hDx h)
  | @bangT Γ₁ Γ₂ i F rhs hTx _ ih => exact fun h ↦ ih (hBangT Γ₁ Γ₂ i F rhs hTx h)

/-! ## Preorder Characterization and Non-Canonicity (`main.tex:454-462`) -/

private lemma forall_mem_bangK_step {I : Type u} {Atom : Type v}
    {P : Formula I Atom → Prop} (hstrip : ∀ j F, P (.bang j F) → P F)
    {Γ Δ : List (Formula I Atom)} {j : I} {F : Formula I Atom}
    (h : (∀ x ∈ Γ ++ [.bang j F], P x) ∧ ∀ x ∈ Δ, P x) :
    (∀ x ∈ Γ, P x) ∧ ∀ x ∈ F :: Δ, P x := by
  refine ⟨fun x hx ↦ h.1 x (by simp [hx]), fun x hx ↦ ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hstrip j x (h.1 (.bang j x) (by simp))
  · exact h.2 x hx

private lemma forall_mem_bang4_step {I : Type u} {Atom : Type v}
    {P : Formula I Atom → Prop} {Γ Δ : List (Formula I Atom)} {j : I} {F : Formula I Atom}
    (h : (∀ x ∈ Γ ++ [.bang j F], P x) ∧ ∀ x ∈ Δ, P x) :
    (∀ x ∈ Γ, P x) ∧ ∀ x ∈ .bang j F :: Δ, P x := by
  refine ⟨fun x hx ↦ h.1 x (by simp [hx]), fun x hx ↦ ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h.1 (.bang j F) (by simp)
  · exact h.2 x hx

private lemma onlyAtomOrBang_bangK_step {I : Type u} {Atom : Type v}
    {b : I} {p : Atom} {Γ Δ : List (Formula I Atom)} {j : I} {F : Formula I Atom}
    (h : OnlyAtomOrBang b p (Γ ++ [.bang j F]) ∧ OnlyAtomOrBang b p Δ) :
    OnlyAtomOrBang b p Γ ∧ OnlyAtomOrBang b p (F :: Δ) :=
  forall_mem_bangK_step (fun _ _ hF ↦ by
    rcases hF with h1 | h2
    · cases h1
    · injection h2 with _ hEq; exact Or.inl hEq) h

private lemma mem_contraction_sub {α : Type u} (Γ₁ Δ Γ₂ : List α) :
    ∀ x ∈ Γ₁ ++ Δ ++ Δ ++ Γ₂, x ∈ Γ₁ ++ Δ ++ Γ₂ := by
  intro x hx
  simp only [List.mem_append] at hx ⊢
  rcases hx with ((h | h) | h) | h <;> simp [h]

private lemma mem_weakening_sub {α : Type u} (Γ₁ Δ Γ₂ : List α) :
    ∀ x ∈ Γ₁ ++ Γ₂, x ∈ Γ₁ ++ Δ ++ Γ₂ := by
  intro x hx
  simp only [List.mem_append] at hx ⊢
  rcases hx with h | h <;> simp [h]

private lemma mem_exchange_sub {α : Type u} (Γ₁ Δ₁ Δ₂ Γ₂ : List α) :
    ∀ x ∈ Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂, x ∈ Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂ := by
  intro x hx
  simp only [List.mem_append] at hx ⊢
  rcases hx with ((h | h) | h) | h <;> simp [h]

private def BadAssocInv {I : Type u} {Atom : Type v} (a b : I) (p : Atom) :
    AssocLNS I Atom → Prop
  | .single ⟨Γ, some (.bang a' (.atom p'))⟩ => a' = a ∧ p' = p ∧ OnlyAtomOrBang b p Γ
  | .single ⟨Γ, some (.atom p')⟩ => p' = p ∧ Γ = []
  | .single ⟨Γ, none⟩ => OnlyAtomOrBang b p Γ
  | .nest ⟨Γ, _⟩ (.unfinished, _) (.single ⟨Δ, none⟩) =>
      OnlyAtomOrBang b p Γ ∧ OnlyAtomOrBang b p Δ
  | .nest ⟨Γ, none⟩ (.unfinished, a') (.single ⟨Δ, some (.atom p')⟩) =>
      a' = a ∧ p' = p ∧ OnlyAtomOrBang b p Γ ∧ Δ = []
  | _ => False

/-- Preorder characterization in associative `LNS_Σ`: for an atomic proposition `p`,
`!ᵇ p ⇒ !ᵃ p` is derivable if and only if `a ≤ b` (`main.tex:462`). -/
theorem assocLNS_bang_atom_iff {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a b : I) (p : Atom) :
    AssocLNSProof sig (.single ⟨[.bang b (.atom p)], some (.bang a (.atom p))⟩) ↔ a ≤ b := by
  constructor
  · intro hproof
    classical
    by_contra hnot
    have hLhs : ∀ Γ G, BadAssocInv a b p (.single ⟨Γ, G⟩) →
        ∀ F ∈ Γ, (∃ x, F = .atom x) ∨ (∃ j A, F = .bang j A) := by
      intro Γ G hinv F hF
      have hAB : OnlyAtomOrBang b p Γ := by
        cases G with
        | none => exact hinv
        | some R =>
          cases R with
          | atom _ => rw [hinv.2]; intro _ hx; nomatch hx
          | bang _ S => cases S with | atom _ => exact hinv.2.2 | _ => exact False.elim hinv
          | _ => exact False.elim hinv
      rcases hAB F hF with rfl | rfl
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨b, .atom p, rfl⟩
    have hRhs : ∀ Γ F, BadAssocInv a b p (.single ⟨Γ, some F⟩) →
        (∃ x, F = .atom x) ∨ (∃ j A, F = .bang j A) ∨ (∃ A B, F = .tensor A B) := by
      intro Γ F hinv
      cases F with
      | atom x => exact Or.inl ⟨x, rfl⟩
      | bang j A => exact Or.inr (Or.inl ⟨j, A, rfl⟩)
      | _ => exact False.elim hinv
    have hCWE : ∀ Γ₁ Γ₂ : List (Formula I Atom), (∀ F ∈ Γ₂, F ∈ Γ₁) →
        ∀ G, BadAssocInv a b p (.single ⟨Γ₁, G⟩) → BadAssocInv a b p (.single ⟨Γ₂, G⟩) := by
      intro Γ₁ Γ₂ hsub G hinv
      cases G with
      | none => exact fun F hF ↦ hinv F (hsub F hF)
      | some R =>
        cases R with
        | atom _ =>
          refine ⟨hinv.1, ?_⟩
          cases Γ₂ with
          | nil => rfl
          | cons x xs =>
            have hx := hsub x (by simp)
            rw [hinv.2] at hx
            nomatch hx
        | bang _ S =>
          cases S with
          | atom _ => exact ⟨hinv.1, hinv.2.1, fun F hF ↦ hinv.2.2 F (hsub F hF)⟩
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
    refine assocLNS_no_of_inv (BadAssocInv a b p) hLhs hRhs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hproof ⟨rfl, rfl, fun F hF ↦ by simp only [List.mem_singleton] at hF; exact Or.inr hF⟩
    · intro A hinv
      cases A with
      | atom _ => exact List.cons_ne_nil _ _ hinv.2
      | bang idx F =>
        cases F with
        | atom q =>
          rcases hinv with ⟨rfl, rfl, hall⟩
          rcases hall (.bang idx (.atom q)) (by simp) with h1 | h2
          · cases h1
          · injection h2 with hba _; exact hnot (hba ▸ le_refl idx)
        | _ => exact hinv
      | _ => exact hinv
    · intro _ _ _ _ hinv; exact False.elim hinv
    · intro Γ₁ Δ Γ₂ G _ hinv; exact hCWE _ _ (mem_contraction_sub Γ₁ Δ Γ₂) G hinv
    · intro Γ₁ Δ Γ₂ G _ hinv; exact hCWE _ _ (mem_weakening_sub Γ₁ Δ Γ₂) G hinv
    · intro Γ₁ Δ₁ Δ₂ Γ₂ G _ hinv; exact hCWE _ _ (mem_exchange_sub Γ₁ Δ₁ Δ₂ Γ₂) G hinv
    · intro Γ i F hinv
      cases F with
      | atom q => rcases hinv with ⟨rfl, rfl, hall⟩; exact ⟨rfl, rfl, hall, rfl⟩
      | _ => exact False.elim hinv
    · intro Γ Δ i j F G H hj hinv
      cases H with
      | none => exact onlyAtomOrBang_bangK_step hinv
      | some R =>
        cases G with
        | some _ => cases R <;> exact False.elim hinv
        | none =>
          cases R with
          | atom q =>
            rcases hinv with ⟨rfl, rfl, hΓ, _⟩
            rcases hΓ (.bang j F) (by simp) with h1 | h2
            · cases h1
            · injection h2 with hjb _
              exact False.elim (hnot (hjb ▸ mem_upset_iff.mp hj))
          | _ => exact False.elim hinv
    · intro Γ Δ i j F G H hj hinv
      cases H with
      | none => exact forall_mem_bang4_step hinv
      | some R =>
        cases G with
        | some _ => cases R <;> exact False.elim hinv
        | none =>
          cases R with
          | atom q =>
            rcases hinv with ⟨rfl, rfl, hΓ, _⟩
            rcases hΓ (.bang j F) (by simp) with h1 | h2
            · cases h1
            · injection h2 with hjb _
              exact False.elim (hnot (hjb ▸ (FunctorialSignature.mem_upsetFour_iff.mp hj).1))
          | _ => exact False.elim hinv
    · intro Δ i G H _ hinv
      cases H with
      | none => exact hinv.2
      | some R =>
        cases G with
        | some _ => cases R <;> exact False.elim hinv
        | none =>
          cases R with
          | atom q => rcases hinv with ⟨_, rfl, _, hΔ⟩; exact ⟨rfl, hΔ⟩
          | _ => exact False.elim hinv
    · intro Γ i F G _ hinv
      have hAB : OnlyAtomOrBang b p (Γ ++ [.bang i F]) := by
        cases G with
        | none => exact hinv
        | some R =>
          cases R with
          | atom _ => exact False.elim (List.append_ne_nil_of_right_ne_nil Γ (by simp) hinv.2)
          | bang _ S => cases S with | atom _ => exact hinv.2.2 | _ => exact False.elim hinv
          | _ => exact False.elim hinv
      rcases hAB (.bang i F) (by simp) with h1 | h2
      · cases h1
      · injection h2 with _ hF; subst hF
        exact ⟨fun x hx ↦ hAB x (by simp [hx]),
          fun x hx ↦ by simp only [List.mem_singleton] at hx; exact Or.inl hx⟩
    · intro Γ₁ Γ₂ i F G _ hinv
      have hstep : ∀ hall : OnlyAtomOrBang b p (Γ₁ ++ [.bang i F] ++ Γ₂),
          OnlyAtomOrBang b p (Γ₁ ++ [F] ++ Γ₂) := by
        intro hall
        rcases hall (.bang i F) (by simp) with h1 | h2
        · cases h1
        · injection h2 with _ hF; subst hF
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact hall x (by simp [hx])
          · exact Or.inl rfl
          · exact hall x (by simp [hx])
      cases G with
      | none => exact hstep hinv
      | some R =>
        cases R with
        | atom _ =>
          have hnil := hinv.2
          simp at hnil
        | bang _ S =>
          cases S with
          | atom _ => exact ⟨hinv.1, hinv.2.1, hstep hinv.2.2⟩
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
  · intro hab
    exact assocLNS_bang_mono sig hab (.atom p)

/-- Non-canonicity in associative `LNS_Σ`: if `¬(a ≤ b)`, then `!ᵇ p ⇒ !ᵃ p` is unprovable
(`main.tex:454-456`). -/
theorem assocLNS_non_canonical {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {a b : I} (hnot : ¬(a ≤ b)) (p : Atom) :
    ¬ AssocLNSProof sig (.single ⟨[.bang b (.atom p)], some (.bang a (.atom p))⟩) := by
  rw [assocLNS_bang_atom_iff]
  exact hnot

/-! ## Independence of `T`, `4`, and `E` in Associative `LNS_Σ` -/

private def BadTInv {I : Type u} {Atom : Type v} (i : I) (p : Atom) : AssocLNS I Atom → Prop
  | .single ⟨Γ, some (.atom p')⟩ => p' = p ∧ ∀ F ∈ Γ, F = .bang i (.atom p)
  | .single ⟨Γ, none⟩ => OnlyAtomOrBang i p Γ
  | .nest ⟨Γ, _⟩ (.unfinished, _) (.single ⟨Δ, none⟩) =>
      OnlyAtomOrBang i p Γ ∧ OnlyAtomOrBang i p Δ
  | _ => False

/-- Independence of modal axiom `T`: when `T ∉ f(i)`, dereliction `!ⁱ p ⇒ p` is not provable
in associative `LNS_Σ` (`main.tex:475-506`). -/
theorem assocLNS_not_T_of_not_mem {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hnT : FunctorialAxiom.T ∉ sig.axioms i) (p : Atom) :
    ¬ AssocLNSProof sig (.single ⟨[.bang i (.atom p)], some (.atom p)⟩) := by
  intro hproof
  have hCWE : ∀ Γ₁ Γ₂ : List (Formula I Atom), (∀ F ∈ Γ₂, F ∈ Γ₁) →
      ∀ G, BadTInv i p (.single ⟨Γ₁, G⟩) → BadTInv i p (.single ⟨Γ₂, G⟩) := by
    intro Γ₁ Γ₂ hsub G hinv
    cases G with
    | none => exact fun F hF ↦ hinv F (hsub F hF)
    | some R =>
      cases R with
      | atom _ => exact ⟨hinv.1, fun F hF ↦ hinv.2 F (hsub F hF)⟩
      | _ => exact False.elim hinv
  refine assocLNS_no_of_inv (BadTInv i p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hproof ⟨rfl, fun F hF ↦ by simpa using hF⟩
  · intro Γ G hinv F hF
    cases G with
    | none =>
      rcases hinv F hF with rfl | rfl
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨i, .atom p, rfl⟩
    | some R =>
      cases R with
      | atom _ => rw [hinv.2 F hF]; exact Or.inr ⟨i, .atom p, rfl⟩
      | _ => exact False.elim hinv
  · intro Γ F hinv
    cases F with
    | atom x => exact Or.inl ⟨x, rfl⟩
    | _ => exact False.elim hinv
  · intro A hinv
    cases A with
    | atom q =>
      have h := hinv.2 (.atom q) (by simp)
      cases h
    | _ => exact hinv
  · intro _ _ _ _ hinv; exact False.elim hinv
  · intro Γ₁ Δ Γ₂ G _ hinv; exact hCWE _ _ (mem_contraction_sub Γ₁ Δ Γ₂) G hinv
  · intro Γ₁ Δ Γ₂ G _ hinv; exact hCWE _ _ (mem_weakening_sub Γ₁ Δ Γ₂) G hinv
  · intro Γ₁ Δ₁ Δ₂ Γ₂ G _ hinv; exact hCWE _ _ (mem_exchange_sub Γ₁ Δ₁ Δ₂ Γ₂) G hinv
  · intro _ _ _ hinv; exact False.elim hinv
  · intro Γ Δ idx j F G H _ hinv
    cases H with
    | some _ => exact False.elim hinv
    | none => exact onlyAtomOrBang_bangK_step hinv
  · intro Γ Δ idx j F G H _ hinv
    cases H with
    | some _ => exact False.elim hinv
    | none => exact forall_mem_bang4_step hinv
  · intro Δ idx G H _ hinv
    cases H with
    | some _ => exact False.elim hinv
    | none => exact hinv.2
  · intro Γ idx F G _ hinv
    have hAB : OnlyAtomOrBang i p (Γ ++ [.bang idx F]) := by
      cases G with
      | none => exact hinv
      | some R =>
        cases R with
        | atom _ => exact fun x hx ↦ Or.inr (hinv.2 x hx)
        | _ => exact False.elim hinv
    rcases hAB (.bang idx F) (by simp) with h1 | h2
    · cases h1
    · injection h2 with _ hF; subst hF
      exact ⟨fun x hx ↦ hAB x (by simp [hx]),
        fun x hx ↦ by simp only [List.mem_singleton] at hx; exact Or.inl hx⟩
  · intro Γ₁ Γ₂ idx F G hT hinv
    have hAB : OnlyAtomOrBang i p (Γ₁ ++ [.bang idx F] ++ Γ₂) := by
      cases G with
      | none => exact hinv
      | some R =>
        cases R with
        | atom _ => exact fun x hx ↦ Or.inr (hinv.2 x hx)
        | _ => exact False.elim hinv
    rcases hAB (.bang idx F) (by simp) with h1 | h2
    · cases h1
    · injection h2 with hidx _
      exact False.elim (hnT (hidx ▸ hT))

private def Bad4Inv {I : Type u} {Atom : Type v} (i : I) (p : Atom) : AssocLNS I Atom → Prop
  | .single ⟨Γ, some (.bang i₁ (.bang i₂ (.atom p')))⟩ =>
      i₁ = i ∧ i₂ = i ∧ p' = p ∧ OnlyAtomOrBang i p Γ
  | .single ⟨Γ, some (.bang i₂ (.atom p'))⟩ =>
      i₂ = i ∧ p' = p ∧ ∀ F ∈ Γ, F = .atom p
  | .single ⟨Γ, some (.atom p')⟩ => p' = p ∧ Γ = []
  | .single ⟨Γ, none⟩ => OnlyAtomOrBang i p Γ
  | .nest ⟨Γ, _⟩ (.unfinished, _) (.single ⟨Δ, none⟩) =>
      OnlyAtomOrBang i p Γ ∧ OnlyAtomOrBang i p Δ
  | .nest ⟨Γ, none⟩ (.unfinished, i₁) (.single ⟨Δ, some (.bang i₂ (.atom p'))⟩) =>
      i₁ = i ∧ i₂ = i ∧ p' = p ∧ OnlyAtomOrBang i p Γ ∧ ∀ F ∈ Δ, F = .atom p
  | .nest ⟨Γ, none⟩ (.unfinished, i₂) (.single ⟨Δ, some (.atom p')⟩) =>
      i₂ = i ∧ p' = p ∧ (∀ F ∈ Γ, F = .atom p) ∧ Δ = []
  | _ => False

/-- Independence of modal axiom `4`: when `4 ∉ f(i)`, persistence `!ⁱ p ⇒ !ⁱ !ⁱ p` is not
provable in associative `LNS_Σ` (`main.tex:475-506`). -/
theorem assocLNS_not_4_of_not_mem {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hn4 : FunctorialAxiom.Four ∉ sig.axioms i) (p : Atom) :
    ¬ AssocLNSProof sig (.single ⟨[.bang i (.atom p)], some (.bang i (.bang i (.atom p)))⟩) := by
  intro hproof
  have hCWE : ∀ Γ₁ Γ₂ : List (Formula I Atom), (∀ F ∈ Γ₂, F ∈ Γ₁) →
      ∀ G, Bad4Inv i p (.single ⟨Γ₁, G⟩) → Bad4Inv i p (.single ⟨Γ₂, G⟩) := by
    intro Γ₁ Γ₂ hsub G hinv
    cases G with
    | none => exact fun F hF ↦ hinv F (hsub F hF)
    | some R =>
      cases R with
      | atom _ =>
        refine ⟨hinv.1, ?_⟩
        cases Γ₂ with
        | nil => rfl
        | cons x xs => have hx := hsub x (by simp); rw [hinv.2] at hx; nomatch hx
      | bang _ S =>
        cases S with
        | atom _ => exact ⟨hinv.1, hinv.2.1, fun F hF ↦ hinv.2.2 F (hsub F hF)⟩
        | bang _ T =>
          cases T with
          | atom _ => exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun F hF ↦ hinv.2.2.2 F (hsub F hF)⟩
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
  refine assocLNS_no_of_inv (Bad4Inv i p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hproof ⟨rfl, rfl, rfl, fun F hF ↦ by simp only [List.mem_singleton] at hF; exact Or.inr hF⟩
  · intro Γ G hinv F hF
    have hAB : OnlyAtomOrBang i p Γ := by
      cases G with
      | none => exact hinv
      | some R =>
        cases R with
        | atom _ => rw [hinv.2]; intro _ hx; nomatch hx
        | bang _ S =>
          cases S with
          | atom _ => exact fun x hx ↦ Or.inl (hinv.2.2 x hx)
          | bang _ T => cases T with | atom _ => exact hinv.2.2.2 | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
    rcases hAB F hF with rfl | rfl
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨i, .atom p, rfl⟩
  · intro Γ F hinv
    cases F with
    | atom x => exact Or.inl ⟨x, rfl⟩
    | bang j A => exact Or.inr (Or.inl ⟨j, A, rfl⟩)
    | _ => exact False.elim hinv
  · intro A hinv
    cases A with
    | atom _ => exact List.cons_ne_nil _ _ hinv.2
    | bang idx F =>
      cases F with
      | atom q =>
        have h := hinv.2.2 (.bang idx (.atom q)) (by simp)
        cases h
      | bang idx₂ G =>
        cases G with
        | atom q =>
          rcases hinv.2.2.2 (.bang idx (.bang idx₂ (.atom q))) (by simp) with h | h
          · cases h
          · injection h with _ h'; cases h'
        | _ => exact hinv
      | _ => exact hinv
    | _ => exact hinv
  · intro _ _ _ _ hinv; exact False.elim hinv
  · intro Γ₁ Δ Γ₂ G _ hinv; exact hCWE _ _ (mem_contraction_sub Γ₁ Δ Γ₂) G hinv
  · intro Γ₁ Δ Γ₂ G _ hinv; exact hCWE _ _ (mem_weakening_sub Γ₁ Δ Γ₂) G hinv
  · intro Γ₁ Δ₁ Δ₂ Γ₂ G _ hinv; exact hCWE _ _ (mem_exchange_sub Γ₁ Δ₁ Δ₂ Γ₂) G hinv
  · intro Γ idx F hinv
    cases F with
    | atom _ => rcases hinv with ⟨rfl, rfl, hall⟩; exact ⟨rfl, rfl, hall, rfl⟩
    | bang _ G =>
      cases G with
      | atom _ =>
        rcases hinv with ⟨rfl, rfl, rfl, hall⟩
        exact ⟨rfl, rfl, rfl, hall, fun _ hx ↦ nomatch hx⟩
      | _ => exact False.elim hinv
    | _ => exact False.elim hinv
  · intro Γ Δ idx j F G H _ hinv
    cases H with
    | none => exact onlyAtomOrBang_bangK_step hinv
    | some R =>
      cases G with
      | some _ => simp only [Bad4Inv] at hinv
      | none =>
        cases R with
        | atom _ =>
          have h := hinv.2.2.1 (.bang j F) (by simp)
          cases h
        | bang _ G' =>
          cases G' with
          | atom _ =>
            rcases hinv with ⟨rfl, rfl, rfl, hΓ, hΔ⟩
            rcases hΓ (.bang j F) (by simp) with h1 | h2
            · cases h1
            · injection h2 with _ hF; subst hF
              refine ⟨rfl, rfl, rfl, fun x hx ↦ hΓ x (by simp [hx]), fun x hx ↦ ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · rfl
              · exact hΔ x hx
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
  · intro Γ Δ idx j F G H hj hinv
    cases H with
    | none => exact forall_mem_bang4_step hinv
    | some R =>
      cases G with
      | some _ => simp only [Bad4Inv] at hinv
      | none =>
        cases R with
        | atom _ =>
          have h := hinv.2.2.1 (.bang j F) (by simp)
          cases h
        | bang _ G' =>
          cases G' with
          | atom _ =>
            rcases hinv with ⟨rfl, rfl, rfl, hΓ, _⟩
            rcases hΓ (.bang j F) (by simp) with h1 | h2
            · cases h1
            · injection h2 with hji _
              exact False.elim (hn4 (hji ▸ (FunctorialSignature.mem_upsetFour_iff.mp hj).2))
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
  · intro Δ idx G H _ hinv
    cases H with
    | none => exact hinv.2
    | some R =>
      cases G with
      | some _ => simp only [Bad4Inv] at hinv
      | none =>
        cases R with
        | atom _ => exact ⟨hinv.2.1, hinv.2.2.2⟩
        | bang _ G' =>
          cases G' with
          | atom _ => exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.2⟩
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
  · intro Γ idx F G _ hinv
    cases G with
    | none =>
      rcases hinv (.bang idx F) (by simp) with h1 | h2
      · cases h1
      · injection h2 with _ hF; subst hF
        exact ⟨fun x hx ↦ hinv x (by simp [hx]),
          fun x hx ↦ by simp only [List.mem_singleton] at hx; exact Or.inl hx⟩
    | some R =>
      cases R with
      | atom _ => exact False.elim (List.append_ne_nil_of_right_ne_nil Γ (by simp) hinv.2)
      | bang _ G' =>
        cases G' with
        | atom _ =>
          have h := hinv.2.2 (.bang idx F) (by simp)
          cases h
        | bang _ H' =>
          cases H' with
          | atom _ =>
            rcases hinv.2.2.2 (.bang idx F) (by simp) with h1 | h2
            · cases h1
            · injection h2 with _ hF; subst hF
              exact ⟨fun x hx ↦ hinv.2.2.2 x (by simp [hx]),
                fun x hx ↦ by simp only [List.mem_singleton] at hx; exact Or.inl hx⟩
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
  · intro Γ₁ Γ₂ idx F G _ hinv
    have hstep : ∀ hall : OnlyAtomOrBang i p (Γ₁ ++ [.bang idx F] ++ Γ₂),
        OnlyAtomOrBang i p (Γ₁ ++ [F] ++ Γ₂) := by
      intro hall
      rcases hall (.bang idx F) (by simp) with h1 | h2
      · cases h1
      · injection h2 with _ hF; subst hF
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hall x (by simp [hx])
        · exact Or.inl rfl
        · exact hall x (by simp [hx])
    cases G with
    | none => exact hstep hinv
    | some R =>
      cases R with
      | atom _ => have hnil := hinv.2; simp at hnil
      | bang _ G' =>
        cases G' with
        | atom _ =>
          have h := hinv.2.2 (.bang idx F) (by simp)
          cases h
        | bang _ H' =>
          cases H' with
          | atom _ => exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hstep hinv.2.2.2⟩
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv

private def BadEInv {I : Type u} {Atom : Type v} (i : I) (a b : Atom) : AssocLNS I Atom → Prop
  | .single ⟨Γ, some (.tensor (.atom b') (.bang i' (.atom a')))⟩ =>
      b' = b ∧ i' = i ∧ a' = a ∧
      ∃ L : List (Formula I Atom), OnlyAtomOrBang i a L ∧ Γ = L ++ [.atom b]
  | .single ⟨Γ, some (.bang i' (.atom a'))⟩ =>
      i' = i ∧ a' = a ∧
      ∃ L : List (Formula I Atom), OnlyAtomOrBang i a L ∧ (Γ = [] ∨ Γ = L ++ [.atom b])
  | .single ⟨Γ, some (.atom a')⟩ => a' = a ∧ Γ = []
  | .single ⟨Γ, none⟩ =>
      ∀ F ∈ Γ, F = .atom a ∨ F = .bang i (.atom a) ∨ F = .atom b
  | .nest ⟨Γ, _⟩ (.unfinished, _) (.single ⟨Δ, none⟩) =>
      (∀ F ∈ Γ, F = .atom a ∨ F = .bang i (.atom a) ∨ F = .atom b) ∧
      (∀ F ∈ Δ, F = .atom a ∨ F = .bang i (.atom a) ∨ F = .atom b)
  | .nest ⟨Γ, none⟩ (.unfinished, i') (.single ⟨Δ, some (.atom a')⟩) =>
      i' = i ∧ a' = a ∧
      ∃ L : List (Formula I Atom), OnlyAtomOrBang i a L ∧
        ((Γ = [] ∧ Δ = []) ∨ (Γ = L ++ [.atom b] ∧ Δ = []))
  | _ => False

private lemma pres_ends_with_b {I : Type u} {Atom : Type v} {i : I} {a b : Atom}
    {Γ₁ Δ Γ₂ L : List (Formula I Atom)}
    (hL : OnlyAtomOrBang i a L) (heq : Γ₁ ++ Δ ++ Γ₂ = L ++ [.atom b])
    (hΔnotB : ∀ F ∈ Δ, F ≠ .atom b)
    {Δ' : List (Formula I Atom)} (hnil : Δ = [] → Δ' = []) (hΔ' : OnlyAtomOrBang i a Δ') :
    ∃ L', OnlyAtomOrBang i a L' ∧ Γ₁ ++ Δ' ++ Γ₂ = L' ++ [.atom b] := by
  cases Δ with
  | nil =>
    have h := hnil rfl
    subst h
    exact ⟨L, hL, heq⟩
  | cons d ds =>
    cases Γ₂ using List.reverseRecOn with
    | nil =>
      exfalso
      rw [List.append_nil] at heq
      have hlast : (d :: ds).getLast (List.cons_ne_nil d ds) = .atom b := by
        have h1 := congrArg List.getLast? heq
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d ds),
          List.getLast?_eq_some_getLast (List.cons_ne_nil d ds)] at h1
        simpa using h1
      exact hΔnotB _ (List.getLast_mem _) hlast
    | append_singleton Γ₂' y =>
      have heq' : (Γ₁ ++ (d :: ds) ++ Γ₂') ++ [y] = L ++ [Formula.atom b] := by
        simpa [List.append_assoc] using heq
      have hy : y = .atom b := by
        simpa using List.append_inj_right' heq' rfl
      subst hy
      have hpref : Γ₁ ++ (d :: ds) ++ Γ₂' = L := List.append_inj_left' heq' rfl
      have h1 := onlyAtomOrBang_append_iff.mp (hpref ▸ hL)
      have h2 := onlyAtomOrBang_append_iff.mp h1.1
      refine ⟨Γ₁ ++ Δ' ++ Γ₂', ?_, by simp [List.append_assoc]⟩
      exact onlyAtomOrBang_append_iff.mpr ⟨onlyAtomOrBang_append_iff.mpr ⟨h2.1, hΔ'⟩, h1.2⟩

/-- Non-commutativity in associative `LNS_Σ`: when `E ∉ f(i)`, `!ⁱ a, b ⇒ b ⊗ !ⁱ a` is not
provable (`main.tex:484, 683`). -/
theorem assocLNS_not_E_of_not_mem {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hnE : FunctorialAxiom.E ∉ sig.axioms i)
    (a b : Atom) :
    ¬ AssocLNSProof sig (.single ⟨[.bang i (.atom a), .atom b],
      some (.tensor (.atom b) (.bang i (.atom a)))⟩) := by
  intro hproof
  have hall_of_L : ∀ {Γ L : List (Formula I Atom)}, OnlyAtomOrBang i a L →
      Γ = L ++ [.atom b] → ∀ F ∈ Γ, F = .atom a ∨ F = .bang i (.atom a) ∨ F = .atom b := by
    intro Γ L hL heq F hF
    rw [heq] at hF
    simp only [List.mem_append, List.mem_singleton] at hF
    rcases hF with hF | rfl
    · rcases hL F hF with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr rfl)
  refine assocLNS_no_of_inv (BadEInv i a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hproof
    ⟨rfl, rfl, rfl, [.bang i (.atom a)],
      fun F hF ↦ by simp only [List.mem_singleton] at hF; exact Or.inr hF, rfl⟩
  · intro Γ G hinv F hF
    have hall : ∀ x ∈ Γ, x = .atom a ∨ x = .bang i (.atom a) ∨ x = .atom b := by
      cases G with
      | none => exact hinv
      | some R =>
        cases R with
        | atom _ => rw [hinv.2]; intro _ hx; nomatch hx
        | bang _ S =>
          cases S with
          | atom _ =>
            rcases hinv.2.2 with ⟨L, hL, h1 | h2⟩
            · rw [h1]; intro _ hx; nomatch hx
            · exact hall_of_L hL h2
          | _ => exact False.elim hinv
        | tensor B C =>
          cases B with
          | atom _ =>
            cases C with
            | bang _ S =>
              cases S with
              | atom _ => rcases hinv.2.2.2 with ⟨L, hL, h2⟩; exact hall_of_L hL h2
              | _ => exact False.elim hinv
            | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
    rcases hall F hF with rfl | rfl | rfl
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨i, .atom a, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
  · intro Γ F hinv
    cases F with
    | atom x => exact Or.inl ⟨x, rfl⟩
    | bang j A => exact Or.inr (Or.inl ⟨j, A, rfl⟩)
    | tensor A B => exact Or.inr (Or.inr ⟨A, B, rfl⟩)
    | _ => exact False.elim hinv
  · intro A hinv
    cases A with
    | atom _ => exact List.cons_ne_nil _ _ hinv.2
    | bang _ F =>
      cases F with
      | atom _ =>
        rcases hinv.2.2 with ⟨L, _, h1 | h2⟩
        · cases h1
        · have := congrArg List.getLast? h2; simp at this
      | _ => exact hinv
    | tensor B C =>
      cases B with
      | atom _ =>
        cases C with
        | bang _ F =>
          cases F with
          | atom _ =>
            rcases hinv.2.2.2 with ⟨L, _, h2⟩
            have := congrArg List.getLast? h2; simp at this
          | _ => exact hinv
        | _ => exact hinv
      | _ => exact hinv
    | _ => exact hinv
  · intro Γ₁ Γ₂ A B hinv
    cases A with
    | atom b' =>
      cases B with
      | bang i' F =>
        cases F with
        | atom a' =>
          rcases hinv with ⟨rfl, rfl, rfl, L, hL, heq⟩
          right
          cases Γ₂ using List.reverseRecOn with
          | nil => exact ⟨rfl, rfl, [], (fun _ hx ↦ nomatch hx), Or.inl rfl⟩
          | append_singleton Γ₂' y =>
            have heq' : (Γ₁ ++ Γ₂') ++ [y] = L ++ [Formula.atom b'] := by
              simpa [List.append_assoc] using heq
            have hy : y = .atom b' := by
              simpa using List.append_inj_right' heq' rfl
            subst hy
            have hpref : Γ₁ ++ Γ₂' = L := List.append_inj_left' heq' rfl
            exact ⟨rfl, rfl, Γ₂', (onlyAtomOrBang_append_iff.mp (hpref ▸ hL)).2, Or.inr rfl⟩
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
    | _ => exact False.elim hinv
  · intro Γ₁ Δ Γ₂ G hC hinv
    have hΔnotB : ∀ F ∈ Δ, F ≠ .atom b := fun F hF hFb ↦
      Formula.hasFunctorialAxiom_atom sig .C b
        (hFb ▸ (List.allHasFunctorialAxiom_iff _ _ _).mp hC F hF)
    have hstep : ∀ {L : List (Formula I Atom)}, OnlyAtomOrBang i a L →
        Γ₁ ++ Δ ++ Γ₂ = L ++ [.atom b] →
        ∃ L', OnlyAtomOrBang i a L' ∧ Γ₁ ++ Δ ++ Δ ++ Γ₂ = L' ++ [.atom b] := by
      intro L hL heq
      have hΔall : OnlyAtomOrBang i a Δ := fun F hF ↦ by
        have hmem : F ∈ L ++ [.atom b] := heq ▸ (by simp [hF])
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hL F hmem
        · exact absurd rfl (hΔnotB _ hF)
      rcases pres_ends_with_b hL heq hΔnotB (Δ' := Δ ++ Δ) (by intro h; simp [h])
        (onlyAtomOrBang_append_iff.mpr ⟨hΔall, hΔall⟩) with ⟨L', hL', heq'⟩
      exact ⟨L', hL', by simpa [List.append_assoc] using heq'⟩
    cases G with
    | none =>
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx <;> exact hinv x (by simp [hx])
    | some R =>
      cases R with
      | atom _ =>
        rcases hinv with ⟨rfl, hnil⟩; simp only [List.append_eq_nil_iff] at hnil
        rcases hnil with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
      | bang _ F =>
        cases F with
        | atom _ =>
          rcases hinv with ⟨rfl, rfl, L, hL, h1 | h2⟩
          · simp only [List.append_eq_nil_iff] at h1
            rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨rfl, rfl, [], (fun _ hx ↦ nomatch hx), Or.inl rfl⟩
          · rcases hstep hL h2 with ⟨L', hL', heq'⟩
            exact ⟨rfl, rfl, L', hL', Or.inr heq'⟩
        | _ => exact False.elim hinv
      | tensor B C =>
        cases B with
        | atom _ =>
          cases C with
          | bang _ F =>
            cases F with
            | atom _ =>
              rcases hinv with ⟨rfl, rfl, rfl, L, hL, h2⟩
              rcases hstep hL h2 with ⟨L', hL', heq'⟩
              exact ⟨rfl, rfl, rfl, L', hL', heq'⟩
            | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
  · intro Γ₁ Δ Γ₂ G hW hinv
    have hΔnotB : ∀ F ∈ Δ, F ≠ .atom b := fun F hF hFb ↦
      Formula.hasFunctorialAxiom_atom sig .W b
        (hFb ▸ (List.allHasFunctorialAxiom_iff _ _ _).mp hW F hF)
    have hstep : ∀ {L : List (Formula I Atom)}, OnlyAtomOrBang i a L →
        Γ₁ ++ Δ ++ Γ₂ = L ++ [.atom b] →
        ∃ L', OnlyAtomOrBang i a L' ∧ Γ₁ ++ Γ₂ = L' ++ [.atom b] := by
      intro L hL heq
      rcases pres_ends_with_b hL heq hΔnotB (Δ' := []) (fun _ ↦ rfl) (fun _ hx ↦ nomatch hx) with
        ⟨L', hL', heq'⟩
      exact ⟨L', hL', by simpa using heq'⟩
    cases G with
    | none =>
      intro x hx; simp only [List.mem_append] at hx
      rcases hx with hx | hx <;> exact hinv x (by simp [hx])
    | some R =>
      cases R with
      | atom _ =>
        rcases hinv with ⟨rfl, hnil⟩; simp only [List.append_eq_nil_iff] at hnil
        rcases hnil with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
      | bang _ F =>
        cases F with
        | atom _ =>
          rcases hinv with ⟨rfl, rfl, L, hL, h1 | h2⟩
          · simp only [List.append_eq_nil_iff] at h1
            rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨rfl, rfl, [], (fun _ hx ↦ nomatch hx), Or.inl rfl⟩
          · rcases hstep hL h2 with ⟨L', hL', heq'⟩
            exact ⟨rfl, rfl, L', hL', Or.inr heq'⟩
        | _ => exact False.elim hinv
      | tensor B C =>
        cases B with
        | atom _ =>
          cases C with
          | bang _ F =>
            cases F with
            | atom _ =>
              rcases hinv with ⟨rfl, rfl, rfl, L, hL, h2⟩
              rcases hstep hL h2 with ⟨L', hL', heq'⟩
              exact ⟨rfl, rfl, rfl, L', hL', heq'⟩
            | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
  · intro Γ₁ Δ₁ Δ₂ Γ₂ G hE hinv
    have hEqList : ∀ hall : ∀ F ∈ Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂,
        F = .atom a ∨ F = .bang i (.atom a) ∨ F = .atom b,
        Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂ = Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂ := by
      intro hall
      rcases hE with hE₁ | hE₂
      · cases Δ₁ with
        | nil => simp [List.append_assoc]
        | cons x xs =>
          exfalso
          have hxE := (List.allHasFunctorialAxiom_iff _ _ _).mp hE₁ x (by simp)
          rcases hall x (by simp) with rfl | rfl | rfl
          · exact Formula.hasFunctorialAxiom_atom sig .E a hxE
          · exact hnE ((Formula.hasFunctorialAxiom_bang sig .E i (.atom a)).mp hxE)
          · exact Formula.hasFunctorialAxiom_atom sig .E b hxE
      · cases Δ₂ with
        | nil => simp [List.append_assoc]
        | cons x xs =>
          exfalso
          have hxE := (List.allHasFunctorialAxiom_iff _ _ _).mp hE₂ x (by simp)
          rcases hall x (by simp) with rfl | rfl | rfl
          · exact Formula.hasFunctorialAxiom_atom sig .E a hxE
          · exact hnE ((Formula.hasFunctorialAxiom_bang sig .E i (.atom a)).mp hxE)
          · exact Formula.hasFunctorialAxiom_atom sig .E b hxE
    cases G with
    | none => rw [hEqList hinv]; exact hinv
    | some R =>
      cases R with
      | atom _ =>
        rcases hinv with ⟨rfl, hnil⟩; simp only [List.append_eq_nil_iff] at hnil
        rcases hnil with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
      | bang _ F =>
        cases F with
        | atom _ =>
          rcases hinv with ⟨rfl, rfl, L, hL, h1 | h2⟩
          · simp only [List.append_eq_nil_iff] at h1
            rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            exact ⟨rfl, rfl, [], (fun _ hx ↦ nomatch hx), Or.inl rfl⟩
          · rw [hEqList (hall_of_L hL h2)]; exact ⟨rfl, rfl, L, hL, Or.inr h2⟩
        | _ => exact False.elim hinv
      | tensor B C =>
        cases B with
        | atom _ =>
          cases C with
          | bang _ F =>
            cases F with
            | atom _ =>
              rcases hinv with ⟨rfl, rfl, rfl, L, hL, h2⟩
              rw [hEqList (hall_of_L hL h2)]; exact ⟨rfl, rfl, rfl, L, hL, h2⟩
            | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
  · intro Γ idx F hinv
    cases F with
    | atom _ =>
      rcases hinv with ⟨rfl, rfl, L, hL, h1 | h2⟩
      · exact ⟨rfl, rfl, L, hL, Or.inl ⟨h1, rfl⟩⟩
      · exact ⟨rfl, rfl, L, hL, Or.inr ⟨h2, rfl⟩⟩
    | _ => exact False.elim hinv
  · intro Γ Δ idx j F G H _ hinv
    cases H with
    | none =>
      exact forall_mem_bangK_step (fun _ _ hF ↦ by
        rcases hF with h1 | h2 | h3
        · cases h1
        · injection h2 with _ hEq; exact Or.inl hEq
        · cases h3) hinv
    | some R =>
      cases G with
      | some _ => simp only [BadEInv] at hinv
      | none =>
        cases R with
        | atom _ =>
          rcases hinv with ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
          · simp at h1
          · have := congrArg List.getLast? h2; simp at this
        | _ => exact False.elim hinv
  · intro Γ Δ idx j F G H _ hinv
    cases H with
    | none => exact forall_mem_bang4_step hinv
    | some R =>
      cases G with
      | some _ => simp only [BadEInv] at hinv
      | none =>
        cases R with
        | atom _ =>
          rcases hinv with ⟨_, _, _, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
          · simp at h1
          · have := congrArg List.getLast? h2; simp at this
        | _ => exact False.elim hinv
  · intro Δ idx G H _ hinv
    cases H with
    | none => exact hinv.2
    | some R =>
      cases G with
      | some _ => simp only [BadEInv] at hinv
      | none =>
        cases R with
        | atom _ =>
          rcases hinv with ⟨_, rfl, _, _, ⟨_, hΔ⟩ | ⟨habs, _⟩⟩
          · exact ⟨rfl, hΔ⟩
          · simp at habs
        | _ => exact False.elim hinv
  · intro Γ idx F G _ hinv
    cases G with
    | none =>
      rcases hinv (.bang idx F) (by simp) with h1 | h2 | h3
      · cases h1
      · injection h2 with _ hF; subst hF
        exact ⟨fun x hx ↦ hinv x (by simp [hx]),
          fun x hx ↦ by simp only [List.mem_singleton] at hx; exact Or.inl hx⟩
      · cases h3
    | some R =>
      cases R with
      | atom _ => exact False.elim (List.append_ne_nil_of_right_ne_nil Γ (by simp) hinv.2)
      | bang _ G' =>
        cases G' with
        | atom _ =>
          rcases hinv with ⟨_, _, _, _, h1 | h2⟩
          · simp at h1
          · have := congrArg List.getLast? h2; simp at this
        | _ => exact False.elim hinv
      | tensor B C =>
        cases B with
        | atom _ =>
          cases C with
          | bang _ G' =>
            cases G' with
            | atom _ =>
              rcases hinv with ⟨_, _, _, _, _, h2⟩
              have := congrArg List.getLast? h2; simp at this
            | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv
  · intro Γ₁ Γ₂ idx F G _ hinv
    have hstep : ∀ {L : List (Formula I Atom)}, OnlyAtomOrBang i a L →
        Γ₁ ++ [.bang idx F] ++ Γ₂ = L ++ [.atom b] →
        ∃ L', OnlyAtomOrBang i a L' ∧ Γ₁ ++ [F] ++ Γ₂ = L' ++ [.atom b] := by
      intro L hL heq
      have hFmem : Formula.bang idx F ∈ L ++ [.atom b] := heq ▸ (by simp)
      simp only [List.mem_append, List.mem_singleton] at hFmem
      rcases hFmem with hFmem | hFabs
      · rcases hL _ hFmem with h1 | h2
        · cases h1
        · injection h2 with _ hFa; subst hFa
          exact pres_ends_with_b hL heq
            (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; simp)
            (Δ' := [.atom a]) (by simp)
            (fun x hx ↦ by simp only [List.mem_singleton] at hx; exact Or.inl hx)
      · cases hFabs
    cases G with
    | none =>
      rcases hinv (.bang idx F) (by simp) with h1 | h2 | h3
      · cases h1
      · injection h2 with _ hFa; subst hFa
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact hinv x (by simp [hx])
        · exact Or.inl rfl
        · exact hinv x (by simp [hx])
      · cases h3
    | some R =>
      cases R with
      | atom _ => have hnil := hinv.2; simp at hnil
      | bang _ G' =>
        cases G' with
        | atom _ =>
          rcases hinv with ⟨rfl, rfl, L, hL, h1 | h2⟩
          · simp at h1
          · rcases hstep hL h2 with ⟨L', hL', heq'⟩
            exact ⟨rfl, rfl, L', hL', Or.inr heq'⟩
        | _ => exact False.elim hinv
      | tensor B C =>
        cases B with
        | atom _ =>
          cases C with
          | bang _ G' =>
            cases G' with
            | atom _ =>
              rcases hinv with ⟨rfl, rfl, rfl, L, hL, h2⟩
              rcases hstep hL h2 with ⟨L', hL', heq'⟩
              exact ⟨rfl, rfl, rfl, L', hL', heq'⟩
            | _ => exact False.elim hinv
          | _ => exact False.elim hinv
        | _ => exact False.elim hinv
      | _ => exact False.elim hinv

end Papers.arxiv_2404_11445
