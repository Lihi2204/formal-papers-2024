module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01712.Structural
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Basic Cut Rules `(E-Cut)` and `(L-Cut)` and Multiset Contraction Combinators

This module proves the first two cut-admissibility rules of Theorem 2 (`main.tex:812, 816,
842-847`) of Indrzejczak and Petrukhin (`arXiv:2412.01712`), together with unbounded rule
combinators and multiset contraction helpers used in the simultaneous cut-admissibility proof.

## Main results

- `contrGamma_add`, `contrDelta_add`, `contrPi_add`, `contrSigma_add`, `contr_bisequent_add`:
  admissible multiset contractions for arbitrary duplicated contexts.
- `eCut_admissible`: admissibility of `(E-Cut)` (`main.tex:812`) in both `K₃` and `K₃^w`.
- `lCut_admissible`, `lCut_admissible_shared`: admissibility of `(L-Cut)` (`main.tex:816`)
  in both `K₃` and `K₃^w`.
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Multiset contraction combinators -/

/-- Admissible multiset contraction on `Γ`. -/
theorem contrGamma_add {v : KleeneVariant} {M Γ Δ Λ Θ : Multiset Sentence}
    (h : Derivable v ⟨M + M + Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨M + Γ, Δ, Λ, Θ⟩ := by
  induction M using Multiset.induction generalizing Γ with
  | empty => simpa using h
  | cons φ M ih =>
      have h' : Derivable v ⟨φ ::ₘ φ ::ₘ (M + M + Γ), Δ, Λ, Θ⟩ := by
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.add_assoc] using h
      have h1 := contrGamma h'
      have h2 : Derivable v ⟨M + M + (φ ::ₘ Γ), Δ, Λ, Θ⟩ := by
        simpa [Multiset.add_cons, Multiset.add_assoc] using h1
      simpa [Multiset.cons_add, Multiset.add_cons] using ih h2

/-- Admissible multiset contraction on `Δ`. -/
theorem contrDelta_add {v : KleeneVariant} {M Γ Δ Λ Θ : Multiset Sentence}
    (h : Derivable v ⟨Γ, M + M + Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, M + Δ, Λ, Θ⟩ := by
  induction M using Multiset.induction generalizing Δ with
  | empty => simpa using h
  | cons φ M ih =>
      have h' : Derivable v ⟨Γ, φ ::ₘ φ ::ₘ (M + M + Δ), Λ, Θ⟩ := by
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.add_assoc] using h
      have h1 := contrDelta h'
      have h2 : Derivable v ⟨Γ, M + M + (φ ::ₘ Δ), Λ, Θ⟩ := by
        simpa [Multiset.add_cons, Multiset.add_assoc] using h1
      simpa [Multiset.cons_add, Multiset.add_cons] using ih h2

/-- Admissible multiset contraction on `Π`. -/
theorem contrPi_add {v : KleeneVariant} {M Γ Δ Λ Θ : Multiset Sentence}
    (h : Derivable v ⟨Γ, Δ, M + M + Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, M + Λ, Θ⟩ := by
  induction M using Multiset.induction generalizing Λ with
  | empty => simpa using h
  | cons φ M ih =>
      have h' : Derivable v ⟨Γ, Δ, φ ::ₘ φ ::ₘ (M + M + Λ), Θ⟩ := by
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.add_assoc] using h
      have h1 := contrPi h'
      have h2 : Derivable v ⟨Γ, Δ, M + M + (φ ::ₘ Λ), Θ⟩ := by
        simpa [Multiset.add_cons, Multiset.add_assoc] using h1
      simpa [Multiset.cons_add, Multiset.add_cons] using ih h2

/-- Admissible multiset contraction on `Σ`. -/
theorem contrSigma_add {v : KleeneVariant} {M Γ Δ Λ Θ : Multiset Sentence}
    (h : Derivable v ⟨Γ, Δ, Λ, M + M + Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, M + Θ⟩ := by
  induction M using Multiset.induction generalizing Θ with
  | empty => simpa using h
  | cons φ M ih =>
      have h' : Derivable v ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ (M + M + Θ)⟩ := by
        simpa [Multiset.cons_add, Multiset.add_cons, Multiset.add_assoc] using h
      have h1 := contrSigma h'
      have h2 : Derivable v ⟨Γ, Δ, Λ, M + M + (φ ::ₘ Θ)⟩ := by
        simpa [Multiset.add_cons, Multiset.add_assoc] using h1
      simpa [Multiset.cons_add, Multiset.add_cons] using ih h2

/-- Admissible simultaneous multiset contraction across all four bisequent components. -/
theorem contr_bisequent_add {v : KleeneVariant}
    {M₁ M₂ M₃ M₄ Γ Δ Λ Θ : Multiset Sentence}
    (h : Derivable v ⟨M₁ + M₁ + Γ, M₂ + M₂ + Δ, M₃ + M₃ + Λ, M₄ + M₄ + Θ⟩) :
    Derivable v ⟨M₁ + Γ, M₂ + Δ, M₃ + Λ, M₄ + Θ⟩ :=
  contrSigma_add (contrPi_add (contrDelta_add (contrGamma_add h)))

/-! ### Unbounded `Derivable` rule combinators -/

/-- Unbounded `(∧ ⇒ |)` combinator. -/
theorem derivable_andGamma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : Derivable v ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨.and φ ψ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .andGamma d⟩

/-- Unbounded `(| ∧ ⇒)` combinator for strong Kleene. -/
theorem derivable_andPiStrong {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : Derivable .strong ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩) :
    Derivable .strong ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .andPiStrong rfl d⟩

/-- Unbounded `(| ⇒ →)` combinator. -/
theorem derivable_impSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : Derivable v ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, .imp φ ψ ::ₘ Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .impSigma d⟩

/-- Unbounded `(⇒ → |)` combinator for strong Kleene. -/
theorem derivable_impDeltaStrong {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : Derivable .strong ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩) :
    Derivable .strong ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .impDeltaStrong rfl d⟩

/-- Unbounded `(⇒ ∀ |)` combinator. -/
theorem derivable_allDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1}
    {a : ℕ} (hfr : Bisequent.Fresh a ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩)
    (h : Derivable v ⟨.existsE (.param a) ::ₘ Γ, φ.openParam a ::ₘ Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, .all φ ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .allDelta hfr d⟩

/-- Unbounded `(| ⇒ ∀)` combinator. -/
theorem derivable_allSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1}
    {a : ℕ} (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩)
    (h : Derivable v ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, φ.openParam a ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, .all φ ::ₘ Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .allSigma hfr d⟩

/-- Unbounded `(∀ ⇒ |)` combinator. -/
theorem derivable_allGamma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1}
    {b : ℕ} (hEb : .existsE (.param b) ∈ Γ) (hAll : .all φ ∈ Γ)
    (h : Derivable v ⟨φ.openParam b ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .allGamma hEb hAll d⟩

/-- Unbounded `(| ∀ ⇒)` combinator. -/
theorem derivable_allPi {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Formula 1}
    {b : ℕ} (hEb : .existsE (.param b) ∈ Γ) (hAll : .all φ ∈ Λ)
    (h : Derivable v ⟨Γ, Δ, φ.openParam b ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .allPi hEb hAll d⟩

/-- Unbounded `(E ⇒ |)` combinator. -/
theorem derivable_existsGamma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {A : Sentence} {t : ClosedTerm} (hR : A.IsRegularAtom) (hA : A ∈ Γ) (ht : t ∈ A.atomArgs)
    (h : Derivable v ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .existsGamma hR hA ht d⟩

/-- Unbounded `(| ⇒ E)` combinator. -/
theorem derivable_existsSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {A : Sentence} {t : ClosedTerm} (hR : A.IsRegularAtom) (hA : A ∈ Θ) (ht : t ∈ A.atomArgs)
    (h : Derivable v ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .existsSigma hR hA ht d⟩

/-- Unbounded `(| E ⇒)` combinator. -/
theorem derivable_existsPi {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence}
    (hR : A.IsRegularAtom) (hE : ∀ t ∈ A.atomArgs, .existsE t ∈ Γ)
    (h : Derivable v ⟨A ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, A ::ₘ Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .existsPi hR hE d⟩

/-- Unbounded `(⇒ E |)` combinator. -/
theorem derivable_existsDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence}
    (hR : A.IsRegularAtom) (hE : ∀ t ∈ A.atomArgs, .existsE t ∈ Γ)
    (h : Derivable v ⟨Γ, Δ, Λ, A ::ₘ Θ⟩) :
    Derivable v ⟨Γ, A ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .existsDelta hR hE d⟩

/-- Unbounded `(E Tr₁)` combinator. -/
theorem derivable_eTr1 {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm}
    (h : Derivable v ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, .existsE t ::ₘ Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .eTr1 d⟩

/-- Unbounded `(E Tr₂)` combinator. -/
theorem derivable_eTr2 {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm}
    (h : Derivable v ⟨Γ, Δ, Λ, .existsE t ::ₘ Θ⟩) :
    Derivable v ⟨Γ, .existsE t ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .eTr2 d⟩

/-- Unbounded `(Ref)` combinator. -/
theorem derivable_idRefl {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm}
    (hEt : .existsE t ∈ Γ) (h : Derivable v ⟨.eq t t ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .idRefl hEt d⟩

/-- Unbounded `(E ι ⇒ |)` combinator. -/
theorem derivable_eIota {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : BaseFormula 1}
    {a : ℕ} (hEd : .existsE (.iota φ) ∈ Γ) (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, Θ⟩)
    (h : Derivable v ⟨.eq (.param a) (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .eIota hEd hfr d⟩

/-- Unbounded `(ι ⇒ | 1)` combinator. -/
theorem derivable_ddGamma1 {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ} (hEq : .eq (.param c) (.iota φ) ∈ Γ)
    (hEc : .existsE (.param c) ∈ Γ)
    (h : Derivable v ⟨(φ.openParam c).toFormula ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .ddGamma1 hEq hEc d⟩

/-- Unbounded `(| ι ⇒ 1)` combinator. -/
theorem derivable_ddPi1 {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ} (hEq : .eq (.param c) (.iota φ) ∈ Λ)
    (hEc : .existsE (.param c) ∈ Γ)
    (h : Derivable v ⟨Γ, Δ, (φ.openParam c).toFormula ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .ddPi1 hEq hEc d⟩

/-! ### Admissibility of `(E-Cut)` (`main.tex:812`) -/

private theorem eCut_admissible_aux (v : KleeneVariant) (t : ClosedTerm)
    {Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    (h₂ : Derivable v ⟨.existsE t ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩) :
    ∀ n : ℕ, ∀ {Γ Δ Λ Θ : Multiset Sentence},
      DerivableH v n ⟨Γ, Δ, Λ, .existsE t ::ₘ Θ⟩ →
      Derivable v ⟨Γ + Γ₂, Δ + Δ₂, Λ + Λ₂, Θ + Θ₂⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ Δ Λ Θ h₁
    generalize hB : (⟨Γ, Δ, Λ, .existsE t ::ₘ Θ⟩ : Bisequent) = B at h₁
    cases h₁ with
    | ax hax =>
        subst hB
        rcases hax with ⟨ψ, hat, hG, hS⟩ | ⟨ψ, hat, hG, hD⟩ |
            ⟨ψ, hat, hP, hS⟩ | ⟨ψ, hpe, hEs, hD, hP⟩
        · rcases Multiset.mem_cons.mp hS with rfl | hS'
          · obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hG
            exact h₂.weaken ⟨by rw [Multiset.cons_add]
                                exact Multiset.cons_le_cons _ (Multiset.le_add_left _ _),
              Multiset.le_add_left _ _, Multiset.le_add_left _ _, Multiset.le_add_left _ _⟩
          · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hG),
              Multiset.mem_add.mpr (Or.inl hS')⟩)⟩
        · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hG),
            Multiset.mem_add.mpr (Or.inl hD)⟩))⟩
        · rcases Multiset.mem_cons.mp hS with rfl | hS'
          · obtain ⟨Λ', rfl⟩ := Multiset.exists_cons_of_mem hP
            exact (derivable_eTr1 h₂).weaken ⟨Multiset.le_add_left _ _, Multiset.le_add_left _ _,
              by rw [Multiset.cons_add]; exact Multiset.cons_le_cons _ (Multiset.le_add_left _ _),
              Multiset.le_add_left _ _⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hP),
              Multiset.mem_add.mpr (Or.inl hS')⟩)))⟩
        · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
            fun s hs ↦ Multiset.mem_add.mpr (Or.inl (hEs s hs)),
            Multiset.mem_add.mpr (Or.inl hD), Multiset.mem_add.mpr (Or.inl hP)⟩)))⟩
    | @negGamma m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_negGamma (by
          simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp))
    | @negDelta m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_negDelta (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @negPi m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_negPi (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @negSigma m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨h, _⟩ | ⟨Θ'', rfl, rfl⟩
        · cases h
        · rw [Multiset.cons_add]
          exact derivable_negSigma (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @andGamma m Γ' Δ' Λ' Θ' φ ψ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andGamma (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @andDelta m Γ' Δ' Λ' Θ' φ ψ hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andDelta (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
    | @andPiStrong m Γ' Δ' Λ' Θ' φ ψ hv hp =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andPiStrong (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @andSigmaStrong m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hv hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨h, _⟩ | ⟨Θ'', rfl, rfl⟩
        · cases h
        · rw [Multiset.cons_add]
          exact derivable_andSigmaStrong
            (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₁))
            (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₂))
    | @andPiWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andPiWeak (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₃)
    | @andSigmaWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨h, _⟩ | ⟨Θ'', rfl, rfl⟩
        · cases h
        · rw [Multiset.cons_add]
          exact derivable_andSigmaWeak
            (by simpa [Multiset.cons_add] using ih m (by omega) (rot3SigmaInv_hp hp₁))
            (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₂))
            (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₃))
    | @impSigma m Γ' Δ' Λ' Θ' φ ψ hp =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨h, _⟩ | ⟨Θ'', rfl, rfl⟩
        · cases h
        · rw [Multiset.cons_add]
          exact derivable_impSigma
            (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp))
    | @impPi m Γ' Δ' Λ' Θ' φ ψ hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impPi (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
    | @impDeltaStrong m Γ' Δ' Λ' Θ' φ ψ hv hp =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impDeltaStrong (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @impGammaStrong m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impGammaStrong
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₁))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
    | @impDeltaWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impDeltaWeak (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₃)
    | @impGammaWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impGammaWeak (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) (rot3SigmaInv_hp hp₂))
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₃))
    | @allDelta m Γ' Δ' Λ' Θ' φ a hfr hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        obtain ⟨a', ha'⟩ := exists_fresh_param
          (Bisequent.mk (Γ + Γ₂) (.all φ ::ₘ (Δ' + Δ₂)) (Λ + Λ₂) (Θ + Θ₂)).params
        rw [Multiset.cons_add]
        exact derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha')
          (by simpa [Multiset.cons_add] using ih m (by omega) (rename_allDelta_hp a' hfr hp))
    | @allSigma m Γ' Δ' Λ' Θ' φ a hfr hp =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨h, _⟩ | ⟨Θ'', rfl, rfl⟩
        · cases h
        · obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (Γ + Γ₂) (Δ + Δ₂) (Λ + Λ₂) (.all φ ::ₘ (Θ'' + Θ₂))).params
          rw [Multiset.cons_add]
          exact derivable_allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (by simpa [Multiset.cons_add] using
              ih m (by omega) (swapSigma_hp (rename_allSigma_hp a' hfr hp)))
    | @allGamma m Γ' Δ' Λ' Θ' φ b hEb hAll hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_allGamma (Multiset.mem_add.mpr (Or.inl hEb))
          (Multiset.mem_add.mpr (Or.inl hAll))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @allPi m Γ' Δ' Λ' Θ' φ b hEb hAll hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_allPi (Multiset.mem_add.mpr (Or.inl hEb))
          (Multiset.mem_add.mpr (Or.inl hAll))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @existsGamma m Γ' Δ' Λ' Θ' A s hR hA hs hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_existsGamma hR (Multiset.mem_add.mpr (Or.inl hA)) hs
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @existsSigma m Γ' Δ' Λ' Θ' A s hR hA hs hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rcases Multiset.mem_cons.mp hA with rfl | hA'
        · exact False.elim hR
        · exact derivable_existsSigma hR (Multiset.mem_add.mpr (Or.inl hA')) hs
            (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @existsPi m Γ' Δ' Λ' Θ' A hR hE hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_existsPi hR (fun s hs ↦ Multiset.mem_add.mpr (Or.inl (hE s hs)))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @existsDelta m Γ' Δ' Λ' Θ' A hR hE hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_existsDelta hR (fun s hs ↦ Multiset.mem_add.mpr (Or.inl (hE s hs)))
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp))
    | @eTr1 m Γ' Δ' Λ' Θ' s hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_eTr1 (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @eTr2 m Γ' Δ' Λ' Θ' s hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_eTr2
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp))
    | @idSubst m Γ' Δ' Λ' Θ' A u w sym hA hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_idSubst hA
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₁))
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₂))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₃)
    | @idRefl m Γ' Δ' Λ' Θ' s hEs hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_idRefl (Multiset.mem_add.mpr (Or.inl hEs))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @eIota m Γ' Δ' Λ' Θ' φ a hEd hfr hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        obtain ⟨a', ha'⟩ := exists_fresh_param
          (Bisequent.mk (Γ + Γ₂) (Δ + Δ₂) (Λ + Λ₂) (Θ + Θ₂)).params
        exact derivable_eIota (Multiset.mem_add.mpr (Or.inl hEd))
          (Bisequent.fresh_iff_not_mem_params.mpr ha')
          (by simpa [Multiset.cons_add] using ih m (by omega) (rename_eIota_hp a' hEd hfr hp))
    | @ddGamma1 m Γ' Δ' Λ' Θ' φ c hEq hEc hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddGamma1 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @ddPi1 m Γ' Δ' Λ' Θ' φ c hEq hEc hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddPi1 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp)
    | @ddGamma2 m Γ' Δ' Λ' Θ' φ b c hEq hEb hEc hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEb)) (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₁))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
    | @ddPi2 m Γ' Δ' Λ' Θ' φ b c hEq hEb hEc hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEb)) (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₂)
    | @ddSigma m Γ' Δ' Λ' Θ' φ a c hEc hfr hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨h, _⟩ | ⟨Θ'', rfl, rfl⟩
        · cases h
        · obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (Γ + Γ₂) (Δ + Δ₂) (Λ + Λ₂)
              (.eq (.param c) (.iota φ) ::ₘ (Θ'' + Θ₂))).params
          rw [Multiset.cons_add]
          exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inl hEc))
            (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (by simpa [Multiset.cons_add] using ih m (by omega) (swapSigma_hp hp₁))
            (by simpa [Multiset.cons_add] using
              ih m (by omega) (swapSigma_hp (rename_ddSigma_hp a' hfr hp₂)))
    | @ddDelta m Γ' Δ' Λ' Θ' φ a c hEc hfr hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        obtain ⟨a', ha'⟩ := exists_fresh_param
          (Bisequent.mk (Γ + Γ₂) (.eq (.param c) (.iota φ) ::ₘ (Δ' + Δ₂)) (Λ + Λ₂) (Θ + Θ₂)).params
        rw [Multiset.cons_add]
        exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inl hEc))
          (Bisequent.fresh_iff_not_mem_params.mpr ha')
          (by simpa [Multiset.cons_add] using ih m (by omega) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) (rename_ddDelta_hp a' hfr hp₂))

/-- **Admissibility of `(E-Cut)` (`main.tex:812`)**:
from `⊢ Γ ⇒ Δ | Λ ⇒ Θ, E t` and `⊢ E t, Π ⇒ Σ | Ξ ⇒ Ω`, derive
`⊢ Γ, Π ⇒ Δ, Σ | Λ, Ξ ⇒ Θ, Ω` in both `K₃` and `K₃^w`. -/
theorem eCut_admissible {v : KleeneVariant} {Γ Δ Λ Θ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    {t : ClosedTerm}
    (h₁ : Derivable v ⟨Γ, Δ, Λ, .existsE t ::ₘ Θ⟩)
    (h₂ : Derivable v ⟨.existsE t ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩) :
    Derivable v ⟨Γ + Γ₂, Δ + Δ₂, Λ + Λ₂, Θ + Θ₂⟩ :=
  let ⟨n, d⟩ := h₁; eCut_admissible_aux v t h₂ n d

/-! ### Admissibility of `(L-Cut)` (`main.tex:816`) -/

private theorem lCut_admissible_aux (v : KleeneVariant) {A : Sentence} (hR : A.IsRegularAtom)
    {Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    (h₂ : Derivable v ⟨A ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩) :
    ∀ n : ℕ, ∀ {Γ Δ Λ Θ : Multiset Sentence},
      (∀ t ∈ A.atomArgs, .existsE t ∈ Γ) →
      DerivableH v n ⟨Γ, Δ, Λ, A ::ₘ Θ⟩ →
      Derivable v ⟨Γ + Γ₂, Δ + Δ₂, Λ + Λ₂, Θ + Θ₂⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ Δ Λ Θ hE h₁
    generalize hB : (⟨Γ, Δ, Λ, A ::ₘ Θ⟩ : Bisequent) = B at h₁
    cases h₁ with
    | ax hax =>
        subst hB
        rcases hax with ⟨ψ, hat, hG, hS⟩ | ⟨ψ, hat, hG, hD⟩ |
            ⟨ψ, hat, hP, hS⟩ | ⟨ψ, hpe, hEs, hD, hP⟩
        · rcases Multiset.mem_cons.mp hS with rfl | hS'
          · obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hG
            exact h₂.weaken ⟨by rw [Multiset.cons_add]
                                exact Multiset.cons_le_cons _ (Multiset.le_add_left _ _),
              Multiset.le_add_left _ _, Multiset.le_add_left _ _, Multiset.le_add_left _ _⟩
          · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hG),
              Multiset.mem_add.mpr (Or.inl hS')⟩)⟩
        · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hG),
            Multiset.mem_add.mpr (Or.inl hD)⟩))⟩
        · rcases Multiset.mem_cons.mp hS with rfl | hS'
          · obtain ⟨Λ', rfl⟩ := Multiset.exists_cons_of_mem hP
            rw [Multiset.cons_add]
            refine derivable_existsPi hR
              (fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hE t ht))) ?_
            exact h₂.weaken ⟨Multiset.cons_le_cons _ (Multiset.le_add_left _ _),
              Multiset.le_add_left _ _, Multiset.le_add_left _ _, Multiset.le_add_left _ _⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hP),
              Multiset.mem_add.mpr (Or.inl hS')⟩)))⟩
        · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
            fun s hs ↦ Multiset.mem_add.mpr (Or.inl (hEs s hs)),
            Multiset.mem_add.mpr (Or.inl hD), Multiset.mem_add.mpr (Or.inl hP)⟩)))⟩
    | @negGamma m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        have hE' : ∀ t ∈ A.atomArgs, .existsE t ∈ Γ' := fun t ht ↦
          (Multiset.mem_cons.mp (hE t ht)).resolve_left (by intro hc; cases hc)
        rw [Multiset.cons_add]
        exact derivable_negGamma
          (by simpa [Multiset.cons_add] using ih m (by omega) hE' (swapSigma_hp hp))
    | @negDelta m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_negDelta (by simpa [Multiset.cons_add] using ih m (by omega) hE hp)
    | @negPi m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_negPi (by simpa [Multiset.cons_add] using ih m (by omega) hE hp)
    | @negSigma m Γ' Δ' Λ' Θ' φ hp =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨rfl, _⟩ | ⟨Θ'', rfl, rfl⟩
        · exact False.elim hR
        · rw [Multiset.cons_add]
          exact derivable_negSigma (by
            simpa [Multiset.cons_add] using
              ih m (by omega) (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @andGamma m Γ' Δ' Λ' Θ' φ ψ hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        have hE' : ∀ t ∈ A.atomArgs, .existsE t ∈ φ ::ₘ ψ ::ₘ Γ' := fun t ht ↦
          Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
            ((Multiset.mem_cons.mp (hE t ht)).resolve_left (by intro hc; cases hc)))
        rw [Multiset.cons_add]
        exact derivable_andGamma (by simpa [Multiset.cons_add] using ih m (by omega) hE' hp)
    | @andDelta m Γ' Δ' Λ' Θ' φ ψ hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andDelta (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₂)
    | @andPiStrong m Γ' Δ' Λ' Θ' φ ψ hv hp =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andPiStrong (by simpa [Multiset.cons_add] using ih m (by omega) hE hp)
    | @andSigmaStrong m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hv hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨rfl, _⟩ | ⟨Θ'', rfl, rfl⟩
        · exact False.elim hR
        · rw [Multiset.cons_add]
          exact derivable_andSigmaStrong
            (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp₁))
            (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp₂))
    | @andPiWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_andPiWeak (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₂)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₃)
    | @andSigmaWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨rfl, _⟩ | ⟨Θ'', rfl, rfl⟩
        · exact False.elim hR
        · rw [Multiset.cons_add]
          exact derivable_andSigmaWeak
            (by simpa [Multiset.cons_add] using ih m (by omega) hE (rot3SigmaInv_hp hp₁))
            (by
              simpa [Multiset.cons_add] using ih m (by omega)
                  (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (swapSigma_hp hp₂))
            (by
              simpa [Multiset.cons_add] using ih m (by omega)
                  (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (swapSigma_hp hp₃))
    | @impSigma m Γ' Δ' Λ' Θ' φ ψ hp =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨rfl, _⟩ | ⟨Θ'', rfl, rfl⟩
        · exact False.elim hR
        · rw [Multiset.cons_add]
          exact derivable_impSigma (by
            simpa [Multiset.cons_add] using
              ih m (by omega) (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (swapSigma_hp hp))
    | @impPi m Γ' Δ' Λ' Θ' φ ψ hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impPi (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₂)
    | @impDeltaStrong m Γ' Δ' Λ' Θ' φ ψ hv hp =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impDeltaStrong (by simpa [Multiset.cons_add] using ih m (by omega) hE hp)
    | @impGammaStrong m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        have hE' : ∀ t ∈ A.atomArgs, .existsE t ∈ Γ' := fun t ht ↦
          (Multiset.mem_cons.mp (hE t ht)).resolve_left (by intro hc; cases hc)
        rw [Multiset.cons_add]
        exact derivable_impGammaStrong
          (by simpa [Multiset.cons_add] using ih m (by omega) hE' (swapSigma_hp hp₁))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE' t ht)) hp₂)
    | @impDeltaWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_impDeltaWeak (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₂)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₃)
    | @impGammaWeak m Γ' Δ' Λ' Θ' φ ψ hv hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hv hG hD hP hS
        have hE' : ∀ t ∈ A.atomArgs, .existsE t ∈ Γ' := fun t ht ↦
          (Multiset.mem_cons.mp (hE t ht)).resolve_left (by intro hc; cases hc)
        rw [Multiset.cons_add]
        exact derivable_impGammaWeak
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (hE' t ht))) hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE' (rot3SigmaInv_hp hp₂))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE' t ht)) (swapSigma_hp hp₃))
    | @allDelta m Γ' Δ' Λ' Θ' φ a hfr hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        obtain ⟨a', ha'⟩ := exists_fresh_param
          (Bisequent.mk (Γ + Γ₂) (.all φ ::ₘ (Δ' + Δ₂)) (Λ + Λ₂) (Θ + Θ₂)).params
        rw [Multiset.cons_add]
        exact derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha')
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (rename_allDelta_hp a' hfr hp))
    | @allSigma m Γ' Δ' Λ' Θ' φ a hfr hp =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨rfl, _⟩ | ⟨Θ'', rfl, rfl⟩
        · exact False.elim hR
        · obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (Γ + Γ₂) (Δ + Δ₂) (Λ + Λ₂) (.all φ ::ₘ (Θ'' + Θ₂))).params
          rw [Multiset.cons_add]
          exact derivable_allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (by
              simpa [Multiset.cons_add] using ih m (by omega)
                  (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht))
                  (swapSigma_hp (rename_allSigma_hp a' hfr hp)))
    | @allGamma m Γ' Δ' Λ' Θ' φ b hEb hAll hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_allGamma (Multiset.mem_add.mpr (Or.inl hEb))
          (Multiset.mem_add.mpr (Or.inl hAll))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @allPi m Γ' Δ' Λ' Θ' φ b hEb hAll hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_allPi (Multiset.mem_add.mpr (Or.inl hEb))
          (Multiset.mem_add.mpr (Or.inl hAll))
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp)
    | @existsGamma m Γ' Δ' Λ' Θ' A' s hR' hA' hs hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_existsGamma hR' (Multiset.mem_add.mpr (Or.inl hA')) hs
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @existsSigma m Γ' Δ' Λ' Θ' A' s hR' hA' hs hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rcases Multiset.mem_cons.mp hA' with rfl | hA''
        · obtain ⟨Γ'', rfl⟩ := Multiset.exists_cons_of_mem (hE s hs)
          exact ih m (by omega) hE (contrGamma_hp_existsE hp)
        · exact derivable_existsSigma hR' (Multiset.mem_add.mpr (Or.inl hA'')) hs
            (by
              simpa [Multiset.cons_add] using ih m (by omega)
                  (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @existsPi m Γ' Δ' Λ' Θ' A' hR' hE' hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_existsPi hR' (fun s hs ↦ Multiset.mem_add.mpr (Or.inl (hE' s hs)))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @existsDelta m Γ' Δ' Λ' Θ' A' hR' hE' hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_existsDelta hR' (fun s hs ↦ Multiset.mem_add.mpr (Or.inl (hE' s hs)))
          (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp))
    | @eTr1 m Γ' Δ' Λ' Θ' s hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_eTr1 (by
          simpa [Multiset.cons_add] using ih m (by omega)
            (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @eTr2 m Γ' Δ' Λ' Θ' s hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        rw [Multiset.cons_add]
        exact derivable_eTr2
          (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp))
    | @idSubst m Γ' Δ' Λ' Θ' A' u w sym hA' hp₁ hp₂ hp₃ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_idSubst hA'
          (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp₁))
          (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp₂))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp₃)
    | @idRefl m Γ' Δ' Λ' Θ' s hEs hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_idRefl (Multiset.mem_add.mpr (Or.inl hEs))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @eIota m Γ' Δ' Λ' Θ' φ a hEd hfr hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        obtain ⟨a', ha'⟩ := exists_fresh_param
          (Bisequent.mk (Γ + Γ₂) (Δ + Δ₂) (Λ + Λ₂) (Θ + Θ₂)).params
        exact derivable_eIota (Multiset.mem_add.mpr (Or.inl hEd))
          (Bisequent.fresh_iff_not_mem_params.mpr ha')
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (rename_eIota_hp a' hEd hfr hp))
    | @ddGamma1 m Γ' Δ' Λ' Θ' φ c hEq hEc hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddGamma1 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEc))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp)
    | @ddPi1 m Γ' Δ' Λ' Θ' φ c hEq hEc hp =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddPi1 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp)
    | @ddGamma2 m Γ' Δ' Λ' Θ' φ b c hEq hEb hEc hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEb)) (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp₁))
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) hp₂)
    | @ddPi2 m Γ' Δ' Λ' Θ' φ b c hEq hEb hEc hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inl hEq))
          (Multiset.mem_add.mpr (Or.inl hEb)) (Multiset.mem_add.mpr (Or.inl hEc))
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₁)
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₂)
    | @ddSigma m Γ' Δ' Λ' Θ' φ a c hEc hfr hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP
        rcases multiset_cons_eq_cons_iff hS with ⟨rfl, _⟩ | ⟨Θ'', rfl, rfl⟩
        · exact False.elim hR
        · obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (Γ + Γ₂) (Δ + Δ₂) (Λ + Λ₂)
              (.eq (.param c) (.iota φ) ::ₘ (Θ'' + Θ₂))).params
          rw [Multiset.cons_add]
          exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inl hEc))
            (Bisequent.fresh_iff_not_mem_params.mpr ha')
            (by simpa [Multiset.cons_add] using ih m (by omega) hE (swapSigma_hp hp₁))
            (by
              simpa [Multiset.cons_add] using ih m (by omega)
                  (fun t ht ↦ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (hE t ht)))
                  (swapSigma_hp (rename_ddSigma_hp a' hfr hp₂)))
    | @ddDelta m Γ' Δ' Λ' Θ' φ a c hEc hfr hp₁ hp₂ =>
        injection hB with hG hD hP hS; subst hG hD hP hS
        obtain ⟨a', ha'⟩ := exists_fresh_param
          (Bisequent.mk (Γ + Γ₂) (.eq (.param c) (.iota φ) ::ₘ (Δ' + Δ₂)) (Λ + Λ₂) (Θ + Θ₂)).params
        rw [Multiset.cons_add]
        exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inl hEc))
          (Bisequent.fresh_iff_not_mem_params.mpr ha')
          (by simpa [Multiset.cons_add] using ih m (by omega) hE hp₁)
          (by
            simpa [Multiset.cons_add] using ih m (by omega)
                (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (rename_ddDelta_hp a' hfr hp₂))

/-- **Admissibility of `(L-Cut)` (`main.tex:816`, additive antecedent form)**:
for any regular atom `A` whose argument terms all satisfy `E t ∈ Γ`, from
`⊢ Γ ⇒ Δ | Λ ⇒ Θ, A` and `⊢ A, Π ⇒ Σ | Ξ ⇒ Ω`, derive `⊢ Γ, Π ⇒ Δ, Σ | Λ, Ξ ⇒ Θ, Ω`. -/
theorem lCut_admissible {v : KleeneVariant} {Γ Δ Λ Θ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    {A : Sentence} (hR : A.IsRegularAtom)
    (hE : ∀ t ∈ A.atomArgs, .existsE t ∈ Γ)
    (h₁ : Derivable v ⟨Γ, Δ, Λ, A ::ₘ Θ⟩)
    (h₂ : Derivable v ⟨A ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩) :
    Derivable v ⟨Γ + Γ₂, Δ + Δ₂, Λ + Λ₂, Θ + Θ₂⟩ :=
  let ⟨n, d⟩ := h₁; lCut_admissible_aux v hR h₂ n hE d

/-- **Admissibility of `(L-Cut)` (`main.tex:816`, Figure 7 shared `E`-context form)**:
for any regular atom `A` and shared existence context `ΓE` with `∀ t ∈ A.atomArgs, E t ∈ ΓE`,
from `⊢ ΓE, Γ ⇒ Δ | Λ ⇒ Θ, A` and `⊢ ΓE, A, Π ⇒ Σ | Ξ ⇒ Ω`, derive
`⊢ ΓE, Γ, Π ⇒ Δ, Σ | Λ, Ξ ⇒ Θ, Ω`. -/
theorem lCut_admissible_shared {v : KleeneVariant} {ΓE Γ Δ Λ Θ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    {A : Sentence} (hR : A.IsRegularAtom)
    (hE : ∀ t ∈ A.atomArgs, .existsE t ∈ ΓE)
    (h₁ : Derivable v ⟨ΓE + Γ, Δ, Λ, A ::ₘ Θ⟩)
    (h₂ : Derivable v ⟨A ::ₘ (ΓE + Γ₂), Δ₂, Λ₂, Θ₂⟩) :
    Derivable v ⟨ΓE + Γ + Γ₂, Δ + Δ₂, Λ + Λ₂, Θ + Θ₂⟩ := by
  have h := lCut_admissible hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hE t ht))) h₁ h₂
  have h' : Derivable v ⟨ΓE + ΓE + (Γ + Γ₂), Δ + Δ₂, Λ + Λ₂, Θ + Θ₂⟩ := by
    have heq : ΓE + Γ + (ΓE + Γ₂) = ΓE + ΓE + (Γ + Γ₂) := by ac_rfl
    rwa [heq] at h
  have hc := contrGamma_add h'
  have heq : ΓE + (Γ + Γ₂) = ΓE + Γ + Γ₂ := by ac_rfl
  rwa [heq] at hc

end Papers.arxiv_2412_01712

end
