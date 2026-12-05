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

public import Papers.arxiv_2412_01712.PropInvertibilityRight
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Admissibility of Contraction and Structural Rules (Lemma 6)

This module proves the positive (sharp) half of **Lemma 6 (`main.tex:731-733`)** in both strong
Kleene (`K₃`) and weak Kleene (`K₃^w`):
- Height-preserving left contractions `contrGamma_hp_of_atomic_or_all` and
  `contrPi_hp_of_atomic_or_all` for all atomic and universal formulas (in particular
  `contrGamma_hp_existsE` for existence formulas `E t`, used in `(L-Cut)`).
- Plain (non-height-preserving) admissibility of all four contractions `contrGamma`, `contrDelta`,
  `contrPi`, and `contrSigma` for arbitrary sentences, proved by strong induction on formula
  complexity using height-preserving propositional/quantifier invertibility (`PropInvertibility*`)
  and sharp plain definite-description invertibility (`DDInvertibility`).
- Combined with height-preserving weakening (`Calculus.lean`), this yields
  `structural_rules_admissible`. (Height-preserving contraction on `Δ` fails for definite
  descriptions; see `StructuralCounterexample.lean` for the concrete refutation.)

## Main results

- `contrGamma_hp_of_atomic_or_all`, `contrGamma_hp_existsE`, `contrPi_hp_of_atomic_or_all`:
  height-preserving left contractions for atomic and universal sentences.
- `contrGamma`, `contrDelta`, `contrPi`, `contrSigma`: admissibility of all four contraction
  rules `(C ⇒ |)`, `(⇒ C |)`, `(| C ⇒)`, `(| ⇒ C)` for all sentences in `K₃` and `K₃^w`.
- `structural_rules_admissible`: bundled **Lemma 6** (height-preserving weakening + plain
  contraction for all four positions).
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Helper predicates and multiset membership lemmas -/

/-- A sentence is either atomic or universally quantified (so it is never principal in a
non-cumulative `Γ` or `Π` propositional rule). -/
def IsAtomicOrAll : Sentence → Prop
  | .pred _ _ _ => True
  | .existsE _ => True
  | .eq _ _ => True
  | .all _ => True
  | _ => False

private theorem mem_cons_of_mem_cons_cons {α : Type*} {a b : α} {s : Multiset α}
    (h : b ∈ a ::ₘ a ::ₘ s) : b ∈ a ::ₘ s := by
  rcases Multiset.mem_cons.mp h with rfl | h'
  · exact Multiset.mem_cons_self _ _
  · exact h'

private theorem multiset_cons_cons_eq_cons_of_ne {α : Type*} {φ ψ : α} {s t : Multiset α}
    (hne : φ ≠ ψ) (h : ψ ::ₘ t = φ ::ₘ φ ::ₘ s) :
    ∃ u, t = φ ::ₘ φ ::ₘ u ∧ s = ψ ::ₘ u := by
  rcases multiset_cons_eq_cons_iff h with ⟨heq, _⟩ | ⟨u₁, ht₁, hs₁⟩
  · exact False.elim (hne heq.symm)
  · rcases multiset_cons_eq_cons_iff hs₁ with ⟨heq, _⟩ | ⟨u₂, hs₂, hu₁⟩
    · exact False.elim (hne heq)
    · exact ⟨u₂, ht₁.trans (congrArg (φ ::ₘ ·) hu₁), hs₂⟩

private theorem Bisequent.Fresh.contrGamma {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Bisequent.Fresh a ⟨φ ::ₘ φ ::ₘ Γ, Δ, Λ, Θ⟩) :
    Bisequent.Fresh a ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  ⟨fun χ hχ ↦ h.1 χ (Multiset.mem_cons_of_mem hχ), h.2.1, h.2.2.1, h.2.2.2⟩

private theorem Bisequent.Fresh.contrDelta {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, φ ::ₘ φ ::ₘ Δ, Λ, Θ⟩) :
    Bisequent.Fresh a ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ :=
  ⟨h.1, fun χ hχ ↦ h.2.1 χ (Multiset.mem_cons_of_mem hχ), h.2.2.1, h.2.2.2⟩

private theorem Bisequent.Fresh.contrPi {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, Δ, φ ::ₘ φ ::ₘ Λ, Θ⟩) :
    Bisequent.Fresh a ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ :=
  ⟨h.1, h.2.1, fun χ hχ ↦ h.2.2.1 χ (Multiset.mem_cons_of_mem hχ), h.2.2.2⟩

private theorem Bisequent.Fresh.contrSigma {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ Θ⟩) :
    Bisequent.Fresh a ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  ⟨h.1, h.2.1, h.2.2.1, fun χ hχ ↦ h.2.2.2 χ (Multiset.mem_cons_of_mem hχ)⟩

private theorem move2_gamma_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨a ::ₘ b ::ₘ c ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨b ::ₘ c ::ₘ a ::ₘ Γ, Δ, Λ, Θ⟩ :=
  rot3Gamma_hp h

private theorem move3_gamma_hp {v : KleeneVariant} {n : ℕ} {a b c d : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨a ::ₘ b ::ₘ c ::ₘ d ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨c ::ₘ d ::ₘ a ::ₘ b ::ₘ Γ, Δ, Λ, Θ⟩ := by
  rwa [Multiset.cons_swap b c, Multiset.cons_swap a c,
    Multiset.cons_swap b d, Multiset.cons_swap a d] at h

private theorem move3_pi_hp {v : KleeneVariant} {n : ℕ} {a b c d : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, a ::ₘ b ::ₘ c ::ₘ d ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨Γ, Δ, c ::ₘ d ::ₘ a ::ₘ b ::ₘ Λ, Θ⟩ := by
  rwa [Multiset.cons_swap b c, Multiset.cons_swap a c,
    Multiset.cons_swap b d, Multiset.cons_swap a d] at h

private theorem move3_sigma_hp {v : KleeneVariant} {n : ℕ} {a b c d : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, Λ, a ::ₘ b ::ₘ c ::ₘ d ::ₘ Θ⟩) :
    DerivableH v n ⟨Γ, Δ, Λ, c ::ₘ d ::ₘ a ::ₘ b ::ₘ Θ⟩ := by
  rwa [Multiset.cons_swap b c, Multiset.cons_swap a c,
    Multiset.cons_swap b d, Multiset.cons_swap a d] at h

private theorem derivable_allDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {ψ : Formula 1} {a : ℕ}
    (hfr : Bisequent.Fresh a ⟨Γ, .all ψ ::ₘ Δ, Λ, Θ⟩)
    (h : Derivable v ⟨.existsE (.param a) ::ₘ Γ, ψ.openParam a ::ₘ Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, .all ψ ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .allDelta hfr d⟩

private theorem derivable_allSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {ψ : Formula 1} {a : ℕ}
    (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, .all ψ ::ₘ Θ⟩)
    (h : Derivable v ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, ψ.openParam a ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, .all ψ ::ₘ Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .allSigma hfr d⟩

private theorem derivable_andGamma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ ψ : Sentence} (h : Derivable v ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨.and φ ψ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .andGamma d⟩

private theorem derivable_andPiStrong {Γ Δ Λ Θ : Multiset Sentence}
    {φ ψ : Sentence} (h : Derivable .strong ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩) :
    Derivable .strong ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .andPiStrong rfl d⟩

private theorem derivable_impSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ ψ : Sentence} (h : Derivable v ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, .imp φ ψ ::ₘ Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .impSigma d⟩

private theorem derivable_impDeltaStrong {Γ Δ Λ Θ : Multiset Sentence}
    {φ ψ : Sentence} (h : Derivable .strong ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩) :
    Derivable .strong ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .impDeltaStrong rfl d⟩

/-! ### Height-preserving left contraction on `Γ` and `Π` for atomic and universal sentences -/

/-- Height-preserving contraction `(C ⇒ |)` for any atomic or universally quantified sentence. -/
theorem contrGamma_hp_of_atomic_or_all {v : KleeneVariant} {φ : Sentence}
    (hφ : IsAtomicOrAll φ) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨φ ::ₘ φ ::ₘ Γ, Δ, Λ, Θ⟩ →
        DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ := by
  have hneNeg : ∀ ψ, φ ≠ .neg ψ := fun ψ heq ↦ by subst heq; exact hφ
  have hneAnd : ∀ ψ₁ ψ₂, φ ≠ .and ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  have hneImp : ∀ ψ₁ ψ₂, φ ≠ .imp ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨φ ::ₘ φ ::ₘ Γ', Δ', Λ', Θ'⟩ →
          DerivableH v m ⟨φ ::ₘ Γ', Δ', Λ', Θ'⟩ :=
        fun hm d ↦ ih _ hm d rfl
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact .ax (Or.inl ⟨ψ, hat, mem_cons_of_mem_cons_cons h1, h2⟩)
          · exact .ax (Or.inr (Or.inl ⟨ψ, hat, mem_cons_of_mem_cons_cons h1, h2⟩))
          · exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩)))
          · exact .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
              fun t ht ↦ mem_cons_of_mem_cons_cons (hall t ht), h1, h2⟩)))
      | @negGamma m _ Δ₀ Λ₀ Θ₀ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneNeg ψ) hΓ
          exact swapGamma_hp (.negGamma (recCall (by omega) d))
      | @negDelta m _ _ _ _ ψ d => cases hB; exact .negDelta (recCall (by omega) d)
      | @negPi m _ _ _ _ ψ d => cases hB; exact .negPi (recCall (by omega) d)
      | @negSigma m _ _ _ _ ψ d =>
          cases hB; exact .negSigma (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @andGamma m _ Δ₀ Λ₀ Θ₀ ψ₁ ψ₂ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAnd ψ₁ ψ₂) hΓ
          exact swapGamma_hp (.andGamma (rot3Gamma_hp (recCall (by omega) (move3_gamma_hp d))))
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB; exact .andDelta (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          cases hB; exact .andPiStrong hv (recCall (by omega) d)
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          cases hB; exact .andSigmaStrong hv (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          exact .andPiWeak hv (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          exact .andSigmaWeak hv (recCall (by omega) d₁)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₂)))
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₃)))
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
          cases hB; exact .impSigma (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB; exact .impPi (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          cases hB; exact .impDeltaStrong hv (recCall (by omega) d)
      | @impGammaStrong m _ Δ₀ Λ₀ Θ₀ ψ₁ ψ₂ hv d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneImp ψ₁ ψ₂) hΓ
          exact swapGamma_hp (.impGammaStrong hv (recCall (by omega) d₁)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₂))))
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          exact .impDeltaWeak hv (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @impGammaWeak m _ Δ₀ Λ₀ Θ₀ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneImp ψ₁ ψ₂) hΓ
          exact swapGamma_hp (.impGammaWeak hv
            (rot3Gamma_hp (recCall (by omega) (move3_gamma_hp d₁)))
            (recCall (by omega) d₂)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₃))))
      | @allDelta m _ _ _ _ ψ a hfr d =>
          cases hB
          exact .allDelta hfr.contrGamma (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @allSigma m _ _ _ _ ψ a hfr d =>
          cases hB
          exact .allSigma hfr.contrGamma (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          exact .allGamma (mem_cons_of_mem_cons_cons hEb) (mem_cons_of_mem_cons_cons hAll)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB; exact .allPi (mem_cons_of_mem_cons_cons hEb) hAll (recCall (by omega) d)
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          exact .existsGamma hR (mem_cons_of_mem_cons_cons hA) ht
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          exact .existsSigma hR hA ht (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @existsPi m _ _ _ _ A hR hE d =>
          cases hB
          exact .existsPi hR (fun t ht ↦ mem_cons_of_mem_cons_cons (hE t ht))
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @existsDelta m _ _ _ _ A hR hE d =>
          cases hB
          exact .existsDelta hR (fun t ht ↦ mem_cons_of_mem_cons_cons (hE t ht))
            (recCall (by omega) d)
      | @eTr1 m _ _ _ _ t d =>
          cases hB; exact .eTr1 (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @eTr2 m _ _ _ _ t d => cases hB; exact .eTr2 (recCall (by omega) d)
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          exact .idSubst hA (recCall (by omega) d₁) (recCall (by omega) d₂)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₃)))
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB
          exact .idRefl (mem_cons_of_mem_cons_cons hEt)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          exact .eIota (mem_cons_of_mem_cons_cons hEd) hfr.contrGamma
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB
          exact .ddGamma1 (mem_cons_of_mem_cons_cons hEq) (mem_cons_of_mem_cons_cons hEc)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d)))
      | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB; exact .ddPi1 hEq (mem_cons_of_mem_cons_cons hEc) (recCall (by omega) d)
      | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact .ddGamma2 (mem_cons_of_mem_cons_cons hEq) (mem_cons_of_mem_cons_cons hEb)
            (mem_cons_of_mem_cons_cons hEc) (recCall (by omega) d₁)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₂)))
      | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact .ddPi2 hEq (mem_cons_of_mem_cons_cons hEb) (mem_cons_of_mem_cons_cons hEc)
            (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @ddSigma m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          exact .ddSigma (mem_cons_of_mem_cons_cons hEc) hfr.contrGamma (recCall (by omega) d₁)
            (rot3Gamma_hp (recCall (by omega) (move3_gamma_hp d₂)))
      | @ddDelta m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          exact .ddDelta (mem_cons_of_mem_cons_cons hEc) hfr.contrGamma (recCall (by omega) d₁)
            (swapGamma_hp (recCall (by omega) (move2_gamma_hp d₂)))

/-- Height-preserving contraction of `E t` in `Γ` (used directly in `(L-Cut)`). -/
theorem contrGamma_hp_existsE {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence}
    {t : ClosedTerm}
    (h : DerivableH v n ⟨.existsE t ::ₘ .existsE t ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ :=
  contrGamma_hp_of_atomic_or_all (φ := .existsE t) trivial h rfl

/-- Height-preserving contraction `(| C ⇒)` for any atomic or universally quantified sentence. -/
theorem contrPi_hp_of_atomic_or_all {v : KleeneVariant} {φ : Sentence}
    (hφ : IsAtomicOrAll φ) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨Γ, Δ, φ ::ₘ φ ::ₘ Λ, Θ⟩ →
        DerivableH v n ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ := by
  have hneNeg : ∀ ψ, φ ≠ .neg ψ := fun ψ heq ↦ by subst heq; exact hφ
  have hneAnd : ∀ ψ₁ ψ₂, φ ≠ .and ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  have hneImp : ∀ ψ₁ ψ₂, φ ≠ .imp ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨Γ', Δ', φ ::ₘ φ ::ₘ Λ', Θ'⟩ →
          DerivableH v m ⟨Γ', Δ', φ ::ₘ Λ', Θ'⟩ :=
        fun hm d ↦ ih _ hm d rfl
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact .ax (Or.inl ⟨ψ, hat, h1, h2⟩)
          · exact .ax (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩))
          · exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, mem_cons_of_mem_cons_cons h1, h2⟩)))
          · exact .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe, hall, h1,
              mem_cons_of_mem_cons_cons h2⟩)))
      | @negGamma m _ _ _ _ ψ d => cases hB; exact .negGamma (recCall (by omega) d)
      | @negDelta m _ _ _ _ ψ d =>
          cases hB; exact .negDelta (swapPi_hp (recCall (by omega) (rot3Pi_hp d)))
      | @negPi m Γ₀ Δ₀ _ Θ₀ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneNeg ψ) hΛ
          exact swapPi_hp (.negPi (recCall (by omega) d))
      | @negSigma m _ _ _ _ ψ d => cases hB; exact .negSigma (recCall (by omega) d)
      | @andGamma m _ _ _ _ ψ₁ ψ₂ d => cases hB; exact .andGamma (recCall (by omega) d)
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB; exact .andDelta (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @andPiStrong m Γ₀ Δ₀ _ Θ₀ ψ₁ ψ₂ hv d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAnd ψ₁ ψ₂) hΛ
          exact swapPi_hp (.andPiStrong hv (rot3Pi_hp (recCall (by omega) (move3_pi_hp d))))
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          cases hB; exact .andSigmaStrong hv (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @andPiWeak m Γ₀ Δ₀ _ Θ₀ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAnd ψ₁ ψ₂) hΛ
          exact swapPi_hp (.andPiWeak hv
            (rot3Pi_hp (recCall (by omega) (move3_pi_hp d₁)))
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₂)))
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₃))))
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          exact .andSigmaWeak hv (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d => cases hB; exact .impSigma (recCall (by omega) d)
      | @impPi m Γ₀ Δ₀ _ Θ₀ ψ₁ ψ₂ d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneImp ψ₁ ψ₂) hΛ
          exact swapPi_hp (.impPi (recCall (by omega) d₁)
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₂))))
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          cases hB; exact .impDeltaStrong hv (swapPi_hp (recCall (by omega) (rot3Pi_hp d)))
      | @impGammaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          cases hB; exact .impGammaStrong hv (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          exact .impDeltaWeak hv (swapPi_hp (recCall (by omega) (rot3Pi_hp d₁)))
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₂)))
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₃)))
      | @impGammaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          exact .impGammaWeak hv (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @allDelta m _ _ _ _ ψ a hfr d =>
          cases hB; exact .allDelta hfr.contrPi (recCall (by omega) d)
      | @allSigma m _ _ _ _ ψ a hfr d =>
          cases hB; exact .allSigma hfr.contrPi (recCall (by omega) d)
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB; exact .allGamma hEb hAll (recCall (by omega) d)
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          exact .allPi hEb (mem_cons_of_mem_cons_cons hAll)
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d)))
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB; exact .existsGamma hR hA ht (recCall (by omega) d)
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB; exact .existsSigma hR hA ht (recCall (by omega) d)
      | @existsPi m Γ₀ Δ₀ _ Θ₀ A hR hE d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          by_cases hEq : φ = A
          · subst hEq
            obtain ⟨rfl⟩ := (Multiset.cons_inj_right _).mp hΛ
            exact .existsPi hR hE (contrGamma_hp_of_atomic_or_all hφ (transferLeft_hp d) rfl)
          · obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne hEq hΛ
            exact swapPi_hp (.existsPi hR hE (recCall (by omega) d))
      | @existsDelta m _ _ _ _ A hR hE d =>
          cases hB; exact .existsDelta hR hE (recCall (by omega) d)
      | @eTr1 m Γ₀ Δ₀ _ Θ₀ t d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          by_cases hEq : φ = .existsE t
          · subst hEq
            obtain ⟨rfl⟩ := (Multiset.cons_inj_right _).mp hΛ
            exact .eTr1 (contrGamma_hp_existsE (transferLeft_hp d))
          · obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne hEq hΛ
            exact swapPi_hp (.eTr1 (recCall (by omega) d))
      | @eTr2 m _ _ _ _ t d => cases hB; exact .eTr2 (recCall (by omega) d)
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          exact .idSubst hA (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @idRefl m _ _ _ _ t hEt d => cases hB; exact .idRefl hEt (recCall (by omega) d)
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB; exact .eIota hEd hfr.contrPi (recCall (by omega) d)
      | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB; exact .ddGamma1 hEq hEc (recCall (by omega) d)
      | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB
          exact .ddPi1 (mem_cons_of_mem_cons_cons hEq) hEc
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d)))
      | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB; exact .ddGamma2 hEq hEb hEc (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact .ddPi2 (mem_cons_of_mem_cons_cons hEq) hEb hEc (recCall (by omega) d₁)
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₂)))
      | @ddSigma m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB; exact .ddSigma hEc hfr.contrPi (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @ddDelta m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          exact .ddDelta hEc hfr.contrPi (recCall (by omega) d₁)
            (swapPi_hp (recCall (by omega) (rot3Pi_hp d₂)))

/-! ### Plain right contraction engines for atomic sentences (`Σ` and `Δ`) -/

/-- Plain contraction engine for an atomic sentence `φ` in `Σ`, parameterized by the principal
`ddSigma` case when `φ = c = ιx ψ`. -/
private theorem contrSigma_atomic {v : KleeneVariant} {φ : Sentence} (hφ : φ.IsAtomic)
    (hDD : ∀ {m Γ Δ Λ Θ ψ a c}, φ = .eq (.param c) (.iota ψ) →
      .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ Θ⟩ →
      DerivableH v m ⟨Γ, Δ, Λ, (ψ.openParam c).toFormula ::ₘ φ ::ₘ Θ⟩ →
      DerivableH v m ⟨.existsE (.param a) ::ₘ (ψ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
        .eq (.param a) (.param c) ::ₘ φ ::ₘ Θ⟩ →
      Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ Θ⟩ →
        Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ := by
  have hneNeg : ∀ ψ, φ ≠ .neg ψ := fun ψ heq ↦ by subst heq; exact hφ
  have hneAnd : ∀ ψ₁ ψ₂, φ ≠ .and ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  have hneImp : ∀ ψ₁ ψ₂, φ ≠ .imp ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  have hneAll : ∀ ψ, φ ≠ .all ψ := fun ψ heq ↦ by subst heq; exact hφ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨Γ', Δ', Λ', φ ::ₘ φ ::ₘ Θ'⟩ →
          Derivable v ⟨Γ', Δ', Λ', φ ::ₘ Θ'⟩ :=
        fun hm d ↦ ih _ hm d rfl
      have swapS : ∀ {Γ' Δ' Λ' Θ' a b},
          Derivable v ⟨Γ', Δ', Λ', a ::ₘ b ::ₘ Θ'⟩ → Derivable v ⟨Γ', Δ', Λ', b ::ₘ a ::ₘ Θ'⟩ :=
        fun ⟨k, dk⟩ ↦ ⟨k, swapSigma_hp dk⟩
      have rot3S : ∀ {Γ' Δ' Λ' Θ' a b c},
          Derivable v ⟨Γ', Δ', Λ', a ::ₘ b ::ₘ c ::ₘ Θ'⟩ →
          Derivable v ⟨Γ', Δ', Λ', b ::ₘ c ::ₘ a ::ₘ Θ'⟩ :=
        fun ⟨k, dk⟩ ↦ ⟨k, rot3Sigma_hp dk⟩
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact ⟨0, .ax (Or.inl ⟨ψ, hat, h1, mem_cons_of_mem_cons_cons h2⟩)⟩
          · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩))⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1, mem_cons_of_mem_cons_cons h2⟩)))⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe, hall, h1, h2⟩)))⟩
      | @negGamma m _ _ _ _ ψ d =>
          cases hB; exact derivable_negGamma (swapS (recCall (by omega) (rot3Sigma_hp d)))
      | @negDelta m _ _ _ _ ψ d => cases hB; exact derivable_negDelta (recCall (by omega) d)
      | @negPi m _ _ _ _ ψ d => cases hB; exact derivable_negPi (recCall (by omega) d)
      | @negSigma m Γ₀ Δ₀ Λ₀ _ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneNeg ψ) hΘ
          exact swapS (derivable_negSigma (recCall (by omega) d))
      | @andGamma m _ _ _ _ ψ₁ ψ₂ d => cases hB; exact derivable_andGamma (recCall (by omega) d)
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB; exact derivable_andDelta (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; cases hB; exact derivable_andPiStrong (recCall (by omega) d)
      | @andSigmaStrong m Γ₀ Δ₀ Λ₀ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAnd ψ₁ ψ₂) hΘ
          exact swapS (derivable_andSigmaStrong
            (swapS (recCall (by omega) (rot3Sigma_hp d₁)))
            (swapS (recCall (by omega) (rot3Sigma_hp d₂))))
      | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          exact derivable_andPiWeak (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @andSigmaWeak m Γ₀ Δ₀ Λ₀ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAnd ψ₁ ψ₂) hΘ
          exact swapS (derivable_andSigmaWeak
            (rot3S (recCall (by omega) (move3_sigma_hp d₁)))
            (swapS (recCall (by omega) (rot3Sigma_hp d₂)))
            (swapS (recCall (by omega) (rot3Sigma_hp d₃))))
      | @impSigma m Γ₀ Δ₀ Λ₀ _ ψ₁ ψ₂ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneImp ψ₁ ψ₂) hΘ
          exact swapS (derivable_impSigma (swapS (recCall (by omega) (rot3Sigma_hp d))))
      | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB; exact derivable_impPi (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; cases hB; exact derivable_impDeltaStrong (recCall (by omega) d)
      | @impGammaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; cases hB
          exact derivable_impGammaStrong (swapS (recCall (by omega) (rot3Sigma_hp d₁)))
            (recCall (by omega) d₂)
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          exact derivable_impDeltaWeak (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @impGammaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          exact derivable_impGammaWeak (recCall (by omega) d₁)
            (rot3S (recCall (by omega) (move3_sigma_hp d₂)))
            (swapS (recCall (by omega) (rot3Sigma_hp d₃)))
      | @allDelta m _ _ _ _ ψ a hfr d =>
          cases hB; exact derivable_allDelta hfr.contrSigma (recCall (by omega) d)
      | @allSigma m Γ₀ Δ₀ Λ₀ _ ψ a hfr d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAll ψ) hΘ
          have hfr' : Bisequent.Fresh a ⟨Γ, Δ, Λ, .all ψ ::ₘ φ ::ₘ u⟩ :=
            ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun χ hχ ↦
              (Multiset.mem_cons.mp hχ).elim
                (fun heq ↦ heq ▸ hfr.2.2.2 _ (Multiset.mem_cons_self _ _))
                (fun hχ' ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ')))⟩
          exact swapS (derivable_allSigma hfr' (swapS (recCall (by omega) (rot3Sigma_hp d))))
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .allGamma hEb hAll dk⟩
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .allPi hEb hAll dk⟩
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .existsGamma hR hA ht dk⟩
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          obtain ⟨k, dk⟩ := recCall (by omega) d
          exact ⟨k + 1, .existsSigma hR (mem_cons_of_mem_cons_cons hA) ht dk⟩
      | @existsPi m _ _ _ _ A hR hE d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .existsPi hR hE dk⟩
      | @existsDelta m _ _ _ _ A hR hE d =>
          cases hB
          obtain ⟨k, dk⟩ := swapS (recCall (by omega) (rot3Sigma_hp d))
          exact ⟨k + 1, .existsDelta hR hE dk⟩
      | @eTr1 m _ _ _ _ t d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .eTr1 dk⟩
      | @eTr2 m _ _ _ _ t d =>
          cases hB
          obtain ⟨k, dk⟩ := swapS (recCall (by omega) (rot3Sigma_hp d))
          exact ⟨k + 1, .eTr2 dk⟩
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          exact derivable_idSubst hA
            (swapS (recCall (by omega) (rot3Sigma_hp d₁)))
            (swapS (recCall (by omega) (rot3Sigma_hp d₂)))
            (recCall (by omega) d₃)
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .idRefl hEt dk⟩
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .eIota hEd hfr.contrSigma dk⟩
      | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .ddGamma1 hEq hEc dk⟩
      | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .ddPi1 hEq hEc dk⟩
      | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact derivable_ddGamma2 hEq hEb hEc
            (swapS (recCall (by omega) (rot3Sigma_hp d₁))) (recCall (by omega) d₂)
      | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact derivable_ddPi2 hEq hEb hEc (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @ddSigma m Γ₀ Δ₀ Λ₀ _ ψ a c hEc hfr d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          by_cases hEq : φ = .eq (.param c) (.iota ψ)
          · subst hEq
            obtain ⟨rfl⟩ := (Multiset.cons_inj_right _).mp hΘ
            exact hDD rfl hEc hfr d₁ d₂
          · obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne hEq hΘ
            have hfr' : Bisequent.Fresh a ⟨Γ, Δ, Λ, .eq (.param c) (.iota ψ) ::ₘ φ ::ₘ u⟩ :=
              ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun χ hχ ↦
                (Multiset.mem_cons.mp hχ).elim
                  (fun heq ↦ heq ▸ hfr.2.2.2 _ (Multiset.mem_cons_self _ _))
                  (fun hχ' ↦ hfr.2.2.2 χ
                    (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ')))⟩
            exact swapS (derivable_ddSigma hEc hfr'
              (swapS (recCall (by omega) (rot3Sigma_hp d₁)))
              (swapS (recCall (by omega) (rot3Sigma_hp d₂))))
      | @ddDelta m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          exact derivable_ddDelta hEc hfr.contrSigma
            (recCall (by omega) d₁) (recCall (by omega) d₂)

/-- Plain contraction engine for an atomic sentence `φ` in `Δ`, parameterized by the principal
`ddDelta` case when `φ = c = ιx ψ`. -/
private theorem contrDelta_atomic {v : KleeneVariant} {φ : Sentence} (hφ : φ.IsAtomic)
    (hDD : ∀ {m Γ Δ Λ Θ ψ a c}, φ = .eq (.param c) (.iota ψ) →
      .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, φ ::ₘ φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v m ⟨Γ, (ψ.openParam c).toFormula ::ₘ φ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v m ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ φ ::ₘ Δ,
        (ψ.openParam a).toFormula ::ₘ Λ, Θ⟩ →
      Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨Γ, φ ::ₘ φ ::ₘ Δ, Λ, Θ⟩ →
        Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ := by
  have hneNeg : ∀ ψ, φ ≠ .neg ψ := fun ψ heq ↦ by subst heq; exact hφ
  have hneAnd : ∀ ψ₁ ψ₂, φ ≠ .and ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  have hneImp : ∀ ψ₁ ψ₂, φ ≠ .imp ψ₁ ψ₂ := fun ψ₁ ψ₂ heq ↦ by subst heq; exact hφ
  have hneAll : ∀ ψ, φ ≠ .all ψ := fun ψ heq ↦ by subst heq; exact hφ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨Γ', φ ::ₘ φ ::ₘ Δ', Λ', Θ'⟩ →
          Derivable v ⟨Γ', φ ::ₘ Δ', Λ', Θ'⟩ :=
        fun hm d ↦ ih _ hm d rfl
      have swapD : ∀ {Γ' Δ' Λ' Θ' a b},
          Derivable v ⟨Γ', a ::ₘ b ::ₘ Δ', Λ', Θ'⟩ → Derivable v ⟨Γ', b ::ₘ a ::ₘ Δ', Λ', Θ'⟩ :=
        fun ⟨k, dk⟩ ↦ ⟨k, swapDelta_hp dk⟩
      have rot3D : ∀ {m Γ' Δ' Λ' Θ' a b c},
          DerivableH v m ⟨Γ', a ::ₘ b ::ₘ c ::ₘ Δ', Λ', Θ'⟩ →
          DerivableH v m ⟨Γ', b ::ₘ c ::ₘ a ::ₘ Δ', Λ', Θ'⟩ :=
        fun {m Γ' Δ' Λ' Θ' a b c} d ↦ by
          rwa [Multiset.cons_swap a b, Multiset.cons_swap a c] at d
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact ⟨0, .ax (Or.inl ⟨ψ, hat, h1, h2⟩)⟩
          · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, h1, mem_cons_of_mem_cons_cons h2⟩))⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1, h2⟩)))⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe, hall,
              mem_cons_of_mem_cons_cons h1, h2⟩)))⟩
      | @negGamma m _ _ _ _ ψ d => cases hB; exact derivable_negGamma (recCall (by omega) d)
      | @negDelta m Γ₀ _ Λ₀ Θ₀ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneNeg ψ) hΔ
          exact swapD (derivable_negDelta (recCall (by omega) d))
      | @negPi m _ _ _ _ ψ d =>
          cases hB; exact derivable_negPi (swapD (recCall (by omega) (rot3D d)))
      | @negSigma m _ _ _ _ ψ d => cases hB; exact derivable_negSigma (recCall (by omega) d)
      | @andGamma m _ _ _ _ ψ₁ ψ₂ d => cases hB; exact derivable_andGamma (recCall (by omega) d)
      | @andDelta m Γ₀ _ Λ₀ Θ₀ ψ₁ ψ₂ d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAnd ψ₁ ψ₂) hΔ
          exact swapD (derivable_andDelta
            (swapD (recCall (by omega) (rot3D d₁)))
            (swapD (recCall (by omega) (rot3D d₂))))
      | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; cases hB; exact derivable_andPiStrong (recCall (by omega) d)
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; cases hB
          exact derivable_andSigmaStrong (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          exact derivable_andPiWeak (recCall (by omega) d₁)
            (swapD (recCall (by omega) (rot3D d₂)))
            (swapD (recCall (by omega) (rot3D d₃)))
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          exact derivable_andSigmaWeak (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d => cases hB; exact derivable_impSigma (recCall (by omega) d)
      | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          exact derivable_impPi (swapD (recCall (by omega) (rot3D d₁))) (recCall (by omega) d₂)
      | @impDeltaStrong m Γ₀ _ Λ₀ Θ₀ ψ₁ ψ₂ hv d =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneImp ψ₁ ψ₂) hΔ
          exact swapD (derivable_impDeltaStrong (swapD (recCall (by omega) (rot3D d))))
      | @impGammaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; cases hB
          exact derivable_impGammaStrong (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @impDeltaWeak m Γ₀ _ Λ₀ Θ₀ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneImp ψ₁ ψ₂) hΔ
          exact swapD (derivable_impDeltaWeak
            (swapD (recCall (by omega) (rot3D d₁)))
            (swapD (recCall (by omega) (rot3D d₂)))
            (swapD (recCall (by omega) (rot3D d₃))))
      | @impGammaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          exact derivable_impGammaWeak (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @allDelta m Γ₀ _ Λ₀ Θ₀ ψ a hfr d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne (hneAll ψ) hΔ
          have hfr' : Bisequent.Fresh a ⟨Γ, .all ψ ::ₘ φ ::ₘ u, Λ, Θ⟩ :=
            ⟨hfr.1, fun χ hχ ↦
              (Multiset.mem_cons.mp hχ).elim
                (fun heq ↦ heq ▸ hfr.2.1 _ (Multiset.mem_cons_self _ _))
                (fun hχ' ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ'))),
             hfr.2.2.1, hfr.2.2.2⟩
          exact swapD (derivable_allDelta hfr' (swapD (recCall (by omega) (rot3D d))))
      | @allSigma m _ _ _ _ ψ a hfr d =>
          cases hB; exact derivable_allSigma hfr.contrDelta (recCall (by omega) d)
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .allGamma hEb hAll dk⟩
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .allPi hEb hAll dk⟩
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .existsGamma hR hA ht dk⟩
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .existsSigma hR hA ht dk⟩
      | @existsPi m _ _ _ _ A hR hE d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .existsPi hR hE dk⟩
      | @existsDelta m Γ₀ _ Λ₀ Θ₀ A hR hE d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          by_cases hEq : φ = A
          · subst hEq
            obtain ⟨rfl⟩ := (Multiset.cons_inj_right _).mp hΔ
            have dS := transferRight_hp d
            obtain ⟨k, dk⟩ := contrSigma_atomic hφ
              (fun heq _ _ _ _ ↦ by subst heq; exact False.elim hR) dS rfl
            exact ⟨k + 1, .existsDelta hR hE dk⟩
          · obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne hEq hΔ
            obtain ⟨k, dk⟩ := recCall (by omega) d
            exact swapD ⟨k + 1, .existsDelta hR hE dk⟩
      | @eTr1 m _ _ _ _ t d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .eTr1 dk⟩
      | @eTr2 m Γ₀ _ Λ₀ Θ₀ t d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          by_cases hEq : φ = .existsE t
          · subst hEq
            obtain ⟨rfl⟩ := (Multiset.cons_inj_right _).mp hΔ
            have dS := transferRight_hp d
            obtain ⟨k, dk⟩ := contrSigma_atomic hφ (fun heq _ _ _ _ ↦ by cases heq) dS rfl
            exact ⟨k + 1, .eTr2 dk⟩
          · obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne hEq hΔ
            obtain ⟨k, dk⟩ := recCall (by omega) d
            exact swapD ⟨k + 1, .eTr2 dk⟩
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          exact derivable_idSubst hA (recCall (by omega) d₁) (recCall (by omega) d₂)
            (recCall (by omega) d₃)
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .idRefl hEt dk⟩
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .eIota hEd hfr.contrDelta dk⟩
      | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .ddGamma1 hEq hEc dk⟩
      | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB; obtain ⟨k, dk⟩ := recCall (by omega) d; exact ⟨k + 1, .ddPi1 hEq hEc dk⟩
      | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact derivable_ddGamma2 hEq hEb hEc (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          exact derivable_ddPi2 hEq hEb hEc (swapD (recCall (by omega) (rot3D d₁)))
            (recCall (by omega) d₂)
      | @ddSigma m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          exact derivable_ddSigma hEc hfr.contrDelta
            (recCall (by omega) d₁) (recCall (by omega) d₂)
      | @ddDelta m Γ₀ _ Λ₀ Θ₀ ψ a c hEc hfr d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          by_cases hEq : φ = .eq (.param c) (.iota ψ)
          · subst hEq
            obtain ⟨rfl⟩ := (Multiset.cons_inj_right _).mp hΔ
            exact hDD rfl hEc hfr d₁ d₂
          · obtain ⟨u, rfl, rfl⟩ := multiset_cons_cons_eq_cons_of_ne hEq hΔ
            have hfr' : Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota ψ) ::ₘ φ ::ₘ u, Λ, Θ⟩ :=
              ⟨hfr.1, fun χ hχ ↦
                (Multiset.mem_cons.mp hχ).elim
                  (fun heq ↦ heq ▸ hfr.2.1 _ (Multiset.mem_cons_self _ _))
                  (fun hχ' ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ'))),
               hfr.2.2.1, hfr.2.2.2⟩
            exact swapD (derivable_ddDelta hEc hfr'
              (swapD (recCall (by omega) (rot3D d₁)))
              (swapD (recCall (by omega) (rot3D d₂))))

/-! ### Simultaneous plain contraction for all sentences by strong induction on complexity -/

private theorem contraction_all_by_complexity (v : KleeneVariant) :
    ∀ d : ℕ, ∀ φ : Sentence, φ.complexity = d →
      (∀ {Γ Δ Λ Θ}, Derivable v ⟨φ ::ₘ φ ::ₘ Γ, Δ, Λ, Θ⟩ → Derivable v ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩) ∧
      (∀ {Γ Δ Λ Θ}, Derivable v ⟨Γ, φ ::ₘ φ ::ₘ Δ, Λ, Θ⟩ → Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) ∧
      (∀ {Γ Δ Λ Θ}, Derivable v ⟨Γ, Δ, φ ::ₘ φ ::ₘ Λ, Θ⟩ → Derivable v ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) ∧
      (∀ {Γ Δ Λ Θ}, Derivable v ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ Θ⟩ → Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro φ hφd
      have ihG : ∀ {ψ Γ Δ Λ Θ}, ψ.complexity < φ.complexity →
          Derivable v ⟨ψ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ → Derivable v ⟨ψ ::ₘ Γ, Δ, Λ, Θ⟩ :=
        fun hlt h ↦ (ih _ (hφd ▸ hlt) _ rfl).1 h
      have ihD : ∀ {ψ Γ Δ Λ Θ}, ψ.complexity < φ.complexity →
          Derivable v ⟨Γ, ψ ::ₘ ψ ::ₘ Δ, Λ, Θ⟩ → Derivable v ⟨Γ, ψ ::ₘ Δ, Λ, Θ⟩ :=
        fun hlt h ↦ (ih _ (hφd ▸ hlt) _ rfl).2.1 h
      have ihP : ∀ {ψ Γ Δ Λ Θ}, ψ.complexity < φ.complexity →
          Derivable v ⟨Γ, Δ, ψ ::ₘ ψ ::ₘ Λ, Θ⟩ → Derivable v ⟨Γ, Δ, ψ ::ₘ Λ, Θ⟩ :=
        fun hlt h ↦ (ih _ (hφd ▸ hlt) _ rfl).2.2.1 h
      have ihS : ∀ {ψ Γ Δ Λ Θ}, ψ.complexity < φ.complexity →
          Derivable v ⟨Γ, Δ, Λ, ψ ::ₘ ψ ::ₘ Θ⟩ → Derivable v ⟨Γ, Δ, Λ, ψ ::ₘ Θ⟩ :=
        fun hlt h ↦ (ih _ (hφd ▸ hlt) _ rfl).2.2.2 h
      cases φ with
      | pred ar p ts =>
          refine ⟨fun ⟨n, h⟩ ↦ ⟨n, contrGamma_hp_of_atomic_or_all
              (φ := .pred ar p ts) trivial h rfl⟩,
            fun ⟨n, h⟩ ↦ contrDelta_atomic (φ := .pred ar p ts) trivial
              (fun heq _ _ _ _ ↦ by cases heq) h rfl,
            fun ⟨n, h⟩ ↦ ⟨n, contrPi_hp_of_atomic_or_all (φ := .pred ar p ts) trivial h rfl⟩,
            fun ⟨n, h⟩ ↦ contrSigma_atomic (φ := .pred ar p ts) trivial
              (fun heq _ _ _ _ ↦ by cases heq) h rfl⟩
      | existsE t =>
          refine ⟨fun ⟨n, h⟩ ↦ ⟨n, contrGamma_hp_of_atomic_or_all (φ := .existsE t) trivial h rfl⟩,
            fun ⟨n, h⟩ ↦ contrDelta_atomic (φ := .existsE t) trivial
              (fun heq _ _ _ _ ↦ by cases heq) h rfl,
            fun ⟨n, h⟩ ↦ ⟨n, contrPi_hp_of_atomic_or_all (φ := .existsE t) trivial h rfl⟩,
            fun ⟨n, h⟩ ↦ contrSigma_atomic (φ := .existsE t) trivial
              (fun heq _ _ _ _ ↦ by cases heq) h rfl⟩
      | eq t₁ t₂ =>
          refine ⟨fun ⟨n, h⟩ ↦ ⟨n, contrGamma_hp_of_atomic_or_all (φ := .eq t₁ t₂) trivial h rfl⟩,
            fun ⟨n, h⟩ ↦ contrDelta_atomic (φ := .eq t₁ t₂) trivial
              (fun {m Γ Δ Λ Θ ψ a c} heq hEc hfr d₁ d₂ ↦ by
                cases heq
                have hlt1 := formulaComplexity_openParam_lt_paramEqDD ψ c c
                have hlt2 := formulaComplexity_openParam_lt_paramEqDD ψ a c
                have hlt3 := formulaComplexity_paramEq_lt_paramEqDD ψ a c c
                have r₁ : Derivable v ⟨Γ, (ψ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩ :=
                  ihD hlt1 (invert_ddDelta hEc ⟨m, swapDelta_hp d₁⟩).1
                have r₂_raw := (invert_ddDelta (Multiset.mem_cons_of_mem hEc)
                  ⟨m, swapDelta_hp d₂⟩).2 a
                have r₂_1 : Derivable v ⟨.existsE (.param a) ::ₘ Γ,
                    .eq (.param a) (.param c) ::ₘ .eq (.param a) (.param c) ::ₘ Δ,
                    (ψ.openParam a).toFormula ::ₘ (ψ.openParam a).toFormula ::ₘ Λ, Θ⟩ :=
                  let ⟨k, dk⟩ := r₂_raw; ⟨k, contrGamma_hp_existsE dk⟩
                have r₂_2 := ihD hlt3 r₂_1
                have r₂ := ihP hlt2 r₂_2
                exact derivable_ddDelta hEc hfr.contrDelta r₁ r₂) h rfl,
            fun ⟨n, h⟩ ↦ ⟨n, contrPi_hp_of_atomic_or_all (φ := .eq t₁ t₂) trivial h rfl⟩,
            fun ⟨n, h⟩ ↦ contrSigma_atomic (φ := .eq t₁ t₂) trivial
              (fun {m Γ Δ Λ Θ ψ a c} heq hEc hfr d₁ d₂ ↦ by
                cases heq
                have hlt1 := formulaComplexity_openParam_lt_paramEqDD ψ c c
                have hlt2 := formulaComplexity_openParam_lt_paramEqDD ψ a c
                have hlt3 := formulaComplexity_paramEq_lt_paramEqDD ψ a c c
                have r₁ : Derivable v ⟨Γ, Δ, Λ, (ψ.openParam c).toFormula ::ₘ Θ⟩ :=
                  ihS hlt1 (invert_ddSigma hEc ⟨m, swapSigma_hp d₁⟩).1
                have r₂_raw := (invert_ddSigma
                  (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc))
                  ⟨m, swapSigma_hp d₂⟩).2 a
                have r₂_sw : Derivable v ⟨.existsE (.param a) ::ₘ .existsE (.param a) ::ₘ
                    (ψ.openParam a).toFormula ::ₘ (ψ.openParam a).toFormula ::ₘ Γ,
                    Δ, Λ, .eq (.param a) (.param c) ::ₘ .eq (.param a) (.param c) ::ₘ Θ⟩ :=
                  let ⟨k, dk⟩ := r₂_raw; ⟨k, rot3GammaInv_hp dk⟩
                have r₂_1 : Derivable v ⟨.existsE (.param a) ::ₘ
                    (ψ.openParam a).toFormula ::ₘ (ψ.openParam a).toFormula ::ₘ Γ,
                    Δ, Λ, .eq (.param a) (.param c) ::ₘ .eq (.param a) (.param c) ::ₘ Θ⟩ :=
                  let ⟨k, dk⟩ := r₂_sw; ⟨k, contrGamma_hp_existsE dk⟩
                have r₂_2 : Derivable v ⟨(ψ.openParam a).toFormula ::ₘ
                    .existsE (.param a) ::ₘ Γ,
                    Δ, Λ, .eq (.param a) (.param c) ::ₘ .eq (.param a) (.param c) ::ₘ Θ⟩ :=
                  ihG hlt2 (let ⟨k, dk⟩ := r₂_1; ⟨k, rot3Gamma_hp dk⟩)
                have r₂_3 : Derivable v ⟨.existsE (.param a) ::ₘ
                    (ψ.openParam a).toFormula ::ₘ Γ,
                    Δ, Λ, .eq (.param a) (.param c) ::ₘ .eq (.param a) (.param c) ::ₘ Θ⟩ :=
                  let ⟨k, dk⟩ := r₂_2; ⟨k, swapGamma_hp dk⟩
                have r₂ := ihS hlt3 r₂_3
                exact derivable_ddSigma hEc hfr.contrSigma r₁ r₂) h rfl⟩
      | neg ψ =>
          have hlt : ψ.complexity < (Formula.neg ψ).complexity := by simp
          refine ⟨fun ⟨n, h⟩ ↦ derivable_negGamma
              (ihS hlt ⟨n, inv_negGamma_hp (inv_negGamma_hp h)⟩),
            fun ⟨n, h⟩ ↦ derivable_negDelta (ihP hlt ⟨n, inv_negDelta_hp (inv_negDelta_hp h)⟩),
            fun ⟨n, h⟩ ↦ derivable_negPi (ihD hlt ⟨n, inv_negPi_hp (inv_negPi_hp h)⟩),
            fun ⟨n, h⟩ ↦ derivable_negSigma (ihG hlt ⟨n, inv_negSigma_hp (inv_negSigma_hp h)⟩)⟩
      | and ψ₁ ψ₂ =>
          have hlt₁ : ψ₁.complexity < (Formula.and ψ₁ ψ₂).complexity := by simp; omega
          have hlt₂ : ψ₂.complexity < (Formula.and ψ₁ ψ₂).complexity := by simp; omega
          refine ⟨fun ⟨n, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_⟩
          · have h1 := inv_andGamma_hp (rot3GammaInv_hp (inv_andGamma_hp h))
            have h2 := ihG hlt₁ ⟨n, rot3GammaInv_hp h1⟩
            have h3 := ihG hlt₂ (let ⟨k, dk⟩ := h2; ⟨k, rot3Gamma_hp dk⟩)
            exact derivable_andGamma (let ⟨k, dk⟩ := h3; ⟨k, swapGamma_hp dk⟩)
          · have h1 := (inv_andDelta_hp (swapDelta_hp (inv_andDelta_hp h).1)).1
            have h2 := (inv_andDelta_hp (swapDelta_hp (inv_andDelta_hp h).2)).2
            exact derivable_andDelta (ihD hlt₁ ⟨n, h1⟩) (ihD hlt₂ ⟨n, h2⟩)
          · cases v with
            | strong =>
                have h1 := inv_andPiStrong_hp (rot3PiInv_hp (inv_andPiStrong_hp h))
                have h2 := ihP hlt₁ ⟨n, rot3PiInv_hp h1⟩
                have h3 := ihP hlt₂ (let ⟨k, dk⟩ := h2; ⟨k, rot3Pi_hp dk⟩)
                exact derivable_andPiStrong (let ⟨k, dk⟩ := h3; ⟨k, swapPi_hp dk⟩)
            | weak =>
                have h1 := (inv_andPiWeak_hp (rot3PiInv_hp (inv_andPiWeak_hp h).1)).1
                have r1_a := ihP hlt₁ ⟨n, rot3PiInv_hp h1⟩
                have r1 := ihP hlt₂ (let ⟨k, dk⟩ := r1_a; ⟨k, rot3Pi_hp dk⟩)
                have h2 := (inv_andPiWeak_hp (swapPi_hp (inv_andPiWeak_hp h).2.1)).2.1
                have r2 := ihD hlt₁ (ihP hlt₁ ⟨n, h2⟩)
                have h3 := (inv_andPiWeak_hp (swapPi_hp (inv_andPiWeak_hp h).2.2)).2.2
                have r3 := ihD hlt₂ (ihP hlt₂ ⟨n, h3⟩)
                exact derivable_andPiWeak (let ⟨k, dk⟩ := r1; ⟨k, swapPi_hp dk⟩) r2 r3
          · cases v with
            | strong =>
                have h1 := (inv_andSigmaStrong_hp (swapSigma_hp (inv_andSigmaStrong_hp h).1)).1
                have h2 := (inv_andSigmaStrong_hp (swapSigma_hp (inv_andSigmaStrong_hp h).2)).2
                exact derivable_andSigmaStrong (ihS hlt₁ ⟨n, h1⟩) (ihS hlt₂ ⟨n, h2⟩)
            | weak =>
                have h1 := (inv_andSigmaWeak_hp (rot3SigmaInv_hp (inv_andSigmaWeak_hp h).1)).1
                have r1_a := ihS hlt₁ ⟨n, rot3SigmaInv_hp h1⟩
                have r1 := ihS hlt₂ (let ⟨k, dk⟩ := r1_a; ⟨k, rot3Sigma_hp dk⟩)
                have h2 := (inv_andSigmaWeak_hp (swapSigma_hp (inv_andSigmaWeak_hp h).2.1)).2.1
                have r2 := ihG hlt₁ (ihS hlt₂ ⟨n, h2⟩)
                have h3 := (inv_andSigmaWeak_hp (swapSigma_hp (inv_andSigmaWeak_hp h).2.2)).2.2
                have r3 := ihG hlt₂ (ihS hlt₁ ⟨n, h3⟩)
                exact derivable_andSigmaWeak (let ⟨k, dk⟩ := r1; ⟨k, swapSigma_hp dk⟩) r2 r3
      | imp ψ₁ ψ₂ =>
          have hlt₁ : ψ₁.complexity < (Formula.imp ψ₁ ψ₂).complexity := by simp; omega
          have hlt₂ : ψ₂.complexity < (Formula.imp ψ₁ ψ₂).complexity := by simp; omega
          refine ⟨fun ⟨n, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_, fun ⟨n, h⟩ ↦ ?_⟩
          · cases v with
            | strong =>
                have h1 := (inv_impGammaStrong_hp (inv_impGammaStrong_hp h).1).1
                have h2 := (inv_impGammaStrong_hp (swapGamma_hp (inv_impGammaStrong_hp h).2)).2
                exact derivable_impGammaStrong (ihS hlt₁ ⟨n, h1⟩) (ihG hlt₂ ⟨n, h2⟩)
            | weak =>
                have h1 := (inv_impGammaWeak_hp (rot3GammaInv_hp (inv_impGammaWeak_hp h).1)).1
                have r1_a := ihG hlt₁ ⟨n, rot3GammaInv_hp h1⟩
                have r1 := ihG hlt₂ (let ⟨k, dk⟩ := r1_a; ⟨k, rot3Gamma_hp dk⟩)
                have h2 := (inv_impGammaWeak_hp (inv_impGammaWeak_hp h).2.1).2.1
                have r2_a := ihS hlt₁ ⟨n, rot3SigmaInv_hp h2⟩
                have r2 := ihS hlt₂ (let ⟨k, dk⟩ := r2_a; ⟨k, rot3Sigma_hp dk⟩)
                have h3 := (inv_impGammaWeak_hp (swapGamma_hp (inv_impGammaWeak_hp h).2.2)).2.2
                have r3 := ihG hlt₂ (ihS hlt₁ ⟨n, h3⟩)
                exact derivable_impGammaWeak (let ⟨k, dk⟩ := r1; ⟨k, swapGamma_hp dk⟩)
                  (let ⟨k, dk⟩ := r2; ⟨k, swapSigma_hp dk⟩) r3
          · cases v with
            | strong =>
                have h1 := inv_impDeltaStrong_hp (swapDelta_hp (inv_impDeltaStrong_hp h))
                exact derivable_impDeltaStrong (ihD hlt₂ (ihP hlt₁ ⟨n, h1⟩))
            | weak =>
                have h1 := (inv_impDeltaWeak_hp (swapDelta_hp (inv_impDeltaWeak_hp h).1)).1
                have r1 := ihD hlt₂ (ihP hlt₁ ⟨n, h1⟩)
                have h2 := (inv_impDeltaWeak_hp (swapDelta_hp (inv_impDeltaWeak_hp h).2.1)).2.1
                have r2 := ihD hlt₁ (ihP hlt₁ ⟨n, h2⟩)
                have h3 := (inv_impDeltaWeak_hp (swapDelta_hp (inv_impDeltaWeak_hp h).2.2)).2.2
                have r3 := ihD hlt₂ (ihP hlt₂ ⟨n, h3⟩)
                exact derivable_impDeltaWeak r1 r2 r3
          · have h1 := (inv_impPi_hp (inv_impPi_hp h).1).1
            have h2 := (inv_impPi_hp (swapPi_hp (inv_impPi_hp h).2)).2
            exact derivable_impPi (ihD hlt₁ ⟨n, h1⟩) (ihP hlt₂ ⟨n, h2⟩)
          · have h1 := inv_impSigma_hp (swapSigma_hp (inv_impSigma_hp h))
            exact derivable_impSigma (ihG hlt₁ (ihS hlt₂ ⟨n, h1⟩))
      | all ψ =>
          refine ⟨fun ⟨n, h⟩ ↦ ⟨n, contrGamma_hp_of_atomic_or_all (φ := .all ψ) trivial h rfl⟩,
            fun {Γ Δ Λ Θ} ⟨n, h⟩ ↦ ?_,
            fun ⟨n, h⟩ ↦ ⟨n, contrPi_hp_of_atomic_or_all (φ := .all ψ) trivial h rfl⟩,
            fun {Γ Δ Λ Θ} ⟨n, h⟩ ↦ ?_⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param (Bisequent.mk Γ (.all ψ ::ₘ Δ) Λ Θ).params
            have h1 := inv_allDelta_hp a (swapDelta_hp (inv_allDelta_hp a h))
            have h2 := contrGamma_hp_existsE h1
            have hlt : (ψ.openParam a).complexity < (Formula.all ψ).complexity := by
              rw [Formula.complexity_openParam]; simp
            exact derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) (ihD hlt ⟨n, h2⟩)
          · obtain ⟨a, ha⟩ := exists_fresh_param (Bisequent.mk Γ Δ Λ (.all ψ ::ₘ Θ)).params
            have h1 := inv_allSigma_hp a (swapSigma_hp (inv_allSigma_hp a h))
            have h2 := contrGamma_hp_existsE h1
            have hlt : (ψ.openParam a).complexity < (Formula.all ψ).complexity := by
              rw [Formula.complexity_openParam]; simp
            exact derivable_allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha) (ihS hlt ⟨n, h2⟩)

/-! ### Public contraction and bundled Lemma 6 theorems -/

/-- Admissibility of `(C ⇒ |)` for all sentences in `K₃` and `K₃^w`. -/
theorem contrGamma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨φ ::ₘ φ ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  (contraction_all_by_complexity v φ.complexity φ rfl).1 h

/-- Admissibility of `(⇒ C |)` for all sentences in `K₃` and `K₃^w`. -/
theorem contrDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, φ ::ₘ φ ::ₘ Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ :=
  (contraction_all_by_complexity v φ.complexity φ rfl).2.1 h

/-- Admissibility of `(| C ⇒)` for all sentences in `K₃` and `K₃^w`. -/
theorem contrPi {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, Δ, φ ::ₘ φ ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ :=
  (contraction_all_by_complexity v φ.complexity φ rfl).2.2.1 h

/-- Admissibility of `(| ⇒ C)` for all sentences in `K₃` and `K₃^w`. -/
theorem contrSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  (contraction_all_by_complexity v φ.complexity φ rfl).2.2.2 h

/-- **Lemma 6 (Admissibility of structural rules, `main.tex:731-733`, sharp repair)**:
all four weakenings are height-preserving admissible and all four contractions are admissible
for every sentence in both `K₃` and `K₃^w`. -/
theorem structural_rules_admissible (v : KleeneVariant) :
    (∀ {n Γ Δ Λ Θ} (φ : Sentence), DerivableH v n ⟨Γ, Δ, Λ, Θ⟩ →
      DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ ∧ DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ ∧
      DerivableH v n ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ ∧ DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) ∧
    (∀ {Γ Δ Λ Θ} (φ : Sentence),
      (Derivable v ⟨φ ::ₘ φ ::ₘ Γ, Δ, Λ, Θ⟩ → Derivable v ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩) ∧
      (Derivable v ⟨Γ, φ ::ₘ φ ::ₘ Δ, Λ, Θ⟩ → Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) ∧
      (Derivable v ⟨Γ, Δ, φ ::ₘ φ ::ₘ Λ, Θ⟩ → Derivable v ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) ∧
      (Derivable v ⟨Γ, Δ, Λ, φ ::ₘ φ ::ₘ Θ⟩ → Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩)) :=
  ⟨fun φ h ↦ ⟨weakenGamma_hp φ h, weakenDelta_hp φ h, weakenPi_hp φ h, weakenSigma_hp φ h⟩,
   fun _ ↦ ⟨contrGamma, contrDelta, contrPi, contrSigma⟩⟩

end Papers.arxiv_2412_01712

end
