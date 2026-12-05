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

public import Papers.arxiv_2412_01712.Transfer
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Definite-Description Invertibility and Counterexamples to Height Preservation (Lemma 7)

This module proves the definite-description half of **Lemma 7 (`main.tex:740-742`)**:
- **Refutation of height-preserving invertibility**: height-`0` counterexamples showing that
  neither `(⇒ ι |)` (`ddDelta`) nor `(| ⇒ ι)` (`ddSigma`) is height-preserving invertible
  (Axioms 2 and 1 close `0 = ιx P₀(x), E 0 ⇒ 0 = ιx P₀(x) | ⇒` and
  `0 = ιx P₀(x), E 0 ⇒ | ⇒ 0 = ιx P₀(x)` at height `0`, whereas their first premises require
  positive height).
- **Sharp plain invertibility**: both `(⇒ ι |)` and `(| ⇒ ι)` ARE plainly invertible (without
  height preservation) in both strong Kleene (`K₃`) and weak Kleene (`K₃^w`). The Axiom 4 case
  for `(⇒ ι |)` uses the cut-free `dd_midE_admissible` rule from `Transfer.lean`.

## Main definitions

- `ddInvBody`: unary predicate body `P₀(x)` used in the Lemma 7 counterexamples.

## Main results

- `not_hp_invertible_ddDelta`, `not_hp_invertible_ddSigma`: refutations of height-preserving
  invertibility for `(⇒ ι |)` and `(| ⇒ ι)`.
- `invert_ddDelta`, `invert_ddSigma`: sharp plain invertibility of `(⇒ ι |)` and `(| ⇒ ι)`.
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Counterexamples refuting height-preserving invertibility of `(⇒ ι |)` and `(| ⇒ ι)` -/

/-- Unary predicate body `P₀(x)` used in the invertibility counterexamples. -/
@[expose]
def ddInvBody : BaseFormula 1 :=
  .pred 1 0 (fun _ ↦ .bvar 0)

/-- Counterexample refuting height-preserving invertibility of `(⇒ ι |)` (`Lemma 7`,
`main.tex:740-742`): `0 = ιx P₀(x), E 0 ⇒ 0 = ιx P₀(x) | ⇒` is derivable at height `0`
(Axiom 2), whereas its first premise `0 = ιx P₀(x), E 0 ⇒ P₀(0) | ⇒` is not derivable at
height `0`. -/
theorem not_hp_invertible_ddDelta (v : KleeneVariant) :
    DerivableH v 0 ⟨.eq (.param 0) (.iota ddInvBody) ::ₘ .existsE (.param 0) ::ₘ 0,
      .eq (.param 0) (.iota ddInvBody) ::ₘ 0, 0, 0⟩ ∧
    ¬ DerivableH v 0 ⟨.eq (.param 0) (.iota ddInvBody) ::ₘ .existsE (.param 0) ::ₘ 0,
      (ddInvBody.openParam 0).toFormula ::ₘ 0, 0, 0⟩ := by
  refine ⟨.ax (Or.inr (Or.inl ⟨.eq (.param 0) (.iota ddInvBody), trivial, by simp, by simp⟩)), ?_⟩
  intro h
  rw [derivableH_zero_iff] at h
  rcases h with ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, _, _, h2⟩
  · simp at h2
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> cases h2
  · simp at h1
  · simp at h2

/-- Counterexample refuting height-preserving invertibility of `(| ⇒ ι)` (`Lemma 7`,
`main.tex:740-742`): `0 = ιx P₀(x), E 0 ⇒ | ⇒ 0 = ιx P₀(x)` is derivable at height `0`
(Axiom 1), whereas its first premise `0 = ιx P₀(x), E 0 ⇒ | ⇒ P₀(0)` is not derivable at
height `0`. -/
theorem not_hp_invertible_ddSigma (v : KleeneVariant) :
    DerivableH v 0 ⟨.eq (.param 0) (.iota ddInvBody) ::ₘ .existsE (.param 0) ::ₘ 0,
      0, 0, .eq (.param 0) (.iota ddInvBody) ::ₘ 0⟩ ∧
    ¬ DerivableH v 0 ⟨.eq (.param 0) (.iota ddInvBody) ::ₘ .existsE (.param 0) ::ₘ 0,
      0, 0, (ddInvBody.openParam 0).toFormula ::ₘ 0⟩ := by
  refine ⟨.ax (Or.inl ⟨.eq (.param 0) (.iota ddInvBody), trivial, by simp, by simp⟩), ?_⟩
  intro h
  rw [derivableH_zero_iff] at h
  rcases h with ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, h1, h2⟩ | ⟨ψ, _, _, _, h2⟩
  · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> cases h2
  · simp at h2
  · simp at h1
  · simp at h2

/-! ### Sharp (plain) invertibility of `(⇒ ι |)` and `(| ⇒ ι)` -/

/-- Generic side-commutation engine for plain (non-height-preserving) inversion of a
definite-description identity `c = ιx φ` in `Δ`. -/
private theorem invert_ddDelta_aux {v : KleeneVariant} (φ : BaseFormula 1) (c : ℕ)
    (addΓ addΔ addΛ addΘ : Multiset Sentence)
    (hAx2 : ∀ Γ Δ Λ Θ, .existsE (.param c) ∈ Γ → .eq (.param c) (.iota φ) ∈ Γ →
      Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hAx4 : ∀ Γ Δ Λ Θ, .existsE (.param c) ∈ Γ → .existsE (.iota φ) ∈ Γ →
      .eq (.param c) (.iota φ) ∈ Λ →
      Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hPrin : ∀ {m Γ Δ Λ Θ a}, .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v m ⟨Γ, (φ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v m ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
        (φ.openParam a).toFormula ::ₘ Λ, Θ⟩ →
      Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ →
        .existsE (.param c) ∈ Γ →
        Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB hEc
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨Γ', .eq (.param c) (.iota φ) ::ₘ Δ', Λ', Θ'⟩ →
          .existsE (.param c) ∈ Γ' →
          Derivable v ⟨addΓ + Γ', addΔ + Δ', addΛ + Λ', addΘ + Θ'⟩ :=
        fun hm d hE' ↦ ih _ hm d rfl hE'
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr h2)⟩)⟩
          · rcases Multiset.mem_cons.mp h2 with rfl | h2'
            · exact hAx2 Γ Δ Λ Θ hEc h1
            · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
                Multiset.mem_add.mpr (Or.inr h2')⟩))⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr h2)⟩)))⟩
          · rcases Multiset.mem_cons.mp h1 with rfl | h1'
            · exact hAx4 Γ Δ Λ Θ hEc (hall (.iota φ) (by simp)) h2
            · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
                fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hall t ht)),
                Multiset.mem_add.mpr (Or.inr h1'), Multiset.mem_add.mpr (Or.inr h2)⟩)))⟩
      | @negGamma m Γ₀ _ _ _ ψ d =>
          cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r := recCall (by omega) d hEc'
          simp only [Multiset.add_cons] at r ⊢
          exact derivable_negGamma r
      | @negDelta m _ _ _ _ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r := recCall (by omega) d hEc
            simp only [Multiset.add_cons] at r ⊢
            exact derivable_negDelta r
      | @negPi m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) (swapDelta_hp d) hEc
          simp only [Multiset.add_cons] at r ⊢
          exact derivable_negPi r
      | @negSigma m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          exact derivable_negSigma r
      | @andGamma m Γ₀ _ _ _ ψ₁ ψ₂ d =>
          cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r := recCall (by omega) d
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc'))
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .andGamma dk⟩
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r₁ := recCall (by omega) (swapDelta_hp d₁) hEc
            have r₂ := recCall (by omega) (swapDelta_hp d₂) hEc
            simp only [Multiset.add_cons] at r₁ r₂ ⊢
            exact derivable_andDelta r₁ r₂
      | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .andPiStrong rfl dk⟩
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          exact derivable_andSigmaStrong r₁ r₂
      | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) (swapDelta_hp d₂) hEc
          have r₃ := recCall (by omega) (swapDelta_hp d₃) hEc
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
          exact derivable_andPiWeak r₁ r₂ r₃
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ (Multiset.mem_cons_of_mem hEc)
          have r₃ := recCall (by omega) d₃ (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
          exact derivable_andSigmaWeak r₁ r₂ r₃
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .impSigma dk⟩
      | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) (swapDelta_hp d₁) hEc
          have r₂ := recCall (by omega) d₂ hEc
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          exact derivable_impPi r₁ r₂
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r := recCall (by omega) (swapDelta_hp d) hEc
            simp only [Multiset.add_cons] at r ⊢
            rcases r with ⟨k, dk⟩; exact ⟨k + 1, .impDeltaStrong rfl dk⟩
      | @impGammaStrong m Γ₀ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r₁ := recCall (by omega) d₁ hEc'
          have r₂ := recCall (by omega) d₂ (Multiset.mem_cons_of_mem hEc')
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          exact derivable_impGammaStrong r₁ r₂
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r₁ := recCall (by omega) (swapDelta_hp d₁) hEc
            have r₂ := recCall (by omega) (swapDelta_hp d₂) hEc
            have r₃ := recCall (by omega) (swapDelta_hp d₃) hEc
            simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
            exact derivable_impDeltaWeak r₁ r₂ r₃
      | @impGammaWeak m Γ₀ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r₁ := recCall (by omega) d₁
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc'))
          have r₂ := recCall (by omega) d₂ hEc'
          have r₃ := recCall (by omega) d₃ (Multiset.mem_cons_of_mem hEc')
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
          exact derivable_impGammaWeak r₁ r₂ r₃
      | @allDelta m Γ₀ _ Λ₀ Θ₀ ψ a hfr d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (addΓ + Γ) (addΔ + (.all ψ ::ₘ u)) (addΛ + Λ) (addΘ + Θ)).params
            have d_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ,
                .eq (.param c) (.iota φ) ::ₘ ψ.openParam a' ::ₘ u, Λ, Θ⟩ := by
              have ds := substitution_hp a a' d
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                subst_fresh_multiset hfr.1
              have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                  .eq (.param c) (.iota φ) :=
                subst_fresh_single
                  (hfr.2.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
              have hus : u.map (Formula.mapParam (replaceParam a a')) = u :=
                subst_fresh_multiset (fun χ hχ ↦
                  hfr.2.1 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ)))
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                subst_fresh_multiset hfr.2.2.1
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                subst_fresh_multiset hfr.2.2.2
              have hψa : Formula.mapParam (replaceParam a a') (ψ.openParam a) = ψ.openParam a' :=
                Formula.substParam_openParam_of_not_mem (by
                  simpa using hfr.2.1 (.all ψ) (Multiset.mem_cons_self _ _))
              have hEa : Formula.mapParam (replaceParam a a')
                  (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
                simp
              have heq : Bisequent.substParam a a'
                  ⟨.existsE (.param a) ::ₘ Γ,
                    ψ.openParam a ::ₘ .eq (.param c) (.iota φ) ::ₘ u, Λ, Θ⟩ =
                  ⟨.existsE (.param a') ::ₘ Γ,
                    ψ.openParam a' ::ₘ .eq (.param c) (.iota φ) ::ₘ u, Λ, Θ⟩ := by
                simp only [Bisequent.substParam_mk, Multiset.map_cons,
                  hΓs, hEqs, hus, hΛs, hΘs, hψa, hEa]
              rw [heq] at ds
              exact swapDelta_hp ds
            have r := recCall (by omega) d_ren (Multiset.mem_cons_of_mem hEc)
            simp only [Multiset.add_cons] at r ⊢
            have hfr' : Bisequent.Fresh a' ⟨addΓ + Γ, .all ψ ::ₘ (addΔ + u),
                addΛ + Λ, addΘ + Θ⟩ := by
              have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
              rwa [Multiset.add_cons] at h0
            rcases r with ⟨k, dk⟩; exact ⟨k + 1, .allDelta hfr' dk⟩
      | @allSigma m _ _ _ Θ₀ ψ a hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + (.all ψ ::ₘ Θ₀))).params
          have d_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ,
              .eq (.param c) (.iota φ) ::ₘ Δ, Λ, ψ.openParam a' ::ₘ Θ₀⟩ := by
            have ds := substitution_hp a a' d
            have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
              subst_fresh_multiset hfr.1
            have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                .eq (.param c) (.iota φ) :=
              subst_fresh_single (hfr.2.1 _ (Multiset.mem_cons_self _ _))
            have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
            have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
              subst_fresh_multiset hfr.2.2.1
            have hΘs : Θ₀.map (Formula.mapParam (replaceParam a a')) = Θ₀ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
            have hψa : Formula.mapParam (replaceParam a a') (ψ.openParam a) = ψ.openParam a' :=
              Formula.substParam_openParam_of_not_mem (by
                simpa using hfr.2.2.2 (.all ψ) (Multiset.mem_cons_self _ _))
            have hEa : Formula.mapParam (replaceParam a a')
                (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
              simp
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ Γ, .eq (.param c) (.iota φ) ::ₘ Δ,
                  Λ, ψ.openParam a ::ₘ Θ₀⟩ =
                ⟨.existsE (.param a') ::ₘ Γ, .eq (.param c) (.iota φ) ::ₘ Δ,
                  Λ, ψ.openParam a' ::ₘ Θ₀⟩ := by
              simp only [Bisequent.substParam_mk, Multiset.map_cons,
                hΓs, hEqs, hΔs, hΛs, hΘs, hψa, hEa]
            rwa [heq] at ds
          have r := recCall (by omega) d_ren (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          have hfr' : Bisequent.Fresh a' ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ,
              .all ψ ::ₘ (addΘ + Θ₀)⟩ := by
            have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
            rwa [Multiset.add_cons] at h0
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .allSigma hfr' dk⟩
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .allGamma (Multiset.mem_add.mpr (Or.inr hEb))
            (Multiset.mem_add.mpr (Or.inr hAll)) dk⟩
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .allPi (Multiset.mem_add.mpr (Or.inr hEb))
            (Multiset.mem_add.mpr (Or.inr hAll)) dk⟩
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsGamma hR (Multiset.mem_add.mpr (Or.inr hA)) ht dk⟩
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsSigma hR (Multiset.mem_add.mpr (Or.inr hA)) ht dk⟩
      | @existsPi m _ _ _ _ A hR hE d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsPi hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht))) dk⟩
      | @existsDelta m _ _ _ _ A hR hE d =>
          injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
          rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, _⟩ | ⟨u, rfl, rfl⟩
          · exact False.elim hR
          · have r := recCall (by omega) d hEc
            simp only [Multiset.add_cons] at r ⊢
            rcases r with ⟨k, dk⟩
            exact ⟨k + 1, .existsDelta hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht))) dk⟩
      | @eTr1 m _ _ _ _ t d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .eTr1 dk⟩
      | @eTr2 m _ _ _ _ t d =>
          injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r := recCall (by omega) d hEc
            simp only [Multiset.add_cons] at r ⊢
            rcases r with ⟨k, dk⟩; exact ⟨k + 1, .eTr2 dk⟩
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          have r₃ := recCall (by omega) d₃ (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r₁ r₂ r₃
          exact derivable_idSubst hA r₁ r₂ r₃
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .idRefl (Multiset.mem_add.mpr (Or.inr hEt)) dk⟩
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + Θ)).params
          have d_ren : DerivableH v m ⟨.eq (.param a') (.iota ψ) ::ₘ Γ,
              .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
            have ds := substitution_hp a a' d
            have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
              subst_fresh_multiset hfr.1
            have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                .eq (.param c) (.iota φ) :=
              subst_fresh_single (hfr.2.1 _ (Multiset.mem_cons_self _ _))
            have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
            have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
              subst_fresh_multiset hfr.2.2.1
            have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
              subst_fresh_multiset hfr.2.2.2
            have hψs : ψ.mapParam (replaceParam a a') = ψ :=
              baseFormula_subst_fresh (fun haψ ↦
                hfr.1 (.existsE (.iota ψ)) hEd (by simpa using haψ))
            have hEqψ : Formula.mapParam (replaceParam a a')
                (Formula.eq (.param a) (.iota ψ) : Sentence) = .eq (.param a') (.iota ψ) := by
              simp [hψs]
            have heq : Bisequent.substParam a a'
                ⟨.eq (.param a) (.iota ψ) ::ₘ Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ =
                ⟨.eq (.param a') (.iota ψ) ::ₘ Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
              simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hEqs, hΔs, hΛs, hΘs, hEqψ]
            rwa [heq] at ds
          have r := recCall (by omega) d_ren (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .eIota (Multiset.mem_add.mpr (Or.inr hEd))
            (Bisequent.fresh_iff_not_mem_params.mpr ha') dk⟩
      | @ddGamma1 m _ _ _ _ ψ c' hEq hEc' d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .ddGamma1 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEc')) dk⟩
      | @ddPi1 m _ _ _ _ ψ c' hEq hEc' d =>
          cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .ddPi1 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEc')) dk⟩
      | @ddGamma2 m _ _ _ _ ψ b c' hEq hEb hEc' d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r₁ r₂
          exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc')) r₁ r₂
      | @ddPi2 m _ _ _ _ ψ b c' hEq hEb hEc' d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) (swapDelta_hp d₁) hEc
          have r₂ := recCall (by omega) d₂ hEc
          simp only [Multiset.add_cons] at r₁ r₂
          exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc')) r₁ r₂
      | @ddSigma m _ _ _ Θ₀ ψ a c' hEc' hfr d₁ d₂ =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ)
              (addΘ + (.eq (.param c') (.iota ψ) ::ₘ Θ₀))).params
          have d₂_ren : DerivableH v m
              ⟨.existsE (.param a') ::ₘ (ψ.openParam a').toFormula ::ₘ Γ,
                .eq (.param c) (.iota φ) ::ₘ Δ, Λ, .eq (.param a') (.param c') ::ₘ Θ₀⟩ := by
            have ds := substitution_hp a a' d₂
            have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
              subst_fresh_multiset hfr.1
            have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                .eq (.param c) (.iota φ) :=
              subst_fresh_single (hfr.2.1 _ (Multiset.mem_cons_self _ _))
            have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
            have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
              subst_fresh_multiset hfr.2.2.1
            have hΘs : Θ₀.map (Formula.mapParam (replaceParam a a')) = Θ₀ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
            have hψa : a ∉ ψ.params := fun haψ ↦
              hfr.2.2.2 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [haψ])
            have hac : c' ≠ a := fun hca ↦
              hfr.2.2.2 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [hca])
            have hψs : Formula.mapParam (replaceParam a a') (ψ.openParam a).toFormula =
                (ψ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hψa
            have hEa : Formula.mapParam (replaceParam a a')
                (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
              simp
            have hEqac : Formula.mapParam (replaceParam a a')
                (Formula.eq (.param a) (.param c') : Sentence) = .eq (.param a') (.param c') := by
              simp [hac]
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ (ψ.openParam a).toFormula ::ₘ Γ,
                  .eq (.param c) (.iota φ) ::ₘ Δ, Λ, .eq (.param a) (.param c') ::ₘ Θ₀⟩ =
                ⟨.existsE (.param a') ::ₘ (ψ.openParam a').toFormula ::ₘ Γ,
                  .eq (.param c) (.iota φ) ::ₘ Δ, Λ, .eq (.param a') (.param c') ::ₘ Θ₀⟩ := by
              simp only [Bisequent.substParam_mk, Multiset.map_cons,
                hΓs, hEqs, hΔs, hΛs, hΘs, hψs, hEa, hEqac]
            rwa [heq] at ds
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂_ren
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc))
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          have hfr' : Bisequent.Fresh a'
              ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, .eq (.param c') (.iota ψ) ::ₘ (addΘ + Θ₀)⟩ := by
            have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
            rwa [Multiset.add_cons] at h0
          exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inr hEc')) hfr' r₁ r₂
      | @ddDelta m Γ₀ _ Λ₀ Θ₀ ψ a c' hEc' hfr d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Λ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΔ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · cases heq
            exact hPrin hEc hfr d₁ d₂
          · obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (addΓ + Γ) (addΔ + (.eq (.param c') (.iota ψ) ::ₘ u))
                (addΛ + Λ) (addΘ + Θ)).params
            have d₂_ren : DerivableH v m
                ⟨.existsE (.param a') ::ₘ Γ,
                  .eq (.param c) (.iota φ) ::ₘ .eq (.param a') (.param c') ::ₘ u,
                  (ψ.openParam a').toFormula ::ₘ Λ, Θ⟩ := by
              have ds := substitution_hp a a' d₂
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                subst_fresh_multiset hfr.1
              have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                  .eq (.param c) (.iota φ) :=
                subst_fresh_single
                  (hfr.2.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
              have hus : u.map (Formula.mapParam (replaceParam a a')) = u :=
                subst_fresh_multiset (fun χ hχ ↦
                  hfr.2.1 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ)))
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                subst_fresh_multiset hfr.2.2.1
              have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
                subst_fresh_multiset hfr.2.2.2
              have hψa : a ∉ ψ.params := fun haψ ↦
                hfr.2.1 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [haψ])
              have hac : c' ≠ a := fun hca ↦
                hfr.2.1 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [hca])
              have hψs : Formula.mapParam (replaceParam a a') (ψ.openParam a).toFormula =
                  (ψ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hψa
              have hEa : Formula.mapParam (replaceParam a a')
                  (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
                simp
              have hEqac : Formula.mapParam (replaceParam a a')
                  (Formula.eq (.param a) (.param c') : Sentence) = .eq (.param a') (.param c') := by
                simp [hac]
              have heq : Bisequent.substParam a a'
                  ⟨.existsE (.param a) ::ₘ Γ,
                    .eq (.param a) (.param c') ::ₘ .eq (.param c) (.iota φ) ::ₘ u,
                    (ψ.openParam a).toFormula ::ₘ Λ, Θ⟩ =
                  ⟨.existsE (.param a') ::ₘ Γ,
                    .eq (.param a') (.param c') ::ₘ .eq (.param c) (.iota φ) ::ₘ u,
                    (ψ.openParam a').toFormula ::ₘ Λ, Θ⟩ := by
                simp only [Bisequent.substParam_mk, Multiset.map_cons,
                  hΓs, hEqs, hus, hΛs, hΘs, hψs, hEa, hEqac]
              rw [heq] at ds
              exact swapDelta_hp ds
            have r₁ := recCall (by omega) (swapDelta_hp d₁) hEc
            have r₂ := recCall (by omega) d₂_ren (Multiset.mem_cons_of_mem hEc)
            simp only [Multiset.add_cons] at r₁ r₂ ⊢
            have hfr' : Bisequent.Fresh a'
                ⟨addΓ + Γ, .eq (.param c') (.iota ψ) ::ₘ (addΔ + u), addΛ + Λ, addΘ + Θ⟩ := by
              have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
              rwa [Multiset.add_cons] at h0
            exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inr hEc')) hfr' r₁ r₂

/-- **Sharp repair of Lemma 7 for `(⇒ ι |)`**: plain (non-height-preserving) invertibility
of `(⇒ ι |)` for both premises. -/
theorem invert_ddDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ}
    (hEc : .existsE (.param c) ∈ Γ)
    (h : Derivable v ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, (φ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩ ∧
    ∀ b : ℕ, Derivable v ⟨.existsE (.param b) ::ₘ Γ, .eq (.param b) (.param c) ::ₘ Δ,
      (φ.openParam b).toFormula ::ₘ Λ, Θ⟩ := by
  rcases h with ⟨n, d⟩
  refine ⟨?_, fun b ↦ ?_⟩
  · have hres := invert_ddDelta_aux φ c 0 ((φ.openParam c).toFormula ::ₘ 0) 0 0
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEq₀ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        obtain ⟨k, dk⟩ := generalised_axiom_2 v (φ.openParam c).toFormula Γ₀ Δ₀ Λ₀ Θ₀
        exact ⟨k + 1, .ddGamma1 hEq₀ hEc₀ dk⟩)
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEd₀ hEqΛ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        obtain ⟨Λ₁, rfl⟩ := Multiset.exists_cons_of_mem hEqΛ
        refine dd_midE_admissible hEd₀ ?_
        obtain ⟨k, dk⟩ := generalised_axiom_2 v (φ.openParam c).toFormula
          (.eq (.param c) (.iota φ) ::ₘ Γ₀) Δ₀ Λ₁ Θ₀
        exact ⟨k + 1, .ddGamma1 (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hEc₀) dk⟩)
      (fun _ _ d₁ _ ↦ by simp only [Multiset.zero_add, Multiset.cons_add]; exact ⟨_, d₁⟩)
      d rfl hEc
    simpa only [Multiset.zero_add, Multiset.cons_add] using hres
  · have hres := invert_ddDelta_aux φ c (.existsE (.param b) ::ₘ 0)
      (.eq (.param b) (.param c) ::ₘ 0) ((φ.openParam b).toFormula ::ₘ 0) 0
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEq₀ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        refine derivable_ddGamma2 (Multiset.mem_cons_of_mem hEq₀) (Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem hEc₀) ?_ ?_
        · exact generalised_axiom_3 v (φ.openParam b).toFormula
            (.existsE (.param b) ::ₘ Γ₀) (.eq (.param b) (.param c) ::ₘ Δ₀) Λ₀ Θ₀
        · exact ⟨0, .ax (Or.inr (Or.inl ⟨.eq (.param b) (.param c), trivial,
            by simp, by simp⟩))⟩)
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEd₀ hEqΛ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        obtain ⟨Λ₁, rfl⟩ := Multiset.exists_cons_of_mem hEqΛ
        have hswap : (φ.openParam b).toFormula ::ₘ .eq (.param c) (.iota φ) ::ₘ Λ₁ =
            .eq (.param c) (.iota φ) ::ₘ (φ.openParam b).toFormula ::ₘ Λ₁ :=
          Multiset.cons_swap _ _ _
        rw [hswap]
        refine dd_midE_admissible (Multiset.mem_cons_of_mem hEd₀) ?_
        refine derivable_ddGamma2 (Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc₀)) ?_ ?_
        · exact generalised_axiom_3 v (φ.openParam b).toFormula _ _ _ _
        · exact ⟨0, .ax (Or.inr (Or.inl ⟨.eq (.param b) (.param c), trivial,
            by simp, by simp⟩))⟩)
      (fun {m Γ₀ Δ₀ Λ₀ Θ₀ a} _ hfr _ d₂ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        have ds := substitution_hp a b d₂
        have hΓs : Γ₀.map (Formula.mapParam (replaceParam a b)) = Γ₀ := subst_fresh_multiset hfr.1
        have hΔs : Δ₀.map (Formula.mapParam (replaceParam a b)) = Δ₀ :=
          subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
        have hΛs : Λ₀.map (Formula.mapParam (replaceParam a b)) = Λ₀ :=
          subst_fresh_multiset hfr.2.2.1
        have hΘs : Θ₀.map (Formula.mapParam (replaceParam a b)) = Θ₀ :=
          subst_fresh_multiset hfr.2.2.2
        have hφa : a ∉ φ.params := fun haφ ↦
          hfr.2.1 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [haφ])
        have hac : c ≠ a := fun hca ↦
          hfr.2.1 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [hca])
        have hφs : Formula.mapParam (replaceParam a b) (φ.openParam a).toFormula =
            (φ.openParam b).toFormula := BaseFormula.substParam_openParam_of_not_mem hφa
        have heq : Bisequent.substParam a b
            ⟨.existsE (.param a) ::ₘ Γ₀, .eq (.param a) (.param c) ::ₘ Δ₀,
              (φ.openParam a).toFormula ::ₘ Λ₀, Θ₀⟩ =
            ⟨.existsE (.param b) ::ₘ Γ₀, .eq (.param b) (.param c) ::ₘ Δ₀,
              (φ.openParam b).toFormula ::ₘ Λ₀, Θ₀⟩ := by
          simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs, hac]
        rw [heq] at ds
        exact ⟨m, ds⟩)
      d rfl hEc
    simpa using hres

/-- Generic side-commutation engine for plain (non-height-preserving) inversion of a
definite-description identity `c = ιx φ` in `Σ`. -/
private theorem invert_ddSigma_aux {v : KleeneVariant} (φ : BaseFormula 1) (c : ℕ)
    (addΓ addΔ addΛ addΘ : Multiset Sentence)
    (hAx1 : ∀ Γ Δ Λ Θ, .existsE (.param c) ∈ Γ → .eq (.param c) (.iota φ) ∈ Γ →
      Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hAx3 : ∀ Γ Δ Λ Θ, .existsE (.param c) ∈ Γ → .eq (.param c) (.iota φ) ∈ Λ →
      Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hPrin : ∀ {m Γ Δ Λ Θ a}, .existsE (.param c) ∈ Γ →
      Bisequent.Fresh a ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ →
      DerivableH v m ⟨Γ, Δ, Λ, (φ.openParam c).toFormula ::ₘ Θ⟩ →
      DerivableH v m ⟨.existsE (.param a) ::ₘ (φ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
        .eq (.param a) (.param c) ::ₘ Θ⟩ →
      Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ →
        .existsE (.param c) ∈ Γ →
        Derivable v ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB hEc
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨Γ', Δ', Λ', .eq (.param c) (.iota φ) ::ₘ Θ'⟩ →
          .existsE (.param c) ∈ Γ' →
          Derivable v ⟨addΓ + Γ', addΔ + Δ', addΛ + Λ', addΘ + Θ'⟩ :=
        fun hm d hE' ↦ ih _ hm d rfl hE'
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · rcases Multiset.mem_cons.mp h2 with rfl | h2'
            · exact hAx1 Γ Δ Λ Θ hEc h1
            · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
                Multiset.mem_add.mpr (Or.inr h2')⟩)⟩
          · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr h2)⟩))⟩
          · rcases Multiset.mem_cons.mp h2 with rfl | h2'
            · exact hAx3 Γ Δ Λ Θ hEc h1
            · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
                Multiset.mem_add.mpr (Or.inr h2')⟩)))⟩
          · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
              fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hall t ht)),
              Multiset.mem_add.mpr (Or.inr h1), Multiset.mem_add.mpr (Or.inr h2)⟩)))⟩
      | @negGamma m Γ₀ _ _ _ ψ d =>
          cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r := recCall (by omega) (swapSigma_hp d) hEc'
          simp only [Multiset.add_cons] at r ⊢
          exact derivable_negGamma r
      | @negDelta m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r ⊢
          exact derivable_negDelta r
      | @negPi m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r ⊢
          exact derivable_negPi r
      | @negSigma m _ _ _ _ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΛ
          rcases multiset_cons_eq_cons_iff hΘ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
            simp only [Multiset.add_cons] at r ⊢
            exact derivable_negSigma r
      | @andGamma m Γ₀ _ _ _ ψ₁ ψ₂ d =>
          cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r := recCall (by omega) d
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc'))
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .andGamma dk⟩
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          exact derivable_andDelta r₁ r₂
      | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .andPiStrong rfl dk⟩
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΛ
          rcases multiset_cons_eq_cons_iff hΘ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r₁ := recCall (by omega) (swapSigma_hp d₁) hEc
            have r₂ := recCall (by omega) (swapSigma_hp d₂) hEc
            simp only [Multiset.add_cons] at r₁ r₂ ⊢
            exact derivable_andSigmaStrong r₁ r₂
      | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          have r₃ := recCall (by omega) d₃ hEc
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
          exact derivable_andPiWeak r₁ r₂ r₃
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΛ
          rcases multiset_cons_eq_cons_iff hΘ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r₁ := recCall (by omega) (rot3SigmaInv_hp d₁) hEc
            have r₂ := recCall (by omega) (swapSigma_hp d₂) (Multiset.mem_cons_of_mem hEc)
            have r₃ := recCall (by omega) (swapSigma_hp d₃) (Multiset.mem_cons_of_mem hEc)
            simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
            exact derivable_andSigmaWeak r₁ r₂ r₃
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΛ
          rcases multiset_cons_eq_cons_iff hΘ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · have r := recCall (by omega) (swapSigma_hp d) (Multiset.mem_cons_of_mem hEc)
            simp only [Multiset.add_cons] at r ⊢
            rcases r with ⟨k, dk⟩; exact ⟨k + 1, .impSigma dk⟩
      | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          exact derivable_impPi r₁ r₂
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          subst hv; cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .impDeltaStrong rfl dk⟩
      | @impGammaStrong m Γ₀ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          subst hv; cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r₁ := recCall (by omega) (swapSigma_hp d₁) hEc'
          have r₂ := recCall (by omega) d₂ (Multiset.mem_cons_of_mem hEc')
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          exact derivable_impGammaStrong r₁ r₂
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          have r₃ := recCall (by omega) d₃ hEc
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
          exact derivable_impDeltaWeak r₁ r₂ r₃
      | @impGammaWeak m Γ₀ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          subst hv; cases hB
          have hEc' : .existsE (.param c) ∈ Γ₀ :=
            (Multiset.mem_cons.mp hEc).resolve_left (by simp)
          have r₁ := recCall (by omega) d₁
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc'))
          have r₂ := recCall (by omega) (rot3SigmaInv_hp d₂) hEc'
          have r₃ := recCall (by omega) (swapSigma_hp d₃) (Multiset.mem_cons_of_mem hEc')
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢
          exact derivable_impGammaWeak r₁ r₂ r₃
      | @allDelta m _ Δ₀ _ _ ψ a hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + (.all ψ ::ₘ Δ₀)) (addΛ + Λ) (addΘ + Θ)).params
          have d_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ,
              ψ.openParam a' ::ₘ Δ₀, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
            have ds := substitution_hp a a' d
            have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
              subst_fresh_multiset hfr.1
            have hΔs : Δ₀.map (Formula.mapParam (replaceParam a a')) = Δ₀ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
            have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
              subst_fresh_multiset hfr.2.2.1
            have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                .eq (.param c) (.iota φ) :=
              subst_fresh_single (hfr.2.2.2 _ (Multiset.mem_cons_self _ _))
            have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
            have hψa : Formula.mapParam (replaceParam a a') (ψ.openParam a) = ψ.openParam a' :=
              Formula.substParam_openParam_of_not_mem (by
                simpa using hfr.2.1 (.all ψ) (Multiset.mem_cons_self _ _))
            have hEa : Formula.mapParam (replaceParam a a')
                (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
              simp
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ Γ, ψ.openParam a ::ₘ Δ₀,
                  Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ =
                ⟨.existsE (.param a') ::ₘ Γ, ψ.openParam a' ::ₘ Δ₀,
                  Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
              simp only [Bisequent.substParam_mk, Multiset.map_cons,
                hΓs, hΔs, hΛs, hEqs, hΘs, hψa, hEa]
            rwa [heq] at ds
          have r := recCall (by omega) d_ren (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          have hfr' : Bisequent.Fresh a' ⟨addΓ + Γ, .all ψ ::ₘ (addΔ + Δ₀),
              addΛ + Λ, addΘ + Θ⟩ := by
            have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
            rwa [Multiset.add_cons] at h0
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .allDelta hfr' dk⟩
      | @allSigma m Γ₀ Δ₀ Λ₀ _ ψ a hfr d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          rcases multiset_cons_eq_cons_iff hΘ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · cases heq
          · obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + (.all ψ ::ₘ u))).params
            have d_ren : DerivableH v m ⟨.existsE (.param a') ::ₘ Γ,
                Δ, Λ, .eq (.param c) (.iota φ) ::ₘ ψ.openParam a' ::ₘ u⟩ := by
              have ds := substitution_hp a a' d
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                subst_fresh_multiset hfr.1
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                subst_fresh_multiset hfr.2.1
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                subst_fresh_multiset hfr.2.2.1
              have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                  .eq (.param c) (.iota φ) :=
                subst_fresh_single
                  (hfr.2.2.2 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
              have hus : u.map (Formula.mapParam (replaceParam a a')) = u :=
                subst_fresh_multiset (fun χ hχ ↦
                  hfr.2.2.2 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ)))
              have hψa : Formula.mapParam (replaceParam a a') (ψ.openParam a) = ψ.openParam a' :=
                Formula.substParam_openParam_of_not_mem (by
                  simpa using hfr.2.2.2 (.all ψ) (Multiset.mem_cons_self _ _))
              have hEa : Formula.mapParam (replaceParam a a')
                  (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
                simp
              have heq : Bisequent.substParam a a'
                  ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ,
                    ψ.openParam a ::ₘ .eq (.param c) (.iota φ) ::ₘ u⟩ =
                  ⟨.existsE (.param a') ::ₘ Γ, Δ, Λ,
                    ψ.openParam a' ::ₘ .eq (.param c) (.iota φ) ::ₘ u⟩ := by
                simp only [Bisequent.substParam_mk, Multiset.map_cons,
                  hΓs, hΔs, hΛs, hEqs, hus, hψa, hEa]
              rw [heq] at ds
              exact swapSigma_hp ds
            have r := recCall (by omega) d_ren (Multiset.mem_cons_of_mem hEc)
            simp only [Multiset.add_cons] at r ⊢
            have hfr' : Bisequent.Fresh a' ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ,
                .all ψ ::ₘ (addΘ + u)⟩ := by
              have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
              rwa [Multiset.add_cons] at h0
            rcases r with ⟨k, dk⟩; exact ⟨k + 1, .allSigma hfr' dk⟩
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .allGamma (Multiset.mem_add.mpr (Or.inr hEb))
            (Multiset.mem_add.mpr (Or.inr hAll)) dk⟩
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .allPi (Multiset.mem_add.mpr (Or.inr hEb))
            (Multiset.mem_add.mpr (Or.inr hAll)) dk⟩
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsGamma hR (Multiset.mem_add.mpr (Or.inr hA)) ht dk⟩
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have hA' : A ∈ Θ :=
            (Multiset.mem_cons.mp hA).resolve_left (fun heq ↦ by subst heq; exact hR)
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsSigma hR (Multiset.mem_add.mpr (Or.inr hA')) ht dk⟩
      | @existsPi m _ _ _ _ A hR hE d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsPi hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht))) dk⟩
      | @existsDelta m _ _ _ _ A hR hE d =>
          cases hB
          have r := recCall (by omega) (swapSigma_hp d) hEc
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .existsDelta hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht))) dk⟩
      | @eTr1 m _ _ _ _ t d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .eTr1 dk⟩
      | @eTr2 m _ _ _ _ t d =>
          cases hB
          have r := recCall (by omega) (swapSigma_hp d) hEc
          simp only [Multiset.add_cons] at r ⊢
          rcases r with ⟨k, dk⟩; exact ⟨k + 1, .eTr2 dk⟩
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) (swapSigma_hp d₁) hEc
          have r₂ := recCall (by omega) (swapSigma_hp d₂) hEc
          have r₃ := recCall (by omega) d₃ (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r₁ r₂ r₃
          exact derivable_idSubst hA r₁ r₂ r₃
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .idRefl (Multiset.mem_add.mpr (Or.inr hEt)) dk⟩
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + Θ)).params
          have d_ren : DerivableH v m ⟨.eq (.param a') (.iota ψ) ::ₘ Γ,
              Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
            have ds := substitution_hp a a' d
            have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
              subst_fresh_multiset hfr.1
            have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
              subst_fresh_multiset hfr.2.1
            have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
              subst_fresh_multiset hfr.2.2.1
            have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                .eq (.param c) (.iota φ) :=
              subst_fresh_single (hfr.2.2.2 _ (Multiset.mem_cons_self _ _))
            have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
            have hψs : ψ.mapParam (replaceParam a a') = ψ :=
              baseFormula_subst_fresh (fun haψ ↦
                hfr.1 (.existsE (.iota ψ)) hEd (by simpa using haψ))
            have hEqψ : Formula.mapParam (replaceParam a a')
                (Formula.eq (.param a) (.iota ψ) : Sentence) = .eq (.param a') (.iota ψ) := by
              simp [hψs]
            have heq : Bisequent.substParam a a'
                ⟨.eq (.param a) (.iota ψ) ::ₘ Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ =
                ⟨.eq (.param a') (.iota ψ) ::ₘ Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
              simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hΔs, hΛs, hEqs, hΘs, hEqψ]
            rwa [heq] at ds
          have r := recCall (by omega) d_ren (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .eIota (Multiset.mem_add.mpr (Or.inr hEd))
            (Bisequent.fresh_iff_not_mem_params.mpr ha') dk⟩
      | @ddGamma1 m _ _ _ _ ψ c' hEq hEc' d =>
          cases hB
          have r := recCall (by omega) d (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .ddGamma1 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEc')) dk⟩
      | @ddPi1 m _ _ _ _ ψ c' hEq hEc' d =>
          cases hB
          have r := recCall (by omega) d hEc
          simp only [Multiset.add_cons] at r
          rcases r with ⟨k, dk⟩
          exact ⟨k + 1, .ddPi1 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEc')) dk⟩
      | @ddGamma2 m _ _ _ _ ψ b c' hEq hEb hEc' d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) (swapSigma_hp d₁) hEc
          have r₂ := recCall (by omega) d₂ (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r₁ r₂
          exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc')) r₁ r₂
      | @ddPi2 m _ _ _ _ ψ b c' hEq hEb hEc' d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂ hEc
          simp only [Multiset.add_cons] at r₁ r₂
          exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc')) r₁ r₂
      | @ddSigma m Γ₀ Δ₀ Λ₀ _ ψ a c' hEc' hfr d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Λ₀
          rcases multiset_cons_eq_cons_iff hΘ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · cases heq
            exact hPrin hEc hfr d₁ d₂
          · obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ)
                (addΘ + (.eq (.param c') (.iota ψ) ::ₘ u))).params
            have d₂_ren : DerivableH v m
                ⟨.existsE (.param a') ::ₘ (ψ.openParam a').toFormula ::ₘ Γ, Δ, Λ,
                  .eq (.param c) (.iota φ) ::ₘ .eq (.param a') (.param c') ::ₘ u⟩ := by
              have ds := substitution_hp a a' d₂
              have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
                subst_fresh_multiset hfr.1
              have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
                subst_fresh_multiset hfr.2.1
              have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
                subst_fresh_multiset hfr.2.2.1
              have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                  .eq (.param c) (.iota φ) :=
                subst_fresh_single
                  (hfr.2.2.2 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
              have hus : u.map (Formula.mapParam (replaceParam a a')) = u :=
                subst_fresh_multiset (fun χ hχ ↦
                  hfr.2.2.2 χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ)))
              have hψa : a ∉ ψ.params := fun haψ ↦
                hfr.2.2.2 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [haψ])
              have hac : c' ≠ a := fun hca ↦
                hfr.2.2.2 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [hca])
              have hψs : Formula.mapParam (replaceParam a a') (ψ.openParam a).toFormula =
                  (ψ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hψa
              have hEa : Formula.mapParam (replaceParam a a')
                  (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
                simp
              have hEqac : Formula.mapParam (replaceParam a a')
                  (Formula.eq (.param a) (.param c') : Sentence) = .eq (.param a') (.param c') := by
                simp [hac]
              have heq : Bisequent.substParam a a'
                  ⟨.existsE (.param a) ::ₘ (ψ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
                    .eq (.param a) (.param c') ::ₘ .eq (.param c) (.iota φ) ::ₘ u⟩ =
                  ⟨.existsE (.param a') ::ₘ (ψ.openParam a').toFormula ::ₘ Γ, Δ, Λ,
                    .eq (.param a') (.param c') ::ₘ .eq (.param c) (.iota φ) ::ₘ u⟩ := by
                simp only [Bisequent.substParam_mk, Multiset.map_cons,
                  hΓs, hΔs, hΛs, hEqs, hus, hψs, hEa, hEqac]
              rw [heq] at ds
              exact swapSigma_hp ds
            have r₁ := recCall (by omega) (swapSigma_hp d₁) hEc
            have r₂ := recCall (by omega) d₂_ren
              (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc))
            simp only [Multiset.add_cons] at r₁ r₂ ⊢
            have hfr' : Bisequent.Fresh a'
                ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, .eq (.param c') (.iota ψ) ::ₘ (addΘ + u)⟩ := by
              have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
              rwa [Multiset.add_cons] at h0
            exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inr hEc')) hfr' r₁ r₂
      | @ddDelta m _ Δ₀ _ _ ψ a c' hEc' hfr d₁ d₂ =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + (.eq (.param c') (.iota ψ) ::ₘ Δ₀))
              (addΛ + Λ) (addΘ + Θ)).params
          have d₂_ren : DerivableH v m
              ⟨.existsE (.param a') ::ₘ Γ, .eq (.param a') (.param c') ::ₘ Δ₀,
                (ψ.openParam a').toFormula ::ₘ Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
            have ds := substitution_hp a a' d₂
            have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ :=
              subst_fresh_multiset hfr.1
            have hΔs : Δ₀.map (Formula.mapParam (replaceParam a a')) = Δ₀ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
            have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ :=
              subst_fresh_multiset hfr.2.2.1
            have hEqs : (Formula.eq (.param c) (.iota φ)).mapParam (replaceParam a a') =
                .eq (.param c) (.iota φ) :=
              subst_fresh_single (hfr.2.2.2 _ (Multiset.mem_cons_self _ _))
            have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
              subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
            have hψa : a ∉ ψ.params := fun haψ ↦
              hfr.2.1 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [haψ])
            have hac : c' ≠ a := fun hca ↦
              hfr.2.1 (.eq (.param c') (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [hca])
            have hψs : Formula.mapParam (replaceParam a a') (ψ.openParam a).toFormula =
                (ψ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hψa
            have hEa : Formula.mapParam (replaceParam a a')
                (Formula.existsE (.param a) : Sentence) = .existsE (.param a') := by
              simp
            have hEqac : Formula.mapParam (replaceParam a a')
                (Formula.eq (.param a) (.param c') : Sentence) = .eq (.param a') (.param c') := by
              simp [hac]
            have heq : Bisequent.substParam a a'
                ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c') ::ₘ Δ₀,
                  (ψ.openParam a).toFormula ::ₘ Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ =
                ⟨.existsE (.param a') ::ₘ Γ, .eq (.param a') (.param c') ::ₘ Δ₀,
                  (ψ.openParam a').toFormula ::ₘ Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
              simp only [Bisequent.substParam_mk, Multiset.map_cons,
                hΓs, hΔs, hΛs, hEqs, hΘs, hψs, hEa, hEqac]
            rwa [heq] at ds
          have r₁ := recCall (by omega) d₁ hEc
          have r₂ := recCall (by omega) d₂_ren (Multiset.mem_cons_of_mem hEc)
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          have hfr' : Bisequent.Fresh a'
              ⟨addΓ + Γ, .eq (.param c') (.iota ψ) ::ₘ (addΔ + Δ₀), addΛ + Λ, addΘ + Θ⟩ := by
            have h0 := Bisequent.fresh_iff_not_mem_params.mpr ha'
            rwa [Multiset.add_cons] at h0
          exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inr hEc')) hfr' r₁ r₂

/-- **Sharp repair of Lemma 7 for `(| ⇒ ι)`**: plain (non-height-preserving) invertibility
of `(| ⇒ ι)` for both premises. -/
theorem invert_ddSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ}
    (hEc : .existsE (.param c) ∈ Γ)
    (h : Derivable v ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, (φ.openParam c).toFormula ::ₘ Θ⟩ ∧
    ∀ b : ℕ, Derivable v ⟨.existsE (.param b) ::ₘ (φ.openParam b).toFormula ::ₘ Γ, Δ, Λ,
      .eq (.param b) (.param c) ::ₘ Θ⟩ := by
  rcases h with ⟨n, d⟩
  refine ⟨?_, fun b ↦ ?_⟩
  · have hres := invert_ddSigma_aux φ c 0 0 0 ((φ.openParam c).toFormula ::ₘ 0)
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEq₀ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        obtain ⟨k, dk⟩ := generalised_axiom_1 v (φ.openParam c).toFormula Γ₀ Δ₀ Λ₀ Θ₀
        exact ⟨k + 1, .ddGamma1 hEq₀ hEc₀ dk⟩)
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEqΛ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        obtain ⟨k, dk⟩ := generalised_axiom_3 v (φ.openParam c).toFormula Γ₀ Δ₀ Λ₀ Θ₀
        exact ⟨k + 1, .ddPi1 hEqΛ hEc₀ dk⟩)
      (fun _ _ d₁ _ ↦ by simp only [Multiset.zero_add, Multiset.cons_add]; exact ⟨_, d₁⟩)
      d rfl hEc
    simpa only [Multiset.zero_add, Multiset.cons_add] using hres
  · have hres := invert_ddSigma_aux φ c
      (.existsE (.param b) ::ₘ (φ.openParam b).toFormula ::ₘ 0) 0 0
      (.eq (.param b) (.param c) ::ₘ 0)
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEq₀ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        refine derivable_ddGamma2 (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEq₀))
          (Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc₀)) ?_ ?_
        · obtain ⟨k, dk⟩ := generalised_axiom_1 v (φ.openParam b).toFormula
            (.existsE (.param b) ::ₘ Γ₀) Δ₀ Λ₀ (.eq (.param b) (.param c) ::ₘ Θ₀)
          exact ⟨k, swapGamma_hp dk⟩
        · exact ⟨0, .ax (Or.inl ⟨.eq (.param b) (.param c), trivial, by simp, by simp⟩)⟩)
      (fun Γ₀ Δ₀ Λ₀ Θ₀ hEc₀ hEqΛ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        refine derivable_ddPi2 hEqΛ (Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hEc₀)) ?_ ?_
        · obtain ⟨k, dk⟩ := generalised_axiom_2 v (φ.openParam b).toFormula
            (.existsE (.param b) ::ₘ Γ₀) Δ₀ Λ₀ (.eq (.param b) (.param c) ::ₘ Θ₀)
          exact ⟨k, swapGamma_hp dk⟩
        · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨.eq (.param b) (.param c), trivial,
            by simp, by simp⟩)))⟩)
      (fun {m Γ₀ Δ₀ Λ₀ Θ₀ a} _ hfr _ d₂ ↦ by
        simp only [Multiset.zero_add, Multiset.cons_add]
        have ds := substitution_hp a b d₂
        have hΓs : Γ₀.map (Formula.mapParam (replaceParam a b)) = Γ₀ := subst_fresh_multiset hfr.1
        have hΔs : Δ₀.map (Formula.mapParam (replaceParam a b)) = Δ₀ :=
          subst_fresh_multiset hfr.2.1
        have hΛs : Λ₀.map (Formula.mapParam (replaceParam a b)) = Λ₀ :=
          subst_fresh_multiset hfr.2.2.1
        have hΘs : Θ₀.map (Formula.mapParam (replaceParam a b)) = Θ₀ :=
          subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
        have hφa : a ∉ φ.params := fun haφ ↦
          hfr.2.2.2 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [haφ])
        have hac : c ≠ a := fun hca ↦
          hfr.2.2.2 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _) (by simp [hca])
        have hφs : Formula.mapParam (replaceParam a b) (φ.openParam a).toFormula =
            (φ.openParam b).toFormula := BaseFormula.substParam_openParam_of_not_mem hφa
        have heq : Bisequent.substParam a b
            ⟨.existsE (.param a) ::ₘ (φ.openParam a).toFormula ::ₘ Γ₀, Δ₀, Λ₀,
              .eq (.param a) (.param c) ::ₘ Θ₀⟩ =
            ⟨.existsE (.param b) ::ₘ (φ.openParam b).toFormula ::ₘ Γ₀, Δ₀, Λ₀,
              .eq (.param b) (.param c) ::ₘ Θ₀⟩ := by
          simp [Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hφs, hac]
        rw [heq] at ds
        exact ⟨m, ds⟩)
      d rfl hEc
    simpa using hres

end Papers.arxiv_2412_01712

end
