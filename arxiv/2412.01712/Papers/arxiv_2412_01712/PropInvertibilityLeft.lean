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

public import Papers.arxiv_2412_01712.DDInvertibility
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Height-Preserving Left Invertibility (`Γ` and `Π` Rules, Lemma 7)

This module proves:
- Eigenvariable-renaming helpers (`rename_allDelta_hp`, `rename_allSigma_hp`, `rename_eIota_hp`,
  `rename_ddSigma_hp`, `rename_ddDelta_hp`) for all five fresh-parameter rules.
- Height-preserving invertibility for all 8 propositional rules acting on `Γ` and `Π` in both
  strong Kleene (`K₃`) and weak Kleene (`K₃^w`), together with `(| E ⇒)` and `(E Tr₁)`.

## Main results

- `inv_negGamma_hp`, `inv_andGamma_hp`, `inv_impGammaStrong_hp`, `inv_impGammaWeak_hp`:
  `Γ`-side propositional height-preserving invertibility.
- `inv_negPi_hp`, `inv_andPiStrong_hp`, `inv_andPiWeak_hp`, `inv_impPi_hp`:
  `Π`-side propositional height-preserving invertibility.
- `inv_existsPi_hp`, `inv_eTr1_hp`: left existence-transfer height-preserving invertibility.
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Height-preserving eigenvariable renaming and atomicity helpers -/

/-- Height-preserving eigenvariable renaming for the premise of `(⇒ ∀ |)`. -/
theorem rename_allDelta_hp {v : KleeneVariant} {m a : ℕ} (a' : ℕ)
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : Formula 1}
    (hfr : Bisequent.Fresh a ⟨Γ, .all ψ ::ₘ Δ, Λ, Θ⟩)
    (d : DerivableH v m ⟨.existsE (.param a) ::ₘ Γ, ψ.openParam a ::ₘ Δ, Λ, Θ⟩) :
    DerivableH v m ⟨.existsE (.param a') ::ₘ Γ, ψ.openParam a' ::ₘ Δ, Λ, Θ⟩ := by
  have ds := substitution_hp a a' d
  have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ := subst_fresh_multiset hfr.1
  have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
    subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
  have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ := subst_fresh_multiset hfr.2.2.1
  have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ := subst_fresh_multiset hfr.2.2.2
  have hψa : Formula.mapParam (replaceParam a a') (ψ.openParam a) = ψ.openParam a' :=
    Formula.substParam_openParam_of_not_mem (by
      simpa using hfr.2.1 (.all ψ) (Multiset.mem_cons_self _ _))
  have hEa : Formula.mapParam (replaceParam a a') (Formula.existsE (.param a) : Sentence) =
      .existsE (.param a') := by
    simp
  have heq : Bisequent.substParam a a'
      ⟨.existsE (.param a) ::ₘ Γ, ψ.openParam a ::ₘ Δ, Λ, Θ⟩ =
      ⟨.existsE (.param a') ::ₘ Γ, ψ.openParam a' ::ₘ Δ, Λ, Θ⟩ := by
    simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hψa, hEa]
  rwa [heq] at ds

/-- Height-preserving eigenvariable renaming for the premise of `(| ⇒ ∀)`. -/
theorem rename_allSigma_hp {v : KleeneVariant} {m a : ℕ} (a' : ℕ)
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : Formula 1}
    (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, .all ψ ::ₘ Θ⟩)
    (d : DerivableH v m ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, ψ.openParam a ::ₘ Θ⟩) :
    DerivableH v m ⟨.existsE (.param a') ::ₘ Γ, Δ, Λ, ψ.openParam a' ::ₘ Θ⟩ := by
  have ds := substitution_hp a a' d
  have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ := subst_fresh_multiset hfr.1
  have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ := subst_fresh_multiset hfr.2.1
  have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ := subst_fresh_multiset hfr.2.2.1
  have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
    subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
  have hψa : Formula.mapParam (replaceParam a a') (ψ.openParam a) = ψ.openParam a' :=
    Formula.substParam_openParam_of_not_mem (by
      simpa using hfr.2.2.2 (.all ψ) (Multiset.mem_cons_self _ _))
  have hEa : Formula.mapParam (replaceParam a a') (Formula.existsE (.param a) : Sentence) =
      .existsE (.param a') := by
    simp
  have heq : Bisequent.substParam a a'
      ⟨.existsE (.param a) ::ₘ Γ, Δ, Λ, ψ.openParam a ::ₘ Θ⟩ =
      ⟨.existsE (.param a') ::ₘ Γ, Δ, Λ, ψ.openParam a' ::ₘ Θ⟩ := by
    simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hψa, hEa]
  rwa [heq] at ds

/-- Height-preserving eigenvariable renaming for the premise of `(E ι ⇒ |)`. -/
theorem rename_eIota_hp {v : KleeneVariant} {m a : ℕ} (a' : ℕ)
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : BaseFormula 1}
    (hEd : .existsE (.iota ψ) ∈ Γ)
    (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, Θ⟩)
    (d : DerivableH v m ⟨.eq (.param a) (.iota ψ) ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v m ⟨.eq (.param a') (.iota ψ) ::ₘ Γ, Δ, Λ, Θ⟩ := by
  have ds := substitution_hp a a' d
  have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ := subst_fresh_multiset hfr.1
  have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ := subst_fresh_multiset hfr.2.1
  have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ := subst_fresh_multiset hfr.2.2.1
  have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ := subst_fresh_multiset hfr.2.2.2
  have hψs : ψ.mapParam (replaceParam a a') = ψ :=
    baseFormula_subst_fresh (fun haψ ↦ hfr.1 (.existsE (.iota ψ)) hEd (by simpa using haψ))
  have hEqψ : Formula.mapParam (replaceParam a a')
      (Formula.eq (.param a) (.iota ψ) : Sentence) = .eq (.param a') (.iota ψ) := by
    simp [hψs]
  have heq : Bisequent.substParam a a' ⟨.eq (.param a) (.iota ψ) ::ₘ Γ, Δ, Λ, Θ⟩ =
      ⟨.eq (.param a') (.iota ψ) ::ₘ Γ, Δ, Λ, Θ⟩ := by
    simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hEqψ]
  rwa [heq] at ds

/-- Height-preserving eigenvariable renaming for the second premise of `(| ⇒ ι)`. -/
theorem rename_ddSigma_hp {v : KleeneVariant} {m a : ℕ} (a' : ℕ)
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : BaseFormula 1} {c : ℕ}
    (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, .eq (.param c) (.iota ψ) ::ₘ Θ⟩)
    (d : DerivableH v m ⟨.existsE (.param a) ::ₘ (ψ.openParam a).toFormula ::ₘ Γ,
      Δ, Λ, .eq (.param a) (.param c) ::ₘ Θ⟩) :
    DerivableH v m ⟨.existsE (.param a') ::ₘ (ψ.openParam a').toFormula ::ₘ Γ,
      Δ, Λ, .eq (.param a') (.param c) ::ₘ Θ⟩ := by
  have ds := substitution_hp a a' d
  have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ := subst_fresh_multiset hfr.1
  have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ := subst_fresh_multiset hfr.2.1
  have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ := subst_fresh_multiset hfr.2.2.1
  have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ :=
    subst_fresh_multiset (fun χ hχ ↦ hfr.2.2.2 χ (Multiset.mem_cons_of_mem hχ))
  have hψa : a ∉ ψ.params := fun haψ ↦
    hfr.2.2.2 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [haψ])
  have hac : c ≠ a := fun hca ↦
    hfr.2.2.2 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [hca])
  have hψs : Formula.mapParam (replaceParam a a') (ψ.openParam a).toFormula =
      (ψ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hψa
  have hEa : Formula.mapParam (replaceParam a a') (Formula.existsE (.param a) : Sentence) =
      .existsE (.param a') := by
    simp
  have hEqac : Formula.mapParam (replaceParam a a')
      (Formula.eq (.param a) (.param c) : Sentence) = .eq (.param a') (.param c) := by
    simp [hac]
  have heq : Bisequent.substParam a a'
      ⟨.existsE (.param a) ::ₘ (ψ.openParam a).toFormula ::ₘ Γ,
        Δ, Λ, .eq (.param a) (.param c) ::ₘ Θ⟩ =
      ⟨.existsE (.param a') ::ₘ (ψ.openParam a').toFormula ::ₘ Γ,
        Δ, Λ, .eq (.param a') (.param c) ::ₘ Θ⟩ := by
    simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hψs, hEa, hEqac]
  rwa [heq] at ds

/-- Height-preserving eigenvariable renaming for the second premise of `(⇒ ι |)`. -/
theorem rename_ddDelta_hp {v : KleeneVariant} {m a : ℕ} (a' : ℕ)
    {Γ Δ Λ Θ : Multiset Sentence} {ψ : BaseFormula 1} {c : ℕ}
    (hfr : Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota ψ) ::ₘ Δ, Λ, Θ⟩)
    (d : DerivableH v m ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
      (ψ.openParam a).toFormula ::ₘ Λ, Θ⟩) :
    DerivableH v m ⟨.existsE (.param a') ::ₘ Γ, .eq (.param a') (.param c) ::ₘ Δ,
      (ψ.openParam a').toFormula ::ₘ Λ, Θ⟩ := by
  have ds := substitution_hp a a' d
  have hΓs : Γ.map (Formula.mapParam (replaceParam a a')) = Γ := subst_fresh_multiset hfr.1
  have hΔs : Δ.map (Formula.mapParam (replaceParam a a')) = Δ :=
    subst_fresh_multiset (fun χ hχ ↦ hfr.2.1 χ (Multiset.mem_cons_of_mem hχ))
  have hΛs : Λ.map (Formula.mapParam (replaceParam a a')) = Λ := subst_fresh_multiset hfr.2.2.1
  have hΘs : Θ.map (Formula.mapParam (replaceParam a a')) = Θ := subst_fresh_multiset hfr.2.2.2
  have hψa : a ∉ ψ.params := fun haψ ↦
    hfr.2.1 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [haψ])
  have hac : c ≠ a := fun hca ↦
    hfr.2.1 (.eq (.param c) (.iota ψ)) (Multiset.mem_cons_self _ _) (by simp [hca])
  have hψs : Formula.mapParam (replaceParam a a') (ψ.openParam a).toFormula =
      (ψ.openParam a').toFormula := BaseFormula.substParam_openParam_of_not_mem hψa
  have hEa : Formula.mapParam (replaceParam a a') (Formula.existsE (.param a) : Sentence) =
      .existsE (.param a') := by
    simp
  have hEqac : Formula.mapParam (replaceParam a a')
      (Formula.eq (.param a) (.param c) : Sentence) = .eq (.param a') (.param c) := by
    simp [hac]
  have heq : Bisequent.substParam a a'
      ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
        (ψ.openParam a).toFormula ::ₘ Λ, Θ⟩ =
      ⟨.existsE (.param a') ::ₘ Γ, .eq (.param a') (.param c) ::ₘ Δ,
        (ψ.openParam a').toFormula ::ₘ Λ, Θ⟩ := by
    simp only [Bisequent.substParam_mk, Multiset.map_cons, hΓs, hΔs, hΛs, hΘs, hψs, hEa, hEqac]
  rwa [heq] at ds

/-- A non-atomic formula cannot equal an atomic formula in a `cons`. -/
theorem not_mem_of_not_atomic {φ ψ : Sentence} {S : Multiset Sentence}
    (hNotAtom : ¬ φ.IsAtomic) (hat : ψ.IsAtomic) (h : ψ ∈ φ ::ₘ S) : ψ ∈ S :=
  (Multiset.mem_cons.mp h).resolve_left (fun heq ↦ hNotAtom (heq ▸ hat))

/-- Every regular atomic sentence is atomic. -/
theorem isAtomic_of_isRegularAtom {ψ : Sentence} (h : ψ.IsRegularAtom) : ψ.IsAtomic := by
  cases ψ with
  | pred _ _ _ => trivial
  | eq _ _ => trivial
  | _ => exact False.elim h

/-- Every predicate or equality sentence is atomic. -/
theorem isAtomic_of_isPredOrEq {ψ : Sentence} (h : IsPredOrEq ψ) : ψ.IsAtomic := by
  cases ψ with
  | pred _ _ _ => trivial
  | eq _ _ => trivial
  | _ => exact False.elim h

/-! ### Generic height-preserving inversion engines for `Γ` and `Π` -/

/-- Generic height-preserving inversion engine for a non-atomic, non-universal formula `φ`
in `Γ`. -/
private theorem invGamma_engine_hp {v : KleeneVariant} (φ : Sentence)
    (hNotAtom : ¬ φ.IsAtomic) (hNotAll : ∀ ψ, φ ≠ .all ψ)
    (addΓ addΔ addΛ addΘ : Multiset Sentence)
    (hNeg : ∀ {m Γ Δ Λ Θ ψ}, φ = .neg ψ →
      DerivableH v m ⟨Γ, Δ, Λ, ψ ::ₘ Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hAnd : ∀ {m Γ Δ Λ Θ ψ₁ ψ₂}, φ = .and ψ₁ ψ₂ →
      DerivableH v m ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hImpS : ∀ {m Γ Δ Λ Θ ψ₁ ψ₂}, v = .strong → φ = .imp ψ₁ ψ₂ →
      DerivableH v m ⟨Γ, Δ, Λ, ψ₁ ::ₘ Θ⟩ → DerivableH v m ⟨ψ₂ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hImpW : ∀ {m Γ Δ Λ Θ ψ₁ ψ₂}, v = .weak → φ = .imp ψ₁ ψ₂ →
      DerivableH v m ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ, Λ, Θ⟩ →
      DerivableH v m ⟨Γ, Δ, Λ, ψ₁ ::ₘ ψ₂ ::ₘ Θ⟩ →
      DerivableH v m ⟨ψ₂ ::ₘ Γ, Δ, Λ, ψ₁ ::ₘ Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ →
        DerivableH v n ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨φ ::ₘ Γ', Δ', Λ', Θ'⟩ →
          DerivableH v m ⟨addΓ + Γ', addΔ + Δ', addΛ + Λ', addΘ + Θ'⟩ :=
        fun hm d ↦ ih _ hm d rfl
      have hmem : ∀ {ψ}, ψ ∈ φ ::ₘ Γ → ψ.IsAtomic → ψ ∈ addΓ + Γ := fun hψ hat ↦
        Multiset.mem_add.mpr (Or.inr (not_mem_of_not_atomic hNotAtom hat hψ))
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact .ax (Or.inl ⟨ψ, hat, hmem h1 hat, Multiset.mem_add.mpr (Or.inr h2)⟩)
          · exact .ax (Or.inr (Or.inl ⟨ψ, hat, hmem h1 hat, Multiset.mem_add.mpr (Or.inr h2)⟩))
          · exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr h2)⟩)))
          · exact .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe, fun t ht ↦ hmem (hall t ht) trivial,
              Multiset.mem_add.mpr (Or.inr h1), Multiset.mem_add.mpr (Or.inr h2)⟩)))
      | @negGamma m _ Δ₀ Λ₀ Θ₀ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΓ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hNeg heq.symm d
          · have r := recCall (by omega) d
            simp only [Multiset.add_cons] at r ⊢; exact .negGamma r
      | @negDelta m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .negDelta r
      | @negPi m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .negPi r
      | @negSigma m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r ⊢; exact .negSigma r
      | @andGamma m _ Δ₀ Λ₀ Θ₀ ψ₁ ψ₂ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΓ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hAnd heq.symm d
          · have r := recCall (by omega) (rot3GammaInv_hp d)
            simp only [Multiset.add_cons] at r ⊢; exact .andGamma r
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .andDelta r₁ r₂
      | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .andPiStrong hv r
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .andSigmaStrong hv r₁ r₂
      | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          have r₃ := recCall (by omega) d₃
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .andPiWeak hv r₁ r₂ r₃
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (swapGamma_hp d₂)
          have r₃ := recCall (by omega) (swapGamma_hp d₃)
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .andSigmaWeak hv r₁ r₂ r₃
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r ⊢; exact .impSigma r
      | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .impPi r₁ r₂
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .impDeltaStrong hv r
      | @impGammaStrong m _ Δ₀ Λ₀ Θ₀ ψ₁ ψ₂ hv d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΓ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hImpS hv heq.symm d₁ d₂
          · have r₁ := recCall (by omega) d₁
            have r₂ := recCall (by omega) (swapGamma_hp d₂)
            simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .impGammaStrong hv r₁ r₂
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          have r₃ := recCall (by omega) d₃
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .impDeltaWeak hv r₁ r₂ r₃
      | @impGammaWeak m _ Δ₀ Λ₀ Θ₀ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Δ₀; subst Λ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΓ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hImpW hv heq.symm d₁ d₂ d₃
          · have r₁ := recCall (by omega) (rot3GammaInv_hp d₁)
            have r₂ := recCall (by omega) d₂
            have r₃ := recCall (by omega) (swapGamma_hp d₃)
            simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .impGammaWeak hv r₁ r₂ r₃
      | @allDelta m _ Δ₀ _ _ ψ a hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + (.all ψ ::ₘ Δ₀)) (addΛ + Λ) (addΘ + Θ)).params
          have r := recCall (by omega) (swapGamma_hp (rename_allDelta_hp a' hfr d))
          simp only [Multiset.add_cons] at r ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .allDelta hfr' r
      | @allSigma m _ _ _ Θ₀ ψ a hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + (.all ψ ::ₘ Θ₀))).params
          have r := recCall (by omega) (swapGamma_hp (rename_allSigma_hp a' hfr d))
          simp only [Multiset.add_cons] at r ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .allSigma hfr' r
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have hAll' : .all ψ ∈ Γ :=
            (Multiset.mem_cons.mp hAll).resolve_left (fun heq ↦ hNotAll ψ heq.symm)
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r
          exact .allGamma (hmem hEb trivial) (Multiset.mem_add.mpr (Or.inr hAll')) r
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .allPi (hmem hEb trivial) (Multiset.mem_add.mpr (Or.inr hAll)) r
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r
          exact .existsGamma hR (hmem hA (isAtomic_of_isRegularAtom hR)) ht r
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r
          exact .existsSigma hR (Multiset.mem_add.mpr (Or.inr hA)) ht r
      | @existsPi m _ _ _ _ A hR hE d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r ⊢
          exact .existsPi hR (fun t ht ↦ hmem (hE t ht) trivial) r
      | @existsDelta m _ _ _ _ A hR hE d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢
          exact .existsDelta hR (fun t ht ↦ hmem (hE t ht) trivial) r
      | @eTr1 m _ _ _ _ t d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r ⊢; exact .eTr1 r
      | @eTr2 m _ _ _ _ t d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .eTr2 r
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          have r₃ := recCall (by omega) (swapGamma_hp d₃)
          simp only [Multiset.add_cons] at r₁ r₂ r₃; exact .idSubst hA r₁ r₂ r₃
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r; exact .idRefl (hmem hEt trivial) r
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + Θ)).params
          have r := recCall (by omega) (swapGamma_hp (rename_eIota_hp a' hEd hfr d))
          simp only [Multiset.add_cons] at r
          exact .eIota (hmem hEd trivial) (Bisequent.fresh_iff_not_mem_params.mpr ha') r
      | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB
          have r := recCall (by omega) (swapGamma_hp d)
          simp only [Multiset.add_cons] at r
          exact .ddGamma1 (hmem hEq trivial) (hmem hEc trivial) r
      | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .ddPi1 (Multiset.mem_add.mpr (Or.inr hEq)) (hmem hEc trivial) r
      | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (swapGamma_hp d₂)
          simp only [Multiset.add_cons] at r₁ r₂
          exact .ddGamma2 (hmem hEq trivial) (hmem hEb trivial) (hmem hEc trivial) r₁ r₂
      | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂
          exact .ddPi2 (Multiset.mem_add.mpr (Or.inr hEq)) (hmem hEb trivial)
            (hmem hEc trivial) r₁ r₂
      | @ddSigma m _ _ _ Θ₀ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ)
              (addΘ + (.eq (.param c) (.iota ψ) ::ₘ Θ₀))).params
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (rot3GammaInv_hp (rename_ddSigma_hp a' hfr d₂))
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .ddSigma (hmem hEc trivial) hfr' r₁ r₂
      | @ddDelta m _ Δ₀ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + (.eq (.param c) (.iota ψ) ::ₘ Δ₀))
              (addΛ + Λ) (addΘ + Θ)).params
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (swapGamma_hp (rename_ddDelta_hp a' hfr d₂))
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .ddDelta (hmem hEc trivial) hfr' r₁ r₂

/-- Generic height-preserving inversion engine for a non-atomic, non-universal formula `φ`
in `Π`. -/
private theorem invPi_engine_hp {v : KleeneVariant} (φ : Sentence)
    (hNotAtom : ¬ φ.IsAtomic) (hNotAll : ∀ ψ, φ ≠ .all ψ)
    (addΓ addΔ addΛ addΘ : Multiset Sentence)
    (hNeg : ∀ {m Γ Δ Λ Θ ψ}, φ = .neg ψ →
      DerivableH v m ⟨Γ, ψ ::ₘ Δ, Λ, Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hAndS : ∀ {m Γ Δ Λ Θ ψ₁ ψ₂}, v = .strong → φ = .and ψ₁ ψ₂ →
      DerivableH v m ⟨Γ, Δ, ψ₁ ::ₘ ψ₂ ::ₘ Λ, Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hAndW : ∀ {m Γ Δ Λ Θ ψ₁ ψ₂}, v = .weak → φ = .and ψ₁ ψ₂ →
      DerivableH v m ⟨Γ, Δ, ψ₁ ::ₘ ψ₂ ::ₘ Λ, Θ⟩ →
      DerivableH v m ⟨Γ, ψ₁ ::ₘ Δ, ψ₁ ::ₘ Λ, Θ⟩ →
      DerivableH v m ⟨Γ, ψ₂ ::ₘ Δ, ψ₂ ::ₘ Λ, Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩)
    (hImp : ∀ {m Γ Δ Λ Θ ψ₁ ψ₂}, φ = .imp ψ₁ ψ₂ →
      DerivableH v m ⟨Γ, ψ₁ ::ₘ Δ, Λ, Θ⟩ → DerivableH v m ⟨Γ, Δ, ψ₂ ::ₘ Λ, Θ⟩ →
      DerivableH v (m + 1) ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩) :
    ∀ {n : ℕ} {B : Bisequent}, DerivableH v n B →
      ∀ {Γ Δ Λ Θ}, B = ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ →
        DerivableH v n ⟨addΓ + Γ, addΔ + Δ, addΛ + Λ, addΘ + Θ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h Γ Δ Λ Θ hB
      have recCall : ∀ {m Γ' Δ' Λ' Θ'}, m < n →
          DerivableH v m ⟨Γ', Δ', φ ::ₘ Λ', Θ'⟩ →
          DerivableH v m ⟨addΓ + Γ', addΔ + Δ', addΛ + Λ', addΘ + Θ'⟩ :=
        fun hm d ↦ ih _ hm d rfl
      cases h with
      | ax hax =>
          subst hB
          rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
              ⟨ψ, hpe, hall, h1, h2⟩
          · exact .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr h2)⟩)
          · exact .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr h2)⟩))
          · exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat,
              Multiset.mem_add.mpr (Or.inr (not_mem_of_not_atomic hNotAtom hat h1)),
              Multiset.mem_add.mpr (Or.inr h2)⟩)))
          · exact .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
              fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hall t ht)),
              Multiset.mem_add.mpr (Or.inr h1),
              Multiset.mem_add.mpr (Or.inr
                (not_mem_of_not_atomic hNotAtom (isAtomic_of_isPredOrEq hpe) h2))⟩)))
      | @negGamma m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .negGamma r
      | @negDelta m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) (swapPi_hp d)
          simp only [Multiset.add_cons] at r ⊢; exact .negDelta r
      | @negPi m Γ₀ Δ₀ _ Θ₀ ψ d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΛ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hNeg heq.symm d
          · have r := recCall (by omega) d
            simp only [Multiset.add_cons] at r ⊢; exact .negPi r
      | @negSigma m _ _ _ _ ψ d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .negSigma r
      | @andGamma m _ _ _ _ ψ₁ ψ₂ d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .andGamma r
      | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .andDelta r₁ r₂
      | @andPiStrong m Γ₀ Δ₀ _ Θ₀ ψ₁ ψ₂ hv d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΛ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hAndS hv heq.symm d
          · have r := recCall (by omega) (rot3PiInv_hp d)
            simp only [Multiset.add_cons] at r ⊢; exact .andPiStrong hv r
      | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .andSigmaStrong hv r₁ r₂
      | @andPiWeak m Γ₀ Δ₀ _ Θ₀ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΛ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hAndW hv heq.symm d₁ d₂ d₃
          · have r₁ := recCall (by omega) (rot3PiInv_hp d₁)
            have r₂ := recCall (by omega) (swapPi_hp d₂)
            have r₃ := recCall (by omega) (swapPi_hp d₃)
            simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .andPiWeak hv r₁ r₂ r₃
      | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          have r₃ := recCall (by omega) d₃
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .andSigmaWeak hv r₁ r₂ r₃
      | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .impSigma r
      | @impPi m Γ₀ Δ₀ _ Θ₀ ψ₁ ψ₂ d₁ d₂ =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΛ with ⟨heq, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact hImp heq.symm d₁ d₂
          · have r₁ := recCall (by omega) d₁
            have r₂ := recCall (by omega) (swapPi_hp d₂)
            simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .impPi r₁ r₂
      | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
          cases hB
          have r := recCall (by omega) (swapPi_hp d)
          simp only [Multiset.add_cons] at r ⊢; exact .impDeltaStrong hv r
      | @impGammaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂ ⊢; exact .impGammaStrong hv r₁ r₂
      | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) (swapPi_hp d₁)
          have r₂ := recCall (by omega) (swapPi_hp d₂)
          have r₃ := recCall (by omega) (swapPi_hp d₃)
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .impDeltaWeak hv r₁ r₂ r₃
      | @impGammaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          have r₃ := recCall (by omega) d₃
          simp only [Multiset.add_cons] at r₁ r₂ r₃ ⊢; exact .impGammaWeak hv r₁ r₂ r₃
      | @allDelta m _ Δ₀ _ _ ψ a hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + (.all ψ ::ₘ Δ₀)) (addΛ + Λ) (addΘ + Θ)).params
          have r := recCall (by omega) (rename_allDelta_hp a' hfr d)
          simp only [Multiset.add_cons] at r ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .allDelta hfr' r
      | @allSigma m _ _ _ Θ₀ ψ a hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + (.all ψ ::ₘ Θ₀))).params
          have r := recCall (by omega) (rename_allSigma_hp a' hfr d)
          simp only [Multiset.add_cons] at r ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .allSigma hfr' r
      | @allGamma m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .allGamma (Multiset.mem_add.mpr (Or.inr hEb))
            (Multiset.mem_add.mpr (Or.inr hAll)) r
      | @allPi m _ _ _ _ ψ b hEb hAll d =>
          cases hB
          have hAll' : .all ψ ∈ Λ :=
            (Multiset.mem_cons.mp hAll).resolve_left (fun heq ↦ hNotAll ψ heq.symm)
          have r := recCall (by omega) (swapPi_hp d)
          simp only [Multiset.add_cons] at r
          exact .allPi (Multiset.mem_add.mpr (Or.inr hEb))
            (Multiset.mem_add.mpr (Or.inr hAll')) r
      | @existsGamma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .existsGamma hR (Multiset.mem_add.mpr (Or.inr hA)) ht r
      | @existsSigma m _ _ _ _ A t hR hA ht d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .existsSigma hR (Multiset.mem_add.mpr (Or.inr hA)) ht r
      | @existsPi m Γ₀ Δ₀ _ Θ₀ A hR hE d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΛ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · exact False.elim (hNotAtom (heq ▸ isAtomic_of_isRegularAtom hR))
          · have r := recCall (by omega) d
            simp only [Multiset.add_cons] at r ⊢
            exact .existsPi hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht))) r
      | @existsDelta m _ _ _ _ A hR hE d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢
          exact .existsDelta hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht))) r
      | @eTr1 m Γ₀ Δ₀ _ Θ₀ t d =>
          injection hB with hΓ hΔ hΛ hΘ; subst Γ₀; subst Δ₀; subst Θ₀
          rcases multiset_cons_eq_cons_iff hΛ with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
          · exact False.elim (hNotAtom (heq ▸ trivial))
          · have r := recCall (by omega) d
            simp only [Multiset.add_cons] at r ⊢; exact .eTr1 r
      | @eTr2 m _ _ _ _ t d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r ⊢; exact .eTr2 r
      | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          have r₃ := recCall (by omega) d₃
          simp only [Multiset.add_cons] at r₁ r₂ r₃; exact .idSubst hA r₁ r₂ r₃
      | @idRefl m _ _ _ _ t hEt d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .idRefl (Multiset.mem_add.mpr (Or.inr hEt)) r
      | @eIota m _ _ _ _ ψ a hEd hfr d =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ) (addΘ + Θ)).params
          have r := recCall (by omega) (rename_eIota_hp a' hEd hfr d)
          simp only [Multiset.add_cons] at r
          exact .eIota (Multiset.mem_add.mpr (Or.inr hEd))
            (Bisequent.fresh_iff_not_mem_params.mpr ha') r
      | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB
          have r := recCall (by omega) d
          simp only [Multiset.add_cons] at r
          exact .ddGamma1 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEc)) r
      | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
          cases hB
          have hEq' : .eq (.param c) (.iota ψ) ∈ Λ := not_mem_of_not_atomic hNotAtom trivial hEq
          have r := recCall (by omega) (swapPi_hp d)
          simp only [Multiset.add_cons] at r
          exact .ddPi1 (Multiset.mem_add.mpr (Or.inr hEq'))
            (Multiset.mem_add.mpr (Or.inr hEc)) r
      | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) d₂
          simp only [Multiset.add_cons] at r₁ r₂
          exact .ddGamma2 (Multiset.mem_add.mpr (Or.inr hEq))
            (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc)) r₁ r₂
      | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
          cases hB
          have hEq' : .eq (.param c) (.iota ψ) ∈ Λ := not_mem_of_not_atomic hNotAtom trivial hEq
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (swapPi_hp d₂)
          simp only [Multiset.add_cons] at r₁ r₂
          exact .ddPi2 (Multiset.mem_add.mpr (Or.inr hEq'))
            (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc)) r₁ r₂
      | @ddSigma m _ _ _ Θ₀ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + Δ) (addΛ + Λ)
              (addΘ + (.eq (.param c) (.iota ψ) ::ₘ Θ₀))).params
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (rename_ddSigma_hp a' hfr d₂)
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .ddSigma (Multiset.mem_add.mpr (Or.inr hEc)) hfr' r₁ r₂
      | @ddDelta m _ Δ₀ _ _ ψ a c hEc hfr d₁ d₂ =>
          cases hB
          obtain ⟨a', ha'⟩ := exists_fresh_param
            (Bisequent.mk (addΓ + Γ) (addΔ + (.eq (.param c) (.iota ψ) ::ₘ Δ₀))
              (addΛ + Λ) (addΘ + Θ)).params
          have r₁ := recCall (by omega) d₁
          have r₂ := recCall (by omega) (swapPi_hp (rename_ddDelta_hp a' hfr d₂))
          simp only [Multiset.add_cons] at r₁ r₂ ⊢
          have hfr' := Bisequent.fresh_iff_not_mem_params.mpr ha'
          rw [Multiset.add_cons] at hfr'
          exact .ddDelta (Multiset.mem_add.mpr (Or.inr hEc)) hfr' r₁ r₂

/-! ### Height-preserving invertibility for `Γ` and `Π` rules -/

/-- Height-preserving invertibility of `(¬ ⇒ |)`. -/
theorem inv_negGamma_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : DerivableH v n ⟨.neg φ ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ := by
  have r := invGamma_engine_hp (.neg φ) (by simp) (by intro _ hc; cases hc)
    0 0 0 (φ ::ₘ 0)
    (fun heq d ↦ by
      cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d.mono (Nat.le_succ _))
    (fun heq _ ↦ by cases heq) (fun _ heq _ _ ↦ by cases heq) (fun _ heq _ _ _ ↦ by cases heq)
    h rfl
  simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(| ¬ ⇒)`. -/
theorem inv_negPi_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : DerivableH v n ⟨Γ, Δ, .neg φ ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ := by
  have r := invPi_engine_hp (.neg φ) (by simp) (by intro _ hc; cases hc)
    0 (φ ::ₘ 0) 0 0
    (fun heq d ↦ by
      cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d.mono (Nat.le_succ _))
    (fun _ heq _ ↦ by cases heq) (fun _ heq _ _ _ ↦ by cases heq) (fun heq _ _ ↦ by cases heq)
    h rfl
  simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(∧ ⇒ |)`. -/
theorem inv_andGamma_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence}
    {φ ψ : Sentence} (h : DerivableH v n ⟨.and φ ψ ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ := by
  have r := invGamma_engine_hp (.and φ ψ) (by simp) (by intro _ hc; cases hc)
    (φ ::ₘ ψ ::ₘ 0) 0 0 0
    (fun heq _ ↦ by cases heq)
    (fun heq d ↦ by
      cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d.mono (Nat.le_succ _))
    (fun _ heq _ _ ↦ by cases heq) (fun _ heq _ _ _ ↦ by cases heq)
    h rfl
  simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(| ∧ ⇒)` in strong Kleene (`K₃`). -/
theorem inv_andPiStrong_hp {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : DerivableH .strong n ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩) :
    DerivableH .strong n ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩ := by
  have r := invPi_engine_hp (.and φ ψ) (by simp) (by intro _ hc; cases hc)
    0 0 (φ ::ₘ ψ ::ₘ 0) 0
    (fun heq _ ↦ by cases heq)
    (fun _ heq d ↦ by
      cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d.mono (Nat.le_succ _))
    (fun hv _ _ _ _ ↦ by cases hv) (fun heq _ _ ↦ by cases heq)
    h rfl
  simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(| ∧ ⇒)` in weak Kleene (`K₃^w`). -/
theorem inv_andPiWeak_hp {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : DerivableH .weak n ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩) :
    DerivableH .weak n ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩ ∧
    DerivableH .weak n ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ ∧
    DerivableH .weak n ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · have r := invPi_engine_hp (.and φ ψ) (by simp) (by intro _ hc; cases hc)
      0 0 (φ ::ₘ ψ ::ₘ 0) 0
      (fun heq _ ↦ by cases heq) (fun hv _ _ ↦ by cases hv)
      (fun _ heq d₁ _ _ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₁.mono (Nat.le_succ _))
      (fun heq _ _ ↦ by cases heq) h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r
  · have r := invPi_engine_hp (.and φ ψ) (by simp) (by intro _ hc; cases hc)
      0 (φ ::ₘ 0) (φ ::ₘ 0) 0
      (fun heq _ ↦ by cases heq) (fun hv _ _ ↦ by cases hv)
      (fun _ heq _ d₂ _ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₂.mono (Nat.le_succ _))
      (fun heq _ _ ↦ by cases heq) h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r
  · have r := invPi_engine_hp (.and φ ψ) (by simp) (by intro _ hc; cases hc)
      0 (ψ ::ₘ 0) (ψ ::ₘ 0) 0
      (fun heq _ ↦ by cases heq) (fun hv _ _ ↦ by cases hv)
      (fun _ heq _ _ d₃ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₃.mono (Nat.le_succ _))
      (fun heq _ _ ↦ by cases heq) h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(| → ⇒)`. -/
theorem inv_impPi_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence}
    {φ ψ : Sentence} (h : DerivableH v n ⟨Γ, Δ, .imp φ ψ ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ ∧ DerivableH v n ⟨Γ, Δ, ψ ::ₘ Λ, Θ⟩ := by
  refine ⟨?_, ?_⟩
  · have r := invPi_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      0 (φ ::ₘ 0) 0 0
      (fun heq _ ↦ by cases heq) (fun _ heq _ ↦ by cases heq) (fun _ heq _ _ _ ↦ by cases heq)
      (fun heq d₁ _ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₁.mono (Nat.le_succ _))
      h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r
  · have r := invPi_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      0 0 (ψ ::ₘ 0) 0
      (fun heq _ ↦ by cases heq) (fun _ heq _ ↦ by cases heq) (fun _ heq _ _ _ ↦ by cases heq)
      (fun heq _ d₂ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₂.mono (Nat.le_succ _))
      h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(→ ⇒ |)` in strong Kleene (`K₃`). -/
theorem inv_impGammaStrong_hp {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : DerivableH .strong n ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH .strong n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ ∧ DerivableH .strong n ⟨ψ ::ₘ Γ, Δ, Λ, Θ⟩ := by
  refine ⟨?_, ?_⟩
  · have r := invGamma_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      0 0 0 (φ ::ₘ 0)
      (fun heq _ ↦ by cases heq) (fun heq _ ↦ by cases heq)
      (fun _ heq d₁ _ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₁.mono (Nat.le_succ _))
      (fun hv _ _ _ _ ↦ by cases hv) h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r
  · have r := invGamma_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      (ψ ::ₘ 0) 0 0 0
      (fun heq _ ↦ by cases heq) (fun heq _ ↦ by cases heq)
      (fun _ heq _ d₂ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₂.mono (Nat.le_succ _))
      (fun hv _ _ _ _ ↦ by cases hv) h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(→ ⇒ |)` in weak Kleene (`K₃^w`). -/
theorem inv_impGammaWeak_hp {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : DerivableH .weak n ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH .weak n ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩ ∧
    DerivableH .weak n ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩ ∧
    DerivableH .weak n ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · have r := invGamma_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      (φ ::ₘ ψ ::ₘ 0) 0 0 0
      (fun heq _ ↦ by cases heq) (fun heq _ ↦ by cases heq) (fun hv _ _ _ ↦ by cases hv)
      (fun _ heq d₁ _ _ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₁.mono (Nat.le_succ _))
      h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r
  · have r := invGamma_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      0 0 0 (φ ::ₘ ψ ::ₘ 0)
      (fun heq _ ↦ by cases heq) (fun heq _ ↦ by cases heq) (fun hv _ _ _ ↦ by cases hv)
      (fun _ heq _ d₂ _ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₂.mono (Nat.le_succ _))
      h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r
  · have r := invGamma_engine_hp (.imp φ ψ) (by simp) (by intro _ hc; cases hc)
      (ψ ::ₘ 0) 0 0 (φ ::ₘ 0)
      (fun heq _ ↦ by cases heq) (fun heq _ ↦ by cases heq) (fun hv _ _ _ ↦ by cases hv)
      (fun _ heq _ _ d₃ ↦ by
        cases heq; simp only [Multiset.zero_add, Multiset.cons_add]; exact d₃.mono (Nat.le_succ _))
      h rfl
    simpa only [Multiset.zero_add, Multiset.cons_add] using r

/-- Height-preserving invertibility of `(| E ⇒)` via Lemma 8 (`(LTr)`). -/
theorem inv_existsPi_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {A : Sentence}
    (h : DerivableH v n ⟨Γ, Δ, A ::ₘ Λ, Θ⟩) : DerivableH v n ⟨A ::ₘ Γ, Δ, Λ, Θ⟩ :=
  transferLeft_hp h

/-- Height-preserving invertibility of `(E Tr₁)` via Lemma 8 (`(LTr)`). -/
theorem inv_eTr1_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {t : ClosedTerm}
    (h : DerivableH v n ⟨Γ, Δ, .existsE t ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨.existsE t ::ₘ Γ, Δ, Λ, Θ⟩ :=
  transferLeft_hp h

end Papers.arxiv_2412_01712

end
