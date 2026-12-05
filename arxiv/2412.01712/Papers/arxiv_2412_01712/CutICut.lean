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

public import Papers.arxiv_2412_01712.CutOCut
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Binary Cut Induction Step: `(I-Cut)`

This module proves the complexity-inductive step `iCut_step` for `(I-Cut)` (`main.tex:824`)
in both `K₃` and `K₃^w` for Theorem 2 (`main.tex:842-845`) of Indrzejczak and Petrukhin
(`arXiv:2412.01712`).

## Main results

- `iCut_step`: complexity-inductive step for `(I-Cut)` (`main.tex:824`).
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### `(I-Cut)` complexity-inductive step -/

/-- The seven right-succedent rules that can be principal on `φ` in `(I-Cut)`. -/
private inductive ICutPrinc (v : KleeneVariant) (n₁ : ℕ)
    (Γ₁ Δ₁ Λ₁ Θ₁ : Multiset Sentence) : Sentence → Prop
  | negSigma {m₁ : ℕ} {ψ : Sentence} : m₁ < n₁ →
      DerivableH v m₁ ⟨ψ ::ₘ Γ₁, Δ₁, Λ₁, Θ₁⟩ → ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ (.neg ψ)
  | andSigmaStrong {m₁ : ℕ} {ψ₁ ψ₂ : Sentence} : m₁ < n₁ → v = .strong →
      DerivableH v m₁ ⟨Γ₁, Δ₁, Λ₁, ψ₁ ::ₘ Θ₁⟩ →
      DerivableH v m₁ ⟨Γ₁, Δ₁, Λ₁, ψ₂ ::ₘ Θ₁⟩ → ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ (.and ψ₁ ψ₂)
  | andSigmaWeak {m₁ : ℕ} {ψ₁ ψ₂ : Sentence} : m₁ < n₁ → v = .weak →
      DerivableH v m₁ ⟨Γ₁, Δ₁, Λ₁, ψ₁ ::ₘ ψ₂ ::ₘ Θ₁⟩ →
      DerivableH v m₁ ⟨ψ₁ ::ₘ Γ₁, Δ₁, Λ₁, ψ₂ ::ₘ Θ₁⟩ →
      DerivableH v m₁ ⟨ψ₂ ::ₘ Γ₁, Δ₁, Λ₁, ψ₁ ::ₘ Θ₁⟩ →
      ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ (.and ψ₁ ψ₂)
  | impSigma {m₁ : ℕ} {ψ₁ ψ₂ : Sentence} : m₁ < n₁ →
      DerivableH v m₁ ⟨ψ₁ ::ₘ Γ₁, Δ₁, Λ₁, ψ₂ ::ₘ Θ₁⟩ → ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ (.imp ψ₁ ψ₂)
  | allSigma {m₁ a : ℕ} {ψ : Formula 1} : m₁ < n₁ →
      Bisequent.Fresh a ⟨Γ₁, Δ₁, Λ₁, .all ψ ::ₘ Θ₁⟩ →
      DerivableH v m₁ ⟨.existsE (.param a) ::ₘ Γ₁, Δ₁, Λ₁, ψ.openParam a ::ₘ Θ₁⟩ →
      ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ (.all ψ)
  | existsSigma {m₁ : ℕ} {A : Sentence} {t : ClosedTerm} : m₁ < n₁ →
      A.IsRegularAtom → t ∈ A.atomArgs →
      DerivableH v m₁ ⟨.existsE t ::ₘ Γ₁, Δ₁, Λ₁, A ::ₘ Θ₁⟩ →
      ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ A
  | ddSigma {m₁ a c : ℕ} {χ : BaseFormula 1} : m₁ < n₁ →
      .existsE (.param c) ∈ Γ₁ →
      Bisequent.Fresh a ⟨Γ₁, Δ₁, Λ₁, .eq (.param c) (.iota χ) ::ₘ Θ₁⟩ →
      DerivableH v m₁ ⟨Γ₁, Δ₁, Λ₁, (χ.openParam c).toFormula ::ₘ Θ₁⟩ →
      DerivableH v m₁ ⟨.existsE (.param a) ::ₘ (χ.openParam a).toFormula ::ₘ Γ₁,
        Δ₁, Λ₁, .eq (.param a) (.param c) ::ₘ Θ₁⟩ →
      ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ (.eq (.param c) (.iota χ))

private theorem iCut_right_step {v : KleeneVariant} {φ : Sentence}
    {n₁ n₂ : ℕ} {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    (ihC : ∀ ψ : Sentence, ψ.complexity < φ.complexity → CutAt v ψ)
    (ihH : ∀ {m₁ m₂ : ℕ} {G₁ D₁ P₁ S₁ G₂ D₂ P₂ S₂ : Multiset Sentence},
      m₁ + m₂ < n₁ + n₂ →
      DerivableH v m₁ ⟨G₁, D₁, P₁, φ ::ₘ S₁⟩ →
      DerivableH v m₂ ⟨G₂, D₂, φ ::ₘ P₂, S₂⟩ →
      Derivable v ⟨G₁ + G₂, D₁ + D₂, P₁ + P₂, S₁ + S₂⟩)
    (h₁ : DerivableH v n₁ ⟨Γ₁, Δ₁, Λ₁, φ ::ₘ Θ₁⟩)
    (hp₁ : ICutPrinc v n₁ Γ₁ Δ₁ Λ₁ Θ₁ φ)
    (h₂ : DerivableH v n₂ ⟨Γ₂, Δ₂, φ ::ₘ Λ₂, Θ₂⟩) :
    Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
  have hnotE : ∀ t : ClosedTerm, φ ≠ .existsE t := by
    cases hp₁ with
    | existsSigma _ hR _ _ => intro _ hc; subst hc; exact hR
    | _ => intro _ hc; cases hc
  generalize hB : (⟨Γ₂, Δ₂, φ ::ₘ Λ₂, Θ₂⟩ : Bisequent) = B at h₂
  cases h₂ with
  | ax hax =>
      subst hB
      rcases hax with ⟨ψ, hat, hG, hS⟩ | ⟨ψ, hat, hG, hD⟩ |
          ⟨ψ, hat, hP, hS⟩ | ⟨ψ, hpe, hEs, hD, hP⟩
      · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr hG),
          Multiset.mem_add.mpr (Or.inr hS)⟩)⟩
      · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr hG),
          Multiset.mem_add.mpr (Or.inr hD)⟩))⟩
      · rcases Multiset.mem_cons.mp hP with rfl | hP'
        · obtain ⟨Θ₂', rfl⟩ := Multiset.exists_cons_of_mem hS
          exact Derivable.weaken ⟨n₁, h₁⟩ ⟨Multiset.le_add_right _ _, Multiset.le_add_right _ _,
            Multiset.le_add_right _ _,
            by rw [Multiset.add_cons]; exact Multiset.cons_le_cons _ (Multiset.le_add_right _ _)⟩
        · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr hP'),
            Multiset.mem_add.mpr (Or.inr hS)⟩)))⟩
      · rcases Multiset.mem_cons.mp hP with rfl | hP'
        · obtain ⟨Δ₂', rfl⟩ := Multiset.exists_cons_of_mem hD
          rcases isPredOrEq_iff_regular_or_dd hpe with hR | ⟨c, χ, rfl⟩
          · rw [Multiset.add_cons]
            refine derivable_existsDelta hR
              (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hEs t ht))) ?_
            exact Derivable.weaken ⟨n₁, h₁⟩ ⟨Multiset.le_add_right _ _,
              Multiset.le_add_right _ _, Multiset.le_add_right _ _,
              Multiset.cons_le_cons _ (Multiset.le_add_right _ _)⟩
          · have hEd : .existsE (.iota χ) ∈ Γ₂ := hEs (.iota χ) (by simp)
            rw [Multiset.add_cons]
            refine dd_rightE_admissible (Multiset.mem_add.mpr (Or.inr hEd)) ?_
            exact Derivable.weaken ⟨n₁, h₁⟩ ⟨Multiset.le_add_right _ _,
              Multiset.le_add_right _ _, Multiset.le_add_right _ _,
              Multiset.cons_le_cons _ (Multiset.le_add_right _ _)⟩
        · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
            fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hEs t ht)),
            Multiset.mem_add.mpr (Or.inr hD), Multiset.mem_add.mpr (Or.inr hP')⟩)))⟩
  | @negGamma m₂ G' D' P' S' ψ d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_negGamma (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @negDelta m₂ G' D' P' S' ψ d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_negDelta
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d))
  | @negPi m₂ G' D' P' S' ψ d =>
      injection hB with hG hD hP hS; subst hG hD hS
      rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · cases hp₁ with
        | negSigma _ d₁ =>
            have hcut := (ihC ψ (by simp)).1 ⟨m₂, d⟩ ⟨_, d₁⟩
            simpa only [add_comm] using hcut
        | existsSigma _ hR _ _ => exact False.elim hR
      · rw [Multiset.add_cons]
        exact derivable_negPi (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @negSigma m₂ G' D' P' S' ψ d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_negSigma (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @andGamma m₂ G' D' P' S' ψ₁ ψ₂ d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_andGamma (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @andDelta m₂ G' D' P' S' ψ₁ ψ₂ d₁ d₂ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_andDelta (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
  | @andPiStrong m₂ G' D' P' S' ψ₁ ψ₂ hv d =>
      injection hB with hG hD hP hS; subst hv hG hD hS
      rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · cases hp₁ with
        | andSigmaStrong _ _ d₁₁ d₁₂ =>
            have c₁ := (ihC ψ₁ (by simp; omega)).2.1 ⟨_, d₁₁⟩ ⟨m₂, d⟩
            have c₁' : Derivable .strong ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, ψ₂ ::ₘ (Λ₁ + Λ₂), Θ₁ + Θ₂⟩ := by
              simpa [Multiset.add_cons] using c₁
            have c₂ := (ihC ψ₂ (by simp; omega)).2.1 ⟨_, d₁₂⟩ c₁'
            have c₂' : Derivable .strong
                ⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂, Λ₁ + Λ₁ + Λ₂, Θ₁ + Θ₁ + Θ₂⟩ := by
              simpa [add_assoc] using c₂
            exact contr_bisequent_add c₂'
        | andSigmaWeak _ hv' _ _ _ => cases hv'
        | existsSigma _ hR _ _ => exact False.elim hR
      · rw [Multiset.add_cons]
        exact derivable_andPiStrong
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (rot3PiInv_hp d))
  | @andSigmaStrong m₂ G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ =>
      injection hB with hG hD hP hS; subst hv hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_andSigmaStrong (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
  | @andPiWeak m₂ G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
      injection hB with hG hD hP hS; subst hv hG hD hS
      rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · cases hp₁ with
        | andSigmaStrong _ hv' _ _ => cases hv'
        | existsSigma _ hR _ _ => exact False.elim hR
        | andSigmaWeak _ _ h₁₁ h₁₂ h₁₃ =>
            have hlt₁ : ψ₁.complexity < (Formula.and ψ₁ ψ₂).complexity := by simp; omega
            have hlt₂ : ψ₂.complexity < (Formula.and ψ₁ ψ₂).complexity := by simp; omega
            have c₁ := (ihC ψ₂ hlt₂).2.2.2 ⟨_, h₁₃⟩ ⟨_, swapSigma_hp h₁₁⟩ ⟨m₂, d₃⟩
            have c₁' : Derivable .weak ⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂, Λ₁ + Λ₁ + Λ₂,
                ψ₁ ::ₘ ψ₁ ::ₘ (Θ₁ + Θ₁ + Θ₂)⟩ := by
              simpa [Multiset.cons_add, Multiset.add_cons, add_assoc] using c₁
            have r₁ : Derivable .weak ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, ψ₁ ::ₘ (Θ₁ + Θ₂)⟩ := by
              have hcs : Derivable .weak ⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂, Λ₁ + Λ₁ + Λ₂,
                  Θ₁ + Θ₁ + (ψ₁ ::ₘ Θ₂)⟩ := by
                simpa only [Multiset.add_cons] using contrSigma c₁'
              simpa only [Multiset.add_cons] using contr_bisequent_add hcs
            have s₂_raw := (ihC ψ₁ hlt₁).2.1 r₁ ⟨m₂, d₁⟩
            have s₂ : Derivable .weak ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, ψ₂ ::ₘ (Λ₁ + Λ₂), Θ₁ + Θ₂⟩ := by
              have h' : Derivable .weak ⟨Γ₂ + Γ₂ + Γ₁, Δ₂ + Δ₂ + Δ₁,
                  Λ₂ + Λ₂ + (ψ₂ ::ₘ Λ₁), Θ₂ + Θ₂ + Θ₁⟩ := by
                have hG' : Γ₁ + Γ₂ + Γ₂ = Γ₂ + Γ₂ + Γ₁ := by ac_rfl
                have hD' : Δ₁ + Δ₂ + Δ₂ = Δ₂ + Δ₂ + Δ₁ := by ac_rfl
                have hP' : Λ₁ + Λ₂ + (ψ₂ ::ₘ Λ₂) = Λ₂ + Λ₂ + (ψ₂ ::ₘ Λ₁) := by
                  rw [Multiset.add_cons, Multiset.add_cons]; congr 1; ac_rfl
                have hS' : Θ₁ + Θ₂ + Θ₂ = Θ₂ + Θ₂ + Θ₁ := by ac_rfl
                rwa [hG', hD', hP', hS'] at s₂_raw
              have h'' := contr_bisequent_add h'
              have hG' : Γ₂ + Γ₁ = Γ₁ + Γ₂ := add_comm _ _
              have hD' : Δ₂ + Δ₁ = Δ₁ + Δ₂ := add_comm _ _
              have hP' : Λ₂ + (ψ₂ ::ₘ Λ₁) = ψ₂ ::ₘ (Λ₁ + Λ₂) := by
                rw [Multiset.add_cons, add_comm]
              have hS' : Θ₂ + Θ₁ = Θ₁ + Θ₂ := add_comm _ _
              rwa [hG', hD', hP', hS'] at h''
            have r₂_raw := (ihC ψ₂ hlt₂).2.1 ⟨_, h₁₂⟩ s₂
            have r₂ : Derivable .weak ⟨ψ₁ ::ₘ (Γ₁ + Γ₂), Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
              have h' : Derivable .weak ⟨Γ₁ + Γ₁ + (ψ₁ ::ₘ Γ₂), Δ₁ + Δ₁ + Δ₂,
                  Λ₁ + Λ₁ + Λ₂, Θ₁ + Θ₁ + Θ₂⟩ := by
                have hG' : (ψ₁ ::ₘ Γ₁) + (Γ₁ + Γ₂) = Γ₁ + Γ₁ + (ψ₁ ::ₘ Γ₂) := by
                  rw [Multiset.cons_add, Multiset.add_cons]; congr 1; ac_rfl
                have hD' : Δ₁ + (Δ₁ + Δ₂) = Δ₁ + Δ₁ + Δ₂ := by ac_rfl
                have hP' : Λ₁ + (Λ₁ + Λ₂) = Λ₁ + Λ₁ + Λ₂ := by ac_rfl
                have hS' : Θ₁ + (Θ₁ + Θ₂) = Θ₁ + Θ₁ + Θ₂ := by ac_rfl
                rwa [hG', hD', hP', hS'] at r₂_raw
              simpa only [Multiset.add_cons] using contr_bisequent_add h'
            have fin := (ihC ψ₁ hlt₁).2.2.2 r₂ r₁ ⟨m₂, d₂⟩
            have fin' : Derivable .weak ⟨Γ₁ + Γ₁ + (Γ₂ + Γ₂ + Γ₂), Δ₁ + Δ₁ + (Δ₂ + Δ₂ + Δ₂),
                Λ₁ + Λ₁ + (Λ₂ + Λ₂ + Λ₂), Θ₁ + Θ₁ + (Θ₂ + Θ₂ + Θ₂)⟩ := by
              have hG' : Γ₁ + Γ₂ + (Γ₁ + Γ₂) + Γ₂ = Γ₁ + Γ₁ + (Γ₂ + Γ₂ + Γ₂) := by ac_rfl
              have hD' : Δ₁ + Δ₂ + (Δ₁ + Δ₂) + Δ₂ = Δ₁ + Δ₁ + (Δ₂ + Δ₂ + Δ₂) := by ac_rfl
              have hP' : Λ₁ + Λ₂ + (Λ₁ + Λ₂) + Λ₂ = Λ₁ + Λ₁ + (Λ₂ + Λ₂ + Λ₂) := by ac_rfl
              have hS' : Θ₁ + Θ₂ + (Θ₁ + Θ₂) + Θ₂ = Θ₁ + Θ₁ + (Θ₂ + Θ₂ + Θ₂) := by ac_rfl
              rwa [hG', hD', hP', hS'] at fin
            have fin₁ := contr_bisequent_add fin'
            have fin₁' : Derivable .weak ⟨Γ₂ + Γ₂ + (Γ₁ + Γ₂), Δ₂ + Δ₂ + (Δ₁ + Δ₂),
                Λ₂ + Λ₂ + (Λ₁ + Λ₂), Θ₂ + Θ₂ + (Θ₁ + Θ₂)⟩ := by
              have hG' : Γ₁ + (Γ₂ + Γ₂ + Γ₂) = Γ₂ + Γ₂ + (Γ₁ + Γ₂) := by ac_rfl
              have hD' : Δ₁ + (Δ₂ + Δ₂ + Δ₂) = Δ₂ + Δ₂ + (Δ₁ + Δ₂) := by ac_rfl
              have hP' : Λ₁ + (Λ₂ + Λ₂ + Λ₂) = Λ₂ + Λ₂ + (Λ₁ + Λ₂) := by ac_rfl
              have hS' : Θ₁ + (Θ₂ + Θ₂ + Θ₂) = Θ₂ + Θ₂ + (Θ₁ + Θ₂) := by ac_rfl
              rwa [hG', hD', hP', hS'] at fin₁
            have fin₂ := contr_bisequent_add fin₁'
            have fin₂' : Derivable .weak ⟨Γ₂ + Γ₂ + Γ₁, Δ₂ + Δ₂ + Δ₁,
                Λ₂ + Λ₂ + Λ₁, Θ₂ + Θ₂ + Θ₁⟩ := by
              have hG' : Γ₂ + (Γ₁ + Γ₂) = Γ₂ + Γ₂ + Γ₁ := by ac_rfl
              have hD' : Δ₂ + (Δ₁ + Δ₂) = Δ₂ + Δ₂ + Δ₁ := by ac_rfl
              have hP' : Λ₂ + (Λ₁ + Λ₂) = Λ₂ + Λ₂ + Λ₁ := by ac_rfl
              have hS' : Θ₂ + (Θ₁ + Θ₂) = Θ₂ + Θ₂ + Θ₁ := by ac_rfl
              rwa [hG', hD', hP', hS'] at fin₂
            simpa only [add_comm] using contr_bisequent_add fin₂'
      · rw [Multiset.add_cons]
        exact derivable_andPiWeak
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (rot3PiInv_hp d₁))
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₂))
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₃))
  | @andSigmaWeak m₂ G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
      injection hB with hG hD hP hS; subst hv hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_andSigmaWeak (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₃)
  | @impSigma m₂ G' D' P' S' ψ₁ ψ₂ d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_impSigma (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @impPi m₂ G' D' P' S' ψ₁ ψ₂ d₁ d₂ =>
      injection hB with hG hD hP hS; subst hG hD hS
      rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · cases hp₁ with
        | impSigma _ d₁' =>
            have c₁ := (ihC ψ₁ (by simp; omega)).1 ⟨m₂, d₁⟩ ⟨_, d₁'⟩
            have c₁' : Derivable v ⟨Γ₂ + Γ₁, Δ₂ + Δ₁, Λ₂ + Λ₁, ψ₂ ::ₘ (Θ₂ + Θ₁)⟩ := by
              simpa [Multiset.add_cons] using c₁
            have c₂ := (ihC ψ₂ (by simp; omega)).2.1 c₁' ⟨m₂, d₂⟩
            have c₂' : Derivable v ⟨Γ₂ + Γ₂ + Γ₁, Δ₂ + Δ₂ + Δ₁, Λ₂ + Λ₂ + Λ₁, Θ₂ + Θ₂ + Θ₁⟩ := by
              have hG' : Γ₂ + Γ₁ + Γ₂ = Γ₂ + Γ₂ + Γ₁ := by ac_rfl
              have hD' : Δ₂ + Δ₁ + Δ₂ = Δ₂ + Δ₂ + Δ₁ := by ac_rfl
              have hP' : Λ₂ + Λ₁ + Λ₂ = Λ₂ + Λ₂ + Λ₁ := by ac_rfl
              have hS' : Θ₂ + Θ₁ + Θ₂ = Θ₂ + Θ₂ + Θ₁ := by ac_rfl
              rwa [hG', hD', hP', hS'] at c₂
            simpa only [add_comm] using contr_bisequent_add c₂'
        | existsSigma _ hR _ _ => exact False.elim hR
      · rw [Multiset.add_cons]
        exact derivable_impPi (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₂))
  | @impDeltaStrong m₂ G' D' P' S' ψ₁ ψ₂ hv d =>
      injection hB with hG hD hP hS; subst hv hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_impDeltaStrong
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d))
  | @impGammaStrong m₂ G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ =>
      injection hB with hG hD hP hS; subst hv hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_impGammaStrong (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
  | @impDeltaWeak m₂ G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
      injection hB with hG hD hP hS; subst hv hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_impDeltaWeak
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₁))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₂))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₃))
  | @impGammaWeak m₂ G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
      injection hB with hG hD hP hS; subst hv hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_impGammaWeak (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₃)
  | @allDelta m₂ G' D' P' S' ψ a hfr d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      obtain ⟨a', ha'⟩ := exists_fresh_param
        (Bisequent.mk (Γ₁ + Γ₂) (.all ψ ::ₘ (Δ₁ + D')) (Λ₁ + Λ₂) (Θ₁ + Θ₂)).params
      rw [Multiset.add_cons]
      exact derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha')
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (rename_allDelta_hp a' hfr d))
  | @allSigma m₂ G' D' P' S' ψ a hfr d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      obtain ⟨a', ha'⟩ := exists_fresh_param
        (Bisequent.mk (Γ₁ + Γ₂) (Δ₁ + Δ₂) (Λ₁ + Λ₂) (.all ψ ::ₘ (Θ₁ + S'))).params
      rw [Multiset.add_cons]
      exact derivable_allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha')
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (rename_allSigma_hp a' hfr d))
  | @allGamma m₂ G' D' P' S' ψ b hEb hAll d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_allGamma (Multiset.mem_add.mpr (Or.inr hEb))
        (Multiset.mem_add.mpr (Or.inr hAll))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @allPi m₂ G' D' P' S' ψ b hEb hAll d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rcases Multiset.mem_cons.mp hAll with rfl | hAll'
      · cases hp₁ with
        | allSigma _ hfr d₁ =>
            have c₁ : Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, ψ.openParam b ::ₘ (Λ₁ + Λ₂), Θ₁ + Θ₂⟩ := by
              simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d)
            have h₁b := rename_allSigma_hp b hfr d₁
            have hlt : (ψ.openParam b).complexity < (Formula.all ψ).complexity := by
              rw [Formula.complexity_openParam]; simp
            have c₂ := (ihC (ψ.openParam b) hlt).2.1 ⟨_, h₁b⟩ c₁
            have c₂' : Derivable v ⟨Γ₁ + Γ₁ + (.existsE (.param b) ::ₘ Γ₂),
                Δ₁ + Δ₁ + Δ₂, Λ₁ + Λ₁ + Λ₂, Θ₁ + Θ₁ + Θ₂⟩ := by
              have hG' : .existsE (.param b) ::ₘ Γ₁ + (Γ₁ + Γ₂) =
                  Γ₁ + Γ₁ + (.existsE (.param b) ::ₘ Γ₂) := by
                rw [Multiset.cons_add, Multiset.add_cons]; congr 1; ac_rfl
              have hD' : Δ₁ + (Δ₁ + Δ₂) = Δ₁ + Δ₁ + Δ₂ := by ac_rfl
              have hP' : Λ₁ + (Λ₁ + Λ₂) = Λ₁ + Λ₁ + Λ₂ := by ac_rfl
              have hS' : Θ₁ + (Θ₁ + Θ₂) = Θ₁ + Θ₁ + Θ₂ := by ac_rfl
              rwa [hG', hD', hP', hS'] at c₂
            have cc : Derivable v ⟨.existsE (.param b) ::ₘ (Γ₁ + Γ₂),
                Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
              simpa only [Multiset.add_cons] using contr_bisequent_add c₂'
            exact contrGamma_of_mem (Multiset.mem_add.mpr (Or.inr hEb)) cc
        | existsSigma _ hR _ _ => exact False.elim hR
      · exact derivable_allPi (Multiset.mem_add.mpr (Or.inr hEb))
          (Multiset.mem_add.mpr (Or.inr hAll'))
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d))
  | @existsGamma m₂ G' D' P' S' A t hR hA ht d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_existsGamma hR (Multiset.mem_add.mpr (Or.inr hA)) ht
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @existsSigma m₂ G' D' P' S' A t hR hA ht d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_existsSigma hR (Multiset.mem_add.mpr (Or.inr hA)) ht
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @existsPi m₂ G' D' P' S' A hR hE d =>
      injection hB with hG hD hP hS; subst hG hD hS
      rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · have h₁w : Derivable v ⟨Γ₂ + Γ₁, Δ₁, Λ₁, φ ::ₘ Θ₁⟩ :=
          Derivable.weaken ⟨n₁, h₁⟩ ⟨Multiset.le_add_left _ _, le_rfl, le_rfl, le_rfl⟩
        have hl := lCut_admissible hR
          (fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hE t ht))) h₁w ⟨m₂, d⟩
        have hl' : Derivable v ⟨Γ₂ + Γ₂ + Γ₁, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
          have hG' : Γ₂ + Γ₁ + Γ₂ = Γ₂ + Γ₂ + Γ₁ := by ac_rfl
          rwa [hG'] at hl
        have hc := contrGamma_add hl'
        have hG' : Γ₂ + Γ₁ = Γ₁ + Γ₂ := add_comm _ _
        rwa [hG'] at hc
      · rw [Multiset.add_cons]
        exact derivable_existsPi hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht)))
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @existsDelta m₂ G' D' P' S' A hR hE d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_existsDelta hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht)))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @eTr1 m₂ G' D' P' S' t d =>
      injection hB with hG hD hP hS; subst hG hD hS
      rcases multiset_cons_eq_cons_iff hP with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
      · exact False.elim (hnotE t heq)
      · rw [Multiset.add_cons]
        exact derivable_eTr1 (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @eTr2 m₂ G' D' P' S' t d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rw [Multiset.add_cons]
      exact derivable_eTr2 (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @idSubst m₂ G' D' P' S' A u w sym hA d₁ d₂ d₃ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_idSubst hA
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₃)
  | @idRefl m₂ G' D' P' S' t hEt d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_idRefl (Multiset.mem_add.mpr (Or.inr hEt))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @eIota m₂ G' D' P' S' χ a hEd hfr d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      obtain ⟨a', ha'⟩ := exists_fresh_param
        (Bisequent.mk (Γ₁ + Γ₂) (Δ₁ + Δ₂) (Λ₁ + Λ₂) (Θ₁ + Θ₂)).params
      exact derivable_eIota (Multiset.mem_add.mpr (Or.inr hEd))
        (Bisequent.fresh_iff_not_mem_params.mpr ha')
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (rename_eIota_hp a' hEd hfr d))
  | @ddGamma1 m₂ G' D' P' S' χ c hEq hEc d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_ddGamma1 (Multiset.mem_add.mpr (Or.inr hEq))
        (Multiset.mem_add.mpr (Or.inr hEc))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d)
  | @ddPi1 m₂ G' D' P' S' χ c hEq hEc d =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rcases Multiset.mem_cons.mp hEq with rfl | hEq'
      · cases hp₁ with
        | ddSigma _ _ _ d₁₁ _ =>
            have c₁ : Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂,
                (χ.openParam c).toFormula ::ₘ (Λ₁ + Λ₂), Θ₁ + Θ₂⟩ := by
              simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d)
            have c₂ := (ihC _ (formulaComplexity_openParam_lt_paramEqDD χ c c)).2.1 ⟨_, d₁₁⟩ c₁
            have c₂' : Derivable v ⟨Γ₁ + Γ₁ + Γ₂, Δ₁ + Δ₁ + Δ₂, Λ₁ + Λ₁ + Λ₂, Θ₁ + Θ₁ + Θ₂⟩ := by
              simpa [add_assoc] using c₂
            exact contr_bisequent_add c₂'
        | existsSigma _ hR _ _ => exact False.elim hR
      · exact derivable_ddPi1 (Multiset.mem_add.mpr (Or.inr hEq'))
          (Multiset.mem_add.mpr (Or.inr hEc))
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d))
  | @ddGamma2 m₂ G' D' P' S' χ b c hEq hEb hEc d₁ d₂ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inr hEq))
        (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc))
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₂)
  | @ddPi2 m₂ G' D' P' S' χ b c hEq hEb hEc d₁ d₂ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      rcases Multiset.mem_cons.mp hEq with rfl | hEq'
      · cases hp₁ with
        | ddSigma _ _ hfr _ d₁₂ =>
            have c₁ : Derivable v ⟨Γ₁ + Γ₂, (χ.openParam b).toFormula ::ₘ (Δ₁ + Δ₂),
                Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
              simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁
            have c₂ : Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂,
                .eq (.param b) (.param c) ::ₘ (Λ₁ + Λ₂), Θ₁ + Θ₂⟩ := by
              simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₂)
            have h₁b := swapGamma_hp (rename_ddSigma_hp b hfr d₁₂)
            have s₁_raw := (ihC _ (formulaComplexity_openParam_lt_paramEqDD χ b c)).1 c₁ ⟨_, h₁b⟩
            have s₁ : Derivable v ⟨.existsE (.param b) ::ₘ (Γ₁ + Γ₂), Δ₁ + Δ₂, Λ₁ + Λ₂,
                .eq (.param b) (.param c) ::ₘ (Θ₁ + Θ₂)⟩ := by
              have h' : Derivable v ⟨Γ₁ + Γ₁ + (.existsE (.param b) ::ₘ Γ₂),
                  Δ₁ + Δ₁ + Δ₂, Λ₁ + Λ₁ + Λ₂,
                  Θ₁ + Θ₁ + (.eq (.param b) (.param c) ::ₘ Θ₂)⟩ := by
                have hG' : Γ₁ + Γ₂ + (.existsE (.param b) ::ₘ Γ₁) =
                    Γ₁ + Γ₁ + (.existsE (.param b) ::ₘ Γ₂) := by
                  rw [Multiset.add_cons, Multiset.add_cons]; congr 1; ac_rfl
                have hD' : Δ₁ + Δ₂ + Δ₁ = Δ₁ + Δ₁ + Δ₂ := by ac_rfl
                have hP' : Λ₁ + Λ₂ + Λ₁ = Λ₁ + Λ₁ + Λ₂ := by ac_rfl
                have hS' : Θ₁ + Θ₂ + (.eq (.param b) (.param c) ::ₘ Θ₁) =
                    Θ₁ + Θ₁ + (.eq (.param b) (.param c) ::ₘ Θ₂) := by
                  rw [Multiset.add_cons, Multiset.add_cons]; congr 1; ac_rfl
                rwa [hG', hD', hP', hS'] at s₁_raw
              simpa only [Multiset.add_cons] using contr_bisequent_add h'
            have s₂_raw := (ihC _ (formulaComplexity_paramEq_lt_paramEqDD χ b c c)).2.1 s₁ c₂
            have s₂' : Derivable v ⟨(Γ₁ + Γ₂) + (Γ₁ + Γ₂) + (.existsE (.param b) ::ₘ 0),
                (Δ₁ + Δ₂) + (Δ₁ + Δ₂) + 0, (Λ₁ + Λ₂) + (Λ₁ + Λ₂) + 0,
                (Θ₁ + Θ₂) + (Θ₁ + Θ₂) + 0⟩ := by
              simpa only [Multiset.cons_add, Multiset.add_cons, add_zero] using s₂_raw
            have s₂ : Derivable v ⟨.existsE (.param b) ::ₘ (Γ₁ + Γ₂),
                Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
              simpa only [Multiset.add_cons, add_zero] using contr_bisequent_add s₂'
            exact contrGamma_of_mem (Multiset.mem_add.mpr (Or.inr hEb)) s₂
        | existsSigma _ hR _ _ => exact False.elim hR
      · exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inr hEq'))
          (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc))
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
          (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (swapPi_hp d₂))
  | @ddSigma m₂ G' D' P' S' χ a c hEc hfr d₁ d₂ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      obtain ⟨a', ha'⟩ := exists_fresh_param
        (Bisequent.mk (Γ₁ + Γ₂) (Δ₁ + Δ₂) (Λ₁ + Λ₂) (.eq (.param c) (.iota χ) ::ₘ (Θ₁ + S'))).params
      rw [Multiset.add_cons]
      exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inr hEc))
        (Bisequent.fresh_iff_not_mem_params.mpr ha')
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ (rename_ddSigma_hp a' hfr d₂))
  | @ddDelta m₂ G' D' P' S' χ a c hEc hfr d₁ d₂ =>
      injection hB with hG hD hP hS; subst hG hD hP hS
      obtain ⟨a', ha'⟩ := exists_fresh_param
        (Bisequent.mk (Γ₁ + Γ₂) (.eq (.param c) (.iota χ) ::ₘ (Δ₁ + D')) (Λ₁ + Λ₂) (Θ₁ + Θ₂)).params
      rw [Multiset.add_cons]
      exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inr hEc))
        (Bisequent.fresh_iff_not_mem_params.mpr ha')
        (by simpa [Multiset.add_cons] using ihH (by omega) h₁ d₁)
        (by
          simpa [Multiset.add_cons] using
            ihH (by omega) h₁ (swapPi_hp (rename_ddDelta_hp a' hfr d₂)))

/-- Complexity-inductive step for `(I-Cut)` (`main.tex:824`). -/
theorem iCut_step {v : KleeneVariant} {φ : Sentence}
    (ihC : ∀ ψ : Sentence, ψ.complexity < φ.complexity → CutAt v ψ) :
    ICut v φ := by
  intro Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ h₁₀ h₂₀
  cases hφE : φ with
  | existsE t =>
      subst hφE
      exact eCut_admissible h₁₀ (transferLeft h₂₀)
  | _ =>
      clear hφE
      rcases h₁₀ with ⟨n₁, d₁⟩; rcases h₂₀ with ⟨n₂, d₂⟩
      suffices hmain : ∀ k : ℕ, ∀ {m₁ m₂ : ℕ} {G₁ D₁ P₁ S₁ G₂ D₂ P₂ S₂ : Multiset Sentence},
          m₁ + m₂ = k →
          DerivableH v m₁ ⟨G₁, D₁, P₁, φ ::ₘ S₁⟩ →
          DerivableH v m₂ ⟨G₂, D₂, φ ::ₘ P₂, S₂⟩ →
          Derivable v ⟨G₁ + G₂, D₁ + D₂, P₁ + P₂, S₁ + S₂⟩ from
        hmain (n₁ + n₂) rfl d₁ d₂
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro m₁ m₂ G₁ D₁ P₁ S₁ G₂ D₂ P₂ S₂ hk h₁ h₂
        have ihH : ∀ {a₁ a₂ : ℕ} {A₁ B₁ C₁ E₁ A₂ B₂ C₂ E₂ : Multiset Sentence},
            a₁ + a₂ < m₁ + m₂ →
            DerivableH v a₁ ⟨A₁, B₁, C₁, φ ::ₘ E₁⟩ →
            DerivableH v a₂ ⟨A₂, B₂, φ ::ₘ C₂, E₂⟩ →
            Derivable v ⟨A₁ + A₂, B₁ + B₂, C₁ + C₂, E₁ + E₂⟩ :=
          fun hlt ↦ ih _ (hk ▸ hlt) rfl
        generalize hB : (⟨G₁, D₁, P₁, φ ::ₘ S₁⟩ : Bisequent) = B at h₁
        cases h₁ with
        | ax hax =>
            subst hB
            rcases hax with ⟨ψ, hat, hG, hS⟩ | ⟨ψ, hat, hG, hD⟩ |
                ⟨ψ, hat, hP, hS⟩ | ⟨ψ, hpe, hEs, hD, hP⟩
            · rcases Multiset.mem_cons.mp hS with rfl | hS'
              · obtain ⟨G₁', rfl⟩ := Multiset.exists_cons_of_mem hG
                exact (transferLeft ⟨m₂, h₂⟩).weaken ⟨by
                  rw [Multiset.cons_add]
                  exact Multiset.cons_le_cons _ (Multiset.le_add_left _ _),
                  Multiset.le_add_left _ _, Multiset.le_add_left _ _, Multiset.le_add_left _ _⟩
              · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hG),
                  Multiset.mem_add.mpr (Or.inl hS')⟩)⟩
            · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hG),
                Multiset.mem_add.mpr (Or.inl hD)⟩))⟩
            · rcases Multiset.mem_cons.mp hS with rfl | hS'
              · obtain ⟨P₁', rfl⟩ := Multiset.exists_cons_of_mem hP
                exact Derivable.weaken ⟨m₂, h₂⟩ ⟨Multiset.le_add_left _ _,
                  Multiset.le_add_left _ _,
                  by rw [Multiset.cons_add]
                     exact Multiset.cons_le_cons _ (Multiset.le_add_left _ _),
                  Multiset.le_add_left _ _⟩
              · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inl hP),
                  Multiset.mem_add.mpr (Or.inl hS')⟩)))⟩
            · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
                fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hEs t ht)),
                Multiset.mem_add.mpr (Or.inl hD), Multiset.mem_add.mpr (Or.inl hP)⟩)))⟩
        | @negGamma m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_negGamma
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d) h₂)
        | @negDelta m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_negDelta (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @negPi m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_negPi (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @negSigma m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hP
            rcases multiset_cons_eq_cons_iff hS with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact iCut_right_step ihC ihH (.negSigma d) (.negSigma (by omega) d) h₂
            · rw [Multiset.cons_add]
              exact derivable_negSigma (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @andGamma m G' D' P' S' ψ₁ ψ₂ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_andGamma (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @andDelta m G' D' P' S' ψ₁ ψ₂ d₁' d₂' =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_andDelta (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
        | @andPiStrong m G' D' P' S' ψ₁ ψ₂ hv d =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_andPiStrong (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @andSigmaStrong m G' D' P' S' ψ₁ ψ₂ hv d₁' d₂' =>
            injection hB with hG hD hP hS; subst hv hG hD hP
            rcases multiset_cons_eq_cons_iff hS with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact iCut_right_step ihC ihH (.andSigmaStrong rfl d₁' d₂')
                (.andSigmaStrong (by omega) rfl d₁' d₂') h₂
            · rw [Multiset.cons_add]
              exact derivable_andSigmaStrong
                (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₁') h₂)
                (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₂') h₂)
        | @andPiWeak m G' D' P' S' ψ₁ ψ₂ hv d₁' d₂' d₃' =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_andPiWeak (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₃' h₂)
        | @andSigmaWeak m G' D' P' S' ψ₁ ψ₂ hv d₁' d₂' d₃' =>
            injection hB with hG hD hP hS; subst hv hG hD hP
            rcases multiset_cons_eq_cons_iff hS with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact iCut_right_step ihC ihH (.andSigmaWeak rfl d₁' d₂' d₃')
                (.andSigmaWeak (by omega) rfl d₁' d₂' d₃') h₂
            · rw [Multiset.cons_add]
              exact derivable_andSigmaWeak
                (by simpa [Multiset.cons_add] using ihH (by omega) (rot3SigmaInv_hp d₁') h₂)
                (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₂') h₂)
                (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₃') h₂)
        | @impSigma m G' D' P' S' ψ₁ ψ₂ d =>
            injection hB with hG hD hP hS; subst hG hD hP
            rcases multiset_cons_eq_cons_iff hS with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact iCut_right_step ihC ihH (.impSigma d) (.impSigma (by omega) d) h₂
            · rw [Multiset.cons_add]
              exact derivable_impSigma
                (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d) h₂)
        | @impPi m G' D' P' S' ψ₁ ψ₂ d₁' d₂' =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_impPi (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
        | @impDeltaStrong m G' D' P' S' ψ₁ ψ₂ hv d =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_impDeltaStrong (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @impGammaStrong m G' D' P' S' ψ₁ ψ₂ hv d₁' d₂' =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_impGammaStrong
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₁') h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
        | @impDeltaWeak m G' D' P' S' ψ₁ ψ₂ hv d₁' d₂' d₃' =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_impDeltaWeak
              (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₃' h₂)
        | @impGammaWeak m G' D' P' S' ψ₁ ψ₂ hv d₁' d₂' d₃' =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_impGammaWeak
              (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) (rot3SigmaInv_hp d₂') h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₃') h₂)
        | @allDelta m G' D' P' S' ψ a hfr d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (G₁ + G₂) (.all ψ ::ₘ (D' + D₂)) (P₁ + P₂) (S₁ + S₂)).params
            rw [Multiset.cons_add]
            exact derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha')
              (by simpa [Multiset.cons_add] using ihH (by omega) (rename_allDelta_hp a' hfr d) h₂)
        | @allSigma m G' D' P' S' ψ a hfr d =>
            injection hB with hG hD hP hS; subst hG hD hP
            rcases multiset_cons_eq_cons_iff hS with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact iCut_right_step ihC ihH (.allSigma hfr d) (.allSigma (by omega) hfr d) h₂
            · obtain ⟨a', ha'⟩ := exists_fresh_param
                (Bisequent.mk (G₁ + G₂) (D₁ + D₂) (P₁ + P₂) (.all ψ ::ₘ (u + S₂))).params
              rw [Multiset.cons_add]
              exact derivable_allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha')
                (by
                  simpa [Multiset.cons_add] using
                    ihH (by omega) (swapSigma_hp (rename_allSigma_hp a' hfr d)) h₂)
        | @allGamma m G' D' P' S' ψ b hEb hAll d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_allGamma (Multiset.mem_add.mpr (Or.inl hEb))
              (Multiset.mem_add.mpr (Or.inl hAll))
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @allPi m G' D' P' S' ψ b hEb hAll d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_allPi (Multiset.mem_add.mpr (Or.inl hEb))
              (Multiset.mem_add.mpr (Or.inl hAll))
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @existsGamma m G' D' P' S' A t hR hA ht d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_existsGamma hR (Multiset.mem_add.mpr (Or.inl hA)) ht
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @existsSigma m G' D' P' S' A t hR hA ht d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rcases Multiset.mem_cons.mp hA with rfl | hA'
            · exact iCut_right_step ihC ihH (.existsSigma hR (Multiset.mem_cons_self _ _) ht d)
                (.existsSigma (by omega) hR ht d) h₂
            · exact derivable_existsSigma hR (Multiset.mem_add.mpr (Or.inl hA')) ht
                (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @existsPi m G' D' P' S' A hR hE d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_existsPi hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hE t ht)))
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @existsDelta m G' D' P' S' A hR hE d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_existsDelta hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hE t ht)))
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d) h₂)
        | @eTr1 m G' D' P' S' t d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_eTr1 (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @eTr2 m G' D' P' S' t d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.cons_add]
            exact derivable_eTr2
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d) h₂)
        | @idSubst m G' D' P' S' A u w sym hA d₁' d₂' d₃' =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_idSubst hA
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₁') h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₂') h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₃' h₂)
        | @idRefl m G' D' P' S' t hEt d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_idRefl (Multiset.mem_add.mpr (Or.inl hEt))
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @eIota m G' D' P' S' χ a hEd hfr d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (G₁ + G₂) (D₁ + D₂) (P₁ + P₂) (S₁ + S₂)).params
            exact derivable_eIota (Multiset.mem_add.mpr (Or.inl hEd))
              (Bisequent.fresh_iff_not_mem_params.mpr ha')
              (by simpa [Multiset.cons_add] using ihH (by omega) (rename_eIota_hp a' hEd hfr d) h₂)
        | @ddGamma1 m G' D' P' S' χ c hEq hEc d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_ddGamma1 (Multiset.mem_add.mpr (Or.inl hEq))
              (Multiset.mem_add.mpr (Or.inl hEc))
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @ddPi1 m G' D' P' S' χ c hEq hEc d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_ddPi1 (Multiset.mem_add.mpr (Or.inl hEq))
              (Multiset.mem_add.mpr (Or.inl hEc))
              (by simpa [Multiset.cons_add] using ihH (by omega) d h₂)
        | @ddGamma2 m G' D' P' S' χ b c hEq hEb hEc d₁' d₂' =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inl hEq))
              (Multiset.mem_add.mpr (Or.inl hEb)) (Multiset.mem_add.mpr (Or.inl hEc))
              (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₁') h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
        | @ddPi2 m G' D' P' S' χ b c hEq hEb hEc d₁' d₂' =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inl hEq))
              (Multiset.mem_add.mpr (Or.inl hEb)) (Multiset.mem_add.mpr (Or.inl hEc))
              (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by simpa [Multiset.cons_add] using ihH (by omega) d₂' h₂)
        | @ddSigma m G' D' P' S' χ a c hEc hfr d₁' d₂' =>
            injection hB with hG hD hP hS; subst hG hD hP
            rcases multiset_cons_eq_cons_iff hS with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact iCut_right_step ihC ihH (.ddSigma hEc hfr d₁' d₂')
                (.ddSigma (by omega) hEc hfr d₁' d₂') h₂
            · obtain ⟨a', ha'⟩ := exists_fresh_param
                (Bisequent.mk (G₁ + G₂) (D₁ + D₂) (P₁ + P₂)
                  (.eq (.param c) (.iota χ) ::ₘ (u + S₂))).params
              rw [Multiset.cons_add]
              exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inl hEc))
                (Bisequent.fresh_iff_not_mem_params.mpr ha')
                (by simpa [Multiset.cons_add] using ihH (by omega) (swapSigma_hp d₁') h₂)
                (by
                  simpa [Multiset.cons_add] using
                    ihH (by omega) (swapSigma_hp (rename_ddSigma_hp a' hfr d₂')) h₂)
        | @ddDelta m G' D' P' S' χ a c hEc hfr d₁' d₂' =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (G₁ + G₂) (.eq (.param c) (.iota χ) ::ₘ (D' + D₂))
                (P₁ + P₂) (S₁ + S₂)).params
            rw [Multiset.cons_add]
            exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inl hEc))
              (Bisequent.fresh_iff_not_mem_params.mpr ha')
              (by simpa [Multiset.cons_add] using ihH (by omega) d₁' h₂)
              (by
                simpa [Multiset.cons_add] using
                  ihH (by omega) (rename_ddDelta_hp a' hfr d₂') h₂)

end Papers.arxiv_2412_01712

end
