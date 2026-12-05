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

public import Papers.arxiv_2412_01712.CutICut
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Three-Premiss Cut `(3-Cut)`, Theorem 2 (Cut Admissibility), and Lambert Derivation

This module completes the simultaneous cut-admissibility proof (**Theorem 2, `main.tex:842-844`**)
for both strong Kleene (`K₃`) and weak Kleene (`K₃^w`) bisequent calculi of Indrzejczak and
Petrukhin (`arXiv:2412.01712`), and formalizes the example derivation of `(⇒ ι |)` from `(L←)`
using cut (`main.tex:692-708`).

## Main results

- `threeCut_step`: complexity-inductive step for `(3-Cut)` (`main.tex:832-835`).
- `cutAt_all`: simultaneous admissibility of `(O-Cut)`, `(I-Cut)`, `(R-Cut)`, and `(3-Cut)`
  for all sentences by strong induction on formula complexity.
- `oCut_admissible`, `iCut_admissible`, `rCut_admissible`, `threeCut_admissible`:
  public admissibility theorems for each cut rule of Figure 7 (`main.tex:812-835`).
- `cut_admissibility`: **Theorem 2 (`main.tex:842-844`)**, bundled admissibility of all six
  cut rules `(E-Cut)`, `(L-Cut)`, `(O-Cut)`, `(I-Cut)`, `(R-Cut)`, and `(3-Cut)` in both
  `K₃` and `K₃^w`.
- `derivable_ddDelta_of_lambertConv`: derivation of `(⇒ ι |)` from `(L←)` using `(O-Cut)`
  (`main.tex:692-708`).
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### `(3-Cut)` complexity-inductive step -/

/-- Helper rewriting `Γ₂ + Γ₃ + Γ₁` to `Γ₁ + Γ₂ + Γ₃` across all four bisequent components. -/
private theorem derivable_rot231 {v : KleeneVariant}
    {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ Γ₃ Δ₃ Λ₃ Θ₃ : Multiset Sentence}
    (h : Derivable v ⟨Γ₂ + Γ₃ + Γ₁, Δ₂ + Δ₃ + Δ₁, Λ₂ + Λ₃ + Λ₁, Θ₂ + Θ₃ + Θ₁⟩) :
    Derivable v ⟨Γ₁ + Γ₂ + Γ₃, Δ₁ + Δ₂ + Δ₃, Λ₁ + Λ₂ + Λ₃, Θ₁ + Θ₂ + Θ₃⟩ := by
  have hG : Γ₂ + Γ₃ + Γ₁ = Γ₁ + Γ₂ + Γ₃ := by ac_rfl
  have hD : Δ₂ + Δ₃ + Δ₁ = Δ₁ + Δ₂ + Δ₃ := by ac_rfl
  have hP : Λ₂ + Λ₃ + Λ₁ = Λ₁ + Λ₂ + Λ₃ := by ac_rfl
  have hS : Θ₂ + Θ₃ + Θ₁ = Θ₁ + Θ₂ + Θ₃ := by ac_rfl
  rwa [hG, hD, hP, hS] at h

/-- Helper rewriting `Γ₂ + (Γ₃ + Γ₁)` to `Γ₁ + Γ₂ + Γ₃` across all four bisequent components. -/
private theorem derivable_rot2_31 {v : KleeneVariant}
    {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ Γ₃ Δ₃ Λ₃ Θ₃ : Multiset Sentence}
    (h : Derivable v ⟨Γ₂ + (Γ₃ + Γ₁), Δ₂ + (Δ₃ + Δ₁), Λ₂ + (Λ₃ + Λ₁), Θ₂ + (Θ₃ + Θ₁)⟩) :
    Derivable v ⟨Γ₁ + Γ₂ + Γ₃, Δ₁ + Δ₂ + Δ₃, Λ₁ + Λ₂ + Λ₃, Θ₁ + Θ₂ + Θ₃⟩ := by
  have hG : Γ₂ + (Γ₃ + Γ₁) = Γ₁ + Γ₂ + Γ₃ := by ac_rfl
  have hD : Δ₂ + (Δ₃ + Δ₁) = Δ₁ + Δ₂ + Δ₃ := by ac_rfl
  have hP : Λ₂ + (Λ₃ + Λ₁) = Λ₁ + Λ₂ + Λ₃ := by ac_rfl
  have hS : Θ₂ + (Θ₃ + Θ₁) = Θ₁ + Θ₂ + Θ₃ := by ac_rfl
  rwa [hG, hD, hP, hS] at h

/-- Complexity-inductive step for `(3-Cut)` (`main.tex:832-835`), given lower-complexity cuts
and `(O-Cut)`/`(I-Cut)` at the current cut formula `φ`. -/
theorem threeCut_step {v : KleeneVariant} {φ : Sentence}
    (ihC : ∀ ψ : Sentence, ψ.complexity < φ.complexity → CutAt v ψ)
    (hO : OCut v φ) (hI : ICut v φ) :
    ThreeCut v φ := by
  intro Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ Γ₃ Δ₃ Λ₃ Θ₃ h₁ h₂ h₃₀
  cases hφE : φ with
  | existsE t =>
      subst hφE
      have he := eCut_admissible h₂ h₁
      have he' : Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
        simpa only [add_comm] using he
      exact he'.weaken ⟨Multiset.le_add_right _ _, Multiset.le_add_right _ _,
        Multiset.le_add_right _ _, Multiset.le_add_right _ _⟩
  | _ =>
      have hnotE : ∀ t : ClosedTerm, φ ≠ .existsE t := by
        subst hφE; intro _ hc; cases hc
      clear hφE
      rcases h₃₀ with ⟨n₃, d₃⟩
      suffices hmain : ∀ n : ℕ, ∀ {G₃ D₃ P₃ S₃ : Multiset Sentence},
          DerivableH v n ⟨G₃, φ ::ₘ D₃, φ ::ₘ P₃, S₃⟩ →
          Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂ + D₃, Λ₁ + Λ₂ + P₃, Θ₁ + Θ₂ + S₃⟩ from
        hmain n₃ d₃
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro G₃ D₃ P₃ S₃ h₃
        have hreg : φ.IsRegularAtom → (∀ t ∈ φ.atomArgs, .existsE t ∈ G₃) →
            Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂ + D₃, Λ₁ + Λ₂ + P₃, Θ₁ + Θ₂ + S₃⟩ := by
          intro hR hE
          have h₂w : Derivable v ⟨G₃ + Γ₂, Δ₂, Λ₂, φ ::ₘ Θ₂⟩ :=
            h₂.weaken ⟨Multiset.le_add_left _ _, le_rfl, le_rfl, le_rfl⟩
          have hl := lCut_admissible hR
            (fun t ht ↦ Multiset.mem_add.mpr (Or.inl (hE t ht))) h₂w h₁
          have hl' : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
            have hG : G₃ + Γ₂ + Γ₁ = Γ₁ + Γ₂ + G₃ := by ac_rfl
            have hD : Δ₂ + Δ₁ = Δ₁ + Δ₂ := add_comm _ _
            have hP : Λ₂ + Λ₁ = Λ₁ + Λ₂ := add_comm _ _
            have hS : Θ₂ + Θ₁ = Θ₁ + Θ₂ := add_comm _ _
            rwa [hG, hD, hP, hS] at hl
          exact hl'.weaken ⟨le_rfl, Multiset.le_add_right _ _,
            Multiset.le_add_right _ _, Multiset.le_add_right _ _⟩
        generalize hB : (⟨G₃, φ ::ₘ D₃, φ ::ₘ P₃, S₃⟩ : Bisequent) = B at h₃
        cases h₃ with
        | ax hax =>
            subst hB
            rcases hax with ⟨ψ, hat, hG, hS⟩ | ⟨ψ, hat, hG, hD⟩ |
                ⟨ψ, hat, hP, hS⟩ | ⟨ψ, hpe, hEs, hD, hP⟩
            · exact ⟨0, .ax (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr hG),
                Multiset.mem_add.mpr (Or.inr hS)⟩)⟩
            · rcases Multiset.mem_cons.mp hD with rfl | hD'
              · obtain ⟨G₃', rfl⟩ := Multiset.exists_cons_of_mem hG
                exact h₁.weaken ⟨by
                  rw [Multiset.add_cons]
                  exact Multiset.cons_le_cons _
                    (le_trans (Multiset.le_add_right _ _) (Multiset.le_add_right _ _)),
                  le_trans (Multiset.le_add_right _ _) (Multiset.le_add_right _ _),
                  le_trans (Multiset.le_add_right _ _) (Multiset.le_add_right _ _),
                  le_trans (Multiset.le_add_right _ _) (Multiset.le_add_right _ _)⟩
              · exact ⟨0, .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr hG),
                  Multiset.mem_add.mpr (Or.inr hD')⟩))⟩
            · rcases Multiset.mem_cons.mp hP with rfl | hP'
              · obtain ⟨S₃', rfl⟩ := Multiset.exists_cons_of_mem hS
                exact h₂.weaken ⟨
                  le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _),
                  le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _),
                  le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _),
                  by
                    rw [Multiset.add_cons]
                    exact Multiset.cons_le_cons _
                      (le_trans (Multiset.le_add_left _ _) (Multiset.le_add_right _ _))⟩
              · exact ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_add.mpr (Or.inr hP'),
                  Multiset.mem_add.mpr (Or.inr hS)⟩)))⟩
            · rcases Multiset.mem_cons.mp hD with rfl | hD'
              · rcases isPredOrEq_iff_regular_or_dd hpe with hR | ⟨c, χ, rfl⟩
                · exact hreg hR hEs
                · have hEd : .existsE (.iota χ) ∈ G₃ :=
                    hEs (.iota χ) (by simp)
                  have h₂w : Derivable v ⟨G₃ + Γ₂, Δ₂, Λ₂, .eq (.param c) (.iota χ) ::ₘ Θ₂⟩ :=
                    h₂.weaken ⟨Multiset.le_add_left _ _, le_rfl, le_rfl, le_rfl⟩
                  have h₂d := dd_rightE_admissible (Multiset.mem_add.mpr (Or.inl hEd)) h₂w
                  have hc := hO h₂d h₁
                  have hc' : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
                    have hG : G₃ + Γ₂ + Γ₁ = Γ₁ + Γ₂ + G₃ := by ac_rfl
                    have hD' : Δ₂ + Δ₁ = Δ₁ + Δ₂ := add_comm _ _
                    have hP' : Λ₂ + Λ₁ = Λ₁ + Λ₂ := add_comm _ _
                    have hS' : Θ₂ + Θ₁ = Θ₁ + Θ₂ := add_comm _ _
                    rwa [hG, hD', hP', hS'] at hc
                  exact hc'.weaken ⟨le_rfl, Multiset.le_add_right _ _,
                    Multiset.le_add_right _ _, Multiset.le_add_right _ _⟩
              · rcases Multiset.mem_cons.mp hP with rfl | hP'
                · rcases isPredOrEq_iff_regular_or_dd hpe with hR | ⟨c, χ, rfl⟩
                  · exact hreg hR hEs
                  · have hEd : .existsE (.iota χ) ∈ G₃ :=
                      hEs (.iota χ) (by simp)
                    have h₂w : Derivable v ⟨G₃ + Γ₂, Δ₂, Λ₂, .eq (.param c) (.iota χ) ::ₘ Θ₂⟩ :=
                      h₂.weaken ⟨Multiset.le_add_left _ _, le_rfl, le_rfl, le_rfl⟩
                    have h₂d := dd_rightE_admissible (Multiset.mem_add.mpr (Or.inl hEd)) h₂w
                    have hc := hO h₂d h₁
                    have hc' : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ := by
                      have hG : G₃ + Γ₂ + Γ₁ = Γ₁ + Γ₂ + G₃ := by ac_rfl
                      have hD'' : Δ₂ + Δ₁ = Δ₁ + Δ₂ := add_comm _ _
                      have hP'' : Λ₂ + Λ₁ = Λ₁ + Λ₂ := add_comm _ _
                      have hS'' : Θ₂ + Θ₁ = Θ₁ + Θ₂ := add_comm _ _
                      rwa [hG, hD'', hP'', hS''] at hc
                    exact hc'.weaken ⟨le_rfl, Multiset.le_add_right _ _,
                      Multiset.le_add_right _ _, Multiset.le_add_right _ _⟩
                · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
                    fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hEs t ht)),
                    Multiset.mem_add.mpr (Or.inr hD'), Multiset.mem_add.mpr (Or.inr hP')⟩)))⟩
        | @negGamma m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_negGamma (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @negDelta m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s₁ : Derivable v ⟨Γ₂ + G₃, Δ₂ + D₃, ψ ::ₘ (Λ₂ + P₃), Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, swapPi_hp d⟩
              exact derivable_rot231 (hO (derivable_negDelta s₁) h₁)
            · rw [Multiset.add_cons]
              exact derivable_negDelta
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d))
        | @negPi m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hS
            rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s₁ : Derivable v ⟨G₃ + Γ₁, ψ ::ₘ (D₃ + Δ₁), P₃ + Λ₁, S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, swapDelta_hp d⟩ h₁
              exact derivable_rot2_31 (hI h₂ (derivable_negPi s₁))
            · rw [Multiset.add_cons]
              exact derivable_negPi
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d))
        | @negSigma m G' D' P' S' ψ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_negSigma (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @andGamma m G' D' P' S' ψ₁ ψ₂ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_andGamma (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @andDelta m G' D' P' S' ψ₁ ψ₂ d₁ d₂ =>
            injection hB with hG hD hP hS; subst hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s₁ : Derivable v ⟨Γ₂ + G₃, ψ₁ ::ₘ (Δ₂ + D₃), Λ₂ + P₃, Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, d₁⟩
              have s₂ : Derivable v ⟨Γ₂ + G₃, ψ₂ ::ₘ (Δ₂ + D₃), Λ₂ + P₃, Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, d₂⟩
              exact derivable_rot231 (hO (derivable_andDelta s₁ s₂) h₁)
            · rw [Multiset.add_cons]
              exact derivable_andDelta
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d₁))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d₂))
        | @andPiStrong m G' D' P' S' ψ₁ ψ₂ hv d =>
            injection hB with hG hD hP hS; subst hv hG hD hS
            rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s : Derivable .strong ⟨G₃ + Γ₁, D₃ + Δ₁, ψ₁ ::ₘ ψ₂ ::ₘ (P₃ + Λ₁), S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, d⟩ h₁
              exact derivable_rot2_31 (hI h₂ (derivable_andPiStrong s))
            · rw [Multiset.add_cons]
              exact derivable_andPiStrong
                (by simpa [Multiset.add_cons] using ih m (by omega) (rot3PiInv_hp d))
        | @andSigmaStrong m G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_andSigmaStrong
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₂)
        | @andPiWeak m G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            injection hB with hG hD hP hS; subst hv hG hD hS
            rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s₁ : Derivable .weak ⟨G₃ + Γ₁, D₃ + Δ₁, ψ₁ ::ₘ ψ₂ ::ₘ (P₃ + Λ₁), S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, d₁⟩ h₁
              have s₂ : Derivable .weak ⟨G₃ + Γ₁, ψ₁ ::ₘ (D₃ + Δ₁), ψ₁ ::ₘ (P₃ + Λ₁), S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, swapDelta_hp d₂⟩ h₁
              have s₃ : Derivable .weak ⟨G₃ + Γ₁, ψ₂ ::ₘ (D₃ + Δ₁), ψ₂ ::ₘ (P₃ + Λ₁), S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, swapDelta_hp d₃⟩ h₁
              exact derivable_rot2_31 (hI h₂ (derivable_andPiWeak s₁ s₂ s₃))
            · rw [Multiset.add_cons]
              exact derivable_andPiWeak
                (by simpa [Multiset.add_cons] using ih m (by omega) (rot3PiInv_hp d₁))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp (swapPi_hp d₂)))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp (swapPi_hp d₃)))
        | @andSigmaWeak m G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_andSigmaWeak
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₂)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₃)
        | @impSigma m G' D' P' S' ψ₁ ψ₂ d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_impSigma (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @impPi m G' D' P' S' ψ₁ ψ₂ d₁ d₂ =>
            injection hB with hG hD hP hS; subst hG hD hS
            rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s₁ : Derivable v ⟨G₃ + Γ₁, ψ₁ ::ₘ (D₃ + Δ₁), P₃ + Λ₁, S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, swapDelta_hp d₁⟩ h₁
              have s₂ : Derivable v ⟨G₃ + Γ₁, D₃ + Δ₁, ψ₂ ::ₘ (P₃ + Λ₁), S₃ + Θ₁⟩ := by
                simpa [Multiset.cons_add] using hO ⟨m, d₂⟩ h₁
              exact derivable_rot2_31 (hI h₂ (derivable_impPi s₁ s₂))
            · rw [Multiset.add_cons]
              exact derivable_impPi
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d₁))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d₂))
        | @impDeltaStrong m G' D' P' S' ψ₁ ψ₂ hv d =>
            injection hB with hG hD hP hS; subst hv hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s : Derivable .strong
                  ⟨Γ₂ + G₃, ψ₂ ::ₘ (Δ₂ + D₃), ψ₁ ::ₘ (Λ₂ + P₃), Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, swapPi_hp d⟩
              exact derivable_rot231 (hO (derivable_impDeltaStrong s) h₁)
            · rw [Multiset.add_cons]
              exact derivable_impDeltaStrong
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp (swapPi_hp d)))
        | @impGammaStrong m G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_impGammaStrong
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₂)
        | @impDeltaWeak m G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            injection hB with hG hD hP hS; subst hv hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have s₁ : Derivable .weak ⟨Γ₂ + G₃, ψ₂ ::ₘ (Δ₂ + D₃), ψ₁ ::ₘ (Λ₂ + P₃), Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, swapPi_hp d₁⟩
              have s₂ : Derivable .weak ⟨Γ₂ + G₃, ψ₁ ::ₘ (Δ₂ + D₃), ψ₁ ::ₘ (Λ₂ + P₃), Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, swapPi_hp d₂⟩
              have s₃ : Derivable .weak ⟨Γ₂ + G₃, ψ₂ ::ₘ (Δ₂ + D₃), ψ₂ ::ₘ (Λ₂ + P₃), Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, swapPi_hp d₃⟩
              exact derivable_rot231 (hO (derivable_impDeltaWeak s₁ s₂ s₃) h₁)
            · rw [Multiset.add_cons]
              exact derivable_impDeltaWeak
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp (swapPi_hp d₁)))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp (swapPi_hp d₂)))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp (swapPi_hp d₃)))
        | @impGammaWeak m G' D' P' S' ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            injection hB with hG hD hP hS; subst hv hG hD hP hS
            rw [Multiset.add_cons]
            exact derivable_impGammaWeak
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₂)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₃)
        | @allDelta m G' D' P' S' ψ a hfr d =>
            injection hB with hG hD hP hS; subst hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · obtain ⟨a', ha'⟩ := exists_fresh_param
                (Bisequent.mk (Γ₂ + G₃) (.all ψ ::ₘ (Δ₂ + D₃)) (Λ₂ + P₃) (Θ₂ + S₃)).params
              have s : Derivable v ⟨.existsE (.param a') ::ₘ (Γ₂ + G₃),
                  ψ.openParam a' ::ₘ (Δ₂ + D₃), Λ₂ + P₃, Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, rename_allDelta_hp a' hfr d⟩
              have ha := derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha') s
              exact derivable_rot231 (hO ha h₁)
            · obtain ⟨a', ha'⟩ := exists_fresh_param
                (Bisequent.mk (Γ₁ + Γ₂ + G₃) (.all ψ ::ₘ (Δ₁ + Δ₂ + u))
                  (Λ₁ + Λ₂ + P₃) (Θ₁ + Θ₂ + S₃)).params
              rw [Multiset.add_cons]
              exact derivable_allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha')
                (by
                  simpa [Multiset.add_cons] using
                    ih m (by omega) (swapDelta_hp (rename_allDelta_hp a' hfr d)))
        | @allSigma m G' D' P' S' ψ a hfr d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (Γ₁ + Γ₂ + G₃) (Δ₁ + Δ₂ + D₃)
                (Λ₁ + Λ₂ + P₃) (.all ψ ::ₘ (Θ₁ + Θ₂ + S'))).params
            rw [Multiset.add_cons]
            exact derivable_allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha')
              (by simpa [Multiset.add_cons] using ih m (by omega) (rename_allSigma_hp a' hfr d))
        | @allGamma m G' D' P' S' ψ b hEb hAll d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_allGamma (Multiset.mem_add.mpr (Or.inr hEb))
              (Multiset.mem_add.mpr (Or.inr hAll))
              (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @allPi m G' D' P' S' ψ b hEb hAll d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rcases Multiset.mem_cons.mp hAll with rfl | hAll'
            · have s₁ : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂ + D₃,
                  ψ.openParam b ::ₘ (Λ₁ + Λ₂ + P₃), Θ₁ + Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d)
              obtain ⟨n₂, d₂⟩ := h₂
              have h₂b : Derivable v ⟨.existsE (.param b) ::ₘ Γ₂, Δ₂, Λ₂,
                  ψ.openParam b ::ₘ Θ₂⟩ := ⟨n₂, inv_allSigma_hp b d₂⟩
              have hlt : (ψ.openParam b).complexity < (Formula.all ψ).complexity := by
                rw [Formula.complexity_openParam]; simp
              have c := (ihC (ψ.openParam b) hlt).2.1 h₂b s₁
              have c' : Derivable v ⟨Γ₂ + Γ₂ + (.existsE (.param b) ::ₘ (Γ₁ + G₃)),
                  Δ₂ + Δ₂ + (Δ₁ + D₃), Λ₂ + Λ₂ + (Λ₁ + P₃), Θ₂ + Θ₂ + (Θ₁ + S₃)⟩ := by
                have hG' : .existsE (.param b) ::ₘ Γ₂ + (Γ₁ + Γ₂ + G₃) =
                    Γ₂ + Γ₂ + (.existsE (.param b) ::ₘ (Γ₁ + G₃)) := by
                  rw [Multiset.cons_add, Multiset.add_cons]; congr 1; ac_rfl
                have hD' : Δ₂ + (Δ₁ + Δ₂ + D₃) = Δ₂ + Δ₂ + (Δ₁ + D₃) := by ac_rfl
                have hP' : Λ₂ + (Λ₁ + Λ₂ + P₃) = Λ₂ + Λ₂ + (Λ₁ + P₃) := by ac_rfl
                have hS' : Θ₂ + (Θ₁ + Θ₂ + S₃) = Θ₂ + Θ₂ + (Θ₁ + S₃) := by ac_rfl
                rwa [hG', hD', hP', hS'] at c
              have cc : Derivable v ⟨.existsE (.param b) ::ₘ (Γ₁ + Γ₂ + G₃),
                  Δ₁ + Δ₂ + D₃, Λ₁ + Λ₂ + P₃, Θ₁ + Θ₂ + S₃⟩ := by
                have hct := contr_bisequent_add c'
                have hG' : Γ₂ + (.existsE (.param b) ::ₘ (Γ₁ + G₃)) =
                    .existsE (.param b) ::ₘ (Γ₁ + Γ₂ + G₃) := by
                  rw [Multiset.add_cons]; congr 1; ac_rfl
                have hD' : Δ₂ + (Δ₁ + D₃) = Δ₁ + Δ₂ + D₃ := by ac_rfl
                have hP' : Λ₂ + (Λ₁ + P₃) = Λ₁ + Λ₂ + P₃ := by ac_rfl
                have hS' : Θ₂ + (Θ₁ + S₃) = Θ₁ + Θ₂ + S₃ := by ac_rfl
                rwa [hG', hD', hP', hS'] at hct
              exact contrGamma_of_mem (Multiset.mem_add.mpr (Or.inr hEb)) cc
            · exact derivable_allPi (Multiset.mem_add.mpr (Or.inr hEb))
                (Multiset.mem_add.mpr (Or.inr hAll'))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d))
        | @existsGamma m G' D' P' S' A t hR hA ht d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_existsGamma hR (Multiset.mem_add.mpr (Or.inr hA)) ht
              (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @existsSigma m G' D' P' S' A t hR hA ht d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_existsSigma hR (Multiset.mem_add.mpr (Or.inr hA)) ht
              (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @existsPi m G' D' P' S' A hR hE d =>
            injection hB with hG hD hP hS; subst hG hD hS
            rcases multiset_cons_eq_cons_iff hP with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact hreg hR hE
            · rw [Multiset.add_cons]
              exact derivable_existsPi hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht)))
                (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @existsDelta m G' D' P' S' A hR hE d =>
            injection hB with hG hD hP hS; subst hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact hreg hR hE
            · rw [Multiset.add_cons]
              exact derivable_existsDelta hR (fun t ht ↦ Multiset.mem_add.mpr (Or.inr (hE t ht)))
                (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @eTr1 m G' D' P' S' t d =>
            injection hB with hG hD hP hS; subst hG hD hS
            rcases multiset_cons_eq_cons_iff hP with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
            · exact False.elim (hnotE t heq)
            · rw [Multiset.add_cons]
              exact derivable_eTr1 (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @eTr2 m G' D' P' S' t d =>
            injection hB with hG hD hP hS; subst hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨heq, _⟩ | ⟨u, rfl, rfl⟩
            · exact False.elim (hnotE t heq)
            · rw [Multiset.add_cons]
              exact derivable_eTr2 (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @idSubst m G' D' P' S' A u w sym hA d₁ d₂ d₃ =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_idSubst hA
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₂)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₃)
        | @idRefl m G' D' P' S' t hEt d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_idRefl (Multiset.mem_add.mpr (Or.inr hEt))
              (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @eIota m G' D' P' S' χ a hEd hfr d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (Γ₁ + Γ₂ + G₃) (Δ₁ + Δ₂ + D₃) (Λ₁ + Λ₂ + P₃) (Θ₁ + Θ₂ + S₃)).params
            exact derivable_eIota (Multiset.mem_add.mpr (Or.inr hEd))
              (Bisequent.fresh_iff_not_mem_params.mpr ha')
              (by simpa [Multiset.add_cons] using ih m (by omega) (rename_eIota_hp a' hEd hfr d))
        | @ddGamma1 m G' D' P' S' χ c hEq hEc d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_ddGamma1 (Multiset.mem_add.mpr (Or.inr hEq))
              (Multiset.mem_add.mpr (Or.inr hEc))
              (by simpa [Multiset.add_cons] using ih m (by omega) d)
        | @ddPi1 m G' D' P' S' χ c hEq hEc d =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rcases Multiset.mem_cons.mp hEq with rfl | hEq'
            · have s₁ : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂ + D₃,
                  (χ.openParam c).toFormula ::ₘ (Λ₁ + Λ₂ + P₃), Θ₁ + Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d)
              have h₂w : Derivable v ⟨.existsE (.param c) ::ₘ Γ₂, Δ₂, Λ₂,
                  .eq (.param c) (.iota χ) ::ₘ Θ₂⟩ :=
                h₂.weaken ⟨Multiset.le_cons_self _ _, le_rfl, le_rfl, le_rfl⟩
              have d₁ := (invert_ddSigma (Multiset.mem_cons_self _ _) h₂w).1
              have hc := (ihC _ (formulaComplexity_openParam_lt_paramEqDD χ c c)).2.1 d₁ s₁
              have c' : Derivable v ⟨Γ₂ + Γ₂ + (.existsE (.param c) ::ₘ (Γ₁ + G₃)),
                  Δ₂ + Δ₂ + (Δ₁ + D₃), Λ₂ + Λ₂ + (Λ₁ + P₃), Θ₂ + Θ₂ + (Θ₁ + S₃)⟩ := by
                have hG' : .existsE (.param c) ::ₘ Γ₂ + (Γ₁ + Γ₂ + G₃) =
                    Γ₂ + Γ₂ + (.existsE (.param c) ::ₘ (Γ₁ + G₃)) := by
                  rw [Multiset.cons_add, Multiset.add_cons]; congr 1; ac_rfl
                have hD' : Δ₂ + (Δ₁ + Δ₂ + D₃) = Δ₂ + Δ₂ + (Δ₁ + D₃) := by ac_rfl
                have hP' : Λ₂ + (Λ₁ + Λ₂ + P₃) = Λ₂ + Λ₂ + (Λ₁ + P₃) := by ac_rfl
                have hS' : Θ₂ + (Θ₁ + Θ₂ + S₃) = Θ₂ + Θ₂ + (Θ₁ + S₃) := by ac_rfl
                rwa [hG', hD', hP', hS'] at hc
              have cc : Derivable v ⟨.existsE (.param c) ::ₘ (Γ₁ + Γ₂ + G₃),
                  Δ₁ + Δ₂ + D₃, Λ₁ + Λ₂ + P₃, Θ₁ + Θ₂ + S₃⟩ := by
                have hct := contr_bisequent_add c'
                have hG' : Γ₂ + (.existsE (.param c) ::ₘ (Γ₁ + G₃)) =
                    .existsE (.param c) ::ₘ (Γ₁ + Γ₂ + G₃) := by
                  rw [Multiset.add_cons]; congr 1; ac_rfl
                have hD' : Δ₂ + (Δ₁ + D₃) = Δ₁ + Δ₂ + D₃ := by ac_rfl
                have hP' : Λ₂ + (Λ₁ + P₃) = Λ₁ + Λ₂ + P₃ := by ac_rfl
                have hS' : Θ₂ + (Θ₁ + S₃) = Θ₁ + Θ₂ + S₃ := by ac_rfl
                rwa [hG', hD', hP', hS'] at hct
              exact contrGamma_of_mem (Multiset.mem_add.mpr (Or.inr hEc)) cc
            · exact derivable_ddPi1 (Multiset.mem_add.mpr (Or.inr hEq'))
                (Multiset.mem_add.mpr (Or.inr hEc))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d))
        | @ddGamma2 m G' D' P' S' χ b c hEq hEb hEc d₁ d₂ =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            exact derivable_ddGamma2 (Multiset.mem_add.mpr (Or.inr hEq))
              (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc))
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) d₂)
        | @ddPi2 m G' D' P' S' χ b c hEq hEb hEc d₁ d₂ =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            rcases Multiset.mem_cons.mp hEq with rfl | hEq'
            · have s₁ : Derivable v ⟨Γ₁ + Γ₂ + G₃,
                  (χ.openParam b).toFormula ::ₘ (Δ₁ + Δ₂ + D₃),
                  Λ₁ + Λ₂ + P₃, Θ₁ + Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d₁)
              have s₂ : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂ + D₃,
                  .eq (.param b) (.param c) ::ₘ (Λ₁ + Λ₂ + P₃), Θ₁ + Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d₂)
              have h₂w : Derivable v ⟨.existsE (.param c) ::ₘ Γ₂, Δ₂, Λ₂,
                  .eq (.param c) (.iota χ) ::ₘ Θ₂⟩ :=
                h₂.weaken ⟨Multiset.le_cons_self _ _, le_rfl, le_rfl, le_rfl⟩
              have inv₂ := (invert_ddSigma (Multiset.mem_cons_self _ _) h₂w).2 b
              have inv₂' : Derivable v ⟨(χ.openParam b).toFormula ::ₘ
                  (.existsE (.param b) ::ₘ .existsE (.param c) ::ₘ Γ₂),
                  Δ₂, Λ₂, .eq (.param b) (.param c) ::ₘ Θ₂⟩ := by
                rcases inv₂ with ⟨k, dk⟩; exact ⟨k, swapGamma_hp dk⟩
              have t₁_raw :=
                (ihC _ (formulaComplexity_openParam_lt_paramEqDD χ b c)).1 s₁ inv₂'
              have t₁_mid : Derivable v ⟨Γ₂ + Γ₂ + (.existsE (.param b) ::ₘ
                  .existsE (.param c) ::ₘ (Γ₁ + G₃)),
                  Δ₂ + Δ₂ + (Δ₁ + D₃), Λ₂ + Λ₂ + (Λ₁ + P₃),
                  Θ₂ + Θ₂ + (.eq (.param b) (.param c) ::ₘ (Θ₁ + S₃))⟩ := by
                have hG' : Γ₁ + Γ₂ + G₃ + (.existsE (.param b) ::ₘ .existsE (.param c) ::ₘ Γ₂) =
                    Γ₂ + Γ₂ + (.existsE (.param b) ::ₘ .existsE (.param c) ::ₘ (Γ₁ + G₃)) := by
                  simp only [Multiset.add_cons]; congr 1; congr 1; ac_rfl
                have hD' : Δ₁ + Δ₂ + D₃ + Δ₂ = Δ₂ + Δ₂ + (Δ₁ + D₃) := by ac_rfl
                have hP' : Λ₁ + Λ₂ + P₃ + Λ₂ = Λ₂ + Λ₂ + (Λ₁ + P₃) := by ac_rfl
                have hS' : Θ₁ + Θ₂ + S₃ + (.eq (.param b) (.param c) ::ₘ Θ₂) =
                    Θ₂ + Θ₂ + (.eq (.param b) (.param c) ::ₘ (Θ₁ + S₃)) := by
                  rw [Multiset.add_cons, Multiset.add_cons]; congr 1; ac_rfl
                rwa [hG', hD', hP', hS'] at t₁_raw
              have t₁_c : Derivable v ⟨.existsE (.param b) ::ₘ .existsE (.param c) ::ₘ
                  (Γ₁ + Γ₂ + G₃), Δ₁ + Δ₂ + D₃, Λ₁ + Λ₂ + P₃,
                  .eq (.param b) (.param c) ::ₘ (Θ₁ + Θ₂ + S₃)⟩ := by
                have hct := contr_bisequent_add t₁_mid
                have hG' : Γ₂ + (.existsE (.param b) ::ₘ .existsE (.param c) ::ₘ (Γ₁ + G₃)) =
                    .existsE (.param b) ::ₘ .existsE (.param c) ::ₘ (Γ₁ + Γ₂ + G₃) := by
                  simp only [Multiset.add_cons]; congr 1; congr 1; ac_rfl
                have hD' : Δ₂ + (Δ₁ + D₃) = Δ₁ + Δ₂ + D₃ := by ac_rfl
                have hP' : Λ₂ + (Λ₁ + P₃) = Λ₁ + Λ₂ + P₃ := by ac_rfl
                have hS' : Θ₂ + (.eq (.param b) (.param c) ::ₘ (Θ₁ + S₃)) =
                    .eq (.param b) (.param c) ::ₘ (Θ₁ + Θ₂ + S₃) := by
                  rw [Multiset.add_cons]; congr 1; ac_rfl
                rwa [hG', hD', hP', hS'] at hct
              have t₁ : Derivable v ⟨Γ₁ + Γ₂ + G₃, Δ₁ + Δ₂ + D₃, Λ₁ + Λ₂ + P₃,
                  .eq (.param b) (.param c) ::ₘ (Θ₁ + Θ₂ + S₃)⟩ :=
                contrGamma_of_mem (Multiset.mem_add.mpr (Or.inr hEc))
                  (contrGamma_of_mem (Multiset.mem_cons_of_mem
                    (Multiset.mem_add.mpr (Or.inr hEb))) t₁_c)
              have fin := (ihC _ (formulaComplexity_paramEq_lt_paramEqDD χ b c c)).2.1 t₁ s₂
              have fin' : Derivable v ⟨(Γ₁ + Γ₂ + G₃) + (Γ₁ + Γ₂ + G₃) + 0,
                  (Δ₁ + Δ₂ + D₃) + (Δ₁ + Δ₂ + D₃) + 0,
                  (Λ₁ + Λ₂ + P₃) + (Λ₁ + Λ₂ + P₃) + 0,
                  (Θ₁ + Θ₂ + S₃) + (Θ₁ + Θ₂ + S₃) + 0⟩ := by
                simpa only [add_zero] using fin
              simpa only [add_zero] using contr_bisequent_add fin'
            · exact derivable_ddPi2 (Multiset.mem_add.mpr (Or.inr hEq'))
                (Multiset.mem_add.mpr (Or.inr hEb)) (Multiset.mem_add.mpr (Or.inr hEc))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d₁))
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapPi_hp d₂))
        | @ddSigma m G' D' P' S' χ a c hEc hfr d₁ d₂ =>
            injection hB with hG hD hP hS; subst hG hD hP hS
            obtain ⟨a', ha'⟩ := exists_fresh_param
              (Bisequent.mk (Γ₁ + Γ₂ + G₃) (Δ₁ + Δ₂ + D₃) (Λ₁ + Λ₂ + P₃)
                (.eq (.param c) (.iota χ) ::ₘ (Θ₁ + Θ₂ + S'))).params
            rw [Multiset.add_cons]
            exact derivable_ddSigma (Multiset.mem_add.mpr (Or.inr hEc))
              (Bisequent.fresh_iff_not_mem_params.mpr ha')
              (by simpa [Multiset.add_cons] using ih m (by omega) d₁)
              (by simpa [Multiset.add_cons] using ih m (by omega) (rename_ddSigma_hp a' hfr d₂))
        | @ddDelta m G' D' P' S' χ a c hEc hfr d₁ d₂ =>
            injection hB with hG hD hP hS; subst hG hP hS
            rcases multiset_cons_eq_cons_iff hD with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · obtain ⟨a', ha'⟩ := exists_fresh_param
                (Bisequent.mk (Γ₂ + G₃) (.eq (.param c) (.iota χ) ::ₘ (Δ₂ + D₃))
                  (Λ₂ + P₃) (Θ₂ + S₃)).params
              have s₁ : Derivable v ⟨Γ₂ + G₃, (χ.openParam c).toFormula ::ₘ (Δ₂ + D₃),
                  Λ₂ + P₃, Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using hI h₂ ⟨m, d₁⟩
              have s₂ : Derivable v ⟨.existsE (.param a') ::ₘ (Γ₂ + G₃),
                  .eq (.param a') (.param c) ::ₘ (Δ₂ + D₃),
                  (χ.openParam a').toFormula ::ₘ (Λ₂ + P₃), Θ₂ + S₃⟩ := by
                simpa [Multiset.add_cons] using
                  hI h₂ ⟨m, swapPi_hp (rename_ddDelta_hp a' hfr d₂)⟩
              have hd := derivable_ddDelta (Multiset.mem_add.mpr (Or.inr hEc))
                (Bisequent.fresh_iff_not_mem_params.mpr ha') s₁ s₂
              exact derivable_rot231 (hO hd h₁)
            · obtain ⟨a', ha'⟩ := exists_fresh_param
                (Bisequent.mk (Γ₁ + Γ₂ + G₃) (.eq (.param c) (.iota χ) ::ₘ (Δ₁ + Δ₂ + u))
                  (Λ₁ + Λ₂ + P₃) (Θ₁ + Θ₂ + S₃)).params
              rw [Multiset.add_cons]
              exact derivable_ddDelta (Multiset.mem_add.mpr (Or.inr hEc))
                (Bisequent.fresh_iff_not_mem_params.mpr ha')
                (by simpa [Multiset.add_cons] using ih m (by omega) (swapDelta_hp d₁))
                (by
                  simpa [Multiset.add_cons] using
                    ih m (by omega) (swapDelta_hp (swapPi_hp (rename_ddDelta_hp a' hfr d₂))))

/-! ### Theorem 2: Simultaneous cut admissibility (`main.tex:842-844`) -/

/-- Simultaneous admissibility of `(O-Cut)`, `(I-Cut)`, `(R-Cut)`, and `(3-Cut)` for every
sentence `φ`, proved by strong induction on `φ.complexity`. -/
theorem cutAt_all (v : KleeneVariant) (φ : Sentence) : CutAt v φ := by
  suffices h : ∀ d : ℕ, ∀ ψ : Sentence, ψ.complexity = d → CutAt v ψ from
    h φ.complexity φ rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro ψ hψ
      have ihC : ∀ χ : Sentence, χ.complexity < ψ.complexity → CutAt v χ :=
        fun χ hlt ↦ ih χ.complexity (hψ ▸ hlt) χ rfl
      have hO : OCut v ψ := oCut_step ihC
      have hI : ICut v ψ := iCut_step ihC
      have hR : RCut v ψ := rCut_of_oCut hO
      have h3 : ThreeCut v ψ := threeCut_step ihC hO hI
      exact ⟨hO, hI, hR, h3⟩

/-- **Admissibility of `(O-Cut)` (`main.tex:820`)** in both `K₃` and `K₃^w`. -/
theorem oCut_admissible {v : KleeneVariant} {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    {φ : Sentence}
    (h₁ : Derivable v ⟨Γ₁, φ ::ₘ Δ₁, Λ₁, Θ₁⟩)
    (h₂ : Derivable v ⟨φ ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩) :
    Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ :=
  (cutAt_all v φ).1 h₁ h₂

/-- **Admissibility of `(I-Cut)` (`main.tex:824`)** in both `K₃` and `K₃^w`. -/
theorem iCut_admissible {v : KleeneVariant} {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    {φ : Sentence}
    (h₁ : Derivable v ⟨Γ₁, Δ₁, Λ₁, φ ::ₘ Θ₁⟩)
    (h₂ : Derivable v ⟨Γ₂, Δ₂, φ ::ₘ Λ₂, Θ₂⟩) :
    Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ :=
  (cutAt_all v φ).2.1 h₁ h₂

/-- **Admissibility of `(R-Cut)` (`main.tex:828`)** in both `K₃` and `K₃^w`. -/
theorem rCut_admissible {v : KleeneVariant} {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence}
    {φ : Sentence}
    (h₁ : Derivable v ⟨Γ₁, Δ₁, φ ::ₘ Λ₁, Θ₁⟩)
    (h₂ : Derivable v ⟨Γ₂, φ ::ₘ Δ₂, Λ₂, Θ₂⟩) :
    Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩ :=
  (cutAt_all v φ).2.2.1 h₁ h₂

/-- **Admissibility of `(3-Cut)` (`main.tex:832-835`)** in both `K₃` and `K₃^w`. -/
theorem threeCut_admissible {v : KleeneVariant}
    {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ Γ₃ Δ₃ Λ₃ Θ₃ : Multiset Sentence} {φ : Sentence}
    (h₁ : Derivable v ⟨φ ::ₘ Γ₁, Δ₁, Λ₁, Θ₁⟩)
    (h₂ : Derivable v ⟨Γ₂, Δ₂, Λ₂, φ ::ₘ Θ₂⟩)
    (h₃ : Derivable v ⟨Γ₃, φ ::ₘ Δ₃, φ ::ₘ Λ₃, Θ₃⟩) :
    Derivable v ⟨Γ₁ + Γ₂ + Γ₃, Δ₁ + Δ₂ + Δ₃, Λ₁ + Λ₂ + Λ₃, Θ₁ + Θ₂ + Θ₃⟩ :=
  (cutAt_all v φ).2.2.2 h₁ h₂ h₃

/-- **Theorem 2 (Cut Admissibility, `main.tex:842-844`)**: all six cut rules of Figure 7 —
`(E-Cut)`, `(L-Cut)`, `(O-Cut)`, `(I-Cut)`, `(R-Cut)`, and `(3-Cut)` — are admissible in both
the strong Kleene (`K₃`) and weak Kleene (`K₃^w`) bisequent calculi. -/
theorem cut_admissibility (v : KleeneVariant) :
    (∀ {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence} {t : ClosedTerm},
      Derivable v ⟨Γ₁, Δ₁, Λ₁, .existsE t ::ₘ Θ₁⟩ →
      Derivable v ⟨.existsE t ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩ →
      Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩) ∧
    (∀ {Γ₁ Δ₁ Λ₁ Θ₁ Γ₂ Δ₂ Λ₂ Θ₂ : Multiset Sentence} {A : Sentence},
      A.IsRegularAtom → (∀ t ∈ A.atomArgs, .existsE t ∈ Γ₁) →
      Derivable v ⟨Γ₁, Δ₁, Λ₁, A ::ₘ Θ₁⟩ →
      Derivable v ⟨A ::ₘ Γ₂, Δ₂, Λ₂, Θ₂⟩ →
      Derivable v ⟨Γ₁ + Γ₂, Δ₁ + Δ₂, Λ₁ + Λ₂, Θ₁ + Θ₂⟩) ∧
    (∀ φ : Sentence, OCut v φ) ∧
    (∀ φ : Sentence, ICut v φ) ∧
    (∀ φ : Sentence, RCut v φ) ∧
    (∀ φ : Sentence, ThreeCut v φ) :=
  ⟨eCut_admissible, lCut_admissible,
   fun φ ↦ (cutAt_all v φ).1, fun φ ↦ (cutAt_all v φ).2.1,
   fun φ ↦ (cutAt_all v φ).2.2.1, fun φ ↦ (cutAt_all v φ).2.2.2⟩

/-! ### Deriving `(⇒ ι |)` from `(L←)` using cuts (`main.tex:692-708`) -/

/-- Auxiliary unfolding: opening the inner body of `lambertConv φ` at outer parameter `c`
and inner parameter `a` gives `φ[x/a] → c = a`. -/
private theorem openParam_lambertConv_body (φ : BaseFormula 1) (c : ℕ) :
    (Formula.imp
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))
      (.eq (.bvar 0) (.iota φ))).openParam c =
    .imp (.and (φ.openParam c).toFormula
      (.all (.imp (φ.toFormula) (.eq (.param c) (.bvar 0)))))
      (.eq (.param c) (.iota φ)) := by
  have hlift : (liftUnderOuter φ).bind (Term.liftEnv (fun _ : Fin 1 ↦ Term.param c)) =
      φ.toFormula := by
    simp only [liftUnderOuter_eq]
    rw [BaseFormula.toFormula_bind, Formula.bind_bind]
    have hfun : (fun i : Fin 1 ↦ (BaseTerm.toTerm (BaseTerm.bvar (0 : Fin 2))).bind
        (Term.liftEnv (fun _ : Fin 1 ↦ Term.param c))) = (fun i : Fin 1 ↦ Term.bvar i) := by
      funext ⟨val, hlt⟩
      have : val = 0 := by omega
      subst this; rfl
    have hbind_id : ∀ {k : ℕ} (χ : Formula k), χ.bind (fun i ↦ .bvar i) = χ := by
      intro k χ
      have ht : ∀ {m : ℕ} (t : Term m), t.bind (fun i ↦ .bvar i) = t := by
        intro m t; cases t <;> rfl
      induction χ with
      | pred ar p ts => simp only [Formula.bind_pred]; congr 1; funext i; exact ht (ts i)
      | existsE t => simp [ht]
      | eq t₁ t₂ => simp [ht]
      | neg _ ih => simp [ih]
      | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | @all m _ ih =>
          simp only [Formula.bind_all]
          have he : Term.liftEnv (fun i : Fin m ↦ Term.bvar i) =
              (fun i : Fin (m + 1) ↦ Term.bvar i) := by
            funext i; refine Fin.cases rfl (fun j ↦ rfl) i
          rw [he, ih]
    rw [hfun, hbind_id]
  simp [BaseFormula.toFormula_openParam, hlift]
  rfl

/-- **Example derivation of `(⇒ ι |)` from `(L←)` using cuts (`main.tex:692-708`)**:
given `E c ∈ Γ`, a fresh parameter `a`, the two premises of `(⇒ ι |)` (with `c = a` matching
`main.tex:697`), and the axiomatic sequent `⇒ (L←) | ⇒`, the conclusion
`Γ ⇒ c = ιx φ, Δ | Λ ⇒ Θ` is derivable in `K₃` via `(⇒ → |)`, `(⇒ ∀ |)`, `(⇒ ∧ |)`,
and `(O-Cut)` without invoking `(⇒ ι |)`. -/
theorem derivable_ddDelta_of_lambertConv {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {a c : ℕ}
    (hEc : .existsE (.param c) ∈ Γ)
    (hfr : Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩)
    (h₁ : Derivable .strong ⟨Γ, (φ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩)
    (h₂ : Derivable .strong ⟨.existsE (.param a) ::ₘ Γ, .eq (.param c) (.param a) ::ₘ Δ,
      (φ.openParam a).toFormula ::ₘ Λ, Θ⟩)
    (hL : Derivable .strong ⟨0, lambertConv φ ::ₘ 0, 0, 0⟩) :
    Derivable .strong ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
  let ψAll : Formula 1 := .imp φ.toFormula (.eq (.param c) (.bvar 0))
  let ψAnd : Sentence := .and (φ.openParam c).toFormula (.all ψAll)
  have hopen_all : ψAll.openParam a =
      .imp (φ.openParam a).toFormula (.eq (.param c) (.param a)) := by
    simp [ψAll, BaseFormula.toFormula_openParam]
  have hfr_all : Bisequent.Fresh a ⟨Γ, .all ψAll ::ₘ Δ, Λ, Θ⟩ := by
    refine ⟨hfr.1, fun χ hχ ↦ ?_, hfr.2.2.1, hfr.2.2.2⟩
    rcases Multiset.mem_cons.mp hχ with rfl | hχ'
    · have ha_eq := hfr.2.1 (.eq (.param c) (.iota φ)) (Multiset.mem_cons_self _ _)
      simpa [ψAll, BaseFormula.params_toFormula] using ha_eq
    · exact hfr.2.1 χ (Multiset.mem_cons_of_mem hχ')
  have hstep1 : Derivable .strong ⟨.existsE (.param a) ::ₘ Γ,
      ψAll.openParam a ::ₘ Δ, Λ, Θ⟩ := by
    rw [hopen_all]
    exact derivable_impDeltaStrong h₂
  have hstep2 : Derivable .strong ⟨Γ, .all ψAll ::ₘ Δ, Λ, Θ⟩ :=
    derivable_allDelta hfr_all hstep1
  have hstep3 : Derivable .strong ⟨Γ, ψAnd ::ₘ Δ, Λ, Θ⟩ :=
    derivable_andDelta h₁ hstep2
  -- Derive `Ec, (L←) ⇒ (ψAnd → c = ιx φ) | ⇒` by `(∀ ⇒ |)`.
  have hinst : Derivable .strong ⟨lambertConv φ ::ₘ .existsE (.param c) ::ₘ 0,
      .imp ψAnd (.eq (.param c) (.iota φ)) ::ₘ 0, 0, 0⟩ := by
    refine derivable_allGamma (b := c)
      (φ := .imp (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))
        (.eq (.bvar 0) (.iota φ)))
      (by simp) (by simp [lambertConv_eq]) ?_
    rw [openParam_lambertConv_body]
    exact generalised_axiom_2 .strong (.imp ψAnd (.eq (.param c) (.iota φ))) _ _ _ _
  -- Derive `(ψAnd → c = ιx φ), ψAnd ⇒ c = ιx φ | ⇒` by `(→ ⇒ |)`.
  have hmp : Derivable .strong ⟨.imp ψAnd (.eq (.param c) (.iota φ)) ::ₘ ψAnd ::ₘ 0,
      .eq (.param c) (.iota φ) ::ₘ 0, 0, 0⟩ :=
    derivable_impGammaStrong
      (generalised_axiom_1 .strong ψAnd 0 (.eq (.param c) (.iota φ) ::ₘ 0) 0 0)
      (generalised_axiom_2 .strong (.eq (.param c) (.iota φ)) (ψAnd ::ₘ 0) 0 0 0)
  -- Cut `hL` with `hinst`, then with `hmp`, then with `hstep3`.
  have hcut1 : Derivable .strong ⟨.existsE (.param c) ::ₘ 0,
      .imp ψAnd (.eq (.param c) (.iota φ)) ::ₘ 0, 0, 0⟩ := by
    simpa only [zero_add] using oCut_admissible hL hinst
  have hcut2 : Derivable .strong ⟨ψAnd ::ₘ .existsE (.param c) ::ₘ 0,
      .eq (.param c) (.iota φ) ::ₘ 0, 0, 0⟩ := by
    have h := oCut_admissible hcut1 hmp
    have hG : (.existsE (.param c) ::ₘ 0) + (ψAnd ::ₘ 0) =
        ψAnd ::ₘ .existsE (.param c) ::ₘ 0 := by
      rw [Multiset.cons_add, Multiset.zero_add, Multiset.cons_swap]
    simpa only [hG, zero_add] using h
  have hcut3 : Derivable .strong ⟨.existsE (.param c) ::ₘ Γ,
      .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
    have h := oCut_admissible hstep3 hcut2
    have hG : Γ + (.existsE (.param c) ::ₘ 0) = .existsE (.param c) ::ₘ Γ := by
      rw [Multiset.add_cons, add_zero]
    have hD : Δ + (.eq (.param c) (.iota φ) ::ₘ 0) = .eq (.param c) (.iota φ) ::ₘ Δ := by
      rw [Multiset.add_cons, add_zero]
    simpa only [hG, hD, add_zero] using h
  exact contrGamma_of_mem hEc hcut3

end Papers.arxiv_2412_01712

end
