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

public import Papers.arxiv_2412_01712.Calculus
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Derived Sequents, Generalized Axioms, Leibniz's Law, and Lambert's Principles

This module proves the core derived-rule results from Sections 3–4 of Indrzejczak and
Petrukhin (`arXiv:2412.01712`):

## Main results

- `generalised_axiom_1`, `generalised_axiom_2`, `generalised_axiom_3`,
  `generalised_axiom_4`: **Lemma 5 (Generalisation of axioms, `main.tex:717-724`)**.
- `lem_exists_bisequent`: **Lemma 3 (`main.tex:624-628`)**, showing
  `⊢ Γ ⇒ Δ, φ | φ, Π ⇒ Σ` whenever every top-level term of `φ` has `E t ∈ Γ`.
- `leibniz_law`: **Lemma 4 (Leibniz Law, `main.tex:633-635`)**, showing
  `⊢ t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂] | Π ⇒ Σ` for every formula `φ`.
- `derivable_lambertImp`, `derivable_lambertConv`: syntactic derivations of Lambert's
  principles `(L→)` and `(L←)` in both strong Kleene (`K₃`) and weak Kleene (`K₃^w`)
  bisequent calculi (`main.tex:640-690`).
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Helper combinators for unbounded `Derivable` -/

private theorem multiset_swap_le {α : Type*} (a b : α) (s : Multiset α) :
    a ::ₘ b ::ₘ s ≤ b ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap]

private theorem multiset_rot3_le {α : Type*} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s ≤ b ::ₘ c ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b, Multiset.cons_swap a c]

private theorem Derivable.swapGamma {v : KleeneVariant} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence} (h : Derivable v ⟨a ::ₘ b ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨b ::ₘ a ::ₘ Γ, Δ, Λ, Θ⟩ :=
  h.weaken ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩

private theorem Derivable.swapDelta {v : KleeneVariant} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence} (h : Derivable v ⟨Γ, a ::ₘ b ::ₘ Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, b ::ₘ a ::ₘ Δ, Λ, Θ⟩ :=
  h.weaken ⟨le_rfl, multiset_swap_le _ _ _, le_rfl, le_rfl⟩

private theorem Derivable.swapPi {v : KleeneVariant} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence} (h : Derivable v ⟨Γ, Δ, a ::ₘ b ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, b ::ₘ a ::ₘ Λ, Θ⟩ :=
  h.weaken ⟨le_rfl, le_rfl, multiset_swap_le _ _ _, le_rfl⟩

private theorem Derivable.swapSigma {v : KleeneVariant} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence} (h : Derivable v ⟨Γ, Δ, Λ, a ::ₘ b ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, b ::ₘ a ::ₘ Θ⟩ :=
  h.weaken ⟨le_rfl, le_rfl, le_rfl, multiset_swap_le _ _ _⟩

private theorem Derivable.rot3Gamma {v : KleeneVariant} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence} (h : Derivable v ⟨a ::ₘ b ::ₘ c ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨b ::ₘ c ::ₘ a ::ₘ Γ, Δ, Λ, Θ⟩ :=
  h.weaken ⟨multiset_rot3_le _ _ _ _, le_rfl, le_rfl, le_rfl⟩

/-- Unbounded `(⇒ ∧ |)` combinator. -/
theorem derivable_andDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) (h₂ : Derivable v ⟨Γ, ψ ::ₘ Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, .and φ ψ ::ₘ Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .andDelta (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(| → ⇒)` combinator. -/
theorem derivable_impPi {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) (h₂ : Derivable v ⟨Γ, Δ, ψ ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, .imp φ ψ ::ₘ Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .impPi (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(| ⇒ ∧)` combinator for strong Kleene. -/
theorem derivable_andSigmaStrong {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable .strong ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) (h₂ : Derivable .strong ⟨Γ, Δ, Λ, ψ ::ₘ Θ⟩) :
    Derivable .strong ⟨Γ, Δ, Λ, .and φ ψ ::ₘ Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1,
    .andSigmaStrong rfl (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(→ ⇒ |)` combinator for strong Kleene. -/
theorem derivable_impGammaStrong {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable .strong ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) (h₂ : Derivable .strong ⟨ψ ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable .strong ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1,
    .impGammaStrong rfl (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(| ∧ ⇒)` combinator for weak Kleene. -/
theorem derivable_andPiWeak {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable .weak ⟨Γ, Δ, φ ::ₘ ψ ::ₘ Λ, Θ⟩)
    (h₂ : Derivable .weak ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩)
    (h₃ : Derivable .weak ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩) :
    Derivable .weak ⟨Γ, Δ, .and φ ψ ::ₘ Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩; rcases h₃ with ⟨n₃, d₃⟩
  let m := max n₁ (max n₂ n₃)
  exact ⟨m + 1, .andPiWeak rfl
    (d₁.mono (le_max_left _ _))
    (d₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (d₃.mono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-- Unbounded `(| ⇒ ∧)` combinator for weak Kleene. -/
theorem derivable_andSigmaWeak {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable .weak ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩)
    (h₂ : Derivable .weak ⟨φ ::ₘ Γ, Δ, Λ, ψ ::ₘ Θ⟩)
    (h₃ : Derivable .weak ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩) :
    Derivable .weak ⟨Γ, Δ, Λ, .and φ ψ ::ₘ Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩; rcases h₃ with ⟨n₃, d₃⟩
  let m := max n₁ (max n₂ n₃)
  exact ⟨m + 1, .andSigmaWeak rfl
    (d₁.mono (le_max_left _ _))
    (d₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (d₃.mono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-- Unbounded `(⇒ → |)` combinator for weak Kleene. -/
theorem derivable_impDeltaWeak {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable .weak ⟨Γ, ψ ::ₘ Δ, φ ::ₘ Λ, Θ⟩)
    (h₂ : Derivable .weak ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩)
    (h₃ : Derivable .weak ⟨Γ, ψ ::ₘ Δ, ψ ::ₘ Λ, Θ⟩) :
    Derivable .weak ⟨Γ, .imp φ ψ ::ₘ Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩; rcases h₃ with ⟨n₃, d₃⟩
  let m := max n₁ (max n₂ n₃)
  exact ⟨m + 1, .impDeltaWeak rfl
    (d₁.mono (le_max_left _ _))
    (d₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (d₃.mono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-- Unbounded `(→ ⇒ |)` combinator for weak Kleene. -/
theorem derivable_impGammaWeak {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h₁ : Derivable .weak ⟨φ ::ₘ ψ ::ₘ Γ, Δ, Λ, Θ⟩)
    (h₂ : Derivable .weak ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩)
    (h₃ : Derivable .weak ⟨ψ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩) :
    Derivable .weak ⟨.imp φ ψ ::ₘ Γ, Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩; rcases h₃ with ⟨n₃, d₃⟩
  let m := max n₁ (max n₂ n₃)
  exact ⟨m + 1, .impGammaWeak rfl
    (d₁.mono (le_max_left _ _))
    (d₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (d₃.mono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-! ### Lemma 5 (Generalisation of axioms, `main.tex:717-724`) & Lemma 3 (`main.tex:624-628`) -/

/-- **Lemma 5 (parts 1–3, `main.tex:717-721`)**: generalized identity axioms for every
sentence `φ`, proved simultaneously by strong induction on `φ.complexity`. -/
theorem generalised_axioms_123 (v : KleeneVariant) :
    ∀ {k : ℕ} (φ : Sentence), φ.complexity ≤ k →
      (∀ Γ Δ Λ Θ, Derivable v ⟨φ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩) ∧
      (∀ Γ Δ Λ Θ, Derivable v ⟨φ ::ₘ Γ, φ ::ₘ Δ, Λ, Θ⟩) ∧
      (∀ Γ Δ Λ Θ, Derivable v ⟨Γ, Δ, φ ::ₘ Λ, φ ::ₘ Θ⟩) := by
  intro k
  induction k with
  | zero =>
      intro φ hle
      have := φ.complexity_pos
      omega
  | succ k ih =>
      intro φ hle
      cases φ with
      | pred ar p ts =>
          exact ⟨fun _ _ _ _ ↦ ⟨0, .ax (Or.inl ⟨.pred ar p ts, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)⟩,
            fun _ _ _ _ ↦ ⟨0, .ax (Or.inr (Or.inl ⟨.pred ar p ts, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))⟩,
            fun _ _ _ _ ↦ ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨.pred ar p ts, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩⟩
      | existsE t =>
          exact ⟨fun _ _ _ _ ↦ ⟨0, .ax (Or.inl ⟨.existsE t, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)⟩,
            fun _ _ _ _ ↦ ⟨0, .ax (Or.inr (Or.inl ⟨.existsE t, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))⟩,
            fun _ _ _ _ ↦ ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨.existsE t, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩⟩
      | eq t₁ t₂ =>
          exact ⟨fun _ _ _ _ ↦ ⟨0, .ax (Or.inl ⟨.eq t₁ t₂, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)⟩,
            fun _ _ _ _ ↦ ⟨0, .ax (Or.inr (Or.inl ⟨.eq t₁ t₂, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))⟩,
            fun _ _ _ _ ↦ ⟨0, .ax (Or.inr (Or.inr (Or.inl ⟨.eq t₁ t₂, trivial,
              Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩⟩
      | neg φ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          obtain ⟨ih1, ih2, ih3⟩ := ih φ hφ
          refine ⟨fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_⟩
          · obtain ⟨n, d⟩ := ih1 Γ Δ Λ Θ
            exact ⟨n + 2, .negGamma (weaken_hp (.negSigma d)
              ⟨le_rfl, le_rfl, le_rfl, multiset_swap_le _ _ _⟩)⟩
          · obtain ⟨n, d⟩ := ih3 Γ Δ Λ Θ
            exact ⟨n + 2, .negGamma (.negDelta d)⟩
          · obtain ⟨n, d⟩ := ih2 Γ Δ Λ Θ
            exact ⟨n + 2, .negPi (.negSigma d)⟩
      | and φ ψ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          have hψ : ψ.complexity ≤ k := by simp at hle; omega
          obtain ⟨ihφ1, ihφ2, ihφ3⟩ := ih φ hφ
          obtain ⟨ihψ1, ihψ2, ihψ3⟩ := ih ψ hψ
          refine ⟨fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_⟩
          · cases v with
            | strong =>
                obtain ⟨n, d⟩ := derivable_andSigmaStrong
                  (ihφ1 (ψ ::ₘ Γ) Δ Λ Θ)
                  (ihψ1 (φ ::ₘ Γ) Δ Λ Θ).swapGamma
                exact ⟨n + 1, .andGamma d⟩
            | weak =>
                have d1 := ihφ1 (ψ ::ₘ Γ) Δ Λ (ψ ::ₘ Θ)
                have d2 := (ihψ1 (φ ::ₘ φ ::ₘ Γ) Δ Λ Θ).rot3Gamma
                have d3 := (ihφ1 (ψ ::ₘ ψ ::ₘ Γ) Δ Λ Θ).swapGamma
                obtain ⟨n, d⟩ := derivable_andSigmaWeak d1 d2 d3
                exact ⟨n + 1, .andGamma d⟩
          · obtain ⟨n, d⟩ := derivable_andDelta
              (ihφ2 (ψ ::ₘ Γ) Δ Λ Θ)
              (ihψ2 (φ ::ₘ Γ) Δ Λ Θ).swapGamma
            exact ⟨n + 1, .andGamma d⟩
          · cases v with
            | strong =>
                obtain ⟨n, d⟩ := derivable_andSigmaStrong
                  (ihφ3 Γ Δ (ψ ::ₘ Λ) Θ)
                  (ihψ3 Γ Δ (φ ::ₘ Λ) Θ).swapPi
                exact ⟨n + 1, .andPiStrong rfl d⟩
            | weak =>
                have b1 := derivable_andSigmaWeak
                  (ihφ3 Γ Δ (ψ ::ₘ Λ) (ψ ::ₘ Θ))
                  (ihψ3 (φ ::ₘ Γ) Δ (φ ::ₘ Λ) Θ).swapPi
                  (ihφ3 (ψ ::ₘ Γ) Δ (ψ ::ₘ Λ) Θ)
                have b2 := derivable_andSigmaWeak
                  (ihφ3 Γ (φ ::ₘ Δ) Λ (ψ ::ₘ Θ))
                  (ihφ2 Γ Δ (φ ::ₘ Λ) (ψ ::ₘ Θ))
                  (ihφ3 (ψ ::ₘ Γ) (φ ::ₘ Δ) Λ Θ)
                have b3 := derivable_andSigmaWeak
                  (ihψ3 Γ (ψ ::ₘ Δ) Λ (φ ::ₘ Θ)).swapSigma
                  (ihψ3 (φ ::ₘ Γ) (ψ ::ₘ Δ) Λ Θ)
                  (ihψ2 Γ Δ (ψ ::ₘ Λ) (φ ::ₘ Θ))
                exact derivable_andPiWeak b1 b2 b3
      | imp φ ψ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          have hψ : ψ.complexity ≤ k := by simp at hle; omega
          obtain ⟨ihφ1, ihφ2, ihφ3⟩ := ih φ hφ
          obtain ⟨ihψ1, ihψ2, ihψ3⟩ := ih ψ hψ
          refine ⟨fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_⟩
          · cases v with
            | strong =>
                obtain ⟨n, d⟩ := derivable_impGammaStrong
                  (ihφ1 Γ Δ Λ (ψ ::ₘ Θ))
                  (ihψ1 (φ ::ₘ Γ) Δ Λ Θ)
                exact ⟨n + 1, .impSigma (weaken_hp d
                  ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩)⟩
            | weak =>
                obtain ⟨n, d⟩ := derivable_impGammaWeak
                  (ihψ1 (φ ::ₘ φ ::ₘ Γ) Δ Λ Θ).swapGamma
                  (ihφ1 Γ Δ Λ (ψ ::ₘ ψ ::ₘ Θ))
                  (ihφ1 (ψ ::ₘ Γ) Δ Λ (ψ ::ₘ Θ)).swapGamma
                exact ⟨n + 1, .impSigma (weaken_hp d
                  ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩)⟩
          · cases v with
            | strong =>
                obtain ⟨n, d⟩ := derivable_impGammaStrong
                  (ihφ3 Γ (ψ ::ₘ Δ) Λ Θ)
                  (ihψ2 Γ Δ (φ ::ₘ Λ) Θ)
                exact ⟨n + 1, .impDeltaStrong rfl d⟩
            | weak =>
                have b1 := derivable_impGammaWeak
                  (ihψ2 (φ ::ₘ Γ) Δ (φ ::ₘ Λ) Θ).swapGamma
                  (ihφ3 Γ (ψ ::ₘ Δ) Λ (ψ ::ₘ Θ))
                  (ihψ2 Γ Δ (φ ::ₘ Λ) (φ ::ₘ Θ))
                have b2 := derivable_impGammaWeak
                  (ihφ2 (ψ ::ₘ Γ) Δ (φ ::ₘ Λ) Θ)
                  (ihφ3 Γ (φ ::ₘ Δ) Λ (ψ ::ₘ Θ))
                  (ihφ3 (ψ ::ₘ Γ) (φ ::ₘ Δ) Λ Θ)
                have b3 := derivable_impGammaWeak
                  (ihψ2 (φ ::ₘ Γ) Δ (ψ ::ₘ Λ) Θ).swapGamma
                  (ihψ3 Γ (ψ ::ₘ Δ) Λ (φ ::ₘ Θ)).swapSigma
                  (ihψ2 Γ Δ (ψ ::ₘ Λ) (φ ::ₘ Θ))
                exact derivable_impDeltaWeak b1 b2 b3
          · obtain ⟨n, d⟩ := derivable_impPi
              (ihφ2 Γ Δ Λ (ψ ::ₘ Θ))
              (ihψ3 (φ ::ₘ Γ) Δ Λ Θ)
            exact ⟨n + 1, .impSigma d⟩
      | all φ =>
          refine ⟨fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_, fun Γ Δ Λ Θ ↦ ?_⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk (.all φ ::ₘ Γ) Δ Λ (.all φ ::ₘ Θ)).params
            have hcomp : (φ.openParam a).complexity ≤ k := by
              rw [Formula.complexity_openParam]; simp at hle; omega
            obtain ⟨n, d⟩ := (ih (φ.openParam a) hcomp).1
              (.existsE (.param a) ::ₘ .all φ ::ₘ Γ) Δ Λ Θ
            have d' : DerivableH v (n + 1)
                ⟨.existsE (.param a) ::ₘ .all φ ::ₘ Γ, Δ, Λ, φ.openParam a ::ₘ Θ⟩ :=
              .allGamma (Multiset.mem_cons_self _ _)
                (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d
            exact ⟨n + 2, .allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha) d'⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk (.all φ ::ₘ Γ) (.all φ ::ₘ Δ) Λ Θ).params
            have hcomp : (φ.openParam a).complexity ≤ k := by
              rw [Formula.complexity_openParam]; simp at hle; omega
            obtain ⟨n, d⟩ := (ih (φ.openParam a) hcomp).2.1
              (.existsE (.param a) ::ₘ .all φ ::ₘ Γ) Δ Λ Θ
            have d' : DerivableH v (n + 1)
                ⟨.existsE (.param a) ::ₘ .all φ ::ₘ Γ, φ.openParam a ::ₘ Δ, Λ, Θ⟩ :=
              .allGamma (Multiset.mem_cons_self _ _)
                (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) d
            exact ⟨n + 2, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) d'⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk Γ Δ (.all φ ::ₘ Λ) (.all φ ::ₘ Θ)).params
            have hcomp : (φ.openParam a).complexity ≤ k := by
              rw [Formula.complexity_openParam]; simp at hle; omega
            obtain ⟨n, d⟩ := (ih (φ.openParam a) hcomp).2.2
              (.existsE (.param a) ::ₘ Γ) Δ (.all φ ::ₘ Λ) Θ
            have d' : DerivableH v (n + 1)
                ⟨.existsE (.param a) ::ₘ Γ, Δ, .all φ ::ₘ Λ, φ.openParam a ::ₘ Θ⟩ :=
              .allPi (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) d
            exact ⟨n + 2, .allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha) d'⟩

/-- **Lemma 5(1)** (`main.tex:719`): `⊢ φ, Γ ⇒ Δ | Π ⇒ Σ, φ`. -/
theorem generalised_axiom_1 (v : KleeneVariant) (φ : Sentence) (Γ Δ Λ Θ : Multiset Sentence) :
    Derivable v ⟨φ ::ₘ Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  (generalised_axioms_123 v φ le_rfl).1 Γ Δ Λ Θ

/-- **Lemma 5(2)** (`main.tex:720`): `⊢ φ, Γ ⇒ Δ, φ | Π ⇒ Σ`. -/
theorem generalised_axiom_2 (v : KleeneVariant) (φ : Sentence) (Γ Δ Λ Θ : Multiset Sentence) :
    Derivable v ⟨φ ::ₘ Γ, φ ::ₘ Δ, Λ, Θ⟩ :=
  (generalised_axioms_123 v φ le_rfl).2.1 Γ Δ Λ Θ

/-- **Lemma 5(3)** (`main.tex:721`): `⊢ Γ ⇒ Δ | φ, Π ⇒ Σ, φ`. -/
theorem generalised_axiom_3 (v : KleeneVariant) (φ : Sentence) (Γ Δ Λ Θ : Multiset Sentence) :
    Derivable v ⟨Γ, Δ, φ ::ₘ Λ, φ ::ₘ Θ⟩ :=
  (generalised_axioms_123 v φ le_rfl).2.2 Γ Δ Λ Θ

private theorem mem_topTerms_bind {n m : ℕ} (ρ : Fin n → Term m) (ψ : Formula n) (t : Term m)
    (ht : t ∈ (ψ.bind ρ).topTerms) :
    ∃ u ∈ ψ.topTerms, t = u.bind ρ := by
  induction ψ generalizing m with
  | pred k p ts =>
      simp only [Formula.bind_pred, Formula.topTerms_pred, List.mem_ofFn] at ht ⊢
      rcases ht with ⟨i, rfl⟩
      exact ⟨ts i, ⟨i, rfl⟩, rfl⟩
  | existsE u =>
      simp only [Formula.bind_existsE, Formula.topTerms_existsE, List.mem_singleton] at ht ⊢
      exact ⟨u, rfl, ht⟩
  | eq t₁ t₂ =>
      simp only [Formula.bind_eq, Formula.topTerms_eq, List.mem_cons, List.not_mem_nil,
        or_false] at ht ⊢
      rcases ht with rfl | rfl
      · exact ⟨t₁, Or.inl rfl, rfl⟩
      · exact ⟨t₂, Or.inr rfl, rfl⟩
  | neg ψ ih => exact ih ρ t ht
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.bind_and, Formula.topTerms_and, List.mem_append] at ht ⊢
      rcases ht with h | h
      · rcases ih₁ ρ t h with ⟨u, hu, rfl⟩; exact ⟨u, Or.inl hu, rfl⟩
      · rcases ih₂ ρ t h with ⟨u, hu, rfl⟩; exact ⟨u, Or.inr hu, rfl⟩
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.bind_imp, Formula.topTerms_imp, List.mem_append] at ht ⊢
      rcases ht with h | h
      · rcases ih₁ ρ t h with ⟨u, hu, rfl⟩; exact ⟨u, Or.inl hu, rfl⟩
      · rcases ih₂ ρ t h with ⟨u, hu, rfl⟩; exact ⟨u, Or.inr hu, rfl⟩
  | all ψ ih =>
      simp only [Formula.bind_all, Formula.topTerms_all, List.mem_filterMap] at ht ⊢
      rcases ht with ⟨w, hw, hfw⟩
      rcases ih (Term.liftEnv ρ) w hw with ⟨u, hu, rfl⟩
      cases u with
      | param a =>
          simp only [Term.bind_param, Option.some.injEq] at hfw
          cases hfw
          exact ⟨.param a, ⟨.param a, hu, rfl⟩, rfl⟩
      | bvar i =>
          refine Fin.cases ?_ ?_ i hu hfw
          · intro _ h0; simp at h0
          · intro j huj hj
            simp only [Term.bind_bvar, Term.liftEnv_succ] at hj
            cases hρj : ρ j with
            | param a =>
                rw [hρj] at hj; cases hj
                exact ⟨.bvar j, ⟨.bvar j.succ, huj, by dsimp⟩, by simp [hρj]⟩
            | bvar k =>
                rw [hρj] at hj
                have hkj : t = Term.bvar k := by
                  simpa using hj.symm
                subst hkj
                exact ⟨.bvar j, ⟨.bvar j.succ, huj, by dsimp⟩, by simp [hρj]⟩
            | iota χ =>
                rw [hρj] at hj; cases hj
                exact ⟨.bvar j, ⟨.bvar j.succ, huj, by dsimp⟩, by simp [hρj]⟩
      | iota χ =>
          simp only [Term.bind_iota, Option.some.injEq] at hfw
          cases hfw
          exact ⟨.iota χ, ⟨.iota χ, hu, rfl⟩, rfl⟩

/-- **Lemma 3 (`main.tex:624-628`) & Lemma 5(4) (`main.tex:722`)**:
if `E t ∈ Γ` for every top-level term `t` occurring in `φ`, then
`⊢ Γ ⇒ Δ, φ | φ, Π ⇒ Σ`. -/
theorem generalised_axiom_4 (v : KleeneVariant) :
    ∀ {k : ℕ} (φ : Sentence), φ.complexity ≤ k →
      ∀ Γ Δ Λ Θ, (∀ t ∈ φ.topTerms, .existsE t ∈ Γ) →
        Derivable v ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ := by
  intro k
  induction k with
  | zero =>
      intro φ hle; have := φ.complexity_pos; omega
  | succ k ih =>
      intro φ hle Γ Δ Λ Θ hE
      cases φ with
      | pred ar p ts =>
          exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨.pred ar p ts, trivial, hE,
            Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩
      | existsE t =>
          have ht : .existsE t ∈ Γ := hE t (by simp)
          exact ⟨0, .ax (Or.inr (Or.inl ⟨.existsE t, trivial, ht, Multiset.mem_cons_self _ _⟩))⟩
      | eq t₁ t₂ =>
          exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨.eq t₁ t₂, trivial, hE,
            Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩
      | neg φ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          obtain ⟨n, d⟩ := ih φ hφ Γ Δ Λ Θ hE
          exact ⟨n + 2, .negDelta (weaken_hp (.negPi d)
            ⟨le_rfl, le_rfl, multiset_swap_le _ _ _, le_rfl⟩)⟩
      | and φ ψ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          have hψ : ψ.complexity ≤ k := by simp at hle; omega
          have hEφ : ∀ t ∈ φ.topTerms, .existsE t ∈ Γ :=
            fun t ht ↦ hE t (List.mem_append_left _ ht)
          have hEψ : ∀ t ∈ ψ.topTerms, .existsE t ∈ Γ :=
            fun t ht ↦ hE t (List.mem_append_right _ ht)
          cases v with
          | strong =>
              obtain ⟨n, d⟩ := derivable_andDelta
                (ih φ hφ Γ Δ (ψ ::ₘ Λ) Θ hEφ)
                (ih ψ hψ Γ Δ (φ ::ₘ Λ) Θ hEψ).swapPi
              exact ⟨n + 1, .andPiStrong rfl d⟩
          | weak =>
              have b1 := derivable_andDelta
                (ih φ hφ Γ Δ (ψ ::ₘ Λ) Θ hEφ)
                (ih ψ hψ Γ Δ (φ ::ₘ Λ) Θ hEψ).swapPi
              have b2 := ih φ hφ Γ (.and φ ψ ::ₘ Δ) Λ Θ hEφ
              have b3 := ih ψ hψ Γ (.and φ ψ ::ₘ Δ) Λ Θ hEψ
              exact derivable_andPiWeak b1 b2 b3
      | imp φ ψ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          have hψ : ψ.complexity ≤ k := by simp at hle; omega
          have hEφ : ∀ t ∈ φ.topTerms, .existsE t ∈ Γ :=
            fun t ht ↦ hE t (List.mem_append_left _ ht)
          have hEψ : ∀ t ∈ ψ.topTerms, .existsE t ∈ Γ :=
            fun t ht ↦ hE t (List.mem_append_right _ ht)
          cases v with
          | strong =>
              obtain ⟨n, d⟩ := derivable_impPi
                (ih φ hφ Γ (ψ ::ₘ Δ) Λ Θ hEφ)
                (ih ψ hψ Γ Δ (φ ::ₘ Λ) Θ hEψ)
              exact ⟨n + 1, .impDeltaStrong rfl (weaken_hp d
                ⟨le_rfl, le_rfl, multiset_swap_le _ _ _, le_rfl⟩)⟩
          | weak =>
              have b1 := (derivable_impPi
                (ih φ hφ Γ (ψ ::ₘ Δ) Λ Θ hEφ)
                (ih ψ hψ Γ Δ (φ ::ₘ Λ) Θ hEψ)).swapPi
              have b2 := ih φ hφ Γ Δ (.imp φ ψ ::ₘ Λ) Θ hEφ
              have b3 := ih ψ hψ Γ Δ (.imp φ ψ ::ₘ Λ) Θ hEψ
              exact derivable_impDeltaWeak b1 b2 b3
      | all φ =>
          obtain ⟨a, ha⟩ := exists_fresh_param
            (Bisequent.mk Γ (.all φ ::ₘ Δ) (.all φ ::ₘ Λ) Θ).params
          have hcomp : (φ.openParam a).complexity ≤ k := by
            rw [Formula.complexity_openParam]; simp at hle; omega
          have hEa : ∀ t ∈ (φ.openParam a).topTerms,
              .existsE t ∈ .existsE (.param a) ::ₘ Γ := by
            intro t ht
            rcases mem_topTerms_bind (fun _ ↦ .param a) φ t ht with ⟨u, hu, rfl⟩
            cases u with
            | param b =>
                exact Multiset.mem_cons_of_mem
                  (hE (.param b) (List.mem_filterMap.mpr ⟨.param b, hu, rfl⟩))
            | bvar i =>
                exact Multiset.mem_cons_self _ _
            | iota χ =>
                exact Multiset.mem_cons_of_mem
                  (hE (.iota χ) (List.mem_filterMap.mpr ⟨.iota χ, hu, rfl⟩))
          obtain ⟨n, d⟩ := ih (φ.openParam a) hcomp (.existsE (.param a) ::ₘ Γ) Δ
            (.all φ ::ₘ Λ) Θ hEa
          have d' : DerivableH v (n + 1)
              ⟨.existsE (.param a) ::ₘ Γ, φ.openParam a ::ₘ Δ, .all φ ::ₘ Λ, Θ⟩ :=
            .allPi (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) d
          exact ⟨n + 2, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) d'⟩

/-- **Lemma 3 (`main.tex:624-628`)**: explicit alias of `generalised_axiom_4`. -/
theorem lem_exists_bisequent (v : KleeneVariant) (φ : Sentence) (Γ Δ Λ Θ : Multiset Sentence)
    (hE : ∀ t ∈ φ.topTerms, .existsE t ∈ Γ) :
    Derivable v ⟨Γ, φ ::ₘ Δ, φ ::ₘ Λ, Θ⟩ :=
  generalised_axiom_4 v φ le_rfl Γ Δ Λ Θ hE

/-! ### Lemma 4 (Leibniz Law, `main.tex:633-635`) -/

private theorem leibniz_both (v : KleeneVariant) :
    ∀ {k : ℕ} (φ : Formula 1), φ.complexity ≤ k →
      ∀ (t₁ t₂ : ClosedTerm) (Γ Δ Λ Θ : Multiset Sentence),
        Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ t₁ ::ₘ Γ, φ.open₀ t₂ ::ₘ Δ, Λ, Θ⟩ ∧
        Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ t₂ ::ₘ Γ, φ.open₀ t₁ ::ₘ Δ, Λ, Θ⟩ ∧
        Derivable v ⟨.eq t₁ t₂ ::ₘ Γ, Δ, φ.open₀ t₁ ::ₘ Λ, φ.open₀ t₂ ::ₘ Θ⟩ ∧
        Derivable v ⟨.eq t₁ t₂ ::ₘ Γ, Δ, φ.open₀ t₂ ::ₘ Λ, φ.open₀ t₁ ::ₘ Θ⟩ := by
  have hbase : ∀ (A : Formula 1), A.IsAtomic → ∀ (t₁ t₂ : ClosedTerm)
      (Γ Δ Λ Θ : Multiset Sentence),
      Derivable v ⟨.eq t₁ t₂ ::ₘ A.open₀ t₁ ::ₘ Γ, A.open₀ t₂ ::ₘ Δ, Λ, Θ⟩ ∧
      Derivable v ⟨.eq t₁ t₂ ::ₘ A.open₀ t₂ ::ₘ Γ, A.open₀ t₁ ::ₘ Δ, Λ, Θ⟩ ∧
      Derivable v ⟨.eq t₁ t₂ ::ₘ Γ, Δ, A.open₀ t₁ ::ₘ Λ, A.open₀ t₂ ::ₘ Θ⟩ ∧
      Derivable v ⟨.eq t₁ t₂ ::ₘ Γ, Δ, A.open₀ t₂ ::ₘ Λ, A.open₀ t₁ ::ₘ Θ⟩ := by
    intro A hA t₁ t₂ Γ Δ Λ Θ
    have hat : ∀ t : ClosedTerm, (A.open₀ t).IsAtomic := by
      intro t; cases A <;> simp at hA ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨1, .idSubst (A := A) (t := t₁) (s := t₂) (sym := false) hA
        (.ax (Or.inl ⟨.eq t₁ t₂, trivial, Multiset.mem_cons_self _ _,
          Multiset.mem_cons_self _ _⟩))
        (.ax (Or.inl ⟨A.open₀ t₁, hat t₁,
          Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Multiset.mem_cons_self _ _⟩))
        (.ax (Or.inr (Or.inl ⟨A.open₀ t₂, hat t₂,
          Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩
    · refine ⟨1, .idSubst (A := A) (t := t₂) (s := t₁) (sym := true) hA
        (.ax (Or.inl ⟨.eq t₁ t₂, trivial, Multiset.mem_cons_self _ _,
          Multiset.mem_cons_self _ _⟩))
        (.ax (Or.inl ⟨A.open₀ t₂, hat t₂,
          Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Multiset.mem_cons_self _ _⟩))
        (.ax (Or.inr (Or.inl ⟨A.open₀ t₁, hat t₁,
          Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))⟩
    · refine ⟨1, .idSubst (A := A) (t := t₁) (s := t₂) (sym := false) hA
        (.ax (Or.inl ⟨.eq t₁ t₂, trivial, Multiset.mem_cons_self _ _,
          Multiset.mem_cons_self _ _⟩))
        (.ax (Or.inr (Or.inr (Or.inl ⟨A.open₀ t₁, hat t₁,
          Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))))
        (.ax (Or.inl ⟨A.open₀ t₂, hat t₂,
          Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))⟩
    · refine ⟨1, .idSubst (A := A) (t := t₂) (s := t₁) (sym := true) hA
        (.ax (Or.inl ⟨.eq t₁ t₂, trivial, Multiset.mem_cons_self _ _,
          Multiset.mem_cons_self _ _⟩))
        (.ax (Or.inr (Or.inr (Or.inl ⟨A.open₀ t₂, hat t₂,
          Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))))
        (.ax (Or.inl ⟨A.open₀ t₁, hat t₁,
          Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))⟩
  intro k
  induction k with
  | zero =>
      intro φ hle; have := φ.complexity_pos; omega
  | succ k ih =>
      intro φ hle t₁ t₂ Γ Δ Λ Θ
      cases φ with
      | pred ar p ts => exact hbase (.pred ar p ts) trivial t₁ t₂ Γ Δ Λ Θ
      | existsE t => exact hbase (.existsE t) trivial t₁ t₂ Γ Δ Λ Θ
      | eq u₁ u₂ => exact hbase (.eq u₁ u₂) trivial t₁ t₂ Γ Δ Λ Θ
      | neg φ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          obtain ⟨ihL1, ihL2, ihR1, ihR2⟩ := ih φ hφ t₁ t₂ Γ Δ Λ Θ
          refine ⟨?_, ?_, ?_, ?_⟩
          · obtain ⟨n, d⟩ := ihR2
            exact ⟨n + 2, .negDelta (weaken_hp (.negGamma d)
              ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩)⟩
          · obtain ⟨n, d⟩ := ihR1
            exact ⟨n + 2, .negDelta (weaken_hp (.negGamma d)
              ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩)⟩
          · obtain ⟨n, d⟩ := ihL2
            exact ⟨n + 2, .negPi (.negSigma (weaken_hp d
              ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩))⟩
          · obtain ⟨n, d⟩ := ihL1
            exact ⟨n + 2, .negPi (.negSigma (weaken_hp d
              ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩))⟩
      | and φ ψ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          have hψ : ψ.complexity ≤ k := by simp at hle; omega
          have hL : ∀ (a b : ClosedTerm) (G D L T : Multiset Sentence),
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ a ::ₘ G', φ.open₀ b ::ₘ D', L', T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ ψ.open₀ a ::ₘ G', ψ.open₀ b ::ₘ D', L', T'⟩) →
              Derivable v ⟨.eq t₁ t₂ ::ₘ (Formula.and φ ψ).open₀ a ::ₘ G,
                (Formula.and φ ψ).open₀ b ::ₘ D, L, T⟩ := by
            intro a b G D L T h1 h2
            obtain ⟨n, d⟩ := derivable_andDelta
              (h1 (ψ.open₀ a ::ₘ G) D L T).rot3Gamma
              (h2 (φ.open₀ a ::ₘ G) D L T).rot3Gamma.swapGamma
            exact ⟨n + 1, weaken_hp (.andGamma d)
              ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩⟩
          have hR : ∀ (a b : ClosedTerm) (G D L T : Multiset Sentence),
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ G', D', φ.open₀ a ::ₘ L', φ.open₀ b ::ₘ T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ G', D', ψ.open₀ a ::ₘ L', ψ.open₀ b ::ₘ T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ b ::ₘ G', φ.open₀ a ::ₘ D', L', T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ ψ.open₀ b ::ₘ G', ψ.open₀ a ::ₘ D', L', T'⟩) →
              Derivable v ⟨.eq t₁ t₂ ::ₘ G, D,
                (Formula.and φ ψ).open₀ a ::ₘ L, (Formula.and φ ψ).open₀ b ::ₘ T⟩ := by
            intro a b G D L T hRφ hRψ hLφ hLψ
            cases v with
            | strong =>
                obtain ⟨n, d⟩ := derivable_andSigmaStrong
                  (hRφ G D (ψ.open₀ a ::ₘ L) T)
                  (hRψ G D (φ.open₀ a ::ₘ L) T).swapPi
                exact ⟨n + 1, .andPiStrong rfl d⟩
            | weak =>
                have p1 := derivable_andSigmaWeak
                  (hRφ G D (ψ.open₀ a ::ₘ L) (ψ.open₀ b ::ₘ T))
                  (hRψ (φ.open₀ b ::ₘ G) D (φ.open₀ a ::ₘ L) T).swapGamma.swapPi
                  (hRφ (ψ.open₀ b ::ₘ G) D (ψ.open₀ a ::ₘ L) T).swapGamma
                have p2 := derivable_andSigmaWeak
                  (hRφ G (φ.open₀ a ::ₘ D) L (ψ.open₀ b ::ₘ T))
                  (hLφ G D (φ.open₀ a ::ₘ L) (ψ.open₀ b ::ₘ T)).swapGamma
                  (hRφ (ψ.open₀ b ::ₘ G) (φ.open₀ a ::ₘ D) L T).swapGamma
                have p3 := derivable_andSigmaWeak
                  (hRψ G (ψ.open₀ a ::ₘ D) L (φ.open₀ b ::ₘ T)).swapSigma
                  (hRψ (φ.open₀ b ::ₘ G) (ψ.open₀ a ::ₘ D) L T).swapGamma
                  (hLψ G D (ψ.open₀ a ::ₘ L) (φ.open₀ b ::ₘ T)).swapGamma
                exact derivable_andPiWeak p1 p2 p3
          refine ⟨hL t₁ t₂ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).1),
                  hL t₂ t₁ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.1),
                  hR t₁ t₂ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.2.1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.2.1)
                    (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.1),
                  hR t₂ t₁ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.2.2)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.2.2)
                    (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).1)⟩
      | imp φ ψ =>
          have hφ : φ.complexity ≤ k := by simp at hle; omega
          have hψ : ψ.complexity ≤ k := by simp at hle; omega
          have hL : ∀ (a b : ClosedTerm) (G D L T : Multiset Sentence),
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ G', D', φ.open₀ b ::ₘ L', φ.open₀ a ::ₘ T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ a ::ₘ G', φ.open₀ b ::ₘ D', L', T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ ψ.open₀ a ::ₘ G', ψ.open₀ b ::ₘ D', L', T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ G', D', ψ.open₀ b ::ₘ L', ψ.open₀ a ::ₘ T'⟩) →
              Derivable v ⟨.eq t₁ t₂ ::ₘ (Formula.imp φ ψ).open₀ a ::ₘ G,
                (Formula.imp φ ψ).open₀ b ::ₘ D, L, T⟩ := by
            intro a b G D L T hRφ hLφ hLψ hRψ
            cases v with
            | strong =>
                obtain ⟨n, d⟩ := derivable_impGammaStrong
                  (hRφ G (ψ.open₀ b ::ₘ D) L T)
                  (hLψ G D (φ.open₀ b ::ₘ L) T).swapGamma
                exact ⟨n + 1, .impDeltaStrong rfl (weaken_hp d
                  ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩)⟩
            | weak =>
                have p1 := (derivable_impGammaWeak
                  (hLψ (φ.open₀ a ::ₘ G) D (φ.open₀ b ::ₘ L) T).rot3Gamma.swapGamma
                  (hRφ G (ψ.open₀ b ::ₘ D) L (ψ.open₀ a ::ₘ T))
                  (hLψ G D (φ.open₀ b ::ₘ L) (φ.open₀ a ::ₘ T)).swapGamma).swapGamma
                have p2 := (derivable_impGammaWeak
                  (hLφ (ψ.open₀ a ::ₘ G) D (φ.open₀ b ::ₘ L) T).rot3Gamma
                  (hRφ G (φ.open₀ b ::ₘ D) L (ψ.open₀ a ::ₘ T))
                  (hRφ (ψ.open₀ a ::ₘ G) (φ.open₀ b ::ₘ D) L T).swapGamma).swapGamma
                have p3 := (derivable_impGammaWeak
                  (hLψ (φ.open₀ a ::ₘ G) D (ψ.open₀ b ::ₘ L) T).rot3Gamma.swapGamma
                  (hRψ G (ψ.open₀ b ::ₘ D) L (φ.open₀ a ::ₘ T)).swapSigma
                  (hLψ G D (ψ.open₀ b ::ₘ L) (φ.open₀ a ::ₘ T)).swapGamma).swapGamma
                exact derivable_impDeltaWeak p1 p2 p3
          have hR : ∀ (a b : ClosedTerm) (G D L T : Multiset Sentence),
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ b ::ₘ G', φ.open₀ a ::ₘ D', L', T'⟩) →
              (∀ G' D' L' T',
                Derivable v ⟨.eq t₁ t₂ ::ₘ G', D', ψ.open₀ a ::ₘ L', ψ.open₀ b ::ₘ T'⟩) →
              Derivable v ⟨.eq t₁ t₂ ::ₘ G, D,
                (Formula.imp φ ψ).open₀ a ::ₘ L, (Formula.imp φ ψ).open₀ b ::ₘ T⟩ := by
            intro a b G D L T hLφ hRψ
            obtain ⟨n, d⟩ := derivable_impPi
              (hLφ G D L (ψ.open₀ b ::ₘ T)).swapGamma
              (hRψ (φ.open₀ b ::ₘ G) D L T).swapGamma
            exact ⟨n + 1, .impSigma d⟩
          refine ⟨hL t₁ t₂ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.2.2)
                    (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.2.2),
                  hL t₂ t₁ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.2.1)
                    (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.2.1),
                  hR t₁ t₂ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).2.1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.2.1),
                  hR t₂ t₁ Γ Δ Λ Θ (fun G D L T ↦ (ih φ hφ t₁ t₂ G D L T).1)
                    (fun G D L T ↦ (ih ψ hψ t₁ t₂ G D L T).2.2.2)⟩
      | all φ =>
          have hswap : ∀ (a : ℕ) (t : ClosedTerm),
              (φ.bind (Term.liftEnv (fun _ : Fin 1 ↦ t))).openParam a =
                (φ.bind (Fin.cases (.param a) (fun _ ↦ .bvar 0))).open₀ t := by
            intro a t
            rw [Formula.openParam_eq_open₀, Formula.open₀_eq_bind, Formula.open₀_eq_bind,
              Formula.bind_bind, Formula.bind_bind]
            have hfun : (fun i : Fin 2 ↦
                (Term.liftEnv (fun _ : Fin 1 ↦ t) i).bind (fun _ : Fin 1 ↦ .param a)) =
                (fun i : Fin 2 ↦
                  (Fin.cases (motive := fun _ ↦ Term 1) (.param a)
                    (fun _ : Fin 1 ↦ Term.bvar (0 : Fin 1)) i).bind
                    (fun _ : Fin 1 ↦ t)) := by
              funext i
              match i with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ =>
                  simp only [Fin.mk_one, Fin.isValue, Nat.reduceAdd]
                  cases t with
                  | param _ => rfl
                  | bvar z => exact Fin.elim0 z
                  | iota _ => rfl
            rw [hfun]
          let φa : ℕ → Formula 1 := fun a ↦
            φ.bind (Fin.cases (motive := fun _ ↦ Term 1) (.param a) (fun _ ↦ .bvar 0))
          have hcomp : ∀ a, (φa a).complexity ≤ k := by
            intro a
            have h0 : ∀ i : Fin 2,
                (Fin.cases (motive := fun _ ↦ Term 1) (.param a)
                  (fun _ : Fin 1 ↦ Term.bvar (0 : Fin 1)) i).complexity = 0 := by
              intro i
              match i with
              | ⟨0, _⟩ => simp
              | ⟨1, _⟩ =>
                  change (Fin.cases (motive := fun _ ↦ Term 1) (.param a)
                    (fun _ : Fin 1 ↦ Term.bvar (0 : Fin 1)) (Fin.succ 0)).complexity = 0
                  rw [Fin.cases_succ]; simp
            rw [Formula.complexity_bind_zero h0]
            simp at hle; omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk (.eq t₁ t₂ ::ₘ (Formula.all φ).open₀ t₁ ::ₘ Γ)
                ((Formula.all φ).open₀ t₂ ::ₘ Δ) Λ Θ).params
            obtain ⟨n, d⟩ := (ih (φa a) (hcomp a) t₁ t₂
              (.existsE (.param a) ::ₘ (Formula.all φ).open₀ t₁ ::ₘ Γ) Δ Λ Θ).1
            rw [← hswap a t₁, ← hswap a t₂] at d
            have d1 : DerivableH v n ⟨(φ.bind (Term.liftEnv (fun _ ↦ t₁))).openParam a ::ₘ
                .existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ (Formula.all φ).open₀ t₁ ::ₘ Γ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₂))).openParam a ::ₘ Δ, Λ, Θ⟩ :=
              weaken_hp d ⟨multiset_rot3_le _ _ _ _, le_rfl, le_rfl, le_rfl⟩
            have d2 : DerivableH v (n + 1) ⟨.existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ
                (Formula.all φ).open₀ t₁ ::ₘ Γ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₂))).openParam a ::ₘ Δ, Λ, Θ⟩ :=
              .allGamma (Multiset.mem_cons_self _ _)
                (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
                d1
            exact ⟨n + 2, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) d2⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk (.eq t₁ t₂ ::ₘ (Formula.all φ).open₀ t₂ ::ₘ Γ)
                ((Formula.all φ).open₀ t₁ ::ₘ Δ) Λ Θ).params
            obtain ⟨n, d⟩ := (ih (φa a) (hcomp a) t₁ t₂
              (.existsE (.param a) ::ₘ (Formula.all φ).open₀ t₂ ::ₘ Γ) Δ Λ Θ).2.1
            rw [← hswap a t₁, ← hswap a t₂] at d
            have d1 : DerivableH v n ⟨(φ.bind (Term.liftEnv (fun _ ↦ t₂))).openParam a ::ₘ
                .existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ (Formula.all φ).open₀ t₂ ::ₘ Γ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₁))).openParam a ::ₘ Δ, Λ, Θ⟩ :=
              weaken_hp d ⟨multiset_rot3_le _ _ _ _, le_rfl, le_rfl, le_rfl⟩
            have d2 : DerivableH v (n + 1) ⟨.existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ
                (Formula.all φ).open₀ t₂ ::ₘ Γ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₁))).openParam a ::ₘ Δ, Λ, Θ⟩ :=
              .allGamma (Multiset.mem_cons_self _ _)
                (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
                d1
            exact ⟨n + 2, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) d2⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk (.eq t₁ t₂ ::ₘ Γ) Δ ((Formula.all φ).open₀ t₁ ::ₘ Λ)
                ((Formula.all φ).open₀ t₂ ::ₘ Θ)).params
            obtain ⟨n, d⟩ := (ih (φa a) (hcomp a) t₁ t₂
              (.existsE (.param a) ::ₘ Γ) Δ ((Formula.all φ).open₀ t₁ ::ₘ Λ) Θ).2.2.1
            rw [← hswap a t₁, ← hswap a t₂] at d
            have d1 : DerivableH v n ⟨.existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ Γ, Δ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₁))).openParam a ::ₘ
                  (Formula.all φ).open₀ t₁ ::ₘ Λ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₂))).openParam a ::ₘ Θ⟩ :=
              weaken_hp d ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩
            have d2 : DerivableH v (n + 1) ⟨.existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ Γ, Δ,
                (Formula.all φ).open₀ t₁ ::ₘ Λ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₂))).openParam a ::ₘ Θ⟩ :=
              .allPi (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) d1
            exact ⟨n + 2, .allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha) d2⟩
          · obtain ⟨a, ha⟩ := exists_fresh_param
              (Bisequent.mk (.eq t₁ t₂ ::ₘ Γ) Δ ((Formula.all φ).open₀ t₂ ::ₘ Λ)
                ((Formula.all φ).open₀ t₁ ::ₘ Θ)).params
            obtain ⟨n, d⟩ := (ih (φa a) (hcomp a) t₁ t₂
              (.existsE (.param a) ::ₘ Γ) Δ ((Formula.all φ).open₀ t₂ ::ₘ Λ) Θ).2.2.2
            rw [← hswap a t₁, ← hswap a t₂] at d
            have d1 : DerivableH v n ⟨.existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ Γ, Δ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₂))).openParam a ::ₘ
                  (Formula.all φ).open₀ t₂ ::ₘ Λ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₁))).openParam a ::ₘ Θ⟩ :=
              weaken_hp d ⟨multiset_swap_le _ _ _, le_rfl, le_rfl, le_rfl⟩
            have d2 : DerivableH v (n + 1) ⟨.existsE (.param a) ::ₘ .eq t₁ t₂ ::ₘ Γ, Δ,
                (Formula.all φ).open₀ t₂ ::ₘ Λ,
                (φ.bind (Term.liftEnv (fun _ ↦ t₁))).openParam a ::ₘ Θ⟩ :=
              .allPi (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) d1
            exact ⟨n + 2, .allSigma (Bisequent.fresh_iff_not_mem_params.mpr ha) d2⟩

/-- **Lemma 4 (Leibniz Law, `main.tex:633-635`)**:
for any formula `φ`, `⊢ t₁ = t₂, φ[x/t₁] ⇒ φ[x/t₂] | Π ⇒ Σ`. -/
theorem leibniz_law (v : KleeneVariant) (φ : Formula 1) (t₁ t₂ : ClosedTerm)
    (Λ Θ : Multiset Sentence) :
    Derivable v ⟨.eq t₁ t₂ ::ₘ φ.open₀ t₁ ::ₘ 0, φ.open₀ t₂ ::ₘ 0, Λ, Θ⟩ :=
  (leibniz_both v φ le_rfl t₁ t₂ 0 0 Λ Θ).1

/-! ### Syntactic derivations of Lambert's principles `(L→)` and `(L←)` (`main.tex:640-690`) -/

private theorem topTerms_base_subset_params {n : ℕ} (φ : BaseFormula n) :
    ∀ t ∈ φ.toFormula.topTerms, (∃ a ∈ φ.params, t = .param a) ∨ (∃ i, t = .bvar i) := by
  induction φ with
  | pred k p ts =>
      intro t ht
      simp only [BaseFormula.toFormula_pred, Formula.topTerms_pred, List.mem_ofFn] at ht
      rcases ht with ⟨j, rfl⟩
      cases hts : ts j with
      | param a =>
          refine Or.inl ⟨a, ?_, rfl⟩
          simp only [BaseFormula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j, by simp [hts]⟩
      | bvar i => exact Or.inr ⟨i, rfl⟩
  | existsE u =>
      intro t ht
      simp only [BaseFormula.toFormula_existsE, Formula.topTerms_existsE,
        List.mem_singleton] at ht
      subst ht
      cases u with
      | param a => exact Or.inl ⟨a, by simp, rfl⟩
      | bvar i => exact Or.inr ⟨i, rfl⟩
  | eq t₁ t₂ =>
      intro t ht
      simp only [BaseFormula.toFormula_eq, Formula.topTerms_eq, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · cases t₁ with
        | param a => exact Or.inl ⟨a, by simp, rfl⟩
        | bvar i => exact Or.inr ⟨i, rfl⟩
      · cases t₂ with
        | param a => exact Or.inl ⟨a, by simp, rfl⟩
        | bvar i => exact Or.inr ⟨i, rfl⟩
  | neg φ ih =>
      simpa [BaseFormula.params_neg] using ih
  | and φ ψ ih₁ ih₂ =>
      intro t ht
      simp only [BaseFormula.toFormula_and, Formula.topTerms_and, List.mem_append] at ht
      rcases ht with h | h
      · rcases ih₁ t h with ⟨a, ha, rfl⟩ | h'
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr h'
      · rcases ih₂ t h with ⟨a, ha, rfl⟩ | h'
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr h'
  | imp φ ψ ih₁ ih₂ =>
      intro t ht
      simp only [BaseFormula.toFormula_imp, Formula.topTerms_imp, List.mem_append] at ht
      rcases ht with h | h
      · rcases ih₁ t h with ⟨a, ha, rfl⟩ | h'
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr h'
      · rcases ih₂ t h with ⟨a, ha, rfl⟩ | h'
        · exact Or.inl ⟨a, by simp [ha], rfl⟩
        · exact Or.inr h'
  | all φ ih =>
      intro t ht
      simp only [BaseFormula.toFormula_all, Formula.topTerms_all, List.mem_filterMap] at ht
      rcases ht with ⟨u, hu, hfu⟩
      rcases ih u hu with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
      · cases hfu; exact Or.inl ⟨a, by simpa using ha, rfl⟩
      · dsimp only at hfu
        split_ifs at hfu with hi
        · exact Or.inr ⟨⟨i.val - 1, by omega⟩, by injection hfu with h; exact h.symm⟩

/-- Symmetry of identity across the bisequent bar under `E c ∈ Γ`:
`⊢ Γ ⇒ Δ, a = c | c = a, Π ⇒ Σ`. -/
theorem derivable_idSymm (v : KleeneVariant) {a c : ℕ} {Γ Δ Λ Θ : Multiset Sentence}
    (hEc : .existsE (.param c) ∈ Γ) :
    Derivable v ⟨Γ, .eq (.param a) (.param c) ::ₘ Δ, .eq (.param c) (.param a) ::ₘ Λ, Θ⟩ := by
  refine ⟨2, .idSubst (A := .eq (.bvar 0) (.param c)) (t := .param c) (s := .param a)
    (sym := false) trivial
    ((DerivableH.ax (Or.inr (Or.inr (Or.inl ⟨.eq (.param c) (.param a), trivial,
      Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))).mono (Nat.zero_le 1))
    (.idRefl hEc (.ax (Or.inl ⟨.eq (.param c) (.param c), trivial,
      Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))
    ((DerivableH.ax (Or.inr (Or.inl ⟨.eq (.param a) (.param c), trivial,
      Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩))).mono (Nat.zero_le 1))⟩

private theorem derivable_exists_openParam (v : KleeneVariant) (φ : BaseFormula 1)
    (a : ℕ) (Γ Δ Λ Θ : Multiset Sentence)
    (hEa : .existsE (.param a) ∈ Γ)
    (hEp : ∀ p ∈ φ.params, .existsE (.param p) ∈ Γ) :
    Derivable v ⟨Γ, (φ.openParam a).toFormula ::ₘ Δ, (φ.openParam a).toFormula ::ₘ Λ, Θ⟩ := by
  apply lem_exists_bisequent
  intro t ht
  rw [BaseFormula.toFormula_openParam] at ht
  rcases mem_topTerms_bind (fun _ ↦ .param a) φ.toFormula t ht with ⟨u, hu, rfl⟩
  rcases topTerms_base_subset_params φ u hu with ⟨p, hp, rfl⟩ | ⟨i, rfl⟩
  · exact hEp p hp
  · exact hEa

private theorem derivable_dd_bivalence (v : KleeneVariant) (φ : BaseFormula 1)
    (a : ℕ) (Γ Δ Λ Θ : Multiset Sentence)
    (hEa : .existsE (.param a) ∈ Γ)
    (hEp : ∀ p ∈ φ.params, .existsE (.param p) ∈ Γ) :
    Derivable v ⟨Γ, .eq (.param a) (.iota φ) ::ₘ Δ, .eq (.param a) (.iota φ) ::ₘ Λ, Θ⟩ := by
  obtain ⟨b, hb⟩ := exists_fresh_param
    (Bisequent.mk Γ (.eq (.param a) (.iota φ) ::ₘ Δ) (.eq (.param a) (.iota φ) ::ₘ Λ) Θ).params
  have h1 : Derivable v ⟨Γ, (φ.openParam a).toFormula ::ₘ Δ,
      .eq (.param a) (.iota φ) ::ₘ Λ, Θ⟩ := by
    obtain ⟨n, d⟩ := derivable_exists_openParam v φ a Γ Δ
      (.eq (.param a) (.iota φ) ::ₘ Λ) Θ hEa hEp
    exact ⟨n + 1, .ddPi1 (Multiset.mem_cons_self _ _) hEa d⟩
  have h2 : Derivable v ⟨.existsE (.param b) ::ₘ Γ, .eq (.param b) (.param a) ::ₘ Δ,
      (φ.openParam b).toFormula ::ₘ .eq (.param a) (.iota φ) ::ₘ Λ, Θ⟩ := by
    obtain ⟨n₁, d₁⟩ := derivable_exists_openParam v φ b
      (.existsE (.param b) ::ₘ Γ) (.eq (.param b) (.param a) ::ₘ Δ)
      (.eq (.param a) (.iota φ) ::ₘ Λ) Θ (Multiset.mem_cons_self _ _)
      (fun p hp ↦ Multiset.mem_cons_of_mem (hEp p hp))
    have d₂ : DerivableH v 0 ⟨.existsE (.param b) ::ₘ Γ, .eq (.param b) (.param a) ::ₘ Δ,
        .eq (.param b) (.param a) ::ₘ (φ.openParam b).toFormula ::ₘ
          .eq (.param a) (.iota φ) ::ₘ Λ, Θ⟩ :=
      .ax (Or.inr (Or.inr (Or.inr ⟨.eq (.param b) (.param a), trivial, by
        intro t ht
        simp only [Formula.atomArgs_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem hEa,
        Multiset.mem_cons_self _ _, Multiset.mem_cons_self _ _⟩)))
    exact ⟨n₁ + 1, .ddPi2
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hEa)
      d₁ (d₂.mono (Nat.zero_le _))⟩
  rcases h1 with ⟨n₁, d₁⟩; rcases h2 with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .ddDelta hEa (Bisequent.fresh_iff_not_mem_params.mpr hb)
    (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩

private def lambertUniq (φ : BaseFormula 1) (a : ℕ) : Sentence :=
  .all (.imp ((liftUnderOuter φ).bind (Term.liftEnv (fun _ : Fin 1 ↦ .param a)))
    (.eq (.param a) (.bvar 0)))

private theorem lambertUniq_openParam (φ : BaseFormula 1) (a c : ℕ) :
    (Formula.imp ((liftUnderOuter φ).bind (Term.liftEnv (fun _ : Fin 1 ↦ .param a)))
      (.eq (.param a) (.bvar 0))).openParam c =
      .imp (φ.openParam c).toFormula (.eq (.param a) (.param c)) := by
  simp only [Formula.openParam_imp, Formula.openParam_eq, Term.bind_param, Term.bind_bvar]
  rw [openParam_liftUnderOuter φ a c]

private theorem topTerms_lambertUniq_subset (φ : BaseFormula 1) (a : ℕ) :
    ∀ t ∈ (lambertUniq φ a).topTerms,
      t = .param a ∨ ∃ p ∈ φ.params, t = .param p := by
  intro t ht
  simp only [lambertUniq, Formula.topTerms_all, Formula.topTerms_imp, Formula.topTerms_eq,
    List.mem_filterMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨u, hu | rfl | rfl, hfu⟩
  · rcases mem_topTerms_bind (Term.liftEnv (fun _ : Fin 1 ↦ .param a))
      (liftUnderOuter φ) u hu with ⟨w, hw, rfl⟩
    rw [liftUnderOuter_eq] at hw
    have hmap : (φ.bind (fun _ : Fin 1 ↦ BaseTerm.bvar (0 : Fin 2))).toFormula =
        φ.toFormula.bind (fun _ : Fin 1 ↦ Term.bvar (0 : Fin 2)) := by
      have hgen : ∀ {n m : ℕ} (ρ : Fin n → BaseTerm m) (χ : BaseFormula n),
          (χ.bind ρ).toFormula = χ.toFormula.bind (fun i ↦ (ρ i).toTerm) := by
        intro n m ρ χ
        induction χ generalizing m with
        | pred k p ts =>
            simp only [BaseFormula.bind_pred, BaseFormula.toFormula_pred, Formula.bind_pred]
            congr 1; funext j; cases ts j <;> rfl
        | existsE s => cases s <;> rfl
        | eq s₁ s₂ =>
            have hs : ∀ s : BaseTerm _,
                (s.bind ρ).toTerm = s.toTerm.bind (fun i ↦ (ρ i).toTerm) :=
              fun s ↦ by cases s <;> rfl
            simp [hs]
        | neg χ ih => simp [ih]
        | and χ₁ χ₂ ih₁ ih₂ =>
            simp [ih₁, ih₂]
        | imp χ₁ χ₂ ih₁ ih₂ =>
            simp [ih₁, ih₂]
        | all χ ih =>
            simp only [BaseFormula.bind_all, BaseFormula.toFormula_all, Formula.bind_all]
            rw [ih]
            congr 1
            refine congrFun (congrArg Formula.bind ?_) _
            funext i
            refine Fin.cases rfl (fun j ↦ ?_) i
            simp only [BaseTerm.liftEnv_succ, Term.liftEnv_succ]
            cases ρ j <;> rfl
      exact hgen _ φ
    rw [hmap] at hw
    rcases mem_topTerms_bind (fun _ : Fin 1 ↦ Term.bvar (0 : Fin 2)) φ.toFormula w hw with
      ⟨v, hv, rfl⟩
    rcases topTerms_base_subset_params φ v hv with ⟨p, hp, rfl⟩ | ⟨i, rfl⟩
    · simp only [Term.bind_param, Option.some.injEq] at hfu
      cases hfu; exact Or.inr ⟨p, hp, rfl⟩
    · simp at hfu
  · cases hfu; exact Or.inl rfl
  · simp at hfu

private theorem derivable_lambertUniq_biv (v : KleeneVariant) (φ : BaseFormula 1)
    (a : ℕ) (Γ Δ Λ Θ : Multiset Sentence)
    (hEa : .existsE (.param a) ∈ Γ)
    (hEp : ∀ p ∈ φ.params, .existsE (.param p) ∈ Γ) :
    Derivable v ⟨Γ, lambertUniq φ a ::ₘ Δ, lambertUniq φ a ::ₘ Λ, Θ⟩ := by
  apply lem_exists_bisequent
  intro t ht
  rcases topTerms_lambertUniq_subset φ a t ht with rfl | ⟨p, hp, rfl⟩
  · exact hEa
  · exact hEp p hp

private theorem derivable_lambertConj_biv (v : KleeneVariant) (φ : BaseFormula 1)
    (a : ℕ) (Γ Δ Λ Θ : Multiset Sentence)
    (hEa : .existsE (.param a) ∈ Γ)
    (hEp : ∀ p ∈ φ.params, .existsE (.param p) ∈ Γ) :
    Derivable v ⟨Γ,
      .and (φ.openParam a).toFormula (lambertUniq φ a) ::ₘ Δ,
      .and (φ.openParam a).toFormula (lambertUniq φ a) ::ₘ Λ, Θ⟩ := by
  apply lem_exists_bisequent
  intro t ht
  simp only [Formula.topTerms_and, List.mem_append] at ht
  rcases ht with ht | ht
  · rw [BaseFormula.toFormula_openParam] at ht
    rcases mem_topTerms_bind (fun _ ↦ .param a) φ.toFormula t ht with ⟨u, hu, rfl⟩
    rcases topTerms_base_subset_params φ u hu with ⟨p, hp, rfl⟩ | ⟨_, rfl⟩
    · exact hEp p hp
    · exact hEa
  · rcases topTerms_lambertUniq_subset φ a t ht with rfl | ⟨p, hp, rfl⟩
    · exact hEa
    · exact hEp p hp

private theorem openParam_lambertImp_body (φ : BaseFormula 1) (a : ℕ) :
    (Formula.imp (.eq (.bvar 0) (.iota φ))
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))).openParam a =
      .imp (.eq (.param a) (.iota φ)) (.and (φ.openParam a).toFormula (lambertUniq φ a)) := by
  simp [lambertUniq, BaseFormula.toFormula_openParam]
  rfl

private theorem openParam_lambertConv_body (φ : BaseFormula 1) (a : ℕ) :
    (Formula.imp
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))
      (.eq (.bvar 0) (.iota φ))).openParam a =
      .imp (.and (φ.openParam a).toFormula (lambertUniq φ a)) (.eq (.param a) (.iota φ)) := by
  simp [lambertUniq, BaseFormula.toFormula_openParam]
  rfl

/-- General syntactic derivability of `(L→)` in both `K₃` and `K₃^w` (`main.tex:661-690`)
whenever `E p ∈ Γ` for every free parameter `p` of `φ`. -/
theorem derivable_lambertImp_of_params (v : KleeneVariant) (φ : BaseFormula 1)
    (Γ : Multiset Sentence) (hEp : ∀ p ∈ φ.params, .existsE (.param p) ∈ Γ) :
    Derivable v ⟨Γ, lambertImp φ ::ₘ 0, 0, 0⟩ := by
  obtain ⟨a, ha⟩ := exists_fresh_param (Bisequent.mk Γ (lambertImp φ ::ₘ 0) 0 0).params
  have hEp' : ∀ p ∈ φ.params, .existsE (.param p) ∈ .existsE (.param a) ::ₘ Γ :=
    fun p hp ↦ Multiset.mem_cons_of_mem (hEp p hp)
  have hInner : Derivable v ⟨.existsE (.param a) ::ₘ Γ,
      .and (φ.openParam a).toFormula (lambertUniq φ a) ::ₘ 0,
      .eq (.param a) (.iota φ) ::ₘ 0, 0⟩ := by
    have hLeft : Derivable v ⟨.existsE (.param a) ::ₘ Γ, (φ.openParam a).toFormula ::ₘ 0,
        .eq (.param a) (.iota φ) ::ₘ 0, 0⟩ := by
      obtain ⟨n, d⟩ := derivable_exists_openParam v φ a (.existsE (.param a) ::ₘ Γ) 0
        (.eq (.param a) (.iota φ) ::ₘ 0) 0 (Multiset.mem_cons_self _ _) hEp'
      exact ⟨n + 1, .ddPi1 (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) d⟩
    have hRight : Derivable v ⟨.existsE (.param a) ::ₘ Γ, lambertUniq φ a ::ₘ 0,
        .eq (.param a) (.iota φ) ::ₘ 0, 0⟩ := by
      obtain ⟨c, hc⟩ := exists_fresh_param
        (Bisequent.mk (.existsE (.param a) ::ₘ Γ) (lambertUniq φ a ::ₘ 0)
          (.eq (.param a) (.iota φ) ::ₘ 0) 0).params
      have hEp'' : ∀ p ∈ φ.params,
          .existsE (.param p) ∈ .existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ :=
        fun p hp ↦ Multiset.mem_cons_of_mem (hEp' p hp)
      have hPrem : Derivable v ⟨.existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ,
          .eq (.param a) (.param c) ::ₘ 0,
          (φ.openParam c).toFormula ::ₘ .eq (.param a) (.iota φ) ::ₘ 0, 0⟩ := by
        obtain ⟨n₁, d₁⟩ := derivable_exists_openParam v φ c
          (.existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ) (.eq (.param a) (.param c) ::ₘ 0)
          (.eq (.param a) (.iota φ) ::ₘ 0) 0 (Multiset.mem_cons_self _ _) hEp''
        obtain ⟨n₂, d₂⟩ := derivable_idSymm v (a := a) (c := c)
          (Γ := .existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ)
          (Δ := 0) (Λ := (φ.openParam c).toFormula ::ₘ .eq (.param a) (.iota φ) ::ₘ 0) (Θ := 0)
          (Multiset.mem_cons_self _ _)
        exact ⟨max n₁ n₂ + 1, .ddPi2
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩
      have hImp : Derivable v ⟨.existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ,
          .imp (φ.openParam c).toFormula (.eq (.param a) (.param c)) ::ₘ 0,
          .eq (.param a) (.iota φ) ::ₘ 0, 0⟩ := by
        cases v with
        | strong =>
            rcases hPrem with ⟨n, d⟩
            exact ⟨n + 1, .impDeltaStrong rfl d⟩
        | weak =>
            refine derivable_impDeltaWeak hPrem ?_ ?_
            · exact derivable_exists_openParam .weak φ c _ 0 _ 0
                (Multiset.mem_cons_self _ _) hEp''
            · exact ⟨0, .ax (Or.inr (Or.inr (Or.inr ⟨.eq (.param a) (.param c), trivial, by
                intro t ht
                simp only [Formula.atomArgs_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl
                · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
                · exact Multiset.mem_cons_self _ _,
                by simp, by simp⟩)))⟩
      rw [← lambertUniq_openParam φ a c] at hImp
      rcases hImp with ⟨n, d⟩
      exact ⟨n + 1, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr hc) d⟩
    exact derivable_andDelta hLeft hRight
  have hImpOuter : Derivable v ⟨.existsE (.param a) ::ₘ Γ,
      .imp (.eq (.param a) (.iota φ))
        (.and (φ.openParam a).toFormula (lambertUniq φ a)) ::ₘ 0, 0, 0⟩ := by
    cases v with
    | strong =>
        rcases hInner with ⟨n, d⟩
        exact ⟨n + 1, .impDeltaStrong rfl d⟩
    | weak =>
        exact derivable_impDeltaWeak hInner
          (derivable_dd_bivalence .weak φ a _ 0 0 0 (Multiset.mem_cons_self _ _) hEp')
          (derivable_lambertConj_biv .weak φ a _ 0 0 0 (Multiset.mem_cons_self _ _) hEp')
  rw [← openParam_lambertImp_body φ a] at hImpOuter
  rcases hImpOuter with ⟨n, d⟩
  exact ⟨n + 1, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) d⟩

/-- Syntactic derivability of `(L→)` in both `K₃` and `K₃^w` for parameter-free `φ`
(`main.tex:661-690`). -/
theorem derivable_lambertImp (v : KleeneVariant) (φ : BaseFormula 1) (hpar : φ.params = ∅) :
    Derivable v ⟨0, lambertImp φ ::ₘ 0, 0, 0⟩ :=
  derivable_lambertImp_of_params v φ 0 (fun p hp ↦ by simp [hpar] at hp)

/-- General syntactic derivability of `(L←)` in both `K₃` and `K₃^w` (`main.tex:640-660, 690`)
whenever `E p ∈ Γ` for every free parameter `p` of `φ`. -/
theorem derivable_lambertConv_of_params (v : KleeneVariant) (φ : BaseFormula 1)
    (Γ : Multiset Sentence) (hEp : ∀ p ∈ φ.params, .existsE (.param p) ∈ Γ) :
    Derivable v ⟨Γ, lambertConv φ ::ₘ 0, 0, 0⟩ := by
  obtain ⟨a, ha⟩ := exists_fresh_param (Bisequent.mk Γ (lambertConv φ ::ₘ 0) 0 0).params
  have hEp' : ∀ p ∈ φ.params, .existsE (.param p) ∈ .existsE (.param a) ::ₘ Γ :=
    fun p hp ↦ Multiset.mem_cons_of_mem (hEp p hp)
  have hInner : Derivable v ⟨.existsE (.param a) ::ₘ Γ,
      .eq (.param a) (.iota φ) ::ₘ 0,
      .and (φ.openParam a).toFormula (lambertUniq φ a) ::ₘ 0, 0⟩ := by
    have hPi1 : Derivable v ⟨.existsE (.param a) ::ₘ Γ,
        .eq (.param a) (.iota φ) ::ₘ 0,
        (φ.openParam a).toFormula ::ₘ lambertUniq φ a ::ₘ 0, 0⟩ := by
      obtain ⟨c, hc⟩ := exists_fresh_param
        (Bisequent.mk (.existsE (.param a) ::ₘ Γ) (.eq (.param a) (.iota φ) ::ₘ 0)
          ((φ.openParam a).toFormula ::ₘ lambertUniq φ a ::ₘ 0) 0).params
      have hEp'' : ∀ p ∈ φ.params,
          .existsE (.param p) ∈ .existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ :=
        fun p hp ↦ Multiset.mem_cons_of_mem (hEp' p hp)
      have hD1 : Derivable v ⟨.existsE (.param a) ::ₘ Γ, (φ.openParam a).toFormula ::ₘ 0,
          (φ.openParam a).toFormula ::ₘ lambertUniq φ a ::ₘ 0, 0⟩ :=
        derivable_exists_openParam v φ a _ 0 (lambertUniq φ a ::ₘ 0) 0
          (Multiset.mem_cons_self _ _) hEp'
      have hD2 : Derivable v ⟨.existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ,
          .eq (.param c) (.param a) ::ₘ 0,
          (φ.openParam c).toFormula ::ₘ (φ.openParam a).toFormula ::ₘ lambertUniq φ a ::ₘ 0,
          0⟩ := by
        have hImpL := derivable_exists_openParam v φ c
          (.existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ) (.eq (.param c) (.param a) ::ₘ 0)
          ((φ.openParam a).toFormula ::ₘ lambertUniq φ a ::ₘ 0) 0
          (Multiset.mem_cons_self _ _) hEp''
        have hImpR := derivable_idSymm v (a := c) (c := a)
          (Γ := .existsE (.param c) ::ₘ .existsE (.param a) ::ₘ Γ)
          (Δ := 0)
          (Λ := (φ.openParam c).toFormula ::ₘ (φ.openParam a).toFormula ::ₘ
            lambertUniq φ a ::ₘ 0)
          (Θ := 0) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        have hImpPi := derivable_impPi hImpL hImpR
        rw [← lambertUniq_openParam φ a c] at hImpPi
        rcases hImpPi with ⟨n, d⟩
        exact ⟨n + 1, .allPi (Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) d⟩
      rcases hD1 with ⟨n₁, d₁⟩; rcases hD2 with ⟨n₂, d₂⟩
      exact ⟨max n₁ n₂ + 1, .ddDelta (Multiset.mem_cons_self _ _)
        (Bisequent.fresh_iff_not_mem_params.mpr hc)
        (d₁.mono (le_max_left _ _)) (d₂.mono (le_max_right _ _))⟩
    cases v with
    | strong =>
        rcases hPi1 with ⟨n, d⟩
        exact ⟨n + 1, .andPiStrong rfl d⟩
    | weak =>
        refine derivable_andPiWeak hPi1 ?_ ?_
        · exact derivable_exists_openParam .weak φ a _ (.eq (.param a) (.iota φ) ::ₘ 0) 0 0
            (Multiset.mem_cons_self _ _) hEp'
        · exact derivable_lambertUniq_biv .weak φ a _ (.eq (.param a) (.iota φ) ::ₘ 0) 0 0
            (Multiset.mem_cons_self _ _) hEp'
  have hImpOuter : Derivable v ⟨.existsE (.param a) ::ₘ Γ,
      .imp (.and (φ.openParam a).toFormula (lambertUniq φ a))
        (.eq (.param a) (.iota φ)) ::ₘ 0, 0, 0⟩ := by
    cases v with
    | strong =>
        rcases hInner with ⟨n, d⟩
        exact ⟨n + 1, .impDeltaStrong rfl d⟩
    | weak =>
        exact derivable_impDeltaWeak hInner
          (derivable_lambertConj_biv .weak φ a _ 0 0 0 (Multiset.mem_cons_self _ _) hEp')
          (derivable_dd_bivalence .weak φ a _ 0 0 0 (Multiset.mem_cons_self _ _) hEp')
  rw [← openParam_lambertConv_body φ a] at hImpOuter
  rcases hImpOuter with ⟨n, d⟩
  exact ⟨n + 1, .allDelta (Bisequent.fresh_iff_not_mem_params.mpr ha) d⟩

/-- Syntactic derivability of `(L←)` in both `K₃` and `K₃^w` for parameter-free `φ`
(`main.tex:640-660, 690`). -/
theorem derivable_lambertConv (v : KleeneVariant) (φ : BaseFormula 1) (hpar : φ.params = ∅) :
    Derivable v ⟨0, lambertConv φ ::ₘ 0, 0, 0⟩ :=
  derivable_lambertConv_of_params v φ 0 (fun p hp ↦ by simp [hpar] at hp)

end Papers.arxiv_2412_01712

end
