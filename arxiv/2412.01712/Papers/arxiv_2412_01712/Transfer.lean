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

public import Papers.arxiv_2412_01712.DerivedRules
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Transfer Rules (Lemma 8) and Definite-Description `E`-Transfer

This module proves:
- Multiset, parameter-freshness, permutation, and unbounded combinator helpers used across
  the invertibility, contraction, and cut-admissibility proofs.
- **Lemma 8 (Transfer, `main.tex:749-760`)**: height-preserving admissibility of `(LTr)` and
  `(RTr)` in both strong Kleene (`K₃`) and weak Kleene (`K₃^w`) bisequent calculi.
- **Admissible `E`-transfer for `c = ιx φ`**: height-`+3` transfer across the bisequent bar
  for definite-description identities whenever `E(ιx φ) ∈ Γ`, proved directly from `(E ι ⇒ |)`
  and two applications of `(=)` without cuts or contraction.

## Main results

- `transferLeft_hp`, `transferRight_hp`, `transferLeft`, `transferRight`: **Lemma 8**.
- `dd_midE_admissible_hp`, `dd_midE_admissible`, `dd_rightE_admissible_hp`,
  `dd_rightE_admissible`: admissible `E`-transfer rules for `c = ιx φ`.
-/

public section

namespace Papers.arxiv_2412_01712

/-! ### Multiset, substitution, freshness, and permutation helpers -/

/-- Case split on an equality of two multiset `cons`es. -/
theorem multiset_cons_eq_cons_iff {α : Type*} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u := by
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hb : b ∈ s := by
      have : b ∈ a ::ₘ s := h ▸ Multiset.mem_cons_self b t
      exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hab)
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.cons_swap a b u] at h
    exact Or.inr ⟨u, rfl, ((Multiset.cons_inj_right _).mp h).symm⟩

/-- `substParam a a'` leaves a sentence unchanged when `a` does not occur in it. -/
theorem subst_fresh_single {a a' : ℕ} {φ : Sentence} (h : a ∉ φ.params) :
    φ.mapParam (replaceParam a a') = φ := by
  conv_rhs => rw [← Formula.mapParam_id φ]
  refine Formula.mapParam_congr (fun x hx ↦ ?_)
  have hxa : x ≠ a := fun h' ↦ h (h' ▸ hx)
  simp [hxa]

/-- `substParam a a'` leaves a multiset of sentences unchanged when `a` is fresh for all
elements. -/
theorem subst_fresh_multiset {a a' : ℕ} {S : Multiset Sentence}
    (h : ∀ ψ ∈ S, a ∉ ψ.params) :
    S.map (Formula.mapParam (replaceParam a a')) = S := by
  conv_rhs => rw [← Multiset.map_id S]
  refine Multiset.map_congr rfl (fun ψ hψ ↦ ?_)
  exact subst_fresh_single (h ψ hψ)

/-- `replaceParam a a'` acts as the identity on a `BaseFormula` not containing `a`. -/
theorem baseFormula_subst_fresh {n : ℕ} {a a' : ℕ} {φ : BaseFormula n} (h : a ∉ φ.params) :
    φ.mapParam (replaceParam a a') = φ := by
  have hid : ∀ {k : ℕ} (χ : BaseFormula k), χ.mapParam id = χ := by
    intro k χ
    induction χ with
    | pred ar p ts =>
        simp only [BaseFormula.mapParam_pred]
        congr 1; funext i; cases ts i <;> rfl
    | existsE t => cases t <;> rfl
    | eq t₁ t₂ => cases t₁ <;> cases t₂ <;> rfl
    | neg _ ih => simp [ih]
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | all _ ih => simp [ih]
  conv_rhs => rw [← hid φ]
  refine BaseFormula.mapParam_congr (fun x hx ↦ ?_)
  have hxa : x ≠ a := fun h' ↦ h (h' ▸ hx)
  simp [hxa]

/-- Freshness is preserved by moving a formula from `Π` to `Γ`. -/
theorem Bisequent.Fresh.transferLeft {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) :
    Bisequent.Fresh a ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  ⟨fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun heq ↦ heq ▸ h.2.2.1 φ (Multiset.mem_cons_self _ _)) (h.1 χ),
   h.2.1, fun χ hχ ↦ h.2.2.1 χ (Multiset.mem_cons_of_mem hχ), h.2.2.2⟩

/-- Freshness is preserved by moving a formula from `Δ` to `Σ`. -/
theorem Bisequent.Fresh.transferRight {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) :
    Bisequent.Fresh a ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  ⟨h.1, fun χ hχ ↦ h.2.1 χ (Multiset.mem_cons_of_mem hχ), h.2.2.1,
   fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
      (fun heq ↦ heq ▸ h.2.1 φ (Multiset.mem_cons_self _ _)) (h.2.2.2 χ)⟩

/-- Freshness is preserved by swapping the first two elements of `Σ`. -/
theorem Bisequent.Fresh.swapSigma {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, Δ, Λ, φ ::ₘ ψ ::ₘ Θ⟩) :
    Bisequent.Fresh a ⟨Γ, Δ, Λ, ψ ::ₘ φ ::ₘ Θ⟩ := by
  simpa [Multiset.cons_swap] using h

/-- Freshness is preserved by swapping the first two elements of `Δ`. -/
theorem Bisequent.Fresh.swapDelta {a : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ ψ : Sentence}
    (h : Bisequent.Fresh a ⟨Γ, φ ::ₘ ψ ::ₘ Δ, Λ, Θ⟩) :
    Bisequent.Fresh a ⟨Γ, ψ ::ₘ φ ::ₘ Δ, Λ, Θ⟩ := by
  simpa [Multiset.cons_swap] using h

/-- Swap the leading two formulas in `Γ` preserving height. -/
theorem swapGamma_hp {v : KleeneVariant} {n : ℕ} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨a ::ₘ b ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨b ::ₘ a ::ₘ Γ, Δ, Λ, Θ⟩ := by
  rwa [Multiset.cons_swap]

/-- Swap the leading two formulas in `Δ` preserving height. -/
theorem swapDelta_hp {v : KleeneVariant} {n : ℕ} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, a ::ₘ b ::ₘ Δ, Λ, Θ⟩) :
    DerivableH v n ⟨Γ, b ::ₘ a ::ₘ Δ, Λ, Θ⟩ := by
  rwa [Multiset.cons_swap]

/-- Swap the leading two formulas in `Π` preserving height. -/
theorem swapPi_hp {v : KleeneVariant} {n : ℕ} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, a ::ₘ b ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨Γ, Δ, b ::ₘ a ::ₘ Λ, Θ⟩ := by
  rwa [Multiset.cons_swap]

/-- Swap the leading two formulas in `Σ` preserving height. -/
theorem swapSigma_hp {v : KleeneVariant} {n : ℕ} {a b : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, Λ, a ::ₘ b ::ₘ Θ⟩) :
    DerivableH v n ⟨Γ, Δ, Λ, b ::ₘ a ::ₘ Θ⟩ := by
  rwa [Multiset.cons_swap]

/-- Rotate three leading formulas in `Γ` (`a, b, c` ↦ `b, c, a`) preserving height. -/
theorem rot3Gamma_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨a ::ₘ b ::ₘ c ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨b ::ₘ c ::ₘ a ::ₘ Γ, Δ, Λ, Θ⟩ := by
  rwa [Multiset.cons_swap a b, Multiset.cons_swap a c] at h

/-- Inverse-rotate three leading formulas in `Γ` (`b, c, a` ↦ `a, b, c`) preserving height. -/
theorem rot3GammaInv_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨b ::ₘ c ::ₘ a ::ₘ Γ, Δ, Λ, Θ⟩) :
    DerivableH v n ⟨a ::ₘ b ::ₘ c ::ₘ Γ, Δ, Λ, Θ⟩ := by
  rwa [Multiset.cons_swap a b, Multiset.cons_swap a c]

/-- Rotate three leading formulas in `Π` (`a, b, c` ↦ `b, c, a`) preserving height. -/
theorem rot3Pi_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, a ::ₘ b ::ₘ c ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨Γ, Δ, b ::ₘ c ::ₘ a ::ₘ Λ, Θ⟩ := by
  rwa [Multiset.cons_swap a b, Multiset.cons_swap a c] at h

/-- Inverse-rotate three leading formulas in `Π` (`b, c, a` ↦ `a, b, c`) preserving height. -/
theorem rot3PiInv_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, b ::ₘ c ::ₘ a ::ₘ Λ, Θ⟩) :
    DerivableH v n ⟨Γ, Δ, a ::ₘ b ::ₘ c ::ₘ Λ, Θ⟩ := by
  rwa [Multiset.cons_swap a b, Multiset.cons_swap a c]

/-- Rotate three leading formulas in `Σ` (`a, b, c` ↦ `b, c, a`) preserving height. -/
theorem rot3Sigma_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, Λ, a ::ₘ b ::ₘ c ::ₘ Θ⟩) :
    DerivableH v n ⟨Γ, Δ, Λ, b ::ₘ c ::ₘ a ::ₘ Θ⟩ := by
  rwa [Multiset.cons_swap a b, Multiset.cons_swap a c] at h

/-- Inverse-rotate three leading formulas in `Σ` (`b, c, a` ↦ `a, b, c`) preserving height. -/
theorem rot3SigmaInv_hp {v : KleeneVariant} {n : ℕ} {a b c : Sentence}
    {Γ Δ Λ Θ : Multiset Sentence}
    (h : DerivableH v n ⟨Γ, Δ, Λ, b ::ₘ c ::ₘ a ::ₘ Θ⟩) :
    DerivableH v n ⟨Γ, Δ, Λ, a ::ₘ b ::ₘ c ::ₘ Θ⟩ := by
  rwa [Multiset.cons_swap a b, Multiset.cons_swap a c]

/-- Unbounded `(¬ ⇒ |)` combinator. -/
theorem derivable_negGamma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩) : Derivable v ⟨.neg φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .negGamma d⟩

/-- Unbounded `(⇒ ¬ |)` combinator. -/
theorem derivable_negDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) : Derivable v ⟨Γ, .neg φ ::ₘ Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .negDelta d⟩

/-- Unbounded `(| ¬ ⇒)` combinator. -/
theorem derivable_negPi {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) : Derivable v ⟨Γ, Δ, .neg φ ::ₘ Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .negPi d⟩

/-- Unbounded `(| ⇒ ¬)` combinator. -/
theorem derivable_negSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩) : Derivable v ⟨Γ, Δ, Λ, .neg φ ::ₘ Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n + 1, .negSigma d⟩

/-- Unbounded `(ι₂ ⇒ |)` combinator. -/
theorem derivable_ddGamma2 {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {b c : ℕ}
    (hEq : .eq (.param c) (.iota φ) ∈ Γ) (hEb : .existsE (.param b) ∈ Γ)
    (hEc : .existsE (.param c) ∈ Γ)
    (h₁ : Derivable v ⟨Γ, Δ, Λ, (φ.openParam b).toFormula ::ₘ Θ⟩)
    (h₂ : Derivable v ⟨.eq (.param b) (.param c) ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .ddGamma2 hEq hEb hEc (d₁.mono (le_max_left _ _))
    (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(| ι₂ ⇒)` combinator. -/
theorem derivable_ddPi2 {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {b c : ℕ}
    (hEq : .eq (.param c) (.iota φ) ∈ Λ) (hEb : .existsE (.param b) ∈ Γ)
    (hEc : .existsE (.param c) ∈ Γ)
    (h₁ : Derivable v ⟨Γ, (φ.openParam b).toFormula ::ₘ Δ, Λ, Θ⟩)
    (h₂ : Derivable v ⟨Γ, Δ, .eq (.param b) (.param c) ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .ddPi2 hEq hEb hEc (d₁.mono (le_max_left _ _))
    (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(| ⇒ ι)` combinator. -/
theorem derivable_ddSigma {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {a c : ℕ}
    (hEc : .existsE (.param c) ∈ Γ)
    (hfr : Bisequent.Fresh a ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩)
    (h₁ : Derivable v ⟨Γ, Δ, Λ, (φ.openParam c).toFormula ::ₘ Θ⟩)
    (h₂ : Derivable v ⟨.existsE (.param a) ::ₘ (φ.openParam a).toFormula ::ₘ Γ, Δ, Λ,
      .eq (.param a) (.param c) ::ₘ Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .ddSigma hEc hfr (d₁.mono (le_max_left _ _))
    (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(⇒ ι |)` combinator. -/
theorem derivable_ddDelta {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {a c : ℕ}
    (hEc : .existsE (.param c) ∈ Γ)
    (hfr : Bisequent.Fresh a ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩)
    (h₁ : Derivable v ⟨Γ, (φ.openParam c).toFormula ::ₘ Δ, Λ, Θ⟩)
    (h₂ : Derivable v ⟨.existsE (.param a) ::ₘ Γ, .eq (.param a) (.param c) ::ₘ Δ,
      (φ.openParam a).toFormula ::ₘ Λ, Θ⟩) :
    Derivable v ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩
  exact ⟨max n₁ n₂ + 1, .ddDelta hEc hfr (d₁.mono (le_max_left _ _))
    (d₂.mono (le_max_right _ _))⟩

/-- Unbounded `(=)` combinator. -/
theorem derivable_idSubst {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {A : Formula 1} {t s : ClosedTerm} {sym : Bool} (hA : A.IsAtomic)
    (h₁ : Derivable v ⟨Γ, Δ, Λ, symEq sym t s ::ₘ Θ⟩)
    (h₂ : Derivable v ⟨Γ, Δ, Λ, A.open₀ t ::ₘ Θ⟩)
    (h₃ : Derivable v ⟨A.open₀ s ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, Λ, Θ⟩ := by
  rcases h₁ with ⟨n₁, d₁⟩; rcases h₂ with ⟨n₂, d₂⟩; rcases h₃ with ⟨n₃, d₃⟩
  let m := max n₁ (max n₂ n₃)
  exact ⟨m + 1, .idSubst hA (d₁.mono (le_max_left _ _))
    (d₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (d₃.mono (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-! ### Lemma 8: Height-preserving Transfer `(LTr)` and `(RTr)` (`main.tex:749-760`) -/

private theorem transfer_both_hp (v : KleeneVariant) :
    ∀ n : ℕ,
      (∀ B, DerivableH v n B →
        (∀ Γ Δ Λ Θ φ, B = ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ → DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩) ∧
        (∀ Γ Δ Λ Θ φ, B = ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ → DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro B h
      have ihL : ∀ {m Γ Δ Λ Θ φ}, m < n →
          DerivableH v m ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩ → DerivableH v m ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
        fun hm d ↦ (ih _ hm _ d).1 _ _ _ _ _ rfl
      have ihR : ∀ {m Γ Δ Λ Θ φ}, m < n →
          DerivableH v m ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩ → DerivableH v m ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
        fun hm d ↦ (ih _ hm _ d).2 _ _ _ _ _ rfl
      refine ⟨fun Γ Δ Λ Θ φ hB ↦ ?_, fun Γ Δ Λ Θ φ hB ↦ ?_⟩
      · cases h with
        | ax hax =>
            subst hB
            rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
                ⟨ψ, hpe, hall, h1, h2⟩
            · exact .ax (Or.inl ⟨ψ, hat, Multiset.mem_cons_of_mem h1, h2⟩)
            · exact .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_cons_of_mem h1, h2⟩))
            · rcases Multiset.mem_cons.mp h1 with rfl | h1'
              · exact .ax (Or.inl ⟨ψ, hat, Multiset.mem_cons_self _ _, h2⟩)
              · exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1', h2⟩)))
            · rcases Multiset.mem_cons.mp h2 with rfl | h2'
              · have hat : ψ.IsAtomic := by
                  cases ψ with
                  | pred _ _ _ => trivial
                  | eq _ _ => trivial
                  | _ => exact False.elim hpe
                exact .ax (Or.inr (Or.inl ⟨ψ, hat, Multiset.mem_cons_self _ _, h1⟩))
              · exact .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe,
                  fun t ht ↦ Multiset.mem_cons_of_mem (hall t ht), h1, h2'⟩)))
        | @negGamma m _ _ _ _ ψ d =>
            cases hB
            exact swapGamma_hp (.negGamma (ihL (by omega) d))
        | @negDelta m _ _ _ _ ψ d =>
            cases hB
            exact .negDelta (ihL (by omega) (swapPi_hp d))
        | @negPi m _ _ _ _ ψ d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΛ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .negGamma (ihR (by omega) d)
            · exact .negPi (ihL (by omega) d)
        | @negSigma m _ _ _ _ ψ d =>
            cases hB
            exact .negSigma (swapGamma_hp (ihL (by omega) d))
        | @andGamma m _ _ _ _ ψ₁ ψ₂ d =>
            cases hB
            exact swapGamma_hp (.andGamma (rot3Gamma_hp (ihL (by omega) d)))
        | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
            cases hB
            exact .andDelta (ihL (by omega) d₁) (ihL (by omega) d₂)
        | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΛ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .andGamma (swapGamma_hp (ihL (by omega) (ihL (by omega) d)))
            · exact .andPiStrong hv (ihL (by omega) (rot3PiInv_hp d))
        | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
            cases hB
            exact .andSigmaStrong hv (ihL (by omega) d₁) (ihL (by omega) d₂)
        | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΛ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .andGamma (swapGamma_hp (ihL (by omega) (ihL (by omega) d₁)))
            · exact .andPiWeak hv (ihL (by omega) (rot3PiInv_hp d₁))
                (ihL (by omega) (swapPi_hp d₂)) (ihL (by omega) (swapPi_hp d₃))
        | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            cases hB
            exact .andSigmaWeak hv (ihL (by omega) d₁)
              (swapGamma_hp (ihL (by omega) d₂)) (swapGamma_hp (ihL (by omega) d₃))
        | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
            cases hB
            exact .impSigma (swapGamma_hp (ihL (by omega) d))
        | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΛ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have d₁' := ihR (by omega) d₁
              have d₂' := ihL (by omega) d₂
              cases v with
              | strong => exact .impGammaStrong rfl d₁' d₂'
              | weak =>
                  exact .impGammaWeak rfl (weakenGamma_hp ψ₁ d₂')
                    (swapSigma_hp (weakenSigma_hp ψ₂ d₁')) (weakenGamma_hp ψ₂ d₁')
            · exact .impPi (ihL (by omega) d₁) (ihL (by omega) (swapPi_hp d₂))
        | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
            cases hB
            exact .impDeltaStrong hv (ihL (by omega) (swapPi_hp d))
        | @impGammaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
            cases hB
            exact swapGamma_hp (.impGammaStrong hv (ihL (by omega) d₁)
              (swapGamma_hp (ihL (by omega) d₂)))
        | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            cases hB
            exact .impDeltaWeak hv (ihL (by omega) (swapPi_hp d₁))
              (ihL (by omega) (swapPi_hp d₂)) (ihL (by omega) (swapPi_hp d₃))
        | @impGammaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            cases hB
            exact swapGamma_hp (.impGammaWeak hv (rot3Gamma_hp (ihL (by omega) d₁))
              (ihL (by omega) d₂) (swapGamma_hp (ihL (by omega) d₃)))
        | @allDelta m _ _ _ _ ψ a hfr d =>
            cases hB
            exact .allDelta hfr.transferLeft (swapGamma_hp (ihL (by omega) d))
        | @allSigma m _ _ _ _ ψ a hfr d =>
            cases hB
            exact .allSigma hfr.transferLeft (swapGamma_hp (ihL (by omega) d))
        | @allGamma m _ _ _ _ ψ b hEb hAll d =>
            cases hB
            exact .allGamma (Multiset.mem_cons_of_mem hEb) (Multiset.mem_cons_of_mem hAll)
              (swapGamma_hp (ihL (by omega) d))
        | @allPi m _ _ _ _ ψ b hEb hAll d =>
            cases hB
            rcases Multiset.mem_cons.mp hAll with rfl | hAll'
            · exact .allGamma (Multiset.mem_cons_of_mem hEb) (Multiset.mem_cons_self _ _)
                (swapGamma_hp (ihL (by omega) (ihL (by omega) d)))
            · exact .allPi (Multiset.mem_cons_of_mem hEb) hAll' (ihL (by omega) (swapPi_hp d))
        | @existsGamma m _ _ _ _ A t hR hA ht d =>
            cases hB
            exact .existsGamma hR (Multiset.mem_cons_of_mem hA) ht (swapGamma_hp (ihL (by omega) d))
        | @existsSigma m _ _ _ _ A t hR hA ht d =>
            cases hB
            exact .existsSigma hR hA ht (swapGamma_hp (ihL (by omega) d))
        | @existsPi m _ _ _ _ A hR hE d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΛ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact d.mono (Nat.le_succ _)
            · exact .existsPi hR (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht))
                (swapGamma_hp (ihL (by omega) d))
        | @existsDelta m _ _ _ _ A hR hE d =>
            cases hB
            exact .existsDelta hR (fun t ht ↦ Multiset.mem_cons_of_mem (hE t ht)) (ihL (by omega) d)
        | @eTr1 m _ _ _ _ t d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΔ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΛ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact d.mono (Nat.le_succ _)
            · exact .eTr1 (swapGamma_hp (ihL (by omega) d))
        | @eTr2 m _ _ _ _ t d =>
            cases hB
            exact .eTr2 (ihL (by omega) d)
        | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
            cases hB
            exact .idSubst hA (ihL (by omega) d₁) (ihL (by omega) d₂)
              (swapGamma_hp (ihL (by omega) d₃))
        | @idRefl m _ _ _ _ t hEt d =>
            cases hB
            exact .idRefl (Multiset.mem_cons_of_mem hEt) (swapGamma_hp (ihL (by omega) d))
        | @eIota m _ _ _ _ ψ a hEd hfr d =>
            cases hB
            exact .eIota (Multiset.mem_cons_of_mem hEd) hfr.transferLeft
              (swapGamma_hp (ihL (by omega) d))
        | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
            cases hB
            exact .ddGamma1 (Multiset.mem_cons_of_mem hEq) (Multiset.mem_cons_of_mem hEc)
              (swapGamma_hp (ihL (by omega) d))
        | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
            cases hB
            rcases Multiset.mem_cons.mp hEq with rfl | hEq'
            · exact .ddGamma1 (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hEc)
                (swapGamma_hp (ihL (by omega) (ihL (by omega) d)))
            · exact .ddPi1 hEq' (Multiset.mem_cons_of_mem hEc) (ihL (by omega) (swapPi_hp d))
        | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
            cases hB
            exact .ddGamma2 (Multiset.mem_cons_of_mem hEq) (Multiset.mem_cons_of_mem hEb)
              (Multiset.mem_cons_of_mem hEc) (ihL (by omega) d₁) (swapGamma_hp (ihL (by omega) d₂))
        | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
            cases hB
            rcases Multiset.mem_cons.mp hEq with rfl | hEq'
            · exact .ddGamma2 (Multiset.mem_cons_self _ _) (Multiset.mem_cons_of_mem hEb)
                (Multiset.mem_cons_of_mem hEc) (ihL (by omega) (ihR (by omega) d₁))
                (swapGamma_hp (ihL (by omega) (ihL (by omega) d₂)))
            · exact .ddPi2 hEq' (Multiset.mem_cons_of_mem hEb) (Multiset.mem_cons_of_mem hEc)
                (ihL (by omega) d₁) (ihL (by omega) (swapPi_hp d₂))
        | @ddSigma m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
            cases hB
            exact .ddSigma (Multiset.mem_cons_of_mem hEc) hfr.transferLeft
              (ihL (by omega) d₁) (rot3Gamma_hp (ihL (by omega) d₂))
        | @ddDelta m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
            cases hB
            exact .ddDelta (Multiset.mem_cons_of_mem hEc) hfr.transferLeft
              (ihL (by omega) d₁) (swapGamma_hp (ihL (by omega) (swapPi_hp d₂)))
      · cases h with
        | ax hax =>
            subst hB
            rcases hax with ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ | ⟨ψ, hat, h1, h2⟩ |
                ⟨ψ, hpe, hall, h1, h2⟩
            · exact .ax (Or.inl ⟨ψ, hat, h1, Multiset.mem_cons_of_mem h2⟩)
            · rcases Multiset.mem_cons.mp h2 with rfl | h2'
              · exact .ax (Or.inl ⟨ψ, hat, h1, Multiset.mem_cons_self _ _⟩)
              · exact .ax (Or.inr (Or.inl ⟨ψ, hat, h1, h2'⟩))
            · exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h1, Multiset.mem_cons_of_mem h2⟩)))
            · rcases Multiset.mem_cons.mp h1 with rfl | h1'
              · have hat : ψ.IsAtomic := by
                  cases ψ with
                  | pred _ _ _ => trivial
                  | eq _ _ => trivial
                  | _ => exact False.elim hpe
                exact .ax (Or.inr (Or.inr (Or.inl ⟨ψ, hat, h2, Multiset.mem_cons_self _ _⟩)))
              · exact .ax (Or.inr (Or.inr (Or.inr ⟨ψ, hpe, hall, h1', h2⟩)))
        | @negGamma m _ _ _ _ ψ d =>
            cases hB
            exact .negGamma (swapSigma_hp (ihR (by omega) d))
        | @negDelta m _ _ _ _ ψ d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .negSigma (ihL (by omega) d)
            · exact .negDelta (ihR (by omega) d)
        | @negPi m _ _ _ _ ψ d =>
            cases hB
            exact .negPi (ihR (by omega) (swapDelta_hp d))
        | @negSigma m _ _ _ _ ψ d =>
            cases hB
            exact swapSigma_hp (.negSigma (ihR (by omega) d))
        | @andGamma m _ _ _ _ ψ₁ ψ₂ d =>
            cases hB
            exact .andGamma (ihR (by omega) d)
        | @andDelta m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · have d₁' := ihR (by omega) d₁
              have d₂' := ihR (by omega) d₂
              cases v with
              | strong => exact .andSigmaStrong rfl d₁' d₂'
              | weak =>
                  exact .andSigmaWeak rfl (swapSigma_hp (weakenSigma_hp ψ₂ d₁'))
                    (weakenGamma_hp ψ₁ d₂') (weakenGamma_hp ψ₂ d₁')
            · exact .andDelta (ihR (by omega) (swapDelta_hp d₁)) (ihR (by omega) (swapDelta_hp d₂))
        | @andPiStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
            cases hB
            exact .andPiStrong hv (ihR (by omega) d)
        | @andSigmaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
            cases hB
            exact swapSigma_hp (.andSigmaStrong hv
              (swapSigma_hp (ihR (by omega) d₁)) (swapSigma_hp (ihR (by omega) d₂)))
        | @andPiWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            cases hB
            exact .andPiWeak hv (ihR (by omega) d₁)
              (ihR (by omega) (swapDelta_hp d₂)) (ihR (by omega) (swapDelta_hp d₃))
        | @andSigmaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            cases hB
            exact swapSigma_hp (.andSigmaWeak hv (rot3Sigma_hp (ihR (by omega) d₁))
              (swapSigma_hp (ihR (by omega) d₂)) (swapSigma_hp (ihR (by omega) d₃)))
        | @impSigma m _ _ _ _ ψ₁ ψ₂ d =>
            cases hB
            exact swapSigma_hp (.impSigma (swapSigma_hp (ihR (by omega) d)))
        | @impPi m _ _ _ _ ψ₁ ψ₂ d₁ d₂ =>
            cases hB
            exact .impPi (ihR (by omega) (swapDelta_hp d₁)) (ihR (by omega) d₂)
        | @impDeltaStrong m _ _ _ _ ψ₁ ψ₂ hv d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .impSigma (ihR (by omega) (ihL (by omega) d))
            · exact .impDeltaStrong hv (ihR (by omega) (swapDelta_hp d))
        | @impGammaStrong m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ =>
            cases hB
            exact .impGammaStrong hv (swapSigma_hp (ihR (by omega) d₁)) (ihR (by omega) d₂)
        | @impDeltaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .impSigma (ihR (by omega) (ihL (by omega) d₁))
            · exact .impDeltaWeak hv (ihR (by omega) (swapDelta_hp d₁))
                (ihR (by omega) (swapDelta_hp d₂)) (ihR (by omega) (swapDelta_hp d₃))
        | @impGammaWeak m _ _ _ _ ψ₁ ψ₂ hv d₁ d₂ d₃ =>
            cases hB
            exact .impGammaWeak hv (ihR (by omega) d₁)
              (rot3Sigma_hp (ihR (by omega) d₂)) (swapSigma_hp (ihR (by omega) d₃))
        | @allDelta m _ _ _ _ ψ a hfr d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .allSigma hfr.transferRight (ihR (by omega) d)
            · exact .allDelta hfr.swapDelta.transferRight (ihR (by omega) (swapDelta_hp d))
        | @allSigma m _ _ _ _ ψ a hfr d =>
            cases hB
            exact swapSigma_hp (.allSigma hfr.transferRight.swapSigma
              (swapSigma_hp (ihR (by omega) d)))
        | @allGamma m _ _ _ _ ψ b hEb hAll d =>
            cases hB; exact .allGamma hEb hAll (ihR (by omega) d)
        | @allPi m _ _ _ _ ψ b hEb hAll d =>
            cases hB; exact .allPi hEb hAll (ihR (by omega) d)
        | @existsGamma m _ _ _ _ A t hR hA ht d =>
            cases hB; exact .existsGamma hR hA ht (ihR (by omega) d)
        | @existsSigma m _ _ _ _ A t hR hA ht d =>
            cases hB; exact .existsSigma hR (Multiset.mem_cons_of_mem hA) ht (ihR (by omega) d)
        | @existsPi m _ _ _ _ A hR hE d =>
            cases hB; exact .existsPi hR hE (ihR (by omega) d)
        | @existsDelta m _ _ _ _ A hR hE d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact d.mono (Nat.le_succ _)
            · exact .existsDelta hR hE (swapSigma_hp (ihR (by omega) d))
        | @eTr1 m _ _ _ _ t d =>
            cases hB; exact .eTr1 (ihR (by omega) d)
        | @eTr2 m _ _ _ _ t d =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact d.mono (Nat.le_succ _)
            · exact .eTr2 (swapSigma_hp (ihR (by omega) d))
        | @idSubst m _ _ _ _ A t s sym hA d₁ d₂ d₃ =>
            cases hB
            exact .idSubst hA (swapSigma_hp (ihR (by omega) d₁))
              (swapSigma_hp (ihR (by omega) d₂)) (ihR (by omega) d₃)
        | @idRefl m _ _ _ _ t hEt d =>
            cases hB; exact .idRefl hEt (ihR (by omega) d)
        | @eIota m _ _ _ _ ψ a hEd hfr d =>
            cases hB; exact .eIota hEd hfr.transferRight (ihR (by omega) d)
        | @ddGamma1 m _ _ _ _ ψ c hEq hEc d =>
            cases hB; exact .ddGamma1 hEq hEc (ihR (by omega) d)
        | @ddPi1 m _ _ _ _ ψ c hEq hEc d =>
            cases hB; exact .ddPi1 hEq hEc (ihR (by omega) d)
        | @ddGamma2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
            cases hB
            exact .ddGamma2 hEq hEb hEc (swapSigma_hp (ihR (by omega) d₁)) (ihR (by omega) d₂)
        | @ddPi2 m _ _ _ _ ψ b c hEq hEb hEc d₁ d₂ =>
            cases hB
            exact .ddPi2 hEq hEb hEc (ihR (by omega) (swapDelta_hp d₁)) (ihR (by omega) d₂)
        | @ddSigma m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
            cases hB
            exact swapSigma_hp (.ddSigma hEc hfr.transferRight.swapSigma
              (swapSigma_hp (ihR (by omega) d₁)) (swapSigma_hp (ihR (by omega) d₂)))
        | @ddDelta m _ _ _ _ ψ a c hEc hfr d₁ d₂ =>
            injection hB with hΓ hΔ hΛ hΘ; subst hΓ; subst hΛ; subst hΘ
            rcases multiset_cons_eq_cons_iff hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
            · exact .ddSigma hEc hfr.transferRight (ihR (by omega) d₁)
                (swapGamma_hp (ihR (by omega) (ihL (by omega) d₂)))
            · exact .ddDelta hEc hfr.swapDelta.transferRight
                (ihR (by omega) (swapDelta_hp d₁)) (ihR (by omega) (swapDelta_hp d₂))

/-- **Lemma 8 (`(LTr)`, `main.tex:749-760`)**: height-preserving left transfer
`Γ ⇒ Δ | φ, Π ⇒ Σ` ⊢ `φ, Γ ⇒ Δ | Π ⇒ Σ`. -/
theorem transferLeft_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : DerivableH v n ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) : DerivableH v n ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  (transfer_both_hp v n _ h).1 Γ Δ Λ Θ φ rfl

/-- **Lemma 8 (`(RTr)`, `main.tex:749-760`)**: height-preserving right transfer
`Γ ⇒ Δ, φ | Π ⇒ Σ` ⊢ `Γ ⇒ Δ | Π ⇒ Σ, φ`. -/
theorem transferRight_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : DerivableH v n ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) : DerivableH v n ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  (transfer_both_hp v n _ h).2 Γ Δ Λ Θ φ rfl

/-- Unbounded left transfer `(LTr)`. -/
theorem transferLeft {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, Δ, φ ::ₘ Λ, Θ⟩) : Derivable v ⟨φ ::ₘ Γ, Δ, Λ, Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n, transferLeft_hp d⟩

/-- Unbounded right transfer `(RTr)`. -/
theorem transferRight {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence} {φ : Sentence}
    (h : Derivable v ⟨Γ, φ ::ₘ Δ, Λ, Θ⟩) : Derivable v ⟨Γ, Δ, Λ, φ ::ₘ Θ⟩ :=
  let ⟨n, d⟩ := h; ⟨n, transferRight_hp d⟩

/-! ### Admissible `E`-transfer lemmas for definite-description identities `c = ιx φ` -/

/-- Admissible `E`-transfer across the bar for `c = ιx φ` when `E(ιx φ) ∈ Γ`:
`E(ιx φ) ∈ Γ`, `⊢_n c = ιx φ, Γ ⇒ Δ | c = ιx φ, Π ⇒ Σ` implies
`⊢_{n+3} Γ ⇒ Δ | c = ιx φ, Π ⇒ Σ`. -/
theorem dd_midE_admissible_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ}
    (hEd : .existsE (.iota φ) ∈ Γ)
    (h : DerivableH v n ⟨.eq (.param c) (.iota φ) ::ₘ Γ, Δ,
      .eq (.param c) (.iota φ) ::ₘ Λ, Θ⟩) :
    DerivableH v (n + 3) ⟨Γ, Δ, .eq (.param c) (.iota φ) ::ₘ Λ, Θ⟩ := by
  obtain ⟨a, ha⟩ := exists_fresh_param
    (Bisequent.mk Γ Δ (.eq (.param c) (.iota φ) ::ₘ Λ) Θ).params
  refine .eIota hEd (Bisequent.fresh_iff_not_mem_params.mpr ha) ?_
  refine .idSubst (A := .eq (.param c) (.bvar 0)) (t := .iota φ) (s := .param a) (sym := true)
    trivial
    ((DerivableH.ax (Or.inl ⟨.eq (.param a) (.iota φ), trivial,
      by simp, by simp⟩)).mono (Nat.zero_le _))
    ((DerivableH.ax (Or.inr (Or.inr (Or.inl ⟨.eq (.param c) (.iota φ), trivial,
      by simp, by simp⟩)))).mono (Nat.zero_le _))
    ?_
  refine .idSubst (A := .eq (.bvar 0) (.iota φ)) (t := .param a) (s := .param c) (sym := true)
    trivial
    ((DerivableH.ax (Or.inl ⟨.eq (.param c) (.param a), trivial,
      by simp, by simp⟩)).mono (Nat.zero_le _))
    ((DerivableH.ax (Or.inl ⟨.eq (.param a) (.iota φ), trivial,
      by simp, by simp⟩)).mono (Nat.zero_le _))
    ?_
  exact weaken_hp h ⟨by
    simpa using le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _),
    le_rfl, le_rfl, le_rfl⟩

/-- Unbounded `E`-transfer `dd_midE_admissible`. -/
theorem dd_midE_admissible {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ}
    (hEd : .existsE (.iota φ) ∈ Γ)
    (h : Derivable v ⟨.eq (.param c) (.iota φ) ::ₘ Γ, Δ, Λ, Θ⟩) :
    Derivable v ⟨Γ, Δ, .eq (.param c) (.iota φ) ::ₘ Λ, Θ⟩ := by
  rcases h with ⟨n, d⟩
  exact ⟨n + 3, dd_midE_admissible_hp hEd (weakenPi_hp _ d)⟩

/-- Admissible right `E`-transfer for `c = ιx φ` when `E(ιx φ) ∈ Γ`:
`E(ιx φ) ∈ Γ`, `⊢_n Γ ⇒ Δ, c = ιx φ | Π ⇒ Σ, c = ιx φ` implies
`⊢_{n+3} Γ ⇒ Δ, c = ιx φ | Π ⇒ Σ`. -/
theorem dd_rightE_admissible_hp {v : KleeneVariant} {n : ℕ} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ}
    (hEd : .existsE (.iota φ) ∈ Γ)
    (h : DerivableH v n ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ,
      .eq (.param c) (.iota φ) ::ₘ Θ⟩) :
    DerivableH v (n + 3) ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
  obtain ⟨a, ha⟩ := exists_fresh_param
    (Bisequent.mk Γ (.eq (.param c) (.iota φ) ::ₘ Δ) Λ Θ).params
  refine .eIota hEd (Bisequent.fresh_iff_not_mem_params.mpr ha) ?_
  refine .idSubst (A := .eq (.bvar 0) (.iota φ)) (t := .param a) (s := .param c) (sym := false)
    trivial
    ?_
    ((DerivableH.ax (Or.inl ⟨.eq (.param a) (.iota φ), trivial,
      by simp, by simp⟩)).mono (Nat.zero_le _))
    ((DerivableH.ax (Or.inr (Or.inl ⟨.eq (.param c) (.iota φ), trivial,
      by simp, by simp⟩))).mono (Nat.zero_le _))
  refine .idSubst (A := .eq (.param a) (.bvar 0)) (t := .iota φ) (s := .param c) (sym := true)
    trivial
    (weaken_hp h ⟨Multiset.le_cons_self _ _, le_rfl, le_rfl, by
      simpa using Multiset.le_cons_self _ _⟩)
    ((DerivableH.ax (Or.inl ⟨.eq (.param a) (.iota φ), trivial,
      by simp, by simp⟩)).mono (Nat.zero_le _))
    ((DerivableH.ax (Or.inl ⟨.eq (.param a) (.param c), trivial,
      by simp, by simp⟩)).mono (Nat.zero_le _))

/-- Unbounded right `E`-transfer `dd_rightE_admissible`. -/
theorem dd_rightE_admissible {v : KleeneVariant} {Γ Δ Λ Θ : Multiset Sentence}
    {φ : BaseFormula 1} {c : ℕ}
    (hEd : .existsE (.iota φ) ∈ Γ)
    (h : Derivable v ⟨Γ, Δ, Λ, .eq (.param c) (.iota φ) ::ₘ Θ⟩) :
    Derivable v ⟨Γ, .eq (.param c) (.iota φ) ::ₘ Δ, Λ, Θ⟩ := by
  rcases h with ⟨n, d⟩
  exact ⟨n + 3, dd_rightE_admissible_hp hEd (weakenDelta_hp _ d)⟩

end Papers.arxiv_2412_01712

end
