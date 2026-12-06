module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Blomet and Paul Égré, "ST and TS as Product and Sum", arXiv:2401.03436 (2024-01-07),
https://arxiv.org/abs/2401.03436. Original paper copyright (c) 2024 Quentin Blomet and Paul
Égré, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_03436.Defs

import Mathlib.Tactic.TFAE

/-!
# Converse Orderings: $\mathbb{K}_3^+ \dag \mathbb{LP}^+$ and $\mathbb{LP}^+ \mid \mathbb{K}_3^+$

This module formalizes Section 6 of `STTS.tex` (arXiv:2401.03436), showing
that $\mathbb{K}_3^+$ and $\mathbb{LP}^+$ cannot be swapped in either the relational-sum
characterization of $\mathbb{TS}^+$ or (over the full language with $\lambda$) the
relational-product characterization of $\mathbb{ST}^+$:

1. **General antitheorem and theorem equivalences (Facts 6.1–6.3)**:
   - Unconditional equivalences `(i) ↔ (ii)` between antitheorems (respectively theorems) and
     universal validity against arbitrary conclusions (respectively premises), plus universal
     validity against single formulas whenever a constant witness exists.
   - Four-way TFAE characterizations for arbitrary finitary valuation semantics
     (`tfae_isAntitheorem_of_eval`, `tfae_isTheorem_of_eval`, with algebraic and Strong Kleene
     specializations `tfae_isAntitheoremAlg`, `tfae_isTheoremAlg`, `tfae_isAntitheorem`,
     `tfae_isTheorem`) including the fresh-variable criterion under `[Infinite α]` and
     non-triviality of designated sets (`∃ x, x ∉ D₂`, `D₁.Nonempty`), together with exact
     refutations showing those hypotheses are sharp when `D₂ = Set.univ` or `D₁ = ∅`.
   - Extraction of antitheorems and theorems by relative sum for arbitrary pairs of finitary logics
     over possibly distinct truth-value types
     (`relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval`, with specializations
     `relSum_validSetAlg_eq_antitheoremSet_union_theoremSet`,
     `relSum_validSet_eq_antitheoremSet_union_theoremSet`) plus the unconditional reverse
     inclusion `antitheoremSet_union_theoremSet_subset_relSum` and sharpness witness
     `not_relSum_subset_antitheorem_union_theorem_of_univ`.
2. **Converse relative sum $\mathbb{K}_3^+ \dag \mathbb{LP}^+$ (Fact 6.4, Theorem 6.1)**:
   - Equality of $\mathsf{K}_3$ and $\mathsf{ST}$ antitheorems
     (`k3AntitheoremSet_eq_stAntitheoremSet`) and of $\mathsf{LP}$ and $\mathsf{ST}$ theorems
     (`lpTheoremSet_eq_stTheoremSet`).
   - Identity $\mathbb{K}_3^+ \dag \mathbb{LP}^+ = \mathbb{K}_3^a \cup \mathbb{LP}^t =
     \mathbb{ST}^a \cup \mathbb{ST}^t$ (`relSum_k3ValidSet_lpValidSet_eq`) and separation from
     $\mathbb{TS}^+$ (`relSum_k3ValidSet_lpValidSet_ne_tsValidSet`).
3. **Converse relative product $\mathbb{LP}^+ \mid \mathbb{K}_3^+$ (Fact 6.5, Theorem 6.2)**:
   - Over the full language $\mathcal{L}$ containing $\lambda$, $\mathbb{LP}^+ \mid \mathbb{K}_3^+
     = \mathcal{P}(\mathcal{L}) \times \mathcal{P}(\mathcal{L}) \neq \mathbb{ST}^+$
     (`relProd_lpValidSet_k3ValidSet_eq_univ`, `stValidSet_ne_relProd_lp_k3`).
   - Over the $\lambda$-free fragment $\mathcal{L}^-$ (`SKMinusFormula α`), $\mathbb{ST}^+ =
     \mathbb{LP}^+ \mid \mathbb{K}_3^+$ holds unconditionally (`stMinusValidSet_eq_relProd_lp_k3`).

## Main declarations

- `Papers.arxiv_2401_03436.isAntitheorem_iff_forall_valid`,
  `Papers.arxiv_2401_03436.isAntitheorem_iff_forall_valid_singleton`,
  `Papers.arxiv_2401_03436.tfae_isAntitheorem_of_eval`,
  `Papers.arxiv_2401_03436.tfae_isAntitheoremAlg`,
  `Papers.arxiv_2401_03436.tfae_isAntitheorem`: general, algebraic, and Strong Kleene antitheorem
  equivalences.
- `Papers.arxiv_2401_03436.isTheorem_iff_forall_valid`,
  `Papers.arxiv_2401_03436.isTheorem_iff_forall_valid_singleton`,
  `Papers.arxiv_2401_03436.tfae_isTheorem_of_eval`,
  `Papers.arxiv_2401_03436.tfae_isTheoremAlg`, `Papers.arxiv_2401_03436.tfae_isTheorem`: general,
  algebraic, and Strong Kleene theorem equivalences.
- `Papers.arxiv_2401_03436.antitheoremSet_union_theoremSet_subset_relSum`,
  `Papers.arxiv_2401_03436.relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval`,
  `Papers.arxiv_2401_03436.relSum_validSetAlg_eq_antitheoremSet_union_theoremSet`,
  `Papers.arxiv_2401_03436.relSum_validSet_eq_antitheoremSet_union_theoremSet`: extraction of
  antitheorems and theorems by relative sum, plus sharpness counterexamples
  `not_isAntitheorem_of_valid_univ`, `not_isTheorem_of_valid_empty`,
  `not_relSum_subset_antitheorem_union_theorem_of_univ`, and
  `not_relSum_subset_antitheorem_union_theorem_of_empty`.
- `Papers.arxiv_2401_03436.k3AntitheoremSet_eq_stAntitheoremSet`,
  `Papers.arxiv_2401_03436.lpTheoremSet_eq_stTheoremSet`,
  `Papers.arxiv_2401_03436.relSum_k3ValidSet_lpValidSet_eq`,
  `Papers.arxiv_2401_03436.relSum_k3ValidSet_lpValidSet_ne_tsValidSet`: characterization of
  $\mathbb{K}_3^+ \dag \mathbb{LP}^+$ and separation from $\mathbb{TS}^+$.
- `Papers.arxiv_2401_03436.relProd_lpValidSet_k3ValidSet_eq_univ`,
  `Papers.arxiv_2401_03436.stValidSet_ne_relProd_lp_k3`,
  `Papers.arxiv_2401_03436.stMinusValidSet_eq_relProd_lp_k3`: collapse of
  $\mathbb{LP}^+ \mid \mathbb{K}_3^+$ over $\mathcal{L}$ and recovery of $\mathbb{ST}^+$ over the
  $\lambda$-free fragment $\mathcal{L}^-$.

## Source correspondence

All anchors refer to `STTS.tex` (Section 6, ll. 583–755):

- Fact 6.1 (ll. 607–616): `isAntitheorem_iff_forall_valid`,
  `isAntitheorem_iff_forall_valid_singleton`, `tfae_isAntitheorem_of_eval`,
  `tfae_isAntitheoremAlg`, `tfae_isAntitheorem`.
- Fact 6.2 (ll. 630–639): `isTheorem_iff_forall_valid`,
  `isTheorem_iff_forall_valid_singleton`, `tfae_isTheorem_of_eval`,
  `tfae_isTheoremAlg`, `tfae_isTheorem`.
- Fact 6.3 (ll. 657–662): `antitheoremSet_union_theoremSet_subset_relSum`,
  `relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval`,
  `relSum_validSetAlg_eq_antitheoremSet_union_theoremSet`,
  `relSum_validSet_eq_antitheoremSet_union_theoremSet`.
- Fact 6.4 (ll. 672–674): `k3AntitheoremSet_eq_stAntitheoremSet`,
  `lpTheoremSet_eq_stTheoremSet`.
- Theorem 6.1 (ll. 682–684) and separation witness (l. 700): `relSum_k3ValidSet_lpValidSet_eq`,
  `relSum_k3ValidSet_lpValidSet_ne_tsValidSet`.
- Fact 6.5 (ll. 708–710): `relProd_lpValidSet_k3ValidSet_eq_univ`, `stValidSet_ne_relProd_lp_k3`.
- Theorem 6.2 (ll. 717–722): `stMinusValidSet_eq_relProd_lp_k3`.
-/

public section

namespace Papers.arxiv_2401_03436

section GeneralTheoremsAndAntitheorems

section Unconditional
variable {F Val α : Type*} (eval : (α → Val) → F → Val) (D₁ D₂ : Set Val)

/-- A finite set `Γ` is an antitheorem wrt `(D₁, D₂)` if and only if `Γ ⇒ Δ` is valid for every
finite set `Δ`. -/
theorem isAntitheorem_iff_forall_valid (Γ : Finset F) :
    IsAntitheorem eval D₁ D₂ Γ ↔ ∀ Δ : Finset F, valid eval D₁ D₂ Γ Δ := by
  constructor
  · intro h Δ
    rw [valid_iff]
    intro v
    rw [satisfies_iff]
    intro hv
    have hsat := (valid_iff eval D₁ D₂ Γ ∅).mp ((isAntitheorem_iff eval D₁ D₂ Γ).mp h) v
    obtain ⟨δ, hδ, _⟩ := (satisfies_iff eval D₁ D₂ v Γ ∅).mp hsat hv
    simp at hδ
  · intro h
    exact (isAntitheorem_iff eval D₁ D₂ Γ).mpr (h ∅)

/-- A finite set `Δ` is a theorem wrt `(D₁, D₂)` if and only if `Γ ⇒ Δ` is valid for every finite
set `Γ`. -/
theorem isTheorem_iff_forall_valid (Δ : Finset F) :
    IsTheorem eval D₁ D₂ Δ ↔ ∀ Γ : Finset F, valid eval D₁ D₂ Γ Δ := by
  constructor
  · intro h Γ
    rw [valid_iff]
    intro v
    rw [satisfies_iff]
    intro _
    have hsat := (valid_iff eval D₁ D₂ ∅ Δ).mp ((isTheorem_iff eval D₁ D₂ Δ).mp h) v
    exact (satisfies_iff eval D₁ D₂ v ∅ Δ).mp hsat (fun _ hγ ↦ by simp at hγ)
  · intro h
    exact (isTheorem_iff eval D₁ D₂ Δ).mpr (h ∅)

/-- If `Γ` is an antitheorem wrt `(D₁, D₂)`, then `Γ ⇒ {φ}` is valid for every formula `φ`. -/
theorem valid_singleton_of_isAntitheorem {Γ : Finset F} (h : IsAntitheorem eval D₁ D₂ Γ)
    (φ : F) : valid eval D₁ D₂ Γ {φ} :=
  (isAntitheorem_iff_forall_valid eval D₁ D₂ Γ).mp h {φ}

/-- If `Δ` is a theorem wrt `(D₁, D₂)`, then `{φ} ⇒ Δ` is valid for every formula `φ`. -/
theorem valid_singleton_of_isTheorem {Δ : Finset F} (h : IsTheorem eval D₁ D₂ Δ) (φ : F) :
    valid eval D₁ D₂ {φ} Δ :=
  (isTheorem_iff_forall_valid eval D₁ D₂ Δ).mp h {φ}

/-- When some formula evaluates outside `D₂` under every valuation, `Γ` is an antitheorem iff
`Γ ⇒ {φ}` is valid for all formulas `φ`. -/
theorem isAntitheorem_iff_forall_valid_singleton
    (hnon : ∃ φ : F, ∀ v : α → Val, eval v φ ∉ D₂) (Γ : Finset F) :
    IsAntitheorem eval D₁ D₂ Γ ↔ ∀ φ : F, valid eval D₁ D₂ Γ {φ} := by
  constructor
  · intro h φ
    exact valid_singleton_of_isAntitheorem eval D₁ D₂ h φ
  · intro h
    obtain ⟨φ₀, hφ₀⟩ := hnon
    rw [isAntitheorem_iff, valid_iff]
    intro v
    rw [satisfies_iff]
    intro hv
    have hsat := (valid_iff eval D₁ D₂ Γ {φ₀}).mp (h φ₀) v
    obtain ⟨δ, hδ, hδD⟩ := (satisfies_iff eval D₁ D₂ v Γ {φ₀}).mp hsat hv
    rw [Finset.mem_singleton] at hδ
    subst hδ
    exact absurd hδD (hφ₀ v)

/-- When some formula evaluates inside `D₁` under every valuation, `Δ` is a theorem iff
`{φ} ⇒ Δ` is valid for all formulas `φ`. -/
theorem isTheorem_iff_forall_valid_singleton
    (hnon : ∃ φ : F, ∀ v : α → Val, eval v φ ∈ D₁) (Δ : Finset F) :
    IsTheorem eval D₁ D₂ Δ ↔ ∀ φ : F, valid eval D₁ D₂ {φ} Δ := by
  constructor
  · intro h φ
    exact valid_singleton_of_isTheorem eval D₁ D₂ h φ
  · intro h
    obtain ⟨φ₀, hφ₀⟩ := hnon
    rw [isTheorem_iff, valid_iff]
    intro v
    rw [satisfies_iff]
    intro _
    have hsat := (valid_iff eval D₁ D₂ {φ₀} Δ).mp (h φ₀) v
    exact (satisfies_iff eval D₁ D₂ v {φ₀} Δ).mp hsat (by simpa using hφ₀ v)

end Unconditional

/-- Unconditional reverse inclusion for relative sum: `L₁ᵃ ∪ L₂ᵗ ⊆ L₁⁺ † L₂⁺`. -/
theorem antitheoremSet_union_theoremSet_subset_relSum
    {F Val₁ Val₂ α₁ α₂ : Type*}
    (eval₁ : (α₁ → Val₁) → F → Val₁) (D1₁ D1₂ : Set Val₁)
    (eval₂ : (α₂ → Val₂) → F → Val₂) (D2₁ D2₂ : Set Val₂) :
    antitheoremSet eval₁ D1₁ D1₂ ∪ theoremSet eval₂ D2₁ D2₂ ⊆
      relSum (singletonInferences F) (validSet eval₁ D1₁ D1₂) (validSet eval₂ D2₁ D2₂) := by
  rintro ⟨Γ, Δ⟩ (h | h) <;> rw [mem_relSum_iff] <;> intro Θ hΘ
  · obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    left
    rw [mem_validSet_iff]
    exact valid_singleton_of_isAntitheorem eval₁ D1₁ D1₂
      ((mem_antitheoremSet_iff_isAntitheorem eval₁ D1₁ D1₂ Γ Δ).mp h) φ
  · obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    right
    rw [mem_validSet_iff]
    exact valid_singleton_of_isTheorem eval₂ D2₁ D2₂
      ((mem_theoremSet_iff_isTheorem eval₂ D2₁ D2₂ Γ Δ).mp h) φ

section FinitaryConsequence

/-- Under an infinite supply of propositional variables and `∃ x : Val, x ∉ D₂`, the four
characterizations of antitheorems (`IsAntitheorem`, universal validity against all sets, universal
validity against single formulas, and validity against a fresh propositional variable) are
equivalent for any finitary valuation semantics `(var, vars, eval)`. -/
theorem tfae_isAntitheorem_of_eval {F Val α : Type*} [Infinite α]
    (var : α → F) (vars : F → Finset α)
    (eval : (α → Val) → F → Val)
    (heval_var : ∀ (v : α → Val) (p : α), eval v (var p) = v p)
    (heval_eq : ∀ (φ : F) (v₁ v₂ : α → Val),
      (∀ q ∈ vars φ, v₁ q = v₂ q) → eval v₁ φ = eval v₂ φ)
    (D₁ D₂ : Set Val) (hD₂ : ∃ x : Val, x ∉ D₂) (Γ : Finset F) :
    List.TFAE [
      IsAntitheorem eval D₁ D₂ Γ,
      ∀ Δ : Finset F, valid eval D₁ D₂ Γ Δ,
      ∀ φ : F, valid eval D₁ D₂ Γ {φ},
      ∃ p : α, (∀ γ ∈ Γ, p ∉ vars γ) ∧ valid eval D₁ D₂ Γ {var p}
    ] := by
  classical
  tfae_have 1 → 2 := fun h ↦ (isAntitheorem_iff_forall_valid _ _ _ _).mp h
  tfae_have 2 → 3 := fun h φ ↦ h {φ}
  tfae_have 3 → 4 := by
    intro h
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (Γ.biUnion vars)
    refine ⟨p, fun γ hγ hmem ↦ hp (Finset.mem_biUnion.mpr ⟨γ, hγ, hmem⟩), h (var p)⟩
  tfae_have 4 → 1 := by
    rintro ⟨p, hp, hval⟩
    obtain ⟨x₀, hx₀⟩ := hD₂
    by_contra hnot
    rw [isAntitheorem_iff, valid_iff] at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    rw [satisfies_iff] at hv
    push Not at hv
    obtain ⟨hvΓ, _⟩ := hv
    let v' : α → Val := fun q ↦ if q = p then x₀ else v q
    have hv'Γ : ∀ γ ∈ Γ, eval v' γ ∈ D₁ := by
      intro γ hγ
      have heq : eval v' γ = eval v γ := by
        apply heval_eq
        intro q hq
        have hqp : q ≠ p := fun hqp ↦ hp γ hγ (hqp ▸ hq)
        simp [v', hqp]
      rw [heq]
      exact hvΓ γ hγ
    have hsat := (valid_iff eval D₁ D₂ Γ {var p}).mp hval v'
    obtain ⟨δ, hδ, hδD⟩ := (satisfies_iff eval D₁ D₂ v' Γ {var p}).mp hsat hv'Γ
    rw [Finset.mem_singleton] at hδ
    subst hδ
    rw [heval_var] at hδD
    simp [v', hx₀] at hδD
  tfae_finish

/-- Under an infinite supply of propositional variables and `D₁.Nonempty`, the four
characterizations of theorems (`IsTheorem`, universal validity from all sets, universal validity
from single formulas, and validity from a fresh propositional variable) are equivalent for any
finitary valuation semantics `(var, vars, eval)`. -/
theorem tfae_isTheorem_of_eval {F Val α : Type*} [Infinite α]
    (var : α → F) (vars : F → Finset α)
    (eval : (α → Val) → F → Val)
    (heval_var : ∀ (v : α → Val) (p : α), eval v (var p) = v p)
    (heval_eq : ∀ (φ : F) (v₁ v₂ : α → Val),
      (∀ q ∈ vars φ, v₁ q = v₂ q) → eval v₁ φ = eval v₂ φ)
    (D₁ D₂ : Set Val) (hD₁ : D₁.Nonempty) (Δ : Finset F) :
    List.TFAE [
      IsTheorem eval D₁ D₂ Δ,
      ∀ Γ : Finset F, valid eval D₁ D₂ Γ Δ,
      ∀ φ : F, valid eval D₁ D₂ {φ} Δ,
      ∃ p : α, (∀ δ ∈ Δ, p ∉ vars δ) ∧ valid eval D₁ D₂ {var p} Δ
    ] := by
  classical
  tfae_have 1 → 2 := fun h ↦ (isTheorem_iff_forall_valid _ _ _ _).mp h
  tfae_have 2 → 3 := fun h φ ↦ h {φ}
  tfae_have 3 → 4 := by
    intro h
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (Δ.biUnion vars)
    refine ⟨p, fun δ hδ hmem ↦ hp (Finset.mem_biUnion.mpr ⟨δ, hδ, hmem⟩), h (var p)⟩
  tfae_have 4 → 1 := by
    rintro ⟨p, hp, hval⟩
    obtain ⟨x₀, hx₀⟩ := hD₁
    by_contra hnot
    rw [isTheorem_iff, valid_iff] at hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    rw [satisfies_iff] at hv
    push Not at hv
    obtain ⟨_, hvΔ⟩ := hv
    let v' : α → Val := fun q ↦ if q = p then x₀ else v q
    have hv'p : ∀ φ ∈ ({var p} : Finset F), eval v' φ ∈ D₁ := by
      intro φ hφ
      rw [Finset.mem_singleton.mp hφ, heval_var]
      simpa [v'] using hx₀
    have hsat := (valid_iff eval D₁ D₂ {var p} Δ).mp hval v'
    obtain ⟨δ, hδ, hδD⟩ := (satisfies_iff eval D₁ D₂ v' {var p} Δ).mp hsat hv'p
    have heq : eval v' δ = eval v δ := by
      apply heval_eq
      intro q hq
      have hqp : q ≠ p := fun hqp ↦ hp δ hδ (hqp ▸ hq)
      simp [v', hqp]
    rw [heq] at hδD
    exact hvΔ δ hδ hδD
  tfae_finish

/-- Over an infinite supply of propositional variables, when `D1₂ ≠ Set.univ` and
`D2₁.Nonempty`, the relative sum of any two finitary logics `(eval₁, D1₁, D1₂)` and
`(eval₂, D2₁, D2₂)` (over possibly distinct truth-value types `Val₁` and `Val₂`) extracts the
antitheorems of the first and the theorems of the second: `L₁⁺ † L₂⁺ = L₁ᵃ ∪ L₂ᵗ`. -/
theorem relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval
    {F Val₁ Val₂ α : Type*} [Infinite α]
    (var : α → F) (vars : F → Finset α)
    (eval₁ : (α → Val₁) → F → Val₁)
    (heval₁_var : ∀ (v : α → Val₁) (p : α), eval₁ v (var p) = v p)
    (heval₁_eq : ∀ (φ : F) (v₁ v₂ : α → Val₁),
      (∀ q ∈ vars φ, v₁ q = v₂ q) → eval₁ v₁ φ = eval₁ v₂ φ)
    (D1₁ D1₂ : Set Val₁) (hD1₂ : ∃ x : Val₁, x ∉ D1₂)
    (eval₂ : (α → Val₂) → F → Val₂)
    (heval₂_var : ∀ (v : α → Val₂) (p : α), eval₂ v (var p) = v p)
    (heval₂_eq : ∀ (φ : F) (v₁ v₂ : α → Val₂),
      (∀ q ∈ vars φ, v₁ q = v₂ q) → eval₂ v₁ φ = eval₂ v₂ φ)
    (D2₁ D2₂ : Set Val₂) (hD2₁ : D2₁.Nonempty) :
    relSum (singletonInferences F) (validSet eval₁ D1₁ D1₂) (validSet eval₂ D2₁ D2₂) =
      antitheoremSet eval₁ D1₁ D1₂ ∪ theoremSet eval₂ D2₁ D2₂ := by
  classical
  apply Set.Subset.antisymm
  · rintro ⟨Γ, Δ⟩ hrel
    rw [mem_relSum_iff] at hrel
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset ((Γ ∪ Δ).biUnion vars)
    simp only [Finset.mem_biUnion, Finset.mem_union, not_exists, not_and] at hp
    rcases hrel {var p} (singleton_mem_singletonInferences (var p)) with h₁ | h₂
    · left
      rw [mem_antitheoremSet_iff_isAntitheorem]
      have htfae :=
        (tfae_isAntitheorem_of_eval var vars eval₁ heval₁_var heval₁_eq D1₁ D1₂ hD1₂ Γ).out 4 1
      exact htfae.mp ⟨p, fun γ hγ hmem ↦ hp γ (Or.inl hγ) hmem, (mem_validSet_iff _ _ _ _ _).mp h₁⟩
    · right
      rw [mem_theoremSet_iff_isTheorem]
      have htfae :=
        (tfae_isTheorem_of_eval var vars eval₂ heval₂_var heval₂_eq D2₁ D2₂ hD2₁ Δ).out 4 1
      exact htfae.mp ⟨p, fun δ hδ hmem ↦ hp δ (Or.inr hδ) hmem, (mem_validSet_iff _ _ _ _ _).mp h₂⟩
  · exact antitheoremSet_union_theoremSet_subset_relSum _ _ _ _ _ _

end FinitaryConsequence

section AlgebraicLanguage
variable {L α : Type*} [BoundedInvolutionLattice L] (lamVal : L) (D₁ D₂ : Set L)

/-- Under an infinite supply of propositional variables and `∃ x : L, x ∉ D₂`, the four
characterizations of antitheorems (`IsAntitheorem`, universal validity against all sets, universal
validity against single formulas, and validity against a fresh propositional variable) are
equivalent for `SKFormula.evalAlg lamVal`. -/
theorem tfae_isAntitheoremAlg [Infinite α] [DecidableEq α] (hD₂ : ∃ x : L, x ∉ D₂)
    (Γ : Finset (SKFormula α)) :
    List.TFAE [
      IsAntitheorem (SKFormula.evalAlg lamVal) D₁ D₂ Γ,
      ∀ Δ : Finset (SKFormula α), valid (SKFormula.evalAlg lamVal) D₁ D₂ Γ Δ,
      ∀ φ : SKFormula α, valid (SKFormula.evalAlg lamVal) D₁ D₂ Γ {φ},
      ∃ p : α, (∀ γ ∈ Γ, p ∉ γ.vars) ∧
        valid (SKFormula.evalAlg lamVal) D₁ D₂ Γ {.var p}
    ] :=
  tfae_isAntitheorem_of_eval SKFormula.var SKFormula.vars (SKFormula.evalAlg lamVal)
    (fun _ _ ↦ SKFormula.evalAlg_var _ _ _)
    (fun _ _ _ h ↦ SKFormula.evalAlg_eq_of_eqOn_vars lamVal h) D₁ D₂ hD₂ Γ

/-- Under an infinite supply of propositional variables and `D₁.Nonempty`, the four
characterizations of theorems (`IsTheorem`, universal validity from all sets, universal validity
from single formulas, and validity from a fresh propositional variable) are equivalent for
`SKFormula.evalAlg lamVal`. -/
theorem tfae_isTheoremAlg [Infinite α] [DecidableEq α] (hD₁ : D₁.Nonempty)
    (Δ : Finset (SKFormula α)) :
    List.TFAE [
      IsTheorem (SKFormula.evalAlg lamVal) D₁ D₂ Δ,
      ∀ Γ : Finset (SKFormula α), valid (SKFormula.evalAlg lamVal) D₁ D₂ Γ Δ,
      ∀ φ : SKFormula α, valid (SKFormula.evalAlg lamVal) D₁ D₂ {φ} Δ,
      ∃ p : α, (∀ δ ∈ Δ, p ∉ δ.vars) ∧
        valid (SKFormula.evalAlg lamVal) D₁ D₂ {.var p} Δ
    ] :=
  tfae_isTheorem_of_eval SKFormula.var SKFormula.vars (SKFormula.evalAlg lamVal)
    (fun _ _ ↦ SKFormula.evalAlg_var _ _ _)
    (fun _ _ _ h ↦ SKFormula.evalAlg_eq_of_eqOn_vars lamVal h) D₁ D₂ hD₁ Δ

/-- Over an infinite supply of propositional variables, when `D1₂ ≠ Set.univ` and
`D2₁.Nonempty`, the relative sum of two algebraic logics extracts the antitheorems of the first
and the theorems of the second: `L₁⁺ † L₂⁺ = L₁ᵃ ∪ L₂ᵗ`. -/
theorem relSum_validSetAlg_eq_antitheoremSet_union_theoremSet [Infinite α]
    (lamVal₁ : L) (D1₁ D1₂ : Set L) (hD1₂ : ∃ x : L, x ∉ D1₂)
    (lamVal₂ : L) (D2₁ D2₂ : Set L) (hD2₁ : D2₁.Nonempty) :
    relSum (singletonInferences (SKFormula α))
        (validSet (SKFormula.evalAlg lamVal₁) D1₁ D1₂)
        (validSet (SKFormula.evalAlg lamVal₂) D2₁ D2₂) =
      antitheoremSet (SKFormula.evalAlg lamVal₁) D1₁ D1₂ ∪
        theoremSet (SKFormula.evalAlg lamVal₂) D2₁ D2₂ := by
  classical
  exact relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval
    SKFormula.var SKFormula.vars
    (SKFormula.evalAlg lamVal₁) (fun _ _ ↦ SKFormula.evalAlg_var _ _ _)
    (fun _ _ _ h ↦ SKFormula.evalAlg_eq_of_eqOn_vars lamVal₁ h) D1₁ D1₂ hD1₂
    (SKFormula.evalAlg lamVal₂) (fun _ _ ↦ SKFormula.evalAlg_var _ _ _)
    (fun _ _ _ h ↦ SKFormula.evalAlg_eq_of_eqOn_vars lamVal₂ h) D2₁ D2₂ hD2₁

end AlgebraicLanguage

section StrongKleeneGeneral

/-- Strong Kleene specialization of `tfae_isAntitheoremAlg` to `SKFormula.eval`. -/
theorem tfae_isAntitheorem {α : Type*} [Infinite α] [DecidableEq α]
    (D₁ D₂ : Set KleeneThreeChain) (hD₂ : ∃ x : KleeneThreeChain, x ∉ D₂)
    (Γ : Finset (SKFormula α)) :
    List.TFAE [
      IsAntitheorem SKFormula.eval D₁ D₂ Γ,
      ∀ Δ : Finset (SKFormula α), valid SKFormula.eval D₁ D₂ Γ Δ,
      ∀ φ : SKFormula α, valid SKFormula.eval D₁ D₂ Γ {φ},
      ∃ p : α, (∀ γ ∈ Γ, p ∉ γ.vars) ∧ valid SKFormula.eval D₁ D₂ Γ {.var p}
    ] := by
  have hev : (SKFormula.eval : (α → KleeneThreeChain) → SKFormula α → KleeneThreeChain) =
      SKFormula.evalAlg .mid := by
    funext v φ
    exact (SKFormula.evalAlg_kleeneThreeChain v φ).symm
  rw [hev]
  exact tfae_isAntitheoremAlg (L := KleeneThreeChain) (α := α) .mid D₁ D₂ hD₂ Γ

/-- Strong Kleene specialization of `tfae_isTheoremAlg` to `SKFormula.eval`. -/
theorem tfae_isTheorem {α : Type*} [Infinite α] [DecidableEq α]
    (D₁ D₂ : Set KleeneThreeChain) (hD₁ : D₁.Nonempty) (Δ : Finset (SKFormula α)) :
    List.TFAE [
      IsTheorem SKFormula.eval D₁ D₂ Δ,
      ∀ Γ : Finset (SKFormula α), valid SKFormula.eval D₁ D₂ Γ Δ,
      ∀ φ : SKFormula α, valid SKFormula.eval D₁ D₂ {φ} Δ,
      ∃ p : α, (∀ δ ∈ Δ, p ∉ δ.vars) ∧ valid SKFormula.eval D₁ D₂ {.var p} Δ
    ] := by
  have hev : (SKFormula.eval : (α → KleeneThreeChain) → SKFormula α → KleeneThreeChain) =
      SKFormula.evalAlg .mid := by
    funext v φ
    exact (SKFormula.evalAlg_kleeneThreeChain v φ).symm
  rw [hev]
  exact tfae_isTheoremAlg (L := KleeneThreeChain) (α := α) .mid D₁ D₂ hD₁ Δ

/-- Strong Kleene specialization of `relSum_validSetAlg_eq_antitheoremSet_union_theoremSet` to
`SKFormula.eval`. -/
theorem relSum_validSet_eq_antitheoremSet_union_theoremSet {α : Type*} [Infinite α]
    (D1₁ D1₂ : Set KleeneThreeChain) (hD1₂ : ∃ x : KleeneThreeChain, x ∉ D1₂)
    (D2₁ D2₂ : Set KleeneThreeChain) (hD2₁ : D2₁.Nonempty) :
    relSum (singletonInferences (SKFormula α))
        (validSet SKFormula.eval D1₁ D1₂) (validSet SKFormula.eval D2₁ D2₂) =
      antitheoremSet SKFormula.eval D1₁ D1₂ ∪ theoremSet SKFormula.eval D2₁ D2₂ := by
  have hev : (SKFormula.eval : (α → KleeneThreeChain) → SKFormula α → KleeneThreeChain) =
      SKFormula.evalAlg .mid := by
    funext v φ
    exact (SKFormula.evalAlg_kleeneThreeChain v φ).symm
  rw [hev]
  exact relSum_validSetAlg_eq_antitheoremSet_union_theoremSet (L := KleeneThreeChain) (α := α)
    .mid D1₁ D1₂ hD1₂ .mid D2₁ D2₂ hD2₁

/-- Sharpness of `∃ x, x ∉ D₂` for antitheorems: when `D₂ = Set.univ`, `∅ ⇒ {p}` is valid for
any variable `p`, yet `∅` is not an antitheorem. -/
theorem not_isAntitheorem_of_valid_univ {α : Type*} (p : α) :
    valid SKFormula.eval strictSet Set.univ (∅ : Finset (SKFormula α)) {.var p} ∧
      ¬ IsAntitheorem SKFormula.eval strictSet Set.univ (∅ : Finset (SKFormula α)) := by
  constructor
  · rw [valid_iff]
    intro v
    rw [satisfies_iff]
    intro _
    exact ⟨.var p, Finset.mem_singleton_self _, Set.mem_univ _⟩
  · intro h
    have hsat := (valid_iff SKFormula.eval strictSet Set.univ ∅ ∅).mp
      ((isAntitheorem_iff SKFormula.eval strictSet Set.univ ∅).mp h) (fun _ ↦ .top)
    obtain ⟨δ, hδ, _⟩ := (satisfies_iff SKFormula.eval strictSet Set.univ (fun _ ↦ .top) ∅ ∅).mp
      hsat (fun _ hγ ↦ by simp at hγ)
    simp at hδ

/-- Sharpness of `D₁.Nonempty` for theorems: when `D₁ = ∅`, `{p} ⇒ ∅` is valid for any variable
`p`, yet `∅` is not a theorem. -/
theorem not_isTheorem_of_valid_empty {α : Type*} (p : α) :
    valid SKFormula.eval ∅ tolerantSet {.var p} (∅ : Finset (SKFormula α)) ∧
      ¬ IsTheorem SKFormula.eval ∅ tolerantSet (∅ : Finset (SKFormula α)) := by
  constructor
  · rw [valid_iff]
    intro v
    rw [satisfies_iff]
    intro hv
    exact False.elim (Set.notMem_empty _ (hv (.var p) (Finset.mem_singleton_self _)))
  · intro h
    have hsat := (valid_iff SKFormula.eval ∅ tolerantSet ∅ ∅).mp
      ((isTheorem_iff SKFormula.eval ∅ tolerantSet ∅).mp h) (fun _ ↦ .top)
    obtain ⟨δ, hδ, _⟩ := (satisfies_iff SKFormula.eval ∅ tolerantSet (fun _ ↦ .top) ∅ ∅).mp
      hsat (fun _ hγ ↦ by simp at hγ)
    simp at hδ

/-- Sharpness of `∃ x, x ∉ D1₂` for relative-sum extraction: when `D1₂ = Set.univ`, `({.top}, ∅)`
belongs to the relative sum of `(strictSet, Set.univ)` and `(strictSet, strictSet)` without
belonging to `antitheoremSet ∪ theoremSet`. -/
theorem not_relSum_subset_antitheorem_union_theorem_of_univ {α : Type*} :
    ¬ (relSum (singletonInferences (SKFormula α))
          (validSet SKFormula.eval strictSet Set.univ)
          (validSet SKFormula.eval strictSet strictSet) ⊆
        antitheoremSet SKFormula.eval strictSet Set.univ ∪
          theoremSet SKFormula.eval strictSet strictSet) := by
  intro hsub
  have hrel : (({.top} : Finset (SKFormula α)), (∅ : Finset (SKFormula α))) ∈
      relSum (singletonInferences (SKFormula α))
        (validSet SKFormula.eval strictSet Set.univ)
        (validSet SKFormula.eval strictSet strictSet) := by
    rw [mem_relSum_iff]
    intro Θ hΘ
    obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    left
    rw [mem_validSet_iff, valid_iff]
    intro v
    rw [satisfies_iff]
    intro _
    exact ⟨φ, Finset.mem_singleton_self _, Set.mem_univ _⟩
  rcases hsub hrel with hath | hth
  · rw [mem_antitheoremSet_iff_isAntitheorem, isAntitheorem_iff, valid_iff] at hath
    have hsat := hath (fun _ ↦ .top)
    obtain ⟨δ, hδ, _⟩ :=
      (satisfies_iff SKFormula.eval strictSet Set.univ (fun _ ↦ .top) {.top} ∅).mp
        hsat (by simp)
    simp at hδ
  · rw [mem_theoremSet_iff_isTheorem, isTheorem_iff, valid_iff] at hth
    have hsat := hth (fun _ ↦ .top)
    obtain ⟨δ, hδ, _⟩ :=
      (satisfies_iff SKFormula.eval strictSet strictSet (fun _ ↦ .top) ∅ ∅).mp
        hsat (fun _ hγ ↦ by simp at hγ)
    simp at hδ

/-- Sharpness of `D2₁.Nonempty` for relative-sum extraction: when `D2₁ = ∅`, `(∅, {.bot})`
belongs to the relative sum of `(tolerantSet, tolerantSet)` and `(∅, tolerantSet)` without
belonging to `antitheoremSet ∪ theoremSet`. -/
theorem not_relSum_subset_antitheorem_union_theorem_of_empty {α : Type*} :
    ¬ (relSum (singletonInferences (SKFormula α))
          (validSet SKFormula.eval tolerantSet tolerantSet)
          (validSet SKFormula.eval ∅ tolerantSet) ⊆
        antitheoremSet SKFormula.eval tolerantSet tolerantSet ∪
          theoremSet SKFormula.eval ∅ tolerantSet) := by
  intro hsub
  have hrel : ((∅ : Finset (SKFormula α)), ({.bot} : Finset (SKFormula α))) ∈
      relSum (singletonInferences (SKFormula α))
        (validSet SKFormula.eval tolerantSet tolerantSet)
        (validSet SKFormula.eval ∅ tolerantSet) := by
    rw [mem_relSum_iff]
    intro Θ hΘ
    obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    right
    rw [mem_validSet_iff, valid_iff]
    intro v
    rw [satisfies_iff]
    intro hv
    exact False.elim (Set.notMem_empty _ (hv φ (Finset.mem_singleton_self _)))
  rcases hsub hrel with hath | hth
  · rw [mem_antitheoremSet_iff_isAntitheorem, isAntitheorem_iff, valid_iff] at hath
    have hsat := hath (fun _ ↦ .top)
    obtain ⟨δ, hδ, _⟩ :=
      (satisfies_iff SKFormula.eval tolerantSet tolerantSet (fun _ ↦ .top) ∅ ∅).mp
        hsat (fun _ hγ ↦ by simp at hγ)
    simp at hδ
  · rw [mem_theoremSet_iff_isTheorem, isTheorem_iff, valid_iff] at hth
    have hsat := hth (fun _ ↦ .top)
    obtain ⟨δ, hδ, hmem⟩ :=
      (satisfies_iff SKFormula.eval ∅ tolerantSet (fun _ ↦ .top) ∅ {.bot}).mp
        hsat (fun _ hγ ↦ by simp at hγ)
    rw [Finset.mem_singleton.mp hδ] at hmem
    simp at hmem

end StrongKleeneGeneral

end GeneralTheoremsAndAntitheorems

section ConverseRelativeSum

/-- $\mathsf{K}_3$ and $\mathsf{ST}$ have the exact same antitheorem inference sets:
`k3AntitheoremSet α = stAntitheoremSet α`. -/
theorem k3AntitheoremSet_eq_stAntitheoremSet (α : Type*) :
    k3AntitheoremSet α = stAntitheoremSet α := by
  ext ⟨Γ, Δ⟩
  simp only [mem_k3AntitheoremSet_iff, mem_stAntitheoremSet_iff, k3Valid_iff, stValid_iff,
    k3Satisfies_iff, stSatisfies_iff, Finset.notMem_empty, false_and, exists_false, imp_false]

/-- $\mathsf{LP}$ and $\mathsf{ST}$ have the exact same theorem inference sets:
`lpTheoremSet α = stTheoremSet α`. -/
theorem lpTheoremSet_eq_stTheoremSet (α : Type*) :
    lpTheoremSet α = stTheoremSet α := by
  ext ⟨Γ, Δ⟩
  simp only [mem_lpTheoremSet_iff, mem_stTheoremSet_iff, lpValid_iff, stValid_iff,
    lpSatisfies_iff, stSatisfies_iff, Finset.notMem_empty, false_implies, implies_true,
    forall_const]

/-- Over an infinite supply of propositional variables, the converse relative sum
$\mathbb{K}_3^+ \dag \mathbb{LP}^+$ equals the union of $\mathsf{K}_3$-antitheorems and
$\mathsf{LP}$-theorems, and equally the union of $\mathsf{ST}$-antitheorems and
$\mathsf{ST}$-theorems. -/
theorem relSum_k3ValidSet_lpValidSet_eq (α : Type*) [Infinite α] :
    relSum (singletonInferences (SKFormula α)) (k3ValidSet α) (lpValidSet α) =
      k3AntitheoremSet α ∪ lpTheoremSet α ∧
    k3AntitheoremSet α ∪ lpTheoremSet α = stAntitheoremSet α ∪ stTheoremSet α := by
  have hsum :
      relSum (singletonInferences (SKFormula α)) (k3ValidSet α) (lpValidSet α) =
        k3AntitheoremSet α ∪ lpTheoremSet α := by
    rw [k3ValidSet_def, lpValidSet_def, k3AntitheoremSet_def, lpTheoremSet_def]
    exact relSum_validSet_eq_antitheoremSet_union_theoremSet
      strictSet strictSet ⟨.bot, by simp⟩
      tolerantSet tolerantSet ⟨.top, by simp⟩
  have hst : k3AntitheoremSet α ∪ lpTheoremSet α = stAntitheoremSet α ∪ stTheoremSet α := by
    rw [k3AntitheoremSet_eq_stAntitheoremSet, lpTheoremSet_eq_stTheoremSet]
  exact ⟨hsum, hst⟩

/-- Explicit separation witnesses between $\mathbb{K}_3^+ \dag \mathbb{LP}^+$ and $\mathbb{TS}^+$:
for any variable $p$, both `∅ ⇒ p ∨ ¬p` and `p ∧ ¬p ⇒ ∅` belong to $\mathbb{ST}^a \cup
\mathbb{ST}^t$ (hence to $\mathbb{K}_3^+ \dag \mathbb{LP}^+$) while neither belongs to
$\mathbb{TS}^+$; in particular, over an infinite variable type,
$\mathbb{K}_3^+ \dag \mathbb{LP}^+ \neq \mathbb{TS}^+$. -/
theorem relSum_k3ValidSet_lpValidSet_ne_tsValidSet (α : Type*) [Infinite α] :
    (∀ p : α,
      ((∅ : Finset (SKFormula α)), ({.or (.var p) (.neg (.var p))} : Finset (SKFormula α))) ∈
          stAntitheoremSet α ∪ stTheoremSet α ∧
        ((∅ : Finset (SKFormula α)), ({.or (.var p) (.neg (.var p))} : Finset (SKFormula α))) ∉
          tsValidSet α ∧
        (({.and (.var p) (.neg (.var p))} : Finset (SKFormula α)), (∅ : Finset (SKFormula α))) ∈
          stAntitheoremSet α ∪ stTheoremSet α ∧
        (({.and (.var p) (.neg (.var p))} : Finset (SKFormula α)), (∅ : Finset (SKFormula α))) ∉
          tsValidSet α) ∧
    relSum (singletonInferences (SKFormula α)) (k3ValidSet α) (lpValidSet α) ≠ tsValidSet α := by
  constructor
  · intro p
    refine ⟨Or.inr ?_, ?_, Or.inl ?_, ?_⟩
    · simp only [mem_stTheoremSet_iff, stValid_iff, stSatisfies_iff, Finset.notMem_empty,
        false_implies, implies_true, Finset.mem_singleton, exists_eq_left, forall_const,
        SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg]
      intro v; cases v p <;> decide
    · simp only [mem_tsValidSet_iff, tsValid_iff, tsSatisfies_iff, Finset.notMem_empty,
        false_implies, implies_true, Finset.mem_singleton, exists_eq_left, forall_const,
        SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg, not_forall]
      refine ⟨fun _ ↦ .mid, ?_⟩
      change KleeneThreeChain.mid ⊔ KleeneThreeChain.inv .mid ≠ .top
      decide
    · simp only [mem_stAntitheoremSet_iff, stValid_iff, stSatisfies_iff, Finset.mem_singleton,
        forall_eq, Finset.notMem_empty, false_and, exists_false, SKFormula.eval_and,
        SKFormula.eval_var, SKFormula.eval_neg, kleeneThreeChain_inf_eq_top_iff,
        kleeneThreeChain_inv_eq_top_iff]
      intro v ⟨h1, h2⟩
      cases h1.symm.trans h2
    · simp only [mem_tsValidSet_iff, tsValid_iff, tsSatisfies_iff, Finset.mem_singleton,
        forall_eq, Finset.notMem_empty, false_and, exists_false, SKFormula.eval_and,
        SKFormula.eval_var, SKFormula.eval_neg, not_forall]
      refine ⟨fun _ ↦ .mid, ?_⟩
      exact ⟨by change KleeneThreeChain.mid ⊓ KleeneThreeChain.inv .mid ≠ .bot; decide, id⟩
  · intro heq
    obtain ⟨p⟩ := ‹Infinite α›.nonempty
    have hmem :
        ((∅ : Finset (SKFormula α)), ({.or (.var p) (.neg (.var p))} : Finset (SKFormula α))) ∈
          relSum (singletonInferences (SKFormula α)) (k3ValidSet α) (lpValidSet α) := by
      rw [(relSum_k3ValidSet_lpValidSet_eq α).1, (relSum_k3ValidSet_lpValidSet_eq α).2]
      right
      simp only [mem_stTheoremSet_iff, stValid_iff, stSatisfies_iff, Finset.notMem_empty,
        false_implies, implies_true, Finset.mem_singleton, exists_eq_left, forall_const,
        SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg]
      intro v; cases v p <;> decide
    rw [heq, mem_tsValidSet_iff, tsValid_iff] at hmem
    have hsat := hmem (fun _ ↦ .mid)
    rw [tsSatisfies_iff] at hsat
    obtain ⟨δ, hδ, htop⟩ := hsat (fun _ hγ ↦ by simp at hγ)
    rw [Finset.mem_singleton.mp hδ] at htop
    simp at htop

end ConverseRelativeSum

section ConverseRelativeProduct

/-- Over the full Strong Kleene language $\mathcal{L}$ containing $\lambda$, the converse
relative product $\mathbb{LP}^+ \mid \mathbb{K}_3^+$ collapses to the universal relation
$\mathcal{P}(\mathcal{L}) \times \mathcal{P}(\mathcal{L})$. -/
theorem relProd_lpValidSet_k3ValidSet_eq_univ (α : Type*) :
    relProd (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) = Set.univ := by
  ext ⟨Γ, Δ⟩
  simp only [Set.mem_univ, iff_true, mem_relProd_iff]
  refine ⟨{.lambda}, singleton_mem_singletonInferences SKFormula.lambda, ?_, ?_⟩
  · simp only [mem_lpValidSet_iff, lpValid_iff, lpSatisfies_iff, Finset.mem_singleton,
      exists_eq_left, SKFormula.eval_lambda]
    intro _ _
    decide
  · simp only [mem_k3ValidSet_iff, k3Valid_iff, k3Satisfies_iff, Finset.mem_singleton,
      forall_eq, SKFormula.eval_lambda]
    intro _ h
    exact absurd h (by decide)

/-- Over the full Strong Kleene language $\mathcal{L}$ containing $\lambda$,
$\mathbb{ST}^+ \neq \mathbb{LP}^+ \mid \mathbb{K}_3^+$. -/
theorem stValidSet_ne_relProd_lp_k3 (α : Type*) :
    stValidSet α ≠ relProd (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) := by
  intro heq
  rw [relProd_lpValidSet_k3ValidSet_eq_univ] at heq
  have hmem : (({.top} : Finset (SKFormula α)), ({.bot} : Finset (SKFormula α))) ∈ stValidSet α :=
    heq ▸ Set.mem_univ _
  rw [mem_stValidSet_iff, stValid_iff] at hmem
  have hsat := (stSatisfies_iff (fun _ : α ↦ .bot) {.top} {.bot}).mp (hmem (fun _ ↦ .bot))
  obtain ⟨δ, hδ, hne⟩ := hsat (by simp)
  rw [Finset.mem_singleton.mp hδ] at hne
  simp at hne

private lemma eval_ne_mid_of_vars_ne_mid {α : Type*} [DecidableEq α] {v : α → KleeneThreeChain}
    (φ : SKMinusFormula α) (hv : ∀ p ∈ φ.vars, v p ≠ .mid) : φ.eval v ≠ .mid := by
  induction φ with
  | var p => simpa using hv p (by simp)
  | top => simp
  | bot => simp
  | neg φ ih =>
    simpa [SKMinusFormula.eval_neg, kleeneThreeChain_inv_eq_mid_iff] using
      ih (fun p hp ↦ hv p (by simpa using hp))
  | or φ ψ ihφ ihψ =>
    have hφ := ihφ (fun p hp ↦ hv p (by simp [hp]))
    have hψ := ihψ (fun p hp ↦ hv p (by simp [hp]))
    simp only [SKMinusFormula.eval_or]
    cases h1 : φ.eval v <;> cases h2 : ψ.eval v <;>
      first | exact absurd h1 hφ | exact absurd h2 hψ | decide
  | and φ ψ ihφ ihψ =>
    have hφ := ihφ (fun p hp ↦ hv p (by simp [hp]))
    have hψ := ihψ (fun p hp ↦ hv p (by simp [hp]))
    simp only [SKMinusFormula.eval_and]
    cases h1 : φ.eval v <;> cases h2 : ψ.eval v <;>
      first | exact absurd h1 hφ | exact absurd h2 hψ | decide

private lemma eval_eq_of_sharpening {α : Type*} {v₁ v₂ : α → KleeneThreeChain}
    (φ : SKMinusFormula α) (hsharp : ∀ p : α, v₁ p ≠ .mid → v₂ p = v₁ p)
    (hφ : φ.eval v₁ ≠ .mid) : φ.eval v₂ = φ.eval v₁ := by
  induction φ with
  | var p =>
    simp only [SKMinusFormula.eval_var] at hφ ⊢
    exact hsharp p hφ
  | top => simp
  | bot => simp
  | neg φ ih =>
    have hφ' : φ.eval v₁ ≠ .mid := by
      simpa [SKMinusFormula.eval_neg, kleeneThreeChain_inv_eq_mid_iff] using hφ
    rw [SKMinusFormula.eval_neg, SKMinusFormula.eval_neg, ih hφ']
  | or φ ψ ihφ ihψ =>
    simp only [SKMinusFormula.eval_or] at hφ ⊢
    cases h1 : φ.eval v₁ <;> cases h2 : ψ.eval v₁ <;> simp only [h1, h2] at hφ ⊢
    · rw [ihφ (by simp [h1]), ihψ (by simp [h2]), h1, h2]
    · exact absurd (by decide : KleeneThreeChain.bot ⊔ .mid = .mid) hφ
    · rw [ihψ (by simp [h2]), h2]; cases φ.eval v₂ <;> decide
    · exact absurd (by decide : KleeneThreeChain.mid ⊔ .bot = .mid) hφ
    · exact absurd (by decide : KleeneThreeChain.mid ⊔ .mid = .mid) hφ
    · rw [ihψ (by simp [h2]), h2]; cases φ.eval v₂ <;> decide
    · rw [ihφ (by simp [h1]), h1]; cases ψ.eval v₂ <;> decide
    · rw [ihφ (by simp [h1]), h1]; cases ψ.eval v₂ <;> decide
    · rw [ihφ (by simp [h1]), h1]; cases ψ.eval v₂ <;> decide
  | and φ ψ ihφ ihψ =>
    simp only [SKMinusFormula.eval_and] at hφ ⊢
    cases h1 : φ.eval v₁ <;> cases h2 : ψ.eval v₁ <;> simp only [h1, h2] at hφ ⊢
    · rw [ihφ (by simp [h1]), h1]; cases ψ.eval v₂ <;> decide
    · rw [ihφ (by simp [h1]), h1]; cases ψ.eval v₂ <;> decide
    · rw [ihφ (by simp [h1]), h1]; cases ψ.eval v₂ <;> decide
    · rw [ihψ (by simp [h2]), h2]; cases φ.eval v₂ <;> decide
    · exact absurd (by decide : KleeneThreeChain.mid ⊓ .mid = .mid) hφ
    · exact absurd (by decide : KleeneThreeChain.mid ⊓ .top = .mid) hφ
    · rw [ihψ (by simp [h2]), h2]; cases φ.eval v₂ <;> decide
    · exact absurd (by decide : KleeneThreeChain.top ⊓ .mid = .mid) hφ
    · rw [ihφ (by simp [h1]), ihψ (by simp [h2]), h1, h2]

/-- Over the $\lambda$-free Strong Kleene fragment $\mathcal{L}^-$ (`SKMinusFormula α`),
$\mathbb{ST}^+ = \mathbb{LP}^+ \mid \mathbb{K}_3^+$ holds for every variable type `α`. -/
theorem stMinusValidSet_eq_relProd_lp_k3 (α : Type*) :
    stMinusValidSet α =
      relProd (singletonInferences (SKMinusFormula α))
        (lpMinusValidSet α) (k3MinusValidSet α) := by
  classical
  apply Set.Subset.antisymm
  · rintro ⟨Γ, Δ⟩ hst
    rw [mem_stMinusValidSet_iff] at hst
    rw [mem_relProd_iff]
    let C : SKMinusFormula α :=
      SKMinusFormula.finAnd
        ((Finset.skMinusVars Δ).image fun p ↦ SKMinusFormula.or (.var p) (.neg (.var p)))
    let D : SKMinusFormula α := .and (SKMinusFormula.finAnd Γ) C
    refine ⟨{D}, singleton_mem_singletonInferences D, ?_, ?_⟩
    · rw [mem_lpMinusValidSet_iff]
      intro v hΓ
      refine ⟨D, Finset.mem_singleton_self D, ?_⟩
      simp only [D, SKMinusFormula.eval_and, ne_eq, kleeneThreeChain_inf_eq_bot_iff, not_or]
      constructor
      · exact (SKMinusFormula.eval_finAnd_ne_bot_iff v Γ).mpr hΓ
      · refine (SKMinusFormula.eval_finAnd_ne_bot_iff v _).mpr ?_
        intro χ hχ
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hχ
        simp only [SKMinusFormula.eval_or, SKMinusFormula.eval_var, SKMinusFormula.eval_neg]
        cases v p <;> decide
    · rw [mem_k3MinusValidSet_iff]
      intro v hD
      have hDtop := hD D (Finset.mem_singleton_self D)
      simp only [D, SKMinusFormula.eval_and, kleeneThreeChain_inf_eq_top_iff] at hDtop
      have hΓtop : ∀ γ ∈ Γ, γ.eval v = .top :=
        (SKMinusFormula.eval_finAnd_eq_top_iff v Γ).mp hDtop.1
      have hCtop := (SKMinusFormula.eval_finAnd_eq_top_iff v _).mp hDtop.2
      have hΔnmid : ∀ δ ∈ Δ, δ.eval v ≠ .mid := by
        intro δ hδ
        refine eval_ne_mid_of_vars_ne_mid δ ?_
        intro p hp
        have hpΔ : p ∈ Finset.skMinusVars Δ := (Finset.mem_skMinusVars_iff Δ p).mpr ⟨δ, hδ, hp⟩
        have hlem :=
          hCtop (.or (.var p) (.neg (.var p))) (Finset.mem_image_of_mem _ hpΔ)
        simp only [SKMinusFormula.eval_or, SKMinusFormula.eval_var, SKMinusFormula.eval_neg]
          at hlem
        intro hvm
        rw [hvm] at hlem
        cases hlem
      obtain ⟨δ, hδ, hδnbot⟩ := hst v hΓtop
      refine ⟨δ, hδ, ?_⟩
      have hδnmid := hΔnmid δ hδ
      cases hval : δ.eval v with
      | bot => exact absurd hval hδnbot
      | mid => exact absurd hval hδnmid
      | top => rfl
  · rintro ⟨Γ, Δ⟩ hrel
    rw [mem_relProd_iff] at hrel
    obtain ⟨Θ, hΘ, hlp, hk3⟩ := hrel
    obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    rw [mem_lpMinusValidSet_iff] at hlp
    rw [mem_k3MinusValidSet_iff] at hk3
    rw [mem_stMinusValidSet_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨v, hvΓ, hvΔ⟩ := hnot
    let v' : α → KleeneThreeChain := fun p ↦ if v p = .mid then .top else v p
    have hsharp : ∀ p : α, v p ≠ .mid → v' p = v p := by
      intro p hp
      simp [v', hp]
    have hv'nmid : ∀ p : α, v' p ≠ .mid := by
      intro p
      cases hvp : v p <;> simp [v', hvp]
    have hv'Γ : ∀ γ ∈ Γ, γ.eval v' ≠ .bot := by
      intro γ hγ
      have heq : γ.eval v' = γ.eval v :=
        eval_eq_of_sharpening γ hsharp (by rw [hvΓ γ hγ]; decide)
      rw [heq, hvΓ γ hγ]
      decide
    have hφnmid : φ.eval v' ≠ .mid :=
      eval_ne_mid_of_vars_ne_mid φ (fun p _ ↦ hv'nmid p)
    have hφnbot : φ.eval v' ≠ .bot := by
      obtain ⟨ψ, hψ, hψnbot⟩ := hlp v' hv'Γ
      rw [Finset.mem_singleton.mp hψ] at hψnbot
      exact hψnbot
    have hφtop : φ.eval v' = .top := by
      cases hval : φ.eval v' with
      | bot => exact absurd hval hφnbot
      | mid => exact absurd hval hφnmid
      | top => rfl
    obtain ⟨δ, hδ, hδtop⟩ := hk3 v' (by simpa using hφtop)
    have heq : δ.eval v' = δ.eval v :=
      eval_eq_of_sharpening δ hsharp (by rw [hvΔ δ hδ]; decide)
    rw [heq, hvΔ δ hδ] at hδtop
    cases hδtop

end ConverseRelativeProduct

end Papers.arxiv_2401_03436
