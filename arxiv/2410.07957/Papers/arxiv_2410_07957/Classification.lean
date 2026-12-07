module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.CommAssoc4Idempotent
public import Papers.arxiv_2410_07957.LieClassification4Dim2Derived
public import Papers.arxiv_2410_07957.LieClassification4Dim3Derived
public import Papers.arxiv_2410_07957.LieClassification4Jordan
public import Papers.arxiv_2410_07957.LieClassification4LowDerived
public import Papers.arxiv_2410_07957.LieClassification4Pairwise
public import Papers.arxiv_2410_07957.OrbitsA02
public import Papers.arxiv_2410_07957.OrbitsA03
public import Papers.arxiv_2410_07957.OrbitsA07
public import Papers.arxiv_2410_07957.OrbitsIdempotentA10A18
public import Papers.arxiv_2410_07957.OrbitsIdempotentA19A26
public import Papers.arxiv_2410_07957.OrbitsIdempotentA27A29
public import Papers.arxiv_2410_07957.OrbitsNilpotentRest
import Mathlib.Tactic.FinCases

/-!
# Classification of Four-Dimensional Complex Poisson Algebras (Theorem 3.2)

This module completes the classification of $4$-dimensional complex Lie algebras (Burde–Steinhoff
Lemma 3) and assembles Theorem 3.2 (`\label{main}`) of Abdelwahab and Sánchez,
*Classification of $4$-dimensional complex Poisson algebras* (`arXiv:2410.07957`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».exists_burdeSteinhoff4_of_finrank_eq_four`: every $4$-dimensional
  complex Lie algebra is isomorphic to a canonical `BurdeSteinhoff4` model.
* `Papers.«arxiv-2410.07957».exists_zeroMulPoisson_burdeSteinhoff4_of_base_a01`: classification
  of $4$-dimensional complex Poisson algebras over the trivial associative algebra
  $\mathcal{A}_{01}$.
* `Papers.«arxiv-2410.07957».PoissonModel4.ParametersEquiv` and
  `Papers.«arxiv-2410.07957».poissonModel4_nonempty_equiv_iff`: complete pairwise isomorphism and
  parameter equivalence characterization across all 71 non-Lie models
  $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$.
* `Papers.«arxiv-2410.07957».exists_fourDim_complex_poissonAlgebra_model`: **Theorem 3.2**
  (existence): every $4$-dimensional complex Poisson algebra is isomorphic either to
  `ZeroMulPoisson m.toLie` for a canonical `m : BurdeSteinhoff4` or to `m.toAlg` for some
  `m : PoissonModel4`.
* `Papers.«arxiv-2410.07957».FullPoissonModel4`,
  `Papers.«arxiv-2410.07957».exists_fullPoissonModel4_equiv`, and
  `Papers.«arxiv-2410.07957».fullPoissonModel4_canonical_nonempty_equiv_iff`: unified complete
  classification (existence and pairwise isomorphism criterion) across all $4$-dimensional complex
  Poisson algebras.

## Source correspondence

* Burde–Steinhoff Lemma 3 (cited at lines 384–385 and 838–840 of `Poisson_algebras.tex`) ↔
  `exists_burdeSteinhoff4_of_finrank_eq_four`,
  `burdeSteinhoff4_canonical_nonempty_lieEquiv_iff`,
  `exists_zeroMulPoisson_burdeSteinhoff4_of_base_a01`.
* Theorem 3.2 (`\label{main}`, lines 381–834) and Section 4 (`\section{The proof of Theorem
  \ref{main}}`, lines 836–2703) ↔ `PoissonModel4.ParametersEquiv`,
  `poissonModel4_nonempty_equiv_iff`, `exists_fourDim_complex_poissonAlgebra_model`,
  `exists_fullPoissonModel4_equiv`, `fullPoissonModel4_canonical_nonempty_equiv_iff`.

## Formalization notes

In Theorem 3.2 (lines 809–810) and Section 4 ($\mathcal{A}_{03}$, lines 1387–1389), the paper
states $\mathcal{P}_{4,20}^\alpha \cong \mathcal{P}_{4,20}^\beta \iff \alpha^2 = \beta^2$. The
sharp isomorphism criterion is $\alpha = \beta$ (`p4_20_equiv_iff`,
`PoissonModel4.parametersEquiv_p4_20_iff`), with explicit counterexample
$\mathcal{P}_{4,20}^1 \not\cong \mathcal{P}_{4,20}^{-1}$ (`not_poissonAlgEquiv_p4_20_one_neg_one`
in `OrbitsA03.lean`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### 1. Complete 4D Complex Lie Classification & Branch $\mathcal{A}_{01}$ -/

/-- Every $4$-dimensional complex Lie algebra `L` is isomorphic to `m.toLie` for a canonical
model `m : BurdeSteinhoff4`. -/
theorem exists_burdeSteinhoff4_of_finrank_eq_four (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  have hle : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) ≤ 4 := by
    have h := Submodule.finrank_le (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
    rwa [hdim] at h
  have hne4 : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) ≠ 4 :=
    finrank_derivedOne_ne_four hdim
  have hcases : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 0 ∨
      Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 1 ∨
      Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 2 ∨
      Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact exists_burdeSteinhoff4_of_finrank_derivedOne_zero hdim h0
  · exact exists_burdeSteinhoff4_of_finrank_derivedOne_one hdim h1
  · exact exists_burdeSteinhoff4_of_finrank_derivedOne_two hdim h2
  · exact exists_burdeSteinhoff4_of_finrank_derivedOne_three hdim h3

/-- Every $4$-dimensional complex Poisson algebra with identically zero associative multiplication
is isomorphic to `ZeroMulPoisson m.toLie` for a canonical `m : BurdeSteinhoff4`. -/
theorem exists_zeroMulPoisson_burdeSteinhoff4_of_mul_eq_zero {P : Type*}
    [PoissonRing P] [PoissonAlgebra ℂ P] (hdim : Module.finrank ℂ P = 4)
    (hzero : ∀ x y : P, x * y = 0) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (P ≃ₚₐ[ℂ] ZeroMulPoisson m.toLie) := by
  obtain ⟨m, hm, ⟨eL⟩⟩ := exists_burdeSteinhoff4_of_finrank_eq_four P hdim
  refine ⟨m, hm, (zeroMulPoissonEquiv_iff_lieEquiv hzero ZeroMulPoisson.mul_eq_zero).mpr ?_⟩
  exact ⟨eL.trans (ZeroMulPoisson.toLieEquiv ℂ m.toLie).symm⟩

/-- If the associative reduct of a complex Poisson algebra `P` is isomorphic to the trivial
$4$-dimensional algebra $\mathcal{A}_{01}$, then `P` is isomorphic to `ZeroMulPoisson m.toLie` for
a canonical `m : BurdeSteinhoff4`. -/
theorem exists_zeroMulPoisson_burdeSteinhoff4_of_base_a01 {P : Type*}
    [PoissonRing P] [PoissonAlgebra ℂ P] (e : P ≃ₙₐ[ℂ] A01) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (P ≃ₚₐ[ℂ] ZeroMulPoisson m.toLie) := by
  have hdim : Module.finrank ℂ P = 4 := by
    rw [LinearEquiv.finrank_eq (NonAssocAlgebra.toLinearEquiv e),
      CommAssoc4Vec.finrank_eq_four .a01]
  have hzero : ∀ x y : P, x * y = 0 := fun x y ↦ e.injective <| by
    rw [map_mul, map_zero]
    rfl
  exact exists_zeroMulPoisson_burdeSteinhoff4_of_mul_eq_zero hdim hzero

/-! ### 2. Pairwise Equivalence Across $\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$ -/

/-- Parameter equivalence relation across all 71 four-dimensional complex Poisson algebra families
$\mathcal{P}_{4,1}$ through $\mathcal{P}_{4,71}$ with non-trivial associative multiplication. -/
def PoissonModel4.ParametersEquiv (m₁ m₂ : PoissonModel4) : Prop :=
  m₁ = m₂ ∨
    (∃ α β : ℂ, m₁ = .p4_4 α ∧ m₂ = .p4_4 β ∧ (α - β) * (α * β - 1) = 0) ∨
    (∃ α β : ℂ, m₁ = .p4_13 α ∧ m₂ = .p4_13 β ∧ α ^ 2 = β ^ 2) ∨
    (∃ α β : ℂ, m₁ = .p4_16 α ∧ m₂ = .p4_16 β ∧ α ^ 2 = β ^ 2) ∨
    (∃ α β : ℂ, m₁ = .p4_31 α ∧ m₂ = .p4_31 β ∧ α ^ 2 = β ^ 2) ∨
    (∃ α β : ℂ, m₁ = .p4_41 α ∧ m₂ = .p4_41 β ∧ (α - β) * (α * β - 1) = 0) ∨
    (∃ α β : ℂ, m₁ = .p4_50 α ∧ m₂ = .p4_50 β ∧ α ^ 2 = β ^ 2) ∨
    (∃ α β : ℂ, m₁ = .p4_62 α ∧ m₂ = .p4_62 β ∧ (α - β) * (α * β - 1) = 0) ∨
    (∃ α β : ℂ, m₁ = .p4_67 α ∧ m₂ = .p4_67 β ∧ α ^ 2 = β ^ 2)

namespace PoissonModel4

/-- Unfolded definition of `PoissonModel4.ParametersEquiv`. -/
theorem parametersEquiv_def (m₁ m₂ : PoissonModel4) :
    m₁.ParametersEquiv m₂ ↔
      m₁ = m₂ ∨
        (∃ α β : ℂ, m₁ = .p4_4 α ∧ m₂ = .p4_4 β ∧ (α - β) * (α * β - 1) = 0) ∨
        (∃ α β : ℂ, m₁ = .p4_13 α ∧ m₂ = .p4_13 β ∧ α ^ 2 = β ^ 2) ∨
        (∃ α β : ℂ, m₁ = .p4_16 α ∧ m₂ = .p4_16 β ∧ α ^ 2 = β ^ 2) ∨
        (∃ α β : ℂ, m₁ = .p4_31 α ∧ m₂ = .p4_31 β ∧ α ^ 2 = β ^ 2) ∨
        (∃ α β : ℂ, m₁ = .p4_41 α ∧ m₂ = .p4_41 β ∧ (α - β) * (α * β - 1) = 0) ∨
        (∃ α β : ℂ, m₁ = .p4_50 α ∧ m₂ = .p4_50 β ∧ α ^ 2 = β ^ 2) ∨
        (∃ α β : ℂ, m₁ = .p4_62 α ∧ m₂ = .p4_62 β ∧ (α - β) * (α * β - 1) = 0) ∨
        (∃ α β : ℂ, m₁ = .p4_67 α ∧ m₂ = .p4_67 β ∧ α ^ 2 = β ^ 2) :=
  Iff.rfl

@[simp] theorem parametersEquiv_refl (m : PoissonModel4) : m.ParametersEquiv m :=
  Or.inl rfl

@[simp] theorem parametersEquiv_p4_4_iff (α β : ℂ) :
    ParametersEquiv (.p4_4 α) (.p4_4 β) ↔ (α - β) * (α * β - 1) = 0 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨α', β', h1, h2, hab⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']; ring
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    all_goals cases h
  · intro hab; exact Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩)

@[simp] theorem parametersEquiv_p4_13_iff (α β : ℂ) :
    ParametersEquiv (.p4_13 α) (.p4_13 β) ↔ α ^ 2 = β ^ 2 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨α', β', h1, h2, hab⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    all_goals cases h
  · intro hab; exact Or.inr (Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩))

@[simp] theorem parametersEquiv_p4_16_iff (α β : ℂ) :
    ParametersEquiv (.p4_16 α) (.p4_16 β) ↔ α ^ 2 = β ^ 2 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨α', β', h1, h2, hab⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']
    · cases h
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    all_goals cases h
  · intro hab; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩)))

@[simp] theorem parametersEquiv_p4_20_iff (α β : ℂ) :
    ParametersEquiv (.p4_20 α) (.p4_20 β) ↔ α = β := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩)
    · injection h
    all_goals cases h
  · rintro rfl; exact Or.inl rfl

@[simp] theorem parametersEquiv_p4_25_iff (α β : ℂ) :
    ParametersEquiv (.p4_25 α) (.p4_25 β) ↔ α = β := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩)
    · injection h
    all_goals cases h
  · rintro rfl; exact Or.inl rfl

@[simp] theorem parametersEquiv_p4_28_iff (α β : ℂ) :
    ParametersEquiv (.p4_28 α) (.p4_28 β) ↔ α = β := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩)
    · injection h
    all_goals cases h
  · rintro rfl; exact Or.inl rfl

@[simp] theorem parametersEquiv_p4_31_iff (α β : ℂ) :
    ParametersEquiv (.p4_31 α) (.p4_31 β) ↔ α ^ 2 = β ^ 2 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨α', β', h1, h2, hab⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']
    · cases h
    · cases h
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    all_goals cases h
  · intro hab; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩))))

@[simp] theorem parametersEquiv_p4_41_iff (α β : ℂ) :
    ParametersEquiv (.p4_41 α) (.p4_41 β) ↔ (α - β) * (α * β - 1) = 0 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨α', β', h1, h2, hab⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']; ring
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    all_goals cases h
  · intro hab; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩)))))

@[simp] theorem parametersEquiv_p4_50_iff (α β : ℂ) :
    ParametersEquiv (.p4_50 α) (.p4_50 β) ↔ α ^ 2 = β ^ 2 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨α', β', h1, h2, hab⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    all_goals cases h
  · intro hab
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, rfl, rfl, hab⟩))))))

@[simp] theorem parametersEquiv_p4_62_iff (α β : ℂ) :
    ParametersEquiv (.p4_62 α) (.p4_62 β) ↔ (α - β) * (α * β - 1) = 0 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨α', β', h1, h2, hab⟩ |
      ⟨_, _, h, _, _⟩)
    · injection h with h'; rw [h']; ring
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
    · cases h
  · intro hab
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨α, β, rfl, rfl, hab⟩

@[simp] theorem parametersEquiv_p4_67_iff (α β : ℂ) :
    ParametersEquiv (.p4_67 α) (.p4_67 β) ↔ α ^ 2 = β ^ 2 := by
  rw [parametersEquiv_def]
  constructor
  · rintro (h | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ |
      ⟨α', β', h1, h2, hab⟩)
    · injection h with h'; rw [h']
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · injection h1 with h1'; injection h2 with h2'; rwa [h1', h2']
  · intro hab
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨α, β, rfl, rfl, hab⟩

end PoissonModel4

/-- Two non-Lie four-dimensional complex Poisson models `m₁.toAlg` and `m₂.toAlg` are isomorphic as
complex Poisson algebras if and only if `PoissonModel4.ParametersEquiv m₁ m₂`. -/
theorem poissonModel4_nonempty_equiv_iff (m₁ m₂ : PoissonModel4) :
    Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) ↔ m₁.ParametersEquiv m₂ := by
  rw [PoissonModel4.parametersEquiv_def]
  constructor
  · intro heqv
    have hbase : m₁.baseIndex = m₂.baseIndex := poissonModel4_baseIndex_eq_of_equiv heqv
    have hnil : 3 ≤ m₁.baseIndex.1 ∧ m₁.baseIndex.1 ≤ 8 →
        Nonempty (m₁.toAlg ≃ₚₐ[ℂ] m₂.toAlg) →
        (m₁ = m₂ ∨ ∃ α β : ℂ, m₁ = .p4_31 α ∧ m₂ = .p4_31 β ∧ α ^ 2 = β ^ 2) :=
      fun hb h ↦ (poissonModel4_equiv_iff_of_base_nilpotentRest hb).mp h
    generalize h₁ : m₁.baseIndex = idx
    have h₂ : m₂.baseIndex = idx := hbase.symm.trans h₁
    fin_cases idx
    · exact False.elim (m₁.baseIndex_ne_zero h₁)
    · rcases (poissonModel4_equiv_iff_of_base_a02 h₁ h₂).mp heqv with hm | h4
      · exact Or.inl hm
      · exact Or.inr (Or.inl h4)
    · rcases (poissonModel4_equiv_iff_of_base_a03 h₁ h₂).mp heqv with hm | h13 | h16
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inl h13))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h16)))
    · rcases hnil (by rw [h₁]; decide) heqv with hm | h31
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
    · rcases hnil (by rw [h₁]; decide) heqv with hm | h31
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
    · rcases hnil (by rw [h₁]; decide) heqv with hm | h31
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
    · rcases hnil (by rw [h₁]; decide) heqv with hm | h31
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
    · rcases hnil (by rw [h₁]; decide) heqv with hm | h31
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
    · rcases hnil (by rw [h₁]; decide) heqv with hm | h31
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a10 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a11 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a12 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a13 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a14 h₁ h₂).mp heqv)
    · rcases (poissonModel4_equiv_iff_of_base_a15 h₁ h₂).mp heqv with hm | h41
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h41)))))
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a16 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a17 h₁ h₂).mp heqv)
    · rcases (poissonModel4_equiv_iff_of_base_a18 h₁ h₂).mp heqv with hm | h50
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h50))))))
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a19 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a20 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a21 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a22 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a23 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a24 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a25 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a26 h₁ h₂).mp heqv)
    · rcases (poissonModel4_equiv_iff_of_base_a27 h₁ h₂).mp heqv with hm | h62
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62)))))))
    · rcases (poissonModel4_equiv_iff_of_base_a28 h₁ h₂).mp heqv with hm | h67
      · exact Or.inl hm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h67)))))))
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a29 h₁ h₂).mp heqv)
    · exact Or.inl ((poissonModel4_equiv_iff_of_base_a30 h₁ h₂).mp heqv)
  · rintro (rfl | ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩ |
      ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩ |
      ⟨α, β, rfl, rfl, hab⟩ | ⟨α, β, rfl, rfl, hab⟩)
    · exact ⟨PoissonAlgEquiv.refl ℂ _⟩
    · exact (p4_4_equiv_iff α β).mpr hab
    · exact (p4_13_equiv_iff α β).mpr hab
    · exact (p4_16_equiv_iff α β).mpr hab
    · exact (p4_31_equiv_iff α β).mpr hab
    · exact (p4_41_equiv_iff α β).mpr hab
    · exact (p4_50_equiv_iff α β).mpr hab
    · exact (p4_62_equiv_iff α β).mpr hab
    · exact (p4_67_equiv_iff α β).mpr hab

/-! ### 3. Main Classification Theorem (Theorem 3.2, `\label{main}`) -/

/-- Dispatch across all 29 non-trivial associative models $\mathcal{A}_{02}$–$\mathcal{A}_{30}$
(`k ≠ 0`): if `e : P ≃ₙₐ[ℂ] CommAssoc4Model k`, then `P` is isomorphic as a complex Poisson algebra
to `m.toAlg` for some `m : PoissonModel4` with `m.baseIndex = k`. -/
theorem exists_poissonModel4_equiv_of_commAssoc4Model {P : Type*}
    [PoissonRing P] [PoissonAlgebra ℂ P] {k : Fin 30} (hk : k ≠ 0)
    (e : P ≃ₙₐ[ℂ] CommAssoc4Model k) :
    ∃ m : PoissonModel4, m.baseIndex = k ∧ Nonempty (P ≃ₚₐ[ℂ] m.toAlg) := by
  fin_cases k
  · exact False.elim (hk rfl)
  · exact exists_poissonModel4_equiv_of_base_a02 e
  · exact exists_poissonModel4_equiv_of_base_a03 e
  · exact exists_poissonModel4_equiv_of_base_a04 e
  · exact exists_poissonModel4_equiv_of_base_a05 e
  · exact exists_poissonModel4_equiv_of_base_a06 e
  · exact exists_poissonModel4_equiv_of_base_a07 e
  · exact exists_poissonModel4_equiv_of_base_a08 e
  · exact exists_poissonModel4_equiv_of_base_a09 e
  · exact exists_poissonModel4_equiv_of_base_a10 e
  · exact exists_poissonModel4_equiv_of_base_a11 e
  · exact exists_poissonModel4_equiv_of_base_a12 e
  · exact exists_poissonModel4_equiv_of_base_a13 e
  · exact exists_poissonModel4_equiv_of_base_a14 e
  · exact exists_poissonModel4_equiv_of_base_a15 e
  · exact exists_poissonModel4_equiv_of_base_a16 e
  · exact exists_poissonModel4_equiv_of_base_a17 e
  · exact exists_poissonModel4_equiv_of_base_a18 e
  · exact exists_poissonModel4_equiv_of_base_a19 e
  · exact exists_poissonModel4_equiv_of_base_a20 e
  · exact exists_poissonModel4_equiv_of_base_a21 e
  · exact exists_poissonModel4_equiv_of_base_a22 e
  · exact exists_poissonModel4_equiv_of_base_a23 e
  · exact exists_poissonModel4_equiv_of_base_a24 e
  · exact exists_poissonModel4_equiv_of_base_a25 e
  · exact exists_poissonModel4_equiv_of_base_a26 e
  · exact exists_poissonModel4_equiv_of_base_a27 e
  · exact exists_poissonModel4_equiv_of_base_a28 e
  · exact exists_poissonModel4_equiv_of_base_a29 e
  · exact exists_poissonModel4_equiv_of_base_a30 e

/-- Let `P` be a $4$-dimensional complex Poisson algebra (`Module.finrank ℂ P = 4`). Then either
`P` is isomorphic to `ZeroMulPoisson m.toLie` for a canonical $4$-dimensional complex Lie algebra
`m : BurdeSteinhoff4`, or `P` is isomorphic to `m.toAlg` for one of the 71 Poisson algebras
`m : PoissonModel4` ($\mathcal{P}_{4,1}$ through $\mathcal{P}_{4,71}$). -/
theorem exists_fourDim_complex_poissonAlgebra_model (P : Type*)
    [PoissonRing P] [PoissonAlgebra ℂ P] (hdim : Module.finrank ℂ P = 4) :
    (∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (P ≃ₚₐ[ℂ] ZeroMulPoisson m.toLie)) ∨
      (∃ m : PoissonModel4, Nonempty (P ≃ₚₐ[ℂ] m.toAlg)) := by
  obtain ⟨k, ⟨e⟩⟩ := exists_commAssoc4Model_equiv P hdim
  by_cases hk : k = 0
  · subst hk
    exact Or.inl (exists_zeroMulPoisson_burdeSteinhoff4_of_base_a01 e)
  · obtain ⟨m, _, heqv⟩ := exists_poissonModel4_equiv_of_commAssoc4Model hk e
    exact Or.inr ⟨m, heqv⟩

/-- Classification of $4$-dimensional complex Poisson algebras stated in terms of
`poissonDim ℂ P = 4`. -/
theorem exists_fourDim_complex_poissonAlgebra_model_of_poissonDim (P : Type*)
    [PoissonRing P] [PoissonAlgebra ℂ P] (hdim : poissonDim ℂ P = 4) :
    (∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (P ≃ₚₐ[ℂ] ZeroMulPoisson m.toLie)) ∨
      (∃ m : PoissonModel4, Nonempty (P ≃ₚₐ[ℂ] m.toAlg)) :=
  exists_fourDim_complex_poissonAlgebra_model P hdim

/-! ### 4. Unified `FullPoissonModel4` Index & Complete Isomorphism Criterion -/

/-- Unified model index packaging both zero-multiplication Lie Poisson algebras `BurdeSteinhoff4`
and non-trivial-multiplication Poisson algebras `PoissonModel4`
($\mathcal{P}_{4,1}$–$\mathcal{P}_{4,71}$). -/
inductive FullPoissonModel4 : Type
  /-- Zero-multiplication complex Poisson algebra `ZeroMulPoisson m.toLie` associated to
  `m : BurdeSteinhoff4`. -/
  | lie (m : BurdeSteinhoff4)
  /-- Non-trivial-multiplication complex Poisson algebra `m.toAlg` from $\mathcal{P}_{4,1}$
  through $\mathcal{P}_{4,71}$. -/
  | nonTrivial (m : PoissonModel4)

namespace FullPoissonModel4

/-- Canonical non-redundant tag predicate (`m.IsCanonical` on `.lie m`, `True` on
`.nonTrivial m`). -/
def IsCanonical : FullPoissonModel4 → Prop
  | .lie m => m.IsCanonical
  | .nonTrivial _ => True

@[simp] theorem isCanonical_lie (m : BurdeSteinhoff4) :
    IsCanonical (.lie m) ↔ m.IsCanonical := Iff.rfl

@[simp] theorem isCanonical_nonTrivial (m : PoissonModel4) :
    IsCanonical (.nonTrivial m) := trivial

/-- Underlying $4$-dimensional complex Poisson algebra carrier of `M : FullPoissonModel4`. -/
@[expose, reducible]
def toAlg : FullPoissonModel4 → Type
  | .lie m => ZeroMulPoisson m.toLie
  | .nonTrivial m => m.toAlg

/-- Poisson ring structure on `M.toAlg`. -/
instance instPoissonRing : ∀ M : FullPoissonModel4, PoissonRing M.toAlg
  | .lie m => inferInstanceAs (PoissonRing (ZeroMulPoisson m.toLie))
  | .nonTrivial m => inferInstanceAs (PoissonRing m.toAlg)

/-- Complex Poisson algebra structure on `M.toAlg`. -/
instance instPoissonAlgebra : ∀ M : FullPoissonModel4, PoissonAlgebra ℂ M.toAlg
  | .lie m => inferInstanceAs (PoissonAlgebra ℂ (ZeroMulPoisson m.toLie))
  | .nonTrivial m => inferInstanceAs (PoissonAlgebra ℂ m.toAlg)

/-- Every `M.toAlg` has complex dimension $4$. -/
theorem finrank_eq : ∀ M : FullPoissonModel4, Module.finrank ℂ M.toAlg = 4
  | .lie m => by
    cases m <;> exact (ZeroMulPoisson.finrank_eq ℂ _).trans CoordLie4.finrank_eq
  | .nonTrivial m => m.finrank_eq

/-- Every `M.toAlg` has `poissonDim ℂ M.toAlg = 4`. -/
theorem poissonDim_eq (M : FullPoissonModel4) : poissonDim ℂ M.toAlg = 4 :=
  M.finrank_eq

/-- Complete parameter equivalence relation across all $4$-dimensional complex Poisson algebra
models (`BurdeSteinhoff4.ParametersEquiv` on `.lie`, `PoissonModel4.ParametersEquiv` on
`.nonTrivial`, and `False` across the two branches). -/
def ParametersEquiv : FullPoissonModel4 → FullPoissonModel4 → Prop
  | .lie m₁, .lie m₂ => BurdeSteinhoff4.ParametersEquiv m₁ m₂
  | .nonTrivial m₁, .nonTrivial m₂ => PoissonModel4.ParametersEquiv m₁ m₂
  | _, _ => False

@[simp] theorem parametersEquiv_lie_lie (m₁ m₂ : BurdeSteinhoff4) :
    ParametersEquiv (.lie m₁) (.lie m₂) ↔ BurdeSteinhoff4.ParametersEquiv m₁ m₂ :=
  Iff.rfl

@[simp] theorem parametersEquiv_nonTrivial_nonTrivial (m₁ m₂ : PoissonModel4) :
    ParametersEquiv (.nonTrivial m₁) (.nonTrivial m₂) ↔ PoissonModel4.ParametersEquiv m₁ m₂ :=
  Iff.rfl

@[simp] theorem not_parametersEquiv_lie_nonTrivial (m₁ : BurdeSteinhoff4) (m₂ : PoissonModel4) :
    ¬ ParametersEquiv (.lie m₁) (.nonTrivial m₂) :=
  id

@[simp] theorem not_parametersEquiv_nonTrivial_lie (m₁ : PoissonModel4) (m₂ : BurdeSteinhoff4) :
    ¬ ParametersEquiv (.nonTrivial m₁) (.lie m₂) :=
  id

end FullPoissonModel4

/-- Every $4$-dimensional complex Poisson algebra `P` is isomorphic to `M.toAlg` for a canonical
`M : FullPoissonModel4`. -/
theorem exists_fullPoissonModel4_equiv (P : Type*) [PoissonRing P] [PoissonAlgebra ℂ P]
    (hdim : Module.finrank ℂ P = 4) :
    ∃ M : FullPoissonModel4, M.IsCanonical ∧ Nonempty (P ≃ₚₐ[ℂ] M.toAlg) := by
  rcases exists_fourDim_complex_poissonAlgebra_model P hdim with ⟨m, hm, heqv⟩ | ⟨m, heqv⟩
  · exact ⟨.lie m, hm, heqv⟩
  · exact ⟨.nonTrivial m, trivial, heqv⟩

/-- Two canonical $4$-dimensional complex Poisson models `M₁.toAlg` and `M₂.toAlg` are isomorphic
as complex Poisson algebras if and only if `FullPoissonModel4.ParametersEquiv M₁ M₂`. -/
theorem fullPoissonModel4_canonical_nonempty_equiv_iff {M₁ M₂ : FullPoissonModel4}
    (h₁ : M₁.IsCanonical) (h₂ : M₂.IsCanonical) :
    Nonempty (M₁.toAlg ≃ₚₐ[ℂ] M₂.toAlg) ↔ M₁.ParametersEquiv M₂ := by
  cases M₁ with
  | lie m₁ =>
    cases M₂ with
    | lie m₂ => exact zeroMulPoisson_burdeSteinhoff4_equiv_iff h₁ h₂
    | nonTrivial m₂ =>
      simp only [FullPoissonModel4.not_parametersEquiv_lie_nonTrivial, iff_false, not_nonempty_iff]
      exact not_poissonAlgEquiv_zeroMulPoisson_poissonModel4 m₁.toLie m₂
  | nonTrivial m₁ =>
    cases M₂ with
    | lie m₂ =>
      simp only [FullPoissonModel4.not_parametersEquiv_nonTrivial_lie, iff_false, not_nonempty_iff]
      exact not_poissonAlgEquiv_poissonModel4_zeroMulPoisson m₂.toLie m₁
    | nonTrivial m₂ => exact poissonModel4_nonempty_equiv_iff m₁ m₂

/-! ### 5. Intended-Domain Non-Vacuity & Concrete Instantiations -/

/-- Non-vacuity witness on a genuine non-solvable zero-multiplication $4$-dimensional complex
Poisson algebra (`ZeroMulPoisson Lie4Sl2PlusC`, $\mathfrak{sl}_2(\mathbb{C}) \oplus \mathbb{C}$):
has complex dimension $4$ with non-zero Lie bracket and classifies into a canonical
`FullPoissonModel4`. -/
theorem nonvacuous_sl2PlusC_classification :
    Module.finrank ℂ (ZeroMulPoisson Lie4Sl2PlusC) = 4 ∧
      (∃ x y : ZeroMulPoisson Lie4Sl2PlusC, ⁅x, y⁆ ≠ 0) ∧
      ∃ M : FullPoissonModel4, M.IsCanonical ∧
        Nonempty (ZeroMulPoisson Lie4Sl2PlusC ≃ₚₐ[ℂ] M.toAlg) := by
  have hdim : Module.finrank ℂ (ZeroMulPoisson Lie4Sl2PlusC) = 4 :=
    FullPoissonModel4.finrank_eq (.lie .sl2PlusC)
  refine ⟨hdim, ⟨⟨Lie4Sl2PlusC.e₂⟩, ⟨Lie4Sl2PlusC.e₃⟩, ?_⟩,
    exists_fullPoissonModel4_equiv (ZeroMulPoisson Lie4Sl2PlusC) hdim⟩
  intro h0
  have he1 : (Lie4Sl2PlusC.e₁ : Lie4Sl2PlusC) = 0 := by
    rw [← Lie4Sl2PlusC.lie_e₂_e₃]
    exact congrArg ZeroMulPoisson.ofLie h0
  exact one_ne_zero (congrArg CoordLie4.x₁ he1)

/-- Non-vacuity witness on a genuine non-nilpotent, non-abelian-bracket $4$-dimensional complex
Poisson algebra (`P4_45`, unital idempotent extension of $\mathfrak{sl}_2(\mathbb{C})$ over
$\mathcal{A}_{15}$): both associative multiplication and Poisson bracket are non-zero, and it
classifies into a canonical `FullPoissonModel4`. -/
theorem nonvacuous_p4_45_classification :
    Module.finrank ℂ P4_45 = 4 ∧
      (∃ x y : P4_45, x * y ≠ 0) ∧
      (∃ x y : P4_45, ⁅x, y⁆ ≠ 0) ∧
      ∃ M : FullPoissonModel4, M.IsCanonical ∧ Nonempty (P4_45 ≃ₚₐ[ℂ] M.toAlg) := by
  have hdim : Module.finrank ℂ P4_45 = 4 := PoissonModel4.finrank_eq .p4_45
  let u₁ : P4_45 := ⟨CommAssoc4Vec.e₁⟩
  let u₂ : P4_45 := ⟨CommAssoc4Vec.e₂⟩
  let u₃ : P4_45 := ⟨CommAssoc4Vec.e₃⟩
  refine ⟨hdim, ⟨u₁, u₁, ?_⟩, ⟨u₂, u₃, ?_⟩, exists_fullPoissonModel4_equiv P4_45 hdim⟩
  · intro h0
    have hx : (u₁ * u₁).val.x₁ = 0 := congrArg (fun z : P4_45 ↦ z.val.x₁) h0
    simp [u₁] at hx
  · intro h0
    have hx : ⁅u₂, u₃⁆.val.x₃ = 0 := congrArg (fun z : P4_45 ↦ z.val.x₃) h0
    simp [u₂, u₃, WithPoissonBracket.lie_val] at hx

end Papers.arxiv_2410_07957

end
