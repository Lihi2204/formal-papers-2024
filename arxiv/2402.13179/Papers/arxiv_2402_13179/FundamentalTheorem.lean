module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Corbyn, Lukas Heidemann, Nick Hu,
   Chiara Sarti, Calin Tataru, Jamie Vicary, "homotopy.io: a proof assistant for
   finitely-presented globular $n$-categories", arXiv:2402.13179 (v1),
   https://arxiv.org/abs/2402.13179. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Retract
public import Papers.arxiv_2402_13179.HopfModules

/-!
# Coinvariant Splittings and the Fundamental Theorem of Hopf Modules

This module formalizes the universal properties of coinvariant splittings and the Fundamental
Theorem of Hopf Modules from Appendix A (`\label{sec:casestudy}`, `\label{lemma:hopf_split_eq}`,
`\label{thm:hopf_fundmod}`) of `arXiv:2402.13179v1` (*homotopy.io: a proof assistant for
finitely-presented globular $n$-categories*):

1. **Equalizer and Coequalizer Universal Properties of Splittings**:
   - `\label{lemma:hopf_split_eq}` (`CoinvariantSplitting`, `CoinvariantSplitting.retract`,
     `splitting_coact_eq`, `existsUnique_factor_of_coact_eq`, `isLimitForkOfSplitting`, and the
     dual coequalizer `splitting_smul_eq`, `existsUnique_factor_of_smul_eq`,
     `isColimitCoforkOfSplitting`): for any splitting `ι : MH ⟶ M`, `υ : M ⟶ MH` of
     `coinvariantMap H M`, `ι` is the equalizer of `ϕ[H, M]` and `(λ_ M).inv ≫ (η[H] ▷ M)`, and
     `υ` is the coequalizer of `γ[H, M]` and `(ε[H] ▷ M) ≫ (λ_ M).hom`.
2. **Comparison Morphisms and the Fundamental Theorem of Hopf Modules**:
   - `comparisonFromFree` ($\xi \coloneqq \alpha \circ (1_H \otimes \iota) : H \otimes M^H \to M$)
     and `comparisonToFree` ($\psi \coloneqq (1_H \otimes \upsilon) \circ \phi :
     M \to H \otimes M^H$, `\label{fig:hopf_comparison}`).
   - `comparisonFromFree_smul`, `comparisonFromFree_coact` (`\label{fig:hopf_compcoact}`), and
     `isLeftHopfModHom_comparisonFromFree`: $\xi$ intertwines both the left $H$-actions and the
     left $H$-coactions.
   - `comparisonToFree_comp_comparisonFromFree` (`\label{fig:hopf_iso1}`),
     `comparisonFromFree_comp_coinvariantMap`, and `comparisonFromFree_comp_comparisonToFree`
     (`\label{fig:hopf_iso2}`): $\xi$ and $\psi$ are mutual inverses.
   - `isLeftHopfModHom_comparisonToFree`, `fundamentalTheoremOfHopfModulesIso`,
     `fundamental_theorem_of_hopf_modules`, `nonempty_coinvariantSplitting_of_isIdempotentComplete`,
     and `fundamental_theorem_of_hopf_modules_of_isIdempotentComplete` (`\label{thm:hopf_fundmod}`
     and idempotent-complete freeness): $H \otimes M^H \cong M$ in `LeftHopfMod H`.
3. **Canonical Free Splitting and Concrete Twisted Instantiation**:
   - `freeCoinvariantSplitting`: canonical coinvariant splitting on any free Hopf module
     $H \otimes B$.
   - `DiagIntCarrier`, `instLeftHopfModObjDiagInt`, `diagIntSplitting`, and
     `fundamentalTheorem_nontrivial_witness`: explicit non-free twisted diagonal left Hopf module
     over the infinite integer group Hopf algebra `Multiplicative ℤ` in `Type 0` where $\nu$ acts
     nontrivially as $(a, b) \mapsto (1, a^{-1} b)$ and `fundamentalTheoremOfHopfModulesIso` gives
     the explicit shear isomorphism $(g, c) \mapsto (g, g c)$ with inverse
     $(a, b) \mapsto (a, a^{-1} b)$.

## Main declarations

- `Papers.«arxiv-2402.13179».CoinvariantSplitting`,
  `Papers.«arxiv-2402.13179».CoinvariantSplitting.retract`,
  `Papers.«arxiv-2402.13179».existsUnique_factor_of_coact_eq`,
  `Papers.«arxiv-2402.13179».isLimitForkOfSplitting`,
  `Papers.«arxiv-2402.13179».existsUnique_factor_of_smul_eq`,
  `Papers.«arxiv-2402.13179».isColimitCoforkOfSplitting`
- `Papers.«arxiv-2402.13179».comparisonFromFree`,
  `Papers.«arxiv-2402.13179».comparisonToFree`,
  `Papers.«arxiv-2402.13179».isLeftHopfModHom_comparisonFromFree`,
  `Papers.«arxiv-2402.13179».comparisonToFree_comp_comparisonFromFree`,
  `Papers.«arxiv-2402.13179».comparisonFromFree_comp_comparisonToFree`,
  `Papers.«arxiv-2402.13179».fundamentalTheoremOfHopfModulesIso`,
  `Papers.«arxiv-2402.13179».fundamental_theorem_of_hopf_modules`,
  `Papers.«arxiv-2402.13179».nonempty_coinvariantSplitting_of_isIdempotentComplete`,
  `Papers.«arxiv-2402.13179».fundamental_theorem_of_hopf_modules_of_isIdempotentComplete`
- `Papers.«arxiv-2402.13179».freeCoinvariantSplitting`,
  `Papers.«arxiv-2402.13179».DiagIntCarrier`,
  `Papers.«arxiv-2402.13179».instLeftHopfModObjDiagInt`,
  `Papers.«arxiv-2402.13179».diagIntSplitting`,
  `Papers.«arxiv-2402.13179».fundamentalTheorem_nontrivial_witness`

## Source correspondence

- `\label{lemma:hopf_split_eq}` (`main.tex:812-828`):
  `Papers.«arxiv-2402.13179».CoinvariantSplitting`,
  `Papers.«arxiv-2402.13179».CoinvariantSplitting.retract`,
  `Papers.«arxiv-2402.13179».splitting_coact_eq`,
  `Papers.«arxiv-2402.13179».splitting_coact_eq_tensorHom`,
  `Papers.«arxiv-2402.13179».eq_comp_coinvariantMap_of_coact_eq`,
  `Papers.«arxiv-2402.13179».existsUnique_factor_of_coact_eq`,
  `Papers.«arxiv-2402.13179».isLimitForkOfSplitting`,
  `Papers.«arxiv-2402.13179».splitting_smul_eq`,
  `Papers.«arxiv-2402.13179».existsUnique_factor_of_smul_eq`,
  `Papers.«arxiv-2402.13179».isColimitCoforkOfSplitting`.
- `\label{thm:hopf_fundmod}` (`main.tex:828-888`,
  `\label{fig:hopf_comparison}`, `\label{fig:hopf_compcoact}`, `\label{fig:hopf_iso1}`,
  `\label{fig:hopf_iso2}`):
  `Papers.«arxiv-2402.13179».comparisonFromFree`,
  `Papers.«arxiv-2402.13179».comparisonToFree`,
  `Papers.«arxiv-2402.13179».comparisonFromFree_smul`,
  `Papers.«arxiv-2402.13179».comparisonFromFree_coact`,
  `Papers.«arxiv-2402.13179».isLeftHopfModHom_comparisonFromFree`,
  `Papers.«arxiv-2402.13179».comparisonToFree_comp_comparisonFromFree`,
  `Papers.«arxiv-2402.13179».comparisonFromFree_comp_coinvariantMap`,
  `Papers.«arxiv-2402.13179».comparisonFromFree_comp_comparisonToFree`,
  `Papers.«arxiv-2402.13179».isLeftHopfModHom_comparisonToFree`,
  `Papers.«arxiv-2402.13179».fundamentalTheoremOfHopfModulesIso`,
  `Papers.«arxiv-2402.13179».fundamental_theorem_of_hopf_modules`,
  `Papers.«arxiv-2402.13179».nonempty_coinvariantSplitting_of_isIdempotentComplete`,
  `Papers.«arxiv-2402.13179».fundamental_theorem_of_hopf_modules_of_isIdempotentComplete`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2402_13179

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj HopfObj ModObj MonoidalLeftAction LeftHopfModObj

/-! ### 1. Coinvariant Splittings and Equalizer/Coequalizer Universal Properties -/

section CoinvariantSplitting

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- A splitting of the idempotent endomorphism `coinvariantMap H M : M ⟶ M` through an object `MH`
of coinvariants, consisting of morphisms `inc : MH ⟶ M` ($\iota$) and `υ : M ⟶ MH` ($\upsilon$)
satisfying `inc ≫ υ = 𝟙 MH` and `υ ≫ inc = coinvariantMap H M`. -/
structure CoinvariantSplitting (H M : C) [HopfObj H] [LeftHopfModObj H M] where
  /-- The object of coinvariants $M^H$. -/
  MH : C
  /-- The inclusion morphism $\iota : M^H \to M$. -/
  inc : MH ⟶ M
  /-- The retraction morphism $\upsilon : M \to M^H$. -/
  υ : M ⟶ MH
  /-- The retraction law $\upsilon \circ \iota = 1_{M^H}$ (`inc ≫ υ = 𝟙 MH`). -/
  inc_υ : inc ≫ υ = 𝟙 MH
  /-- The factorization of $\nu$ (`υ ≫ inc = coinvariantMap H M`). -/
  υ_inc : υ ≫ inc = coinvariantMap H M

attribute [reassoc (attr := simp)] CoinvariantSplitting.inc_υ

/-- The canonical `CategoryTheory.Retract s.MH M` associated to a coinvariant splitting `s`. -/
@[simps]
def CoinvariantSplitting.retract {H M : C} [HopfObj H] [LeftHopfModObj H M]
    (s : CoinvariantSplitting H M) : Retract s.MH M where
  i := s.inc
  r := s.υ
  retract := s.inc_υ

/-- Any morphism `inc : MH ⟶ M` that is part of a splitting `(inc, υ)` of `coinvariantMap H M` is
fixed by postcomposition with `coinvariantMap H M` (`inc ≫ coinvariantMap H M = inc`). -/
@[reassoc]
theorem splitting_comp_coinvariantMap {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    inc ≫ coinvariantMap H M = inc := by
  rw [← hυ, ← Category.assoc, hinc, Category.id_comp]

/-- Any morphism `υ : M ⟶ MH` that is part of a splitting `(inc, υ)` of `coinvariantMap H M` absorbs
precomposition with `coinvariantMap H M` (`coinvariantMap H M ≫ υ = υ`). -/
@[reassoc]
theorem coinvariantMap_comp_splitting {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    coinvariantMap H M ≫ υ = υ := by
  rw [← hυ, Category.assoc, hinc, Category.comp_id]

/-- Equalizer condition for a splitting `(inc, υ)` of `coinvariantMap H M`: `inc` equalizes the
coaction `ϕ[H,M]` and the trivial coaction `(λ_ M).inv ≫ (η[H] ▷ M)`. -/
@[reassoc]
theorem splitting_coact_eq {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    inc ≫ ϕ[H,M] = inc ≫ (λ_ M).inv ≫ (η[H] ▷ M) := by
  calc
    inc ≫ ϕ[H,M] = (inc ≫ coinvariantMap H M) ≫ ϕ[H,M] := by
      rw [splitting_comp_coinvariantMap inc υ hinc hυ]
    _ = inc ≫ (coinvariantMap H M ≫ ϕ[H,M]) := Category.assoc _ _ _
    _ = inc ≫ coinvariantMap H M ≫ (λ_ M).inv ≫ (η[H] ▷ M) := by
      rw [coinvariantMap_coact H M]
    _ = inc ≫ (λ_ M).inv ≫ (η[H] ▷ M) := by
      rw [splitting_comp_coinvariantMap_assoc inc υ hinc hυ]

/-- Tensor-morphism form of `splitting_coact_eq`: `inc ≫ ϕ[H,M] = (λ_ MH).inv ≫ (η[H] ⊗ₘ inc)`. -/
@[reassoc]
theorem splitting_coact_eq_tensorHom {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    inc ≫ ϕ[H,M] = (λ_ MH).inv ≫ (η[H] ⊗ₘ inc) := by
  rw [splitting_coact_eq inc υ hinc hυ, leftUnitor_inv_naturality_assoc, ← tensorHom_def']

/-- If a morphism `χ : P ⟶ M` satisfies `χ ≫ ϕ[H,M] = χ ≫ (λ_ M).inv ≫ (η[H] ▷ M)`, then `χ` is
fixed by `coinvariantMap H M` (`χ ≫ coinvariantMap H M = χ`). -/
@[reassoc]
theorem eq_comp_coinvariantMap_of_coact_eq {H M P : C} [HopfObj H] [LeftHopfModObj H M]
    (χ : P ⟶ M) (hχ : χ ≫ ϕ[H,M] = χ ≫ (λ_ M).inv ≫ (η[H] ▷ M)) :
    χ ≫ coinvariantMap H M = χ := by
  rw [coinvariantMap_def, ← Category.assoc, hχ, Category.assoc, Category.assoc,
    ← comp_whiskerRight_assoc, hopf_unit_antipode H,
    ModObj.one_smul_self, Iso.inv_hom_id, Category.comp_id]

/-- Unique equalizer factorization for a splitting `(inc, υ)` of `coinvariantMap H M`: any morphism
`χ : P ⟶ M` equalizing `ϕ[H,M]` and `(λ_ M).inv ≫ (η[H] ▷ M)` factors uniquely through `inc` via
`χ ≫ υ`. -/
theorem existsUnique_factor_of_coact_eq {H M MH P : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M)
    (χ : P ⟶ M) (hχ : χ ≫ ϕ[H,M] = χ ≫ (λ_ M).inv ≫ (η[H] ▷ M)) :
    ∃! k : P ⟶ MH, k ≫ inc = χ := by
  refine ⟨χ ≫ υ, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [Category.assoc, hυ, eq_comp_coinvariantMap_of_coact_eq χ hχ]
  · rw [← hk, Category.assoc, hinc, Category.comp_id]

/-- Categorical limit equalizer cone for a splitting `inc : MH ⟶ M`, `υ : M ⟶ MH` of
`coinvariantMap H M`: `Fork.ofι inc (splitting_coact_eq inc υ hinc hυ)` is a limit equalizer of
`ϕ[H,M]` and `(λ_ M).inv ≫ (η[H] ▷ M)`. -/
def isLimitForkOfSplitting {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    IsLimit (Fork.ofι inc (splitting_coact_eq inc υ hinc hυ)) :=
  Fork.IsLimit.mk _
    (fun s ↦ s.ι ≫ υ)
    (fun s ↦ by
      dsimp only [Fork.ι_ofι]
      rw [Category.assoc, hυ, eq_comp_coinvariantMap_of_coact_eq s.ι s.condition])
    (fun s m hm ↦ by
      change m ≫ inc = s.ι at hm
      rw [← hm, Category.assoc, hinc]
      exact (Category.comp_id m).symm)

/-- Dual coequalizer condition for a splitting `(inc, υ)` of `coinvariantMap H M`: `υ` coequalizes
the left action `γ[H,M]` and the trivial counit action `(ε[H] ▷ M) ≫ (λ_ M).hom`. -/
theorem splitting_smul_eq {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    γ[H,M] ≫ υ = ((ε[H] ▷ M) ≫ (λ_ M).hom) ≫ υ := by
  calc
    γ[H,M] ≫ υ = (γ[H,M] ≫ coinvariantMap H M) ≫ υ := by
      rw [Category.assoc, coinvariantMap_comp_splitting inc υ hinc hυ]
    _ = ((ε[H] ▷ M) ≫ (λ_ M).hom ≫ coinvariantMap H M) ≫ υ := by
      rw [smul_coinvariantMap H M]
    _ = ((ε[H] ▷ M) ≫ (λ_ M).hom) ≫ υ := by
      simp only [Category.assoc, coinvariantMap_comp_splitting inc υ hinc hυ]

/-- Unique coequalizer factorization for a splitting `(inc, υ)` of `coinvariantMap H M`: any
morphism `π : M ⟶ P` coequalizing `γ[H,M]` and `(ε[H] ▷ M) ≫ (λ_ M).hom` factors uniquely through
`υ` via `inc ≫ π`. -/
theorem existsUnique_factor_of_smul_eq {H M MH P : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M)
    (π : M ⟶ P) (hπ : γ[H,M] ≫ π = ((ε[H] ▷ M) ≫ (λ_ M).hom) ≫ π) :
    ∃! k : MH ⟶ P, υ ≫ k = π := by
  have hs : coinvariantMap H M ≫ π = π := by
    rw [coinvariantMap_def, Category.assoc, Category.assoc, hπ, ← Category.assoc]
    slice_lhs 2 3 => rw [← comp_whiskerRight, hopf_antipode_counit H]
    rw [← Category.assoc, LeftHopfModObj.coact_counit_leftUnitor_hom H M, Category.id_comp]
  refine ⟨inc ≫ π, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [← Category.assoc, hυ, hs]
  · rw [← hk, ← Category.assoc, hinc, Category.id_comp]

/-- Dual categorical colimit coequalizer cocone for a splitting `inc : MH ⟶ M`, `υ : M ⟶ MH` of
`coinvariantMap H M`: `Cofork.ofπ υ (splitting_smul_eq inc υ hinc hυ)` is a colimit coequalizer of
`γ[H,M]` and `(ε[H] ▷ M) ≫ (λ_ M).hom`. -/
def isColimitCoforkOfSplitting {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    IsColimit (Cofork.ofπ υ (splitting_smul_eq inc υ hinc hυ)) :=
  Cofork.IsColimit.mk _
    (fun s ↦ inc ≫ s.π)
    (fun s ↦ by
      dsimp only [Cofork.π_ofπ]
      have hs : coinvariantMap H M ≫ s.π = s.π := by
        rw [coinvariantMap_def, Category.assoc, Category.assoc, s.condition, ← Category.assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, hopf_antipode_counit H]
        rw [← Category.assoc, LeftHopfModObj.coact_counit_leftUnitor_hom H M, Category.id_comp]
      rw [← Category.assoc, hυ, hs])
    (fun s m hm ↦ by
      change υ ≫ m = s.π at hm
      rw [← hm, ← Category.assoc, hinc]
      exact (Category.id_comp m).symm)

end CoinvariantSplitting

/-! ### 2. Comparison Morphisms and the Fundamental Theorem of Hopf Modules -/

section FundamentalTheorem

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

/-- The forward comparison morphism $\xi \coloneqq \alpha \circ (1_H \otimes \iota) :
H \otimes M^H \to M$ from the free Hopf module on $M^H$ to $M$. -/
def comparisonFromFree (H M : C) [BimonObj H] [LeftHopfModObj H M]
    {MH : C} (inc : MH ⟶ M) : H ⊗ MH ⟶ M :=
  (H ◁ inc) ≫ γ[H,M]

/-- Definitional unfolding of `comparisonFromFree H M inc`. -/
theorem comparisonFromFree_def (H M : C) [BimonObj H] [LeftHopfModObj H M]
    {MH : C} (inc : MH ⟶ M) :
    comparisonFromFree H M inc = (H ◁ inc) ≫ γ[H,M] := rfl

/-- The backward comparison morphism $\psi \coloneqq (1_H \otimes \upsilon) \circ \phi :
M \to H \otimes M^H$ from $M$ to the free Hopf module on $M^H$. -/
def comparisonToFree (H M : C) [BimonObj H] [LeftHopfModObj H M]
    {MH : C} (υ : M ⟶ MH) : M ⟶ H ⊗ MH :=
  ϕ[H,M] ≫ (H ◁ υ)

/-- Definitional unfolding of `comparisonToFree H M υ`. -/
theorem comparisonToFree_def (H M : C) [BimonObj H] [LeftHopfModObj H M]
    {MH : C} (υ : M ⟶ MH) :
    comparisonToFree H M υ = ϕ[H,M] ≫ (H ◁ υ) := rfl

/-- Left action compatibility of `comparisonFromFree H M inc`: $\xi$ intertwines the free action
`(α_ H H MH).inv ≫ (μ[H] ▷ MH)` on $H \otimes M^H$ with the action `γ[H,M]` on $M$. -/
@[reassoc]
theorem comparisonFromFree_smul (H M : C) [BimonObj H] [LeftHopfModObj H M]
    {MH : C} (inc : MH ⟶ M) :
    ((α_ H H MH).inv ≫ (μ[H] ▷ MH)) ≫ comparisonFromFree H M inc =
      (H ◁ comparisonFromFree H M inc) ≫ γ[H,M] := by
  rw [comparisonFromFree_def, Category.assoc, ← whisker_exchange_assoc,
    ModObj.mul_smul_self H M, associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, Category.assoc]

/-- Left coaction compatibility of `comparisonFromFree H M inc`: when `(inc, υ)` splits
`coinvariantMap H M`, $\xi$ intertwines the free coaction `(Δ[H] ▷ MH) ≫ (α_ H H MH).hom` on
$H \otimes M^H$ with the coaction `ϕ[H,M]` on $M$. -/
@[reassoc]
theorem comparisonFromFree_coact {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    comparisonFromFree H M inc ≫ ϕ[H,M] =
      ((Δ[H] ▷ MH) ≫ (α_ H H MH).hom) ≫ (H ◁ comparisonFromFree H M inc) := by
  rw [comparisonFromFree_def, Category.assoc, LeftHopfModObj.act_coact_comm H M]
  have h1 :
      (H ◁ inc) ≫ (Δ[H] ⊗ₘ ϕ[H,M]) =
        (Δ[H] ▷ MH) ≫ ((H ⊗ H) ◁ (inc ≫ ϕ[H,M])) := by
    rw [tensorHom_def, whisker_exchange_assoc, whiskerLeft_comp]
  slice_lhs 1 2 => rw [h1]
  rw [splitting_coact_eq inc υ hinc hυ]
  have h2 :
      ((H ⊗ H) ◁ (inc ≫ (λ_ M).inv ≫ (η[H] ▷ M))) ≫ tensorμ H H H M ≫ (μ[H] ⊗ₘ γ[H,M]) =
        (α_ H H MH).hom ≫ (H ◁ ((H ◁ inc) ≫ γ[H,M])) := by
    calc
      ((H ⊗ H) ◁ (inc ≫ (λ_ M).inv ≫ (η[H] ▷ M))) ≫ tensorμ H H H M ≫ (μ[H] ⊗ₘ γ[H,M])
        = ((H ⊗ H) ◁ inc) ≫ ((H ⊗ H) ◁ (λ_ M).inv) ≫ ((H ⊗ H) ◁ (η[H] ▷ M)) ≫
            tensorμ H H H M ≫ (μ[H] ⊗ₘ γ[H,M]) := by
          simp only [whiskerLeft_comp, Category.assoc]
      _ = ((H ⊗ H) ◁ inc) ≫ ((H ⊗ H) ◁ (λ_ M).inv) ≫
            (α_ H H (𝟙_ C ⊗ M)).hom ≫ (H ◁ (α_ H (𝟙_ C) M).inv) ≫
            (H ◁ ((β_ H (𝟙_ C)).hom ▷ M)) ≫ (H ◁ (α_ (𝟙_ C) H M).hom) ≫
            (α_ H (𝟙_ C) (H ⊗ M)).inv ≫ ((ρ_ H).hom ▷ (H ⊗ M)) ≫ (H ◁ γ[H,M]) := by
          dsimp only [tensorμ]
          simp only [tensorHom_def, Category.assoc]
          have hbr :
              ((H ⊗ H) ◁ (η[H] ▷ M)) ≫ (α_ H H (H ⊗ M)).hom =
              (α_ H H (𝟙_ C ⊗ M)).hom ≫ (H ◁ (H ◁ (η[H] ▷ M))) := by
            rw [associator_naturality_right]
          have hbr2 :
              (H ◁ (H ◁ (η[H] ▷ M))) ≫ (H ◁ (α_ H H M).inv) ≫
                (H ◁ ((β_ H H).hom ▷ M)) ≫ (H ◁ (α_ H H M).hom) =
              (H ◁ (α_ H (𝟙_ C) M).inv) ≫ (H ◁ ((β_ H (𝟙_ C)).hom ▷ M)) ≫
                (H ◁ (α_ (𝟙_ C) H M).hom) ≫ (H ◁ (η[H] ▷ (H ⊗ M))) := by
            have hcore :
                (H ◁ (η[H] ▷ M)) ≫ (α_ H H M).inv ≫ ((β_ H H).hom ▷ M) ≫ (α_ H H M).hom =
                (α_ H (𝟙_ C) M).inv ≫ ((β_ H (𝟙_ C)).hom ▷ M) ≫ (α_ (𝟙_ C) H M).hom ≫
                  (η[H] ▷ (H ⊗ M)) := by
              rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
                BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
                associator_naturality_left]
            have hw := congrArg (H ◁ ·) hcore
            simpa only [whiskerLeft_comp] using hw
          have hbr3 :
              (H ◁ (η[H] ▷ (H ⊗ M))) ≫ (α_ H H (H ⊗ M)).inv ≫
                (μ[H] ▷ (H ⊗ M)) ≫ (H ◁ γ[H,M]) =
              (α_ H (𝟙_ C) (H ⊗ M)).inv ≫ ((ρ_ H).hom ▷ (H ⊗ M)) ≫ (H ◁ γ[H,M]) := by
            rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
              MonObj.mul_one H]
          slice_lhs 3 4 => rw [hbr]
          simp only [Category.assoc]
          slice_lhs 4 7 => rw [hbr2]
          simp only [Category.assoc]
          slice_lhs 7 10 => rw [hbr3]
      _ = ((H ⊗ H) ◁ inc) ≫ (α_ H H M).hom ≫ (H ◁ γ[H,M]) := by
          have hunit :
              ((H ⊗ H) ◁ (λ_ M).inv) ≫ (α_ H H (𝟙_ C ⊗ M)).hom ≫
                (H ◁ (α_ H (𝟙_ C) M).inv) ≫ (H ◁ ((β_ H (𝟙_ C)).hom ▷ M)) ≫
                (H ◁ (α_ (𝟙_ C) H M).hom) ≫ (α_ H (𝟙_ C) (H ⊗ M)).inv ≫
                ((ρ_ H).hom ▷ (H ⊗ M)) = (α_ H H M).hom := by
            simp only [braiding_tensorUnit_right, comp_whiskerRight, whiskerLeft_comp,
              Category.assoc]
            monoidal
          slice_lhs 2 8 => rw [hunit]
      _ = (α_ H H MH).hom ≫ (H ◁ ((H ◁ inc) ≫ γ[H,M])) := by
          rw [associator_naturality_right_assoc, whiskerLeft_comp]
  rw [Category.assoc, Category.assoc, h2]
  simp only [Category.assoc]

/-- The forward comparison morphism `comparisonFromFree H M inc : H ⊗ MH ⟶ M` is a morphism of left
`H`-Hopf modules from `freeLeftHopfModObj H MH` to `M`. -/
theorem isLeftHopfModHom_comparisonFromFree {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    let _ : LeftHopfModObj H (H ⊗ MH) := freeLeftHopfModObj H MH
    IsLeftHopfModHom H (comparisonFromFree H M inc) :=
  let _ : LeftHopfModObj H (H ⊗ MH) := freeLeftHopfModObj H MH
  { smul_hom := by
      dsimp only [selfLeftAction_actionHomRight]
      simpa only [freeLeftHopfModObj_smul] using comparisonFromFree_smul H M inc
    coact_hom := by
      simpa only [freeLeftHopfModObj_coact] using comparisonFromFree_coact inc υ hinc hυ }

/-- First mutual-inverse identity for the comparison morphisms:
`comparisonToFree H M υ ≫ comparisonFromFree H M inc = 𝟙 M`. -/
@[reassoc]
theorem comparisonToFree_comp_comparisonFromFree {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    comparisonToFree H M υ ≫ comparisonFromFree H M inc = 𝟙 M := by
  rw [comparisonToFree_def, comparisonFromFree_def, Category.assoc, ← whiskerLeft_comp_assoc,
    hυ, coinvariantMap_def, whiskerLeft_comp, whiskerLeft_comp]
  slice_lhs 1 2 => rw [LeftHopfModObj.coact_coassoc H M]
  simp only [Category.assoc]
  have h1 :
      (H ◁ (𝒮[H] ▷ M)) ≫ (H ◁ γ[H,M]) ≫ γ[H,M] =
      (H ◁ (𝒮[H] ▷ M)) ≫ (α_ H H M).inv ≫ (μ[H] ▷ M) ≫ γ[H,M] := by
    rw [ModObj.mul_smul_self_flip]
  slice_lhs 4 6 => rw [h1]
  slice_lhs 4 5 => rw [associator_inv_naturality_middle]
  slice_lhs 3 4 => rw [Iso.hom_inv_id]
  rw [Category.id_comp]
  have hanti :
      (Δ[H] ▷ M) ≫ ((H ◁ 𝒮[H]) ▷ M) ≫ (μ[H] ▷ M) = (ε[H] ≫ η[H]) ▷ M := by
    simp only [← comp_whiskerRight]
    congr 1
    exact HopfObj.antipode_right H
  slice_lhs 2 4 => rw [hanti]
  simp only [comp_whiskerRight, Category.assoc]
  rw [LeftHopfModObj.coact_counit_assoc H M, ModObj.one_smul_self H M, Iso.inv_hom_id]

/-- Postcomposing `comparisonFromFree H M inc` with the coinvariant projector `coinvariantMap H M`
collapses the `H` factor through the counit `ε[H]`. -/
@[reassoc]
theorem comparisonFromFree_comp_coinvariantMap {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    comparisonFromFree H M inc ≫ coinvariantMap H M = (ε[H] ▷ MH) ≫ (λ_ MH).hom ≫ inc := by
  rw [comparisonFromFree_def, Category.assoc, smul_coinvariantMap H M, whisker_exchange_assoc,
    leftUnitor_naturality_assoc, splitting_comp_coinvariantMap inc υ hinc hυ]

/-- Second mutual-inverse identity for the comparison morphisms:
`comparisonFromFree H M inc ≫ comparisonToFree H M υ = 𝟙 (H ⊗ MH)`. -/
@[reassoc]
theorem comparisonFromFree_comp_comparisonToFree {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    comparisonFromFree H M inc ≫ comparisonToFree H M υ = 𝟙 (H ⊗ MH) := by
  rw [comparisonToFree_def, comparisonFromFree_coact_assoc inc υ hinc hυ]
  have hret : comparisonFromFree H M inc ≫ υ = (ε[H] ▷ MH) ≫ (λ_ MH).hom := by
    calc
      comparisonFromFree H M inc ≫ υ
        = (comparisonFromFree H M inc ≫ coinvariantMap H M) ≫ υ := by
          rw [Category.assoc, coinvariantMap_comp_splitting inc υ hinc hυ]
      _ = ((ε[H] ▷ MH) ≫ (λ_ MH).hom ≫ inc) ≫ υ := by
          rw [comparisonFromFree_comp_coinvariantMap inc υ hinc hυ]
      _ = (ε[H] ▷ MH) ≫ (λ_ MH).hom := by
          simp only [Category.assoc, hinc, Category.comp_id]
  slice_lhs 3 4 => rw [← whiskerLeft_comp]
  rw [hret, whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit H]
  monoidal

/-- The backward comparison morphism `comparisonToFree H M υ : M ⟶ H ⊗ MH` is also a morphism of
left `H`-Hopf modules from `M` to `freeLeftHopfModObj H MH`. -/
theorem isLeftHopfModHom_comparisonToFree {H M MH : C} [HopfObj H] [LeftHopfModObj H M]
    (inc : MH ⟶ M) (υ : M ⟶ MH) (hinc : inc ≫ υ = 𝟙 MH) (hυ : υ ≫ inc = coinvariantMap H M) :
    let _ : LeftHopfModObj H (H ⊗ MH) := freeLeftHopfModObj H MH
    IsLeftHopfModHom H (comparisonToFree H M υ) :=
  let _ : LeftHopfModObj H (H ⊗ MH) := freeLeftHopfModObj H MH
  let _ : IsLeftHopfModHom H (comparisonFromFree H M inc) :=
    isLeftHopfModHom_comparisonFromFree inc υ hinc hυ
  let e : H ⊗ MH ≅ M :=
    { hom := comparisonFromFree H M inc
      inv := comparisonToFree H M υ
      hom_inv_id := comparisonFromFree_comp_comparisonToFree inc υ hinc hυ
      inv_hom_id := comparisonToFree_comp_comparisonFromFree inc υ hυ }
  instIsLeftHopfModHomInv H e

/-- Fundamental Theorem of Hopf Modules (bundled isomorphism form): given a splitting `s` of
`coinvariantMap H M` through `s.MH`, the comparison maps `comparisonFromFree H M s.inc` and
`comparisonToFree H M s.υ` form an isomorphism `LeftHopfMod.free H s.MH ≅ ⟨M⟩` in
`LeftHopfMod H`. -/
def fundamentalTheoremOfHopfModulesIso {H M : C} [HopfObj H] [LeftHopfModObj H M]
    (s : CoinvariantSplitting H M) :
    LeftHopfMod.free H s.MH ≅ ⟨M⟩ :=
  let hfwd :
      @IsLeftHopfModHom C _ _ _ H _ (H ⊗ s.MH) M (freeLeftHopfModObj H s.MH) _
        (comparisonFromFree H M s.inc) :=
    isLeftHopfModHom_comparisonFromFree s.inc s.υ s.inc_υ s.υ_inc
  let hinv :
      @IsLeftHopfModHom C _ _ _ H _ M (H ⊗ s.MH) _ (freeLeftHopfModObj H s.MH)
        (comparisonToFree H M s.υ) :=
    isLeftHopfModHom_comparisonToFree s.inc s.υ s.inc_υ s.υ_inc
  { hom := @LeftHopfMod.Hom.mk C _ _ _ H _ (LeftHopfMod.free H s.MH) ⟨M⟩
      (comparisonFromFree H M s.inc) hfwd
    inv := @LeftHopfMod.Hom.mk C _ _ _ H _ ⟨M⟩ (LeftHopfMod.free H s.MH)
      (comparisonToFree H M s.υ) hinv
    hom_inv_id := by
      ext
      exact comparisonFromFree_comp_comparisonToFree s.inc s.υ s.inc_υ s.υ_inc
    inv_hom_id := by
      ext
      exact comparisonToFree_comp_comparisonFromFree s.inc s.υ s.υ_inc }

/-- Underlying forward morphism of `fundamentalTheoremOfHopfModulesIso s`. -/
@[simp]
theorem fundamentalTheoremOfHopfModulesIso_hom {H M : C} [HopfObj H] [LeftHopfModObj H M]
    (s : CoinvariantSplitting H M) :
    (fundamentalTheoremOfHopfModulesIso s).hom.hom = comparisonFromFree H M s.inc := rfl

/-- Underlying backward morphism of `fundamentalTheoremOfHopfModulesIso s`. -/
@[simp]
theorem fundamentalTheoremOfHopfModulesIso_inv {H M : C} [HopfObj H] [LeftHopfModObj H M]
    (s : CoinvariantSplitting H M) :
    (fundamentalTheoremOfHopfModulesIso s).inv.hom = comparisonToFree H M s.υ := rfl

/-- Fundamental Theorem of Hopf Modules (propositional existence form): every left `H`-Hopf module
`M` over a Hopf algebra `H` in a braided monoidal category `C` whose coinvariant idempotent
`coinvariantMap H M` splits through `s : CoinvariantSplitting H M` is isomorphic in `LeftHopfMod H`
to the free left `H`-Hopf module `LeftHopfMod.free H s.MH`. -/
theorem fundamental_theorem_of_hopf_modules {H M : C} [HopfObj H] [LeftHopfModObj H M]
    (s : CoinvariantSplitting H M) :
    Nonempty (LeftHopfMod.free H s.MH ≅ ⟨M⟩) :=
  ⟨fundamentalTheoremOfHopfModulesIso s⟩

/-- In an idempotent-complete braided monoidal category `C`, the coinvariant idempotent
`coinvariantMap H M` of every left `H`-Hopf module `M` admits a `CoinvariantSplitting`. -/
theorem nonempty_coinvariantSplitting_of_isIdempotentComplete
    [IsIdempotentComplete C] (H M : C) [HopfObj H] [LeftHopfModObj H M] :
    Nonempty (CoinvariantSplitting H M) := by
  obtain ⟨MH, inc, υ, hinc, hυ⟩ :=
    IsIdempotentComplete.idempotents_split M (coinvariantMap H M) (coinvariantMap_idem H M)
  exact ⟨⟨MH, inc, υ, hinc, hυ⟩⟩

/-- Fundamental Theorem of Hopf Modules in an idempotent-complete braided monoidal category `C`:
every left `H`-Hopf module `M` is isomorphic in `LeftHopfMod H` to a free left `H`-Hopf module
`LeftHopfMod.free H MH`. -/
theorem fundamental_theorem_of_hopf_modules_of_isIdempotentComplete
    [IsIdempotentComplete C] (H M : C) [HopfObj H] [LeftHopfModObj H M] :
    ∃ MH : C, Nonempty (LeftHopfMod.free H MH ≅ ⟨M⟩) := by
  obtain ⟨s⟩ := nonempty_coinvariantSplitting_of_isIdempotentComplete H M
  exact ⟨s.MH, fundamental_theorem_of_hopf_modules s⟩

end FundamentalTheorem

/-! ### 3. Canonical Free Splitting and Non-Degenerate Twisted Instantiation -/

section NonVacuity

/-- For any Hopf algebra `H` and object `B` in a braided monoidal category `C`, the free left
`H`-Hopf module `H ⊗ B` admits a canonical splitting of `coinvariantMap H (H ⊗ B)` with
coinvariant object `B`, inclusion `(λ_ B).inv ≫ (η[H] ▷ B)`, and retraction
`(ε[H] ▷ B) ≫ (λ_ B).hom`. -/
def freeCoinvariantSplitting {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (H B : C) [HopfObj H] :
    @CoinvariantSplitting C _ _ _ H (H ⊗ B) _ (freeLeftHopfModObj H B) :=
  let _ : LeftHopfModObj H (H ⊗ B) := freeLeftHopfModObj H B
  { MH := B
    inc := (λ_ B).inv ≫ (η[H] ▷ B)
    υ := (ε[H] ▷ B) ≫ (λ_ B).hom
    inc_υ := by
      rw [Category.assoc, ← comp_whiskerRight_assoc, BimonObj.one_counit, id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id]
    υ_inc := by
      rw [coinvariantMap_def, freeLeftHopfModObj_coact, freeLeftHopfModObj_smul]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
      rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
        ← comp_whiskerRight, HopfObj.antipode_left H] }

/-- Coinvariant object of `freeCoinvariantSplitting H B` is `B`. -/
@[simp]
theorem freeCoinvariantSplitting_MH {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] (H B : C) [HopfObj H] :
    @CoinvariantSplitting.MH C _ _ _ H (H ⊗ B) _ (freeLeftHopfModObj H B)
      (freeCoinvariantSplitting H B) = B := rfl

/-- Carrier for a concrete non-free twisted left Hopf module in `Type 0` over the integer group
Hopf algebra `Multiplicative ℤ`, where `Multiplicative ℤ` acts diagonally on both coordinates
while coacting via the first coordinate. -/
@[ext]
structure DiagIntCarrier : Type where
  /-- First `Multiplicative ℤ` coordinate, governing the left coaction. -/
  fst : Multiplicative ℤ
  /-- Second `Multiplicative ℤ` coordinate, twisted simultaneously by the diagonal action. -/
  snd : Multiplicative ℤ
  deriving DecidableEq, Inhabited

/-- Non-free diagonal `LeftHopfModObj` instance on `DiagIntCarrier` over `Multiplicative ℤ` in
`Type 0`: `g` acts diagonally as `(a, b) ↦ (g * a, g * b)` and coacts as `x ↦ (x.fst, x)`. -/
noncomputable instance instLeftHopfModObjDiagInt :
    LeftHopfModObj (Multiplicative ℤ) DiagIntCarrier where
  smul := ↾fun p : Multiplicative ℤ × DiagIntCarrier ↦ ⟨p.1 * p.2.fst, p.1 * p.2.snd⟩
  one_smul := by
    ext ⟨⟨⟩, x⟩
    · exact one_mul x.fst
    · exact one_mul x.snd
  mul_smul := by
    ext ⟨⟨g, h⟩, x⟩
    · exact mul_assoc g h x.fst
    · exact mul_assoc g h x.snd
  coact := ↾fun x : DiagIntCarrier ↦ (x.fst, x)
  coact_coassoc := rfl
  coact_counit := rfl
  act_coact_comm := by
    apply ConcreteCategory.hom_ext
    intro ⟨g, x⟩
    refine Prod.ext rfl ?_
    ext <;> rfl

/-- Explicit coinvariant splitting of `DiagIntCarrier` through `Multiplicative ℤ` with inclusion
`c ↦ ⟨1, c⟩` and shear retraction `x ↦ x.fst⁻¹ * x.snd`, realizing the nontrivial coinvariant
idempotent `x ↦ ⟨1, x.fst⁻¹ * x.snd⟩`. -/
noncomputable def diagIntSplitting :
    CoinvariantSplitting (Multiplicative ℤ) DiagIntCarrier where
  MH := Multiplicative ℤ
  inc := ↾fun c ↦ ⟨1, c⟩
  υ := ↾fun x ↦ x.fst⁻¹ * x.snd
  inc_υ := by
    ext c
    change (1 : Multiplicative ℤ)⁻¹ * c = c
    simp
  υ_inc := by
    ext x
    · exact (inv_mul_cancel x.fst).symm
    · rfl

/-- Joint non-vacuity and non-degeneracy witness in `Type 0`: on the twisted diagonal Hopf module
`DiagIntCarrier` over `Multiplicative ℤ`, `LeftHopfMod.free (Multiplicative ℤ) (Multiplicative ℤ)`
is isomorphic to `⟨DiagIntCarrier⟩`, the antipode on `Multiplicative ℤ` is not the identity, and
the coinvariant idempotent `coinvariantMap (Multiplicative ℤ) DiagIntCarrier` is not the
identity. -/
theorem fundamentalTheorem_nontrivial_witness :
    Nonempty
      (LeftHopfMod.free (Multiplicative ℤ) (Multiplicative ℤ) ≅
        (⟨DiagIntCarrier⟩ : LeftHopfMod (Multiplicative ℤ))) ∧
      𝒮[Multiplicative ℤ] ≠ 𝟙 (Multiplicative ℤ) ∧
      coinvariantMap (Multiplicative ℤ) DiagIntCarrier ≠ 𝟙 DiagIntCarrier := by
  refine ⟨fundamental_theorem_of_hopf_modules diagIntSplitting,
    HopfObj.antipode_multiplicative_int_ne_id, ?_⟩
  intro h
  have hx := ConcreteCategory.congr_hom h ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 2⟩
  have hfst : (Multiplicative.ofAdd (1 : ℤ))⁻¹ * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 1 :=
    congrArg DiagIntCarrier.fst hx
  have hadd : -(1 : ℤ) + 1 = 1 := by simpa using congrArg Multiplicative.toAdd hfst
  omega

end NonVacuity

end Papers.arxiv_2402_13179
