module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.AEIPWitness
public import Papers.arxiv_2408_02550.PredicatesFlip

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Torus Grid Predicates ($\mathrm{Tori}$, $\mathrm{Tori}'$) and Uniform Fiber Splitting

Formalization of injective invariance for $\mathrm{Cycs}$ (`predCycs_comp_inj`), the torus-grid
predicates $\mathrm{Tori}(X^2, Y^2)$ (`predTori`) and $\mathrm{Tori}'(X^2, Y^2, Z)$
(`predTori'`), uniform fiber splitting (`SplitsUniformly`), and full soundness `predTori'_sound`
from Sections 4.2 and 4.4 of Michał Makowski's paper *On the Complexity of the Conditional
Independence Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Disjoint-cycles invariance**: `predCycs_comp_inj`.
- **Torus grids (`Section 4.2`)**: `predTori`, `predTori_def`, `predTori'`, `predTori'_def`,
  `predTori'_comp_map`, `predTori'_comp_inj`.
- **Uniform splitting & soundness (`Section 4.4`)**: `SplitsUniformly`, `splitsUniformly_def`,
  `splitsUniformly_comp_map`, `splitsUniformly_comp_inj`, `predTori'_sound`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.2:
  $\mathrm{Tori}(X^2, Y^2)$ and $\mathrm{Tori}'(X^2, Y^2, Z)$.
- `ci-conexptime.tex`, Section 4.4:
  uniform fiber splitting (lines 779–781) for edges and faces of the doubled torus.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Injective Invariance of `predCycs` and Torus Predicates (`Section 4.2`) -/

section GridPredicates

/-- Coordinatewise injective post-composition invariance of `predCycs`. -/
theorem predCycs_comp_inj {Ω α₁ α₁' α₂ α₂' β β' : Type*} [Fintype Ω]
    [Fintype α₁] [Fintype α₁'] [Fintype α₂] [Fintype α₂'] [Fintype β] [Fintype β']
    {p : PMF Ω} {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂} (h : predCycs p B X₁ X₂)
    {fB : β → β'} {fX₁ : α₁ → α₁'} {fX₂ : α₂ → α₂'}
    (hfB : Function.Injective fB) (hfX₁ : Function.Injective fX₁)
    (hfX₂ : Function.Injective fX₂) :
    predCycs p (fB ∘ B) (fX₁ ∘ X₁) (fX₂ ∘ X₂) := by
  rw [predCycs_def] at h ⊢
  rcases h with ⟨U, hcU, hX1, hX2, hUk, hi1, hi2, h12U, h21U, hU12⟩
  refine ⟨U, hcU, predUnif_comp_inj hX1 hfX₁, predUnif_comp_inj hX2 hfX₂,
    predUnifK_comp_inj hUk hfB Function.injective_id, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mutualInfoBits_def, condMutualInfoBits_comp_inj_left p X₁ U _ hfX₁, ← mutualInfoBits_def]
    exact hi1
  · rw [mutualInfoBits_def, condMutualInfoBits_comp_inj_left p X₂ U _ hfX₂, ← mutualInfoBits_def]
    exact hi2
  · exact (condEntropyBits_comp_inj_left p X₁ _ hfX₁).2 <|
      (condEntropyBits_comp_inj_right p X₁ (fun ω ↦ (X₂ ω, U ω))
        (hfX₂.prodMap Function.injective_id)).2 h12U
  · exact (condEntropyBits_comp_inj_left p X₂ _ hfX₂).2 <|
      (condEntropyBits_comp_inj_right p X₂ (fun ω ↦ (X₁ ω, U ω))
        (hfX₁.prodMap Function.injective_id)).2 h21U
  · exact (condEntropyBits_comp_inj_right p U (fun ω ↦ (X₁ ω, X₂ ω)) (hfX₁.prodMap hfX₂)).2 hU12

/-- Original grid predicate $\mathrm{Tori}(X^2, Y^2)$ (`Section 4.2`, line 532): two independent
disjoint-cycle pairs `(X₁, X₂)` and `(Y₁, Y₂)`. -/
def predTori {Ω α₁ α₂ γ₁ γ₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype γ₁]
    [Fintype γ₂] [Fintype β] (p : PMF Ω) (B : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂)
    (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) : Prop :=
  predCycs p B X₁ X₂ ∧ predCycs p B Y₁ Y₂ ∧
  mutualInfoBits p (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0

/-- Definitional unfolding of `predTori`. -/
lemma predTori_def {Ω α₁ α₂ γ₁ γ₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype β] (p : PMF Ω) (B : Ω → β) (X₁ : Ω → α₁)
    (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) :
    predTori p B X₁ X₂ Y₁ Y₂ =
      (predCycs p B X₁ X₂ ∧ predCycs p B Y₁ Y₂ ∧
        mutualInfoBits p (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0) := by
  unfold predTori; rfl

/-- Doubled torus grid predicate $\mathrm{Tori}'(X^2, Y^2, Z)$ (`Section 4.2`, lines 546–547):
adds a mutually independent binary sheet selector `Z ~ Unif(2)`. -/
def predTori' {Ω α₁ α₂ γ₁ γ₂ αZ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ) : Prop :=
  predCycs p B X₁ X₂ ∧ predCycs p B Y₁ Y₂ ∧ predUnifK p B 2 unifRat2 unifRat3 Z ∧
  mutualInfoBits p (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) Z = 0 ∧
  mutualInfoBits p (fun ω ↦ ((X₁ ω, X₂ ω), Z ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0 ∧
  mutualInfoBits p (fun ω ↦ ((Y₁ ω, Y₂ ω), Z ω)) (fun ω ↦ (X₁ ω, X₂ ω)) = 0

/-- Definitional unfolding of `predTori'`. -/
lemma predTori'_def {Ω α₁ α₂ γ₁ γ₂ αZ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ) :
    predTori' p B X₁ X₂ Y₁ Y₂ Z =
      (predCycs p B X₁ X₂ ∧ predCycs p B Y₁ Y₂ ∧ predUnifK p B 2 unifRat2 unifRat3 Z ∧
        mutualInfoBits p (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) Z = 0 ∧
        mutualInfoBits p (fun ω ↦ ((X₁ ω, X₂ ω), Z ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0 ∧
        mutualInfoBits p (fun ω ↦ ((Y₁ ω, Y₂ ω), Z ω)) (fun ω ↦ (X₁ ω, X₂ ω)) = 0) := by
  unfold predTori'; rfl

/-- Measure-preserving pullback invariance of `predTori'`. -/
theorem predTori'_comp_map {Ω Ω' α₁ α₂ γ₁ γ₂ αZ β : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ} (h : predTori' p B X₁ X₂ Y₁ Y₂ Z) :
    predTori' p' (B ∘ π) (X₁ ∘ π) (X₂ ∘ π) (Y₁ ∘ π) (Y₂ ∘ π) (Z ∘ π) := by
  rw [predTori'_def] at h ⊢
  rcases h with ⟨hX, hY, hZ, hi1, hi2, hi3⟩
  refine ⟨predCycs_comp_map hπ hle hX, predCycs_comp_map hπ hle hY,
    predUnifK_comp_map hπ hle hZ, ?_, ?_, ?_⟩
  · exact (mutualInfoBits_comp_map_eq_zero hπ
      (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) Z).2 hi1
  · exact (mutualInfoBits_comp_map_eq_zero hπ
      (fun ω ↦ ((X₁ ω, X₂ ω), Z ω)) (fun ω ↦ (Y₁ ω, Y₂ ω))).2 hi2
  · exact (mutualInfoBits_comp_map_eq_zero hπ
      (fun ω ↦ ((Y₁ ω, Y₂ ω), Z ω)) (fun ω ↦ (X₁ ω, X₂ ω))).2 hi3

/-- Injective post-composition invariance of `predTori'`. -/
theorem predTori'_comp_inj {Ω α₁ α₁' α₂ α₂' γ₁ γ₁' γ₂ γ₂' αZ αZ' β β' : Type*}
    [Fintype Ω] [Fintype α₁] [Fintype α₁'] [Fintype α₂] [Fintype α₂']
    [Fintype γ₁] [Fintype γ₁'] [Fintype γ₂] [Fintype γ₂'] [Fintype αZ] [Fintype αZ']
    [Fintype β] [Fintype β'] {p : PMF Ω} {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂} {Z : Ω → αZ} (h : predTori' p B X₁ X₂ Y₁ Y₂ Z)
    {fB : β → β'} {fX₁ : α₁ → α₁'} {fX₂ : α₂ → α₂'} {fY₁ : γ₁ → γ₁'}
    {fY₂ : γ₂ → γ₂'} {fZ : αZ → αZ'} (hfB : Function.Injective fB)
    (hfX₁ : Function.Injective fX₁) (hfX₂ : Function.Injective fX₂)
    (hfY₁ : Function.Injective fY₁) (hfY₂ : Function.Injective fY₂)
    (hfZ : Function.Injective fZ) :
    predTori' p (fB ∘ B) (fX₁ ∘ X₁) (fX₂ ∘ X₂) (fY₁ ∘ Y₁) (fY₂ ∘ Y₂) (fZ ∘ Z) := by
  rw [predTori'_def] at h ⊢
  rcases h with ⟨hX, hY, hZ, hi1, hi2, hi3⟩
  have hX12 := hfX₁.prodMap hfX₂
  have hY12 := hfY₁.prodMap hfY₂
  refine ⟨predCycs_comp_inj hX hfB hfX₁ hfX₂, predCycs_comp_inj hY hfB hfY₁ hfY₂,
    predUnifK_comp_inj hZ hfB hfZ, ?_, ?_, ?_⟩
  · rw [mutualInfoBits_def] at hi1 ⊢
    exact (condMutualInfoBits_comp_inj_left p _ _ _ (hX12.prodMap hY12)).2 <|
      (condMutualInfoBits_comp_inj_right p _ _ _ hfZ).2 hi1
  · rw [mutualInfoBits_def] at hi2 ⊢
    exact (condMutualInfoBits_comp_inj_left p _ _ _ (hX12.prodMap hfZ)).2 <|
      (condMutualInfoBits_comp_inj_right p _ _ _ hY12).2 hi2
  · rw [mutualInfoBits_def] at hi3 ⊢
    exact (condMutualInfoBits_comp_inj_left p _ _ _ (hY12.prodMap hfZ)).2 <|
      (condMutualInfoBits_comp_inj_right p _ _ _ hX12).2 hi3

end GridPredicates

/-! ### Section 2: Uniform Splitting and Soundness of $\mathrm{Tori}'$ (`Section 4.4`) -/

section TorusSplitting

/-- A random variable `E` *splits `X` uniformly into sets of size `l`* (`Section 4.4`,
lines 779–780) if `0 < l`, `H(E | X) = 0`, and for each `e ∈ (p.map E).support`, the fiber of
`X` over `E = e` has size `l` and uniform conditional mass `(p.map E e) / l`. -/
def SplitsUniformly {Ω α ε : Type*} [Fintype α] [Fintype ε]
    (p : PMF Ω) (X : Ω → α) (E : Ω → ε) (l : ℕ) : Prop :=
  0 < l ∧ condEntropyBits p E X = 0 ∧
  ∀ e ∈ (p.map E).support, ∃ S : Finset α,
    S.card = l ∧
    (∀ x : α, p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ↔ x ∈ S) ∧
    ∀ x ∈ S, p.map (fun ω ↦ (X ω, E ω)) (x, e) * (l : ℝ≥0∞) = p.map E e

/-- Definitional unfolding of `SplitsUniformly`. -/
lemma splitsUniformly_def {Ω α ε : Type*} [Fintype α] [Fintype ε]
    (p : PMF Ω) (X : Ω → α) (E : Ω → ε) (l : ℕ) :
    SplitsUniformly p X E l =
      (0 < l ∧ condEntropyBits p E X = 0 ∧
        ∀ e ∈ (p.map E).support, ∃ S : Finset α,
          S.card = l ∧
          (∀ x : α, p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ↔ x ∈ S) ∧
          ∀ x ∈ S, p.map (fun ω ↦ (X ω, E ω)) (x, e) * (l : ℝ≥0∞) = p.map E e) := by
  unfold SplitsUniformly; rfl

/-- Measure-preserving pullback invariance of `SplitsUniformly`. -/
theorem splitsUniformly_comp_map {Ω Ω' α ε : Type*}
    [Fintype α] [Fintype ε] {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    {X : Ω → α} {E : Ω → ε} {l : ℕ} (h : SplitsUniformly p X E l) :
    SplitsUniformly p' (X ∘ π) (E ∘ π) l := by
  rw [splitsUniformly_def] at h ⊢
  rcases h with ⟨hl, hCE, hfib⟩
  have hmE : p'.map (E ∘ π) = p.map E := by rw [← PMF.map_comp, hπ]
  have hmXE : p'.map (fun ω' ↦ ((X ∘ π) ω', (E ∘ π) ω')) = p.map (fun ω ↦ (X ω, E ω)) := by
    rw [show (fun ω' ↦ ((X ∘ π) ω', (E ∘ π) ω')) = (fun ω ↦ (X ω, E ω)) ∘ π from rfl,
      ← PMF.map_comp, hπ]
  refine ⟨hl, (condEntropyBits_comp_map_eq_zero hπ E X).2 hCE, fun e he ↦ ?_⟩
  rw [hmE] at he
  obtain ⟨S, hSc, hSs, hSm⟩ := hfib e he
  exact ⟨S, hSc, fun x ↦ by rw [hmXE]; exact hSs x, fun x hx ↦ by
    rw [hmXE, hmE]; exact hSm x hx⟩

/-- Injective post-composition invariance of `SplitsUniformly`. -/
theorem splitsUniformly_comp_inj {Ω α α' ε ε' : Type*} [Fintype α] [Fintype α']
    [Fintype ε] [Fintype ε'] {p : PMF Ω} {X : Ω → α} {E : Ω → ε} {l : ℕ}
    (h : SplitsUniformly p X E l) {fX : α → α'} {fE : ε → ε'}
    (hfX : Function.Injective fX) (hfE : Function.Injective fE) :
    SplitsUniformly p (fX ∘ X) (fE ∘ E) l := by
  classical
  rw [splitsUniformly_def] at h ⊢
  rcases h with ⟨hl, hCE, hfib⟩
  have hCE' : condEntropyBits p (fE ∘ E) (fX ∘ X) = 0 :=
    (condEntropyBits_comp_inj_left p E _ hfE).2
      ((condEntropyBits_comp_inj_right p E X hfX).2 hCE)
  refine ⟨hl, hCE', fun e' he' ↦ ?_⟩
  obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff (fE ∘ E) p e').1 he'
  let e := E ω₀
  have he_eq : fE e = e' := hE0
  subst he_eq
  have he : e ∈ (p.map E).support := (PMF.mem_support_map_iff E p e).2 ⟨ω₀, hω₀, rfl⟩
  obtain ⟨S, hSc, hSs, hSm⟩ := hfib e he
  have hmE : p.map (fE ∘ E) (fE e) = p.map E e := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : fE e = fE (E ω)
    · simp [hfE hω]
    · have hne : e ≠ E ω := fun h' ↦ hω (congrArg fE h')
      simp [hω, hne]
  have hmXE : ∀ x : α, p.map (fun ω ↦ ((fX ∘ X) ω, (fE ∘ E) ω)) (fX x, fE e) =
      p.map (fun ω ↦ (X ω, E ω)) (x, e) := fun x ↦ by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : (fX x, fE e) = (fX (X ω), fE (E ω))
    · obtain ⟨hx, he2⟩ := Prod.mk.inj hω
      simp [hfX hx, hfE he2]
    · have hne : (x, e) ≠ (X ω, E ω) := fun h' ↦ hω <| by
        obtain ⟨hx, he2⟩ := Prod.mk.inj h'; exact Prod.ext (congrArg fX hx) (congrArg fE he2)
      simp [hω, hne]
  refine ⟨S.image fX, (Finset.card_image_of_injective S hfX).trans hSc,
    fun x' ↦ ?_, fun x' hx' ↦ ?_⟩
  · constructor
    · intro hnz
      obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hnz)
      obtain ⟨hxω, heω⟩ := Prod.mk.inj hωeq
      have he_eq : E ω = e := hfE heω
      have hx_mem : X ω ∈ S := (hSs (X ω)).1 <|
        ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2
          ⟨ω, hω, Prod.ext rfl he_eq⟩)
      exact Finset.mem_image.2 ⟨X ω, hx_mem, hxω⟩
    · intro hx'
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hx'
      rw [hmXE x]; exact (hSs x).2 hxS
  · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hx'
    rw [hmXE x, hmE]; exact hSm x hxS

private lemma support_mem_of_map_ne_zero {Ω α : Type*} {p : PMF Ω} {X : Ω → α} {x : α}
    (hx : p.map X x ≠ 0) : ∃ ω ∈ p.support, X ω = x :=
  (PMF.mem_support_map_iff X p x).1 (((p.map X).mem_support_iff x).2 hx)

private lemma support_map_of_mem_tori {Ω α : Type*} {p : PMF Ω} (X : Ω → α) {ω : Ω}
    (hω : ω ∈ p.support) : p.map X (X ω) ≠ 0 :=
  ((p.map X).mem_support_iff (X ω)).1 ((PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, hω, rfl⟩)

private lemma predCycs_pair_mass_eq {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype β] {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} (h : predCycs p B X₁ X₂) :
    ∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 →
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) * 2 = p.map X₁ x₁ ∧
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) * 2 = p.map X₂ x₂ := by
  classical
  rw [predCycs_def] at h
  rcases h with ⟨U, _, _, _, hU, hi1, hi2, hX12U, hX21U, hU12⟩
  obtain ⟨hUu, hUc⟩ := predUnifK_sound hBc hU
  obtain ⟨g₁, hg₁⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X₁ (fun ω ↦ (X₂ ω, U ω))).1 hX12U
  obtain ⟨g₂, hg₂⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X₂ (fun ω ↦ (X₁ ω, U ω))).1 hX21U
  obtain ⟨gU, hgU⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U (fun ω ↦ (X₁ ω, X₂ ω))).1 hU12
  intro x₁ x₂ hne
  obtain ⟨ω₀, hω₀, h0⟩ := support_mem_of_map_ne_zero hne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
  let u := U ω₀
  have hu_nz : p.map U u ≠ 0 := support_map_of_mem_tori U hω₀
  have hu_val : p.map U u = (2 : ℝ≥0∞)⁻¹ := by
    have hreal := isUniformOnSupport_const_value hUu hu_nz
    rw [hUc] at hreal
    refine (ENNReal.toReal_eq_toReal_iff' ((p.map U).apply_ne_top u) (by simp)).1 ?_
    simpa [one_div] using hreal
  have h12_eq_1U : p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) =
      p.map (fun ω ↦ (X₁ ω, U ω)) (X₁ ω₀, u) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω0 : p ω = 0
    · simp [hω0]
    · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
      by_cases hp1 : (X₁ ω₀, X₂ ω₀) = (X₁ ω, X₂ ω)
      · obtain ⟨hx1, hx2⟩ := Prod.mk.inj hp1
        have huω : u = U ω := by dsimp [u]; rw [hgU ω₀ hω₀, hgU ω hω, hx1, hx2]
        have hp2 : (X₁ ω₀, u) = (X₁ ω, U ω) := Prod.ext hx1 huω
        rw [ite_eq_left hp1, ite_eq_left hp2]
      · have hp2 : (X₁ ω₀, u) ≠ (X₁ ω, U ω) := fun h ↦ hp1 <| by
          obtain ⟨hx1, huω⟩ := Prod.mk.inj h
          have hx2 : X₂ ω₀ = X₂ ω := by
            rw [hg₂ ω₀ hω₀, hg₂ ω hω, hx1]; exact congrArg (fun z ↦ g₂ (X₁ ω, z)) huω
          exact Prod.ext hx1 hx2
        rw [ite_eq_right hp1, ite_eq_right hp2]
  have h12_eq_2U : p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) =
      p.map (fun ω ↦ (X₂ ω, U ω)) (X₂ ω₀, u) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω0 : p ω = 0
    · simp [hω0]
    · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
      by_cases hp1 : (X₁ ω₀, X₂ ω₀) = (X₁ ω, X₂ ω)
      · obtain ⟨hx1, hx2⟩ := Prod.mk.inj hp1
        have huω : u = U ω := by dsimp [u]; rw [hgU ω₀ hω₀, hgU ω hω, hx1, hx2]
        have hp2 : (X₂ ω₀, u) = (X₂ ω, U ω) := Prod.ext hx2 huω
        rw [ite_eq_left hp1, ite_eq_left hp2]
      · have hp2 : (X₂ ω₀, u) ≠ (X₂ ω, U ω) := fun h ↦ hp1 <| by
          obtain ⟨hx2, huω⟩ := Prod.mk.inj h
          have hx1 : X₁ ω₀ = X₁ ω := by
            rw [hg₁ ω₀ hω₀, hg₁ ω hω, hx2]; exact congrArg (fun z ↦ g₁ (X₂ ω, z)) huω
          exact Prod.ext hx1 hx2
        rw [ite_eq_right hp1, ite_eq_right hp2]
  constructor
  · rw [h12_eq_1U, (mutualInfoBits_eq_zero_iff p X₁ U).1 hi1 (X₁ ω₀) u, hu_val, mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  · rw [h12_eq_2U, (mutualInfoBits_eq_zero_iff p X₂ U).1 hi2 (X₂ ω₀) u, hu_val, mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private lemma pmf_map_proj_sum_left {Ω α β : Type*} [Fintype α] [Finite β]
    (p : PMF Ω) (A : Ω → α) (B : Ω → β) (b : β) :
    (∑ a : α, p.map (fun ω ↦ (A ω, B ω)) (a, b)) = p.map B b := by
  let _ : Fintype β := Fintype.ofFinite β
  have hcomp : p.map B = (p.map fun ω ↦ (A ω, B ω)).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb'.symm]
  · intro hm; exact absurd (Finset.mem_univ b) hm

private lemma pmf_map_proj_sum_right {Ω α β : Type*} [Finite α] [Fintype β]
    (p : PMF Ω) (A : Ω → α) (B : Ω → β) (a : α) :
    (∑ b : β, p.map (fun ω ↦ (A ω, B ω)) (a, b)) = p.map A a := by
  let _ : Fintype α := Fintype.ofFinite α
  have hcomp : p.map A = (p.map fun ω ↦ (A ω, B ω)).map Prod.fst := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ ↦ by simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b _ ↦ by simp [ha'.symm]
  · intro hm; exact absurd (Finset.mem_univ a) hm

private lemma pmf_map_det_pair {Ω α ε : Type*} [DecidableEq ε]
    (p : PMF Ω) (T : Ω → α) (E : Ω → ε) (f : α → ε) (hf : E = f ∘ T) (t : α) (e : ε) :
    p.map (fun ω ↦ (T ω, E ω)) (t, e) = if f t = e then p.map T t else 0 := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  by_cases hfe : f t = e
  · rw [ite_eq_left hfe]
    refine tsum_congr fun ω ↦ ?_
    by_cases ht : t = T ω
    · have hE : e = E ω := by rw [← hfe, ht, hf]; rfl
      simp [ht, hE]
    · have hne : (t, e) ≠ (T ω, E ω) := fun h ↦ ht (Prod.mk.inj h).1
      simp [ht, hne]
  · rw [ite_eq_right hfe, tsum_eq_zero_iff]
    intro ω
    have hne : (t, e) ≠ (T ω, E ω) := fun h ↦ by
      obtain ⟨ht, he⟩ := Prod.mk.inj h
      rw [hf, Function.comp_apply, ← ht] at he
      exact hfe he.symm
    simp [hne]

private lemma pmf_map_comp_sum {Ω α ε : Type*} [Fintype α] [Finite ε] [DecidableEq ε]
    (p : PMF Ω) (T : Ω → α) (E : Ω → ε) (f : α → ε) (hf : E = f ∘ T) (e : ε) :
    p.map E e = ∑ t : α, if f t = e then p.map T t else 0 := by
  rw [← pmf_map_proj_sum_left p T E e]
  exact Finset.sum_congr rfl fun t _ ↦ pmf_map_det_pair p T E f hf t e

private lemma splitsUniformly_of_fib2 {Ω α ε : Type*} [Fintype α] [Fintype ε]
    {p : PMF Ω} {T : Ω → α} {E : Ω → ε} (f : α → ε) (hf : E = f ∘ T)
    (g₁ g₂ : ε → α)
    (hspec : ∀ e ∈ (p.map E).support,
      g₁ e ≠ g₂ e ∧
      (∀ t : α, p.map T t ≠ 0 ∧ f t = e ↔ t = g₁ e ∨ t = g₂ e) ∧
      p.map T (g₁ e) * 2 = p.map E e ∧ p.map T (g₂ e) * 2 = p.map E e) :
    SplitsUniformly p T E 2 := by
  classical
  refine ⟨by decide, (condEntropyBits_eq_zero_iff_exists_fun p E T).2
      ⟨f, fun _ _ ↦ by rw [hf]; rfl⟩,
    fun e he ↦ ?_⟩
  obtain ⟨hne, hiff, hm1, hm2⟩ := hspec e he
  refine ⟨{g₁ e, g₂ e}, Finset.card_pair hne, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [pmf_map_det_pair p T E f hf t e]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hiff]
    by_cases hft : f t = e
    · simp [hft]
    · simp [hft]
  · rw [pmf_map_det_pair p T E f hf t e]
    rcases Finset.mem_insert.1 ht with rfl | ht'
    · have hf1 : f (g₁ e) = e := ((hiff (g₁ e)).2 (Or.inl rfl)).2
      rw [ite_eq_left hf1]; exact hm1
    · rw [Finset.mem_singleton.1 ht']
      have hf2 : f (g₂ e) = e := ((hiff (g₂ e)).2 (Or.inr rfl)).2
      rw [ite_eq_left hf2]; exact hm2

private lemma splitsUniformly_of_fib4 {Ω α ε : Type*} [Fintype α] [Fintype ε]
    {p : PMF Ω} {T : Ω → α} {E : Ω → ε} (f : α → ε) (hf : E = f ∘ T)
    (g₁ g₂ g₃ g₄ : ε → α)
    (hspec : ∀ e ∈ (p.map E).support,
      g₁ e ≠ g₂ e ∧ g₁ e ≠ g₃ e ∧ g₁ e ≠ g₄ e ∧
      g₂ e ≠ g₃ e ∧ g₂ e ≠ g₄ e ∧ g₃ e ≠ g₄ e ∧
      (∀ t : α, p.map T t ≠ 0 ∧ f t = e ↔ t = g₁ e ∨ t = g₂ e ∨ t = g₃ e ∨ t = g₄ e) ∧
      p.map T (g₁ e) * 4 = p.map E e ∧ p.map T (g₂ e) * 4 = p.map E e ∧
      p.map T (g₃ e) * 4 = p.map E e ∧ p.map T (g₄ e) * 4 = p.map E e) :
    SplitsUniformly p T E 4 := by
  classical
  refine ⟨by decide, (condEntropyBits_eq_zero_iff_exists_fun p E T).2
      ⟨f, fun _ _ ↦ by rw [hf]; rfl⟩,
    fun e he ↦ ?_⟩
  obtain ⟨h12, h13, h14, h23, h24, h34, hiff, hm1, hm2, hm3, hm4⟩ := hspec e he
  let S : Finset α := {g₁ e, g₂ e, g₃ e, g₄ e}
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  refine ⟨S, hScard, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [pmf_map_det_pair p T E f hf t e]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, ← hiff]
    by_cases hft : f t = e
    · simp [hft]
    · simp [hft]
  · rw [pmf_map_det_pair p T E f hf t e]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [ite_eq_left ((hiff (g₁ e)).2 (Or.inl rfl)).2]; exact hm1
    · rw [ite_eq_left ((hiff (g₂ e)).2 (Or.inr (Or.inl rfl))).2]; exact hm2
    · rw [ite_eq_left ((hiff (g₃ e)).2 (Or.inr (Or.inr (Or.inl rfl)))).2]; exact hm3
    · rw [ite_eq_left ((hiff (g₄ e)).2 (Or.inr (Or.inr (Or.inr rfl)))).2]; exact hm4

/-- Soundness of $\mathrm{Tori}'(X^2, Y^2, Z)$ (`Sections 4.2, 4.4, 4.5`): `X₁, X₂, Y₁, Y₂, Z`
have `predCycs` decompositions, `(X₁, X₂), (Y₁, Y₂), Z` are mutually independent with uniform
laws, and all 4 edge projections, the `Z`-flip projection, and all 3 face projections split
`T := (X₁, X₂, Y₁, Y₂, Z)` uniformly into fibers of sizes `2` and `4`. -/
theorem predTori'_sound {Ω α₁ α₂ γ₁ γ₂ αZ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] {p : PMF Ω} {B : Ω → β}
    (hBc : supportCardRV p B = 2) {X₁ : Ω → α₁} {X₂ : Ω → α₂} {Y₁ : Ω → γ₁} {Y₂ : Ω → γ₂}
    {Z : Ω → αZ} (h : predTori' p B X₁ X₂ Y₁ Y₂ Z) :
    let T := fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)
    IsUniformOnSupport p X₁ ∧ IsUniformOnSupport p X₂ ∧
    IsUniformOnSupport p Y₁ ∧ IsUniformOnSupport p Y₂ ∧
    IsUniformOnSupport p Z ∧ supportCardRV p Z = 2 ∧
    supportCardRV p X₁ = supportCardRV p X₂ ∧ 2 ≤ supportCardRV p X₁ ∧
    supportCardRV p Y₁ = supportCardRV p Y₂ ∧ 2 ≤ supportCardRV p Y₁ ∧
    (∃ z₀ z₁ : αZ, z₀ ≠ z₁ ∧ (∀ z, p.map Z z ≠ 0 ↔ z = z₀ ∨ z = z₁) ∧
      p.map Z z₀ = (2 : ℝ≥0∞)⁻¹ ∧ p.map Z z₁ = (2 : ℝ≥0∞)⁻¹) ∧
    (∀ x₁ x₂ y₁ y₂ z,
      p.map T (x₁, x₂, y₁, y₂, z) =
        p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) *
        p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) * p.map Z z) ∧
    (∃ (fwdX₂ bwdX₂ : α₁ → α₂) (fwdX₁ bwdX₁ : α₂ → α₁),
      (∀ x₁, p.map X₁ x₁ ≠ 0 →
        p.map X₂ (fwdX₂ x₁) ≠ 0 ∧ p.map X₂ (bwdX₂ x₁) ≠ 0 ∧ fwdX₂ x₁ ≠ bwdX₂ x₁ ∧
        bwdX₁ (fwdX₂ x₁) = x₁ ∧ fwdX₁ (bwdX₂ x₁) = x₁) ∧
      (∀ x₂, p.map X₂ x₂ ≠ 0 →
        p.map X₁ (bwdX₁ x₂) ≠ 0 ∧ p.map X₁ (fwdX₁ x₂) ≠ 0 ∧ fwdX₁ x₂ ≠ bwdX₁ x₂ ∧
        fwdX₂ (bwdX₁ x₂) = x₂ ∧ bwdX₂ (fwdX₁ x₂) = x₂) ∧
      (∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 ↔
        p.map X₁ x₁ ≠ 0 ∧ (x₂ = fwdX₂ x₁ ∨ x₂ = bwdX₂ x₁)) ∧
      (∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 →
        p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) * 2 = p.map X₁ x₁ ∧
        p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) * 2 = p.map X₂ x₂)) ∧
    (∃ (fwdY₂ bwdY₂ : γ₁ → γ₂) (fwdY₁ bwdY₁ : γ₂ → γ₁),
      (∀ y₁, p.map Y₁ y₁ ≠ 0 →
        p.map Y₂ (fwdY₂ y₁) ≠ 0 ∧ p.map Y₂ (bwdY₂ y₁) ≠ 0 ∧ fwdY₂ y₁ ≠ bwdY₂ y₁ ∧
        bwdY₁ (fwdY₂ y₁) = y₁ ∧ fwdY₁ (bwdY₂ y₁) = y₁) ∧
      (∀ y₂, p.map Y₂ y₂ ≠ 0 →
        p.map Y₁ (bwdY₁ y₂) ≠ 0 ∧ p.map Y₁ (fwdY₁ y₂) ≠ 0 ∧ fwdY₁ y₂ ≠ bwdY₁ y₂ ∧
        fwdY₂ (bwdY₁ y₂) = y₂ ∧ bwdY₂ (fwdY₁ y₂) = y₂) ∧
      (∀ y₁ y₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) ≠ 0 ↔
        p.map Y₁ y₁ ≠ 0 ∧ (y₂ = fwdY₂ y₁ ∨ y₂ = bwdY₂ y₁)) ∧
      (∀ y₁ y₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) ≠ 0 →
        p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) * 2 = p.map Y₁ y₁ ∧
        p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) * 2 = p.map Y₂ y₂)) ∧
    SplitsUniformly p T (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) 2 ∧
    SplitsUniformly p T (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) 2 ∧
    SplitsUniformly p T (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) 2 ∧
    SplitsUniformly p T (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) 2 ∧
    SplitsUniformly p T (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) 2 ∧
    SplitsUniformly p T (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) 4 ∧
    SplitsUniformly p T (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) 4 ∧
    SplitsUniformly p T (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) 4 := by
  classical
  intro T
  rw [predTori'_def] at h
  rcases h with ⟨hCX, hCY, hUZ, hMI_XY_Z, hMI_XZ_Y, _⟩
  obtain ⟨hX₁u, hX₂u, hcXeq, hXge2, fwdX₂, bwdX₂, fwdX₁, bwdX₁, hX1p, hX2p, hXsupp⟩ :=
    predCycs_sound hBc hCX
  obtain ⟨hY₁u, hY₂u, hcYeq, hYge2, fwdY₂, bwdY₂, fwdY₁, bwdY₁, hY1p, hY2p, hYsupp⟩ :=
    predCycs_sound hBc hCY
  obtain ⟨hZu, hZc⟩ := predUnifK_sound hBc hUZ
  have hXmass := predCycs_pair_mass_eq hBc hCX
  have hYmass := predCycs_pair_mass_eq hBc hCY
  have hMI_XY : mutualInfoBits p (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0 := by
    have hle := condMutualInfoBits_mono_right p (fun ω ↦ (Y₁ ω, Y₂ ω))
      (fun ω ↦ (X₁ ω, X₂ ω)) Z (fun _ ↦ ())
    have h0 := condMutualInfoBits_nonneg p (fun ω ↦ (Y₁ ω, Y₂ ω))
      (fun ω ↦ (X₁ ω, X₂ ω)) (fun _ ↦ ())
    rw [mutualInfoBits_def, condMutualInfoBits_comm] at hMI_XZ_Y
    rw [mutualInfoBits_def, condMutualInfoBits_comm p (fun ω ↦ (X₁ ω, X₂ ω))]
    linarith
  have hZtwo : ∃ z₀ z₁ : αZ, z₀ ≠ z₁ ∧ (∀ z, p.map Z z ≠ 0 ↔ z = z₀ ∨ z = z₁) ∧
      p.map Z z₀ = (2 : ℝ≥0∞)⁻¹ ∧ p.map Z z₁ = (2 : ℝ≥0∞)⁻¹ := by
    let SZ := Finset.univ.filter fun z : αZ ↦ p.map Z z ≠ 0
    have hSZ : SZ.card = 2 := by
      have hcard : supportCardRV p Z = SZ.card := by
        rw [supportCardRV_def]
        congr 1
        ext z
        simp only [SZ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨ω, hω, hxeq⟩ ↦ ?_, fun hz ↦ ?_⟩
        · subst hxeq; exact support_map_of_mem_tori Z ((p.mem_support_iff ω).2 hω)
        · obtain ⟨ω, hω, hxeq⟩ := support_mem_of_map_ne_zero hz
          exact ⟨ω, (p.mem_support_iff ω).1 hω, hxeq⟩
      omega
    obtain ⟨z₀, hz₀, z₁, hz₁, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < SZ.card)
    have hZpair : ({z₀, z₁} : Finset αZ) = SZ :=
      Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hne, hSZ])
    have hval : ∀ z, p.map Z z ≠ 0 → p.map Z z = (2 : ℝ≥0∞)⁻¹ := fun z hz ↦ by
      have hreal := isUniformOnSupport_const_value hZu hz; rw [hZc] at hreal
      refine (ENNReal.toReal_eq_toReal_iff' ((p.map Z).apply_ne_top z) (by simp)).1 ?_
      simpa [one_div] using hreal
    refine ⟨z₀, z₁, hne, fun z ↦ ?_, hval z₀ (Finset.mem_filter.1 hz₀).2,
      hval z₁ (Finset.mem_filter.1 hz₁).2⟩
    have : z ∈ SZ ↔ z ∈ ({z₀, z₁} : Finset αZ) := by rw [hZpair]
    simpa [SZ] using this
  have hprod : ∀ x₁ x₂ y₁ y₂ z, p.map T (x₁, x₂, y₁, y₂, z) =
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) *
      p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) * p.map Z z := fun x₁ x₂ y₁ y₂ z ↦ by
    have heqT : p.map T (x₁, x₂, y₁, y₂, z) =
        p.map (fun ω ↦ (((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)), Z ω)) (((x₁, x₂), (y₁, y₂)), z) := by
      have hcomp : p.map (fun ω ↦ (((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)), Z ω)) =
          (p.map T).map
            (fun t : α₁ × α₂ × γ₁ × γ₂ × αZ ↦
              (((t.1, t.2.1), (t.2.2.1, t.2.2.2.1)), t.2.2.2.2)) := by
        rw [PMF.map_comp]; rfl
      have hrhs : p.map (fun ω ↦ (((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)), Z ω)) (((x₁, x₂), (y₁, y₂)), z) =
          p.map T (x₁, x₂, y₁, y₂, z) := by
        rw [hcomp, PMF.map_apply, tsum_eq_single (x₁, x₂, y₁, y₂, z)]
        · simp
        · rintro ⟨a₁, a₂, b₁, b₂, c⟩ hne
          have hne' : (((x₁, x₂), (y₁, y₂)), z) ≠ (((a₁, a₂), (b₁, b₂)), c) := fun h' ↦ hne <| by
            cases h'; rfl
          simp [hne']
      exact hrhs.symm
    rw [heqT, (mutualInfoBits_eq_zero_iff p (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) Z).1
      hMI_XY_Z ((x₁, x₂), (y₁, y₂)) z,
      (mutualInfoBits_eq_zero_iff p (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω))).1
        hMI_XY (x₁, x₂) (y₁, y₂)]
  have hXsupp_sym : ∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 ↔
      p.map X₂ x₂ ≠ 0 ∧ (x₁ = fwdX₁ x₂ ∨ x₁ = bwdX₁ x₂) := fun x₁ x₂ ↦ by
    rw [hXsupp]; constructor
    · rintro ⟨hx1, rfl | rfl⟩
      · exact ⟨(hX1p x₁ hx1).1, Or.inr (hX1p x₁ hx1).2.2.2.1.symm⟩
      · exact ⟨(hX1p x₁ hx1).2.1, Or.inl (hX1p x₁ hx1).2.2.2.2.symm⟩
    · rintro ⟨hx2, rfl | rfl⟩
      · exact ⟨(hX2p x₂ hx2).2.1, Or.inr (hX2p x₂ hx2).2.2.2.2.symm⟩
      · exact ⟨(hX2p x₂ hx2).1, Or.inl (hX2p x₂ hx2).2.2.2.1.symm⟩
  have hYsupp_sym : ∀ y₁ y₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) ≠ 0 ↔
      p.map Y₂ y₂ ≠ 0 ∧ (y₁ = fwdY₁ y₂ ∨ y₁ = bwdY₁ y₂) := fun y₁ y₂ ↦ by
    rw [hYsupp]; constructor
    · rintro ⟨hy1, rfl | rfl⟩
      · exact ⟨(hY1p y₁ hy1).1, Or.inr (hY1p y₁ hy1).2.2.2.1.symm⟩
      · exact ⟨(hY1p y₁ hy1).2.1, Or.inl (hY1p y₁ hy1).2.2.2.2.symm⟩
    · rintro ⟨hy2, rfl | rfl⟩
      · exact ⟨(hY2p y₂ hy2).2.1, Or.inr (hY2p y₂ hy2).2.2.2.2.symm⟩
      · exact ⟨(hY2p y₂ hy2).1, Or.inl (hY2p y₂ hy2).2.2.2.1.symm⟩
  have hm_X1_sum : ∀ x₁, (∑ x₂ : α₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂)) = p.map X₁ x₁ :=
    fun x₁ ↦ pmf_map_proj_sum_right p X₁ X₂ x₁
  have hm_X2_sum : ∀ x₂, (∑ x₁ : α₁, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂)) = p.map X₂ x₂ :=
    fun x₂ ↦ pmf_map_proj_sum_left p X₁ X₂ x₂
  have hm_Y1_sum : ∀ y₁, (∑ y₂ : γ₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂)) = p.map Y₁ y₁ :=
    fun y₁ ↦ pmf_map_proj_sum_right p Y₁ Y₂ y₁
  have hm_Y2_sum : ∀ y₂, (∑ y₁ : γ₁, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂)) = p.map Y₂ y₂ :=
    fun y₂ ↦ pmf_map_proj_sum_left p Y₁ Y₂ y₂
  have hm_X12_val : ∀ x₁ x₂,
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 →
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) * 2 = p.map X₁ x₁ := fun x₁ x₂ hx ↦ (hXmass x₁ x₂ hx).1
  have hm_X21_val : ∀ x₁ x₂,
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 →
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) * 2 = p.map X₂ x₂ := fun x₁ x₂ hx ↦ (hXmass x₁ x₂ hx).2
  have hm_Y12_val : ∀ y₁ y₂,
      p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) ≠ 0 →
      p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) * 2 = p.map Y₁ y₁ := fun y₁ y₂ hy ↦ (hYmass y₁ y₂ hy).1
  have hm_Y21_val : ∀ y₁ y₂,
      p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) ≠ 0 →
      p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, y₂) * 2 = p.map Y₂ y₂ := fun y₁ y₂ hy ↦ (hYmass y₁ y₂ hy).2
  have hS112Z : SplitsUniformly p T (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) 2 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₁ × α₂ × γ₁ × αZ :=
      fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib2 f rfl
      (fun e ↦ (e.1, e.2.1, e.2.2.1, fwdY₂ e.2.2.1, e.2.2.2))
      (fun e ↦ (e.1, e.2.1, e.2.2.1, bwdY₂ e.2.2.1, e.2.2.2)) ?_
    rintro ⟨x₁, x₂, y₁, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx12 := support_map_of_mem_tori (fun ω ↦ (X₁ ω, X₂ ω)) hω₀
    have hy1 := support_map_of_mem_tori Y₁ hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hE_val : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Z ω₀) =
        p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      rw [Finset.sum_eq_single (X₁ ω₀), Finset.sum_eq_single (X₂ ω₀),
        Finset.sum_eq_single (Y₁ ω₀)]
      · have hs : (∑ y₂ : γ₂, ∑ z' : αZ,
            if (X₁ ω₀, X₂ ω₀, Y₁ ω₀, z') = (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Z ω₀) then
              p.map T (X₁ ω₀, X₂ ω₀, Y₁ ω₀, y₂, z') else 0) =
            ∑ y₂ : γ₂, p.map T (X₁ ω₀, X₂ ω₀, Y₁ ω₀, y₂, Z ω₀) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_eq_single (Z ω₀)] <;> simp (config := { contextual := true })
        rw [hs]; simp only [hprod, ← Finset.sum_mul, ← Finset.mul_sum, hm_Y1_sum]
      · intro y₁' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        simp [hy']
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x₂' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x₁' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2m : ∀ y₂', (y₂' = fwdY₂ (Y₁ ω₀) ∨ y₂' = bwdY₂ (Y₁ ω₀)) →
        p.map T (X₁ ω₀, X₂ ω₀, Y₁ ω₀, y₂', Z ω₀) * 2 =
          p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Z ω₀) :=
      fun y₂' hy' ↦ by
        rw [hprod, hE_val]
        calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) *
              p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂') * p.map Z (Z ω₀)) * 2
            = p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) *
                (p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂') * 2) * p.map Z (Z ω₀) := by ring
          _ = p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) * p.map Y₁ (Y₁ ω₀) *
                p.map Z (Z ω₀) := by rw [hm_Y12_val _ _ ((hYsupp _ _).2 ⟨hy1, hy'⟩)]
    refine ⟨fun h ↦ (hY1p _ hy1).2.2.1 (by simpa using h), ?_,
      h2m _ (Or.inl rfl), h2m _ (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hYsupp _ b₂).1 hT.1.2 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨hx12, (hYsupp _ _).2 ⟨hy1, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨hx12, (hYsupp _ _).2 ⟨hy1, Or.inr rfl⟩⟩, hz⟩
  have hS122Z : SplitsUniformly p T (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) 2 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₁ × α₂ × γ₂ × αZ :=
      fun t ↦ (t.1, t.2.1, t.2.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib2 f rfl
      (fun e ↦ (e.1, e.2.1, fwdY₁ e.2.2.1, e.2.2.1, e.2.2.2))
      (fun e ↦ (e.1, e.2.1, bwdY₁ e.2.2.1, e.2.2.1, e.2.2.2)) ?_
    rintro ⟨x₁, x₂, y₂, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx12 := support_map_of_mem_tori (fun ω ↦ (X₁ ω, X₂ ω)) hω₀
    have hy2 := support_map_of_mem_tori Y₂ hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hE_val : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) (X₁ ω₀, X₂ ω₀, Y₂ ω₀, Z ω₀) =
        p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) * p.map Y₂ (Y₂ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      rw [Finset.sum_eq_single (X₁ ω₀), Finset.sum_eq_single (X₂ ω₀)]
      · have hs : (∑ y₁ : γ₁, ∑ y₂' : γ₂, ∑ z' : αZ,
            if (X₁ ω₀, X₂ ω₀, y₂', z') = (X₁ ω₀, X₂ ω₀, Y₂ ω₀, Z ω₀) then
              p.map T (X₁ ω₀, X₂ ω₀, y₁, y₂', z') else 0) =
            ∑ y₁ : γ₁, p.map T (X₁ ω₀, X₂ ω₀, y₁, Y₂ ω₀, Z ω₀) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_eq_single (Y₂ ω₀)]
            · rw [Finset.sum_eq_single (Z ω₀)] <;> simp (config := { contextual := true })
            · intro y₂' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
            · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hs]; simp only [hprod, ← Finset.sum_mul, ← Finset.mul_sum, hm_Y2_sum]
      · intro x₂' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x₁' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2m : ∀ y₁', (y₁' = fwdY₁ (Y₂ ω₀) ∨ y₁' = bwdY₁ (Y₂ ω₀)) →
        p.map T (X₁ ω₀, X₂ ω₀, y₁', Y₂ ω₀, Z ω₀) * 2 =
          p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) (X₁ ω₀, X₂ ω₀, Y₂ ω₀, Z ω₀) :=
      fun y₁' hy' ↦ by
        rw [hprod, hE_val]
        calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) *
              p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁', Y₂ ω₀) * p.map Z (Z ω₀)) * 2
            = p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) *
                (p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁', Y₂ ω₀) * 2) * p.map Z (Z ω₀) := by ring
          _ = p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) * p.map Y₂ (Y₂ ω₀) *
                p.map Z (Z ω₀) := by rw [hm_Y21_val _ _ ((hYsupp_sym _ _).2 ⟨hy2, hy'⟩)]
    refine ⟨fun h ↦ (hY2p _ hy2).2.2.1 (by simpa using h), ?_,
      h2m _ (Or.inl rfl), h2m _ (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hYsupp_sym b₁ _).1 hT.1.2 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨hx12, (hYsupp_sym _ _).2 ⟨hy2, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨hx12, (hYsupp_sym _ _).2 ⟨hy2, Or.inr rfl⟩⟩, hz⟩
  have hS1Y12Z : SplitsUniformly p T (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) 2 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₁ × γ₁ × γ₂ × αZ :=
      fun t ↦ (t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib2 f rfl
      (fun e ↦ (e.1, fwdX₂ e.1, e.2.1, e.2.2.1, e.2.2.2))
      (fun e ↦ (e.1, bwdX₂ e.1, e.2.1, e.2.2.1, e.2.2.2)) ?_
    rintro ⟨x₁, y₁, y₂, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx1 := support_map_of_mem_tori X₁ hω₀
    have hy12 := support_map_of_mem_tori (fun ω ↦ (Y₁ ω, Y₂ ω)) hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hE_val : p.map (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) (X₁ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) =
        p.map X₁ (X₁ ω₀) * p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      rw [Finset.sum_eq_single (X₁ ω₀)]
      · have hs : (∑ x₂ : α₂, ∑ y₁' : γ₁, ∑ y₂' : γ₂, ∑ z' : αZ,
            if (X₁ ω₀, y₁', y₂', z') = (X₁ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) then
              p.map T (X₁ ω₀, x₂, y₁', y₂', z') else 0) =
            ∑ x₂ : α₂, p.map T (X₁ ω₀, x₂, Y₁ ω₀, Y₂ ω₀, Z ω₀) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_eq_single (Y₁ ω₀), Finset.sum_eq_single (Y₂ ω₀),
              Finset.sum_eq_single (Z ω₀)]
            · simp
            · intro z' _ hz'; simp [hz']
            · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y₂' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
            · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro y₁' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
            · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hs]; simp only [hprod, ← Finset.sum_mul, hm_X1_sum]
      · intro x₁' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2m : ∀ x₂', (x₂' = fwdX₂ (X₁ ω₀) ∨ x₂' = bwdX₂ (X₁ ω₀)) →
        p.map T (X₁ ω₀, x₂', Y₁ ω₀, Y₂ ω₀, Z ω₀) * 2 =
          p.map (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) (X₁ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) :=
      fun x₂' hx' ↦ by
        rw [hprod, hE_val]
        calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂') *
              p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) * p.map Z (Z ω₀)) * 2
            = (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂') * 2) *
                p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) * p.map Z (Z ω₀) := by ring
          _ = p.map X₁ (X₁ ω₀) * p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) *
                p.map Z (Z ω₀) := by rw [hm_X12_val _ _ ((hXsupp _ _).2 ⟨hx1, hx'⟩)]
    refine ⟨fun h ↦ (hX1p _ hx1).2.2.1 (by simpa using h), ?_,
      h2m _ (Or.inl rfl), h2m _ (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hXsupp _ a₂).1 hT.1.1 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inl rfl⟩, hy12⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inr rfl⟩, hy12⟩, hz⟩
  have hS2Y12Z : SplitsUniformly p T (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) 2 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₂ × γ₁ × γ₂ × αZ :=
      fun t ↦ (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib2 f rfl
      (fun e ↦ (fwdX₁ e.1, e.1, e.2.1, e.2.2.1, e.2.2.2))
      (fun e ↦ (bwdX₁ e.1, e.1, e.2.1, e.2.2.1, e.2.2.2)) ?_
    rintro ⟨x₂, y₁, y₂, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx2 := support_map_of_mem_tori X₂ hω₀
    have hy12 := support_map_of_mem_tori (fun ω ↦ (Y₁ ω, Y₂ ω)) hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hE_val : p.map (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) =
        p.map X₂ (X₂ ω₀) * p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      have hs : (∑ x₁ : α₁, ∑ x₂' : α₂, ∑ y₁' : γ₁, ∑ y₂' : γ₂, ∑ z' : αZ,
          if (x₂', y₁', y₂', z') = (X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) then
            p.map T (x₁, x₂', y₁', y₂', z') else 0) =
          ∑ x₁ : α₁, p.map T (x₁, X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_eq_single (X₂ ω₀), Finset.sum_eq_single (Y₁ ω₀),
            Finset.sum_eq_single (Y₂ ω₀), Finset.sum_eq_single (Z ω₀)]
          · simp
          · intro z' _ hz'; simp [hz']
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y₂' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro y₁' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x₂' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hs]; simp only [hprod, ← Finset.sum_mul, hm_X2_sum]
    have h2m : ∀ x₁', (x₁' = fwdX₁ (X₂ ω₀) ∨ x₁' = bwdX₁ (X₂ ω₀)) →
        p.map T (x₁', X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) * 2 =
          p.map (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (X₂ ω₀, Y₁ ω₀, Y₂ ω₀, Z ω₀) :=
      fun x₁' hx' ↦ by
        rw [hprod, hE_val]
        calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁', X₂ ω₀) *
              p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) * p.map Z (Z ω₀)) * 2
            = (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁', X₂ ω₀) * 2) *
                p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) * p.map Z (Z ω₀) := by ring
          _ = p.map X₂ (X₂ ω₀) * p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) *
                p.map Z (Z ω₀) := by rw [hm_X21_val _ _ ((hXsupp_sym _ _).2 ⟨hx2, hx'⟩)]
    refine ⟨fun h ↦ (hX2p _ hx2).2.2.1 (by simpa using h), ?_,
      h2m _ (Or.inl rfl), h2m _ (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hXsupp_sym a₁ _).1 hT.1.1 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp_sym _ _).2 ⟨hx2, Or.inl rfl⟩, hy12⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp_sym _ _).2 ⟨hx2, Or.inr rfl⟩, hy12⟩, hz⟩
  have hSZ : SplitsUniformly p T (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) 2 := by
    obtain ⟨z₀, z₁, hzne, hzsupp, hz₀v, hz₁v⟩ := hZtwo
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₁ × α₂ × γ₁ × γ₂ :=
      fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1)
    refine splitsUniformly_of_fib2 f rfl
      (fun e ↦ (e.1, e.2.1, e.2.2.1, e.2.2.2, z₀))
      (fun e ↦ (e.1, e.2.1, e.2.2.1, e.2.2.2, z₁)) ?_
    rintro ⟨x₁, x₂, y₁, y₂⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx12 := support_map_of_mem_tori (fun ω ↦ (X₁ ω, X₂ ω)) hω₀
    have hy12 := support_map_of_mem_tori (fun ω ↦ (Y₁ ω, Y₂ ω)) hω₀
    have hE_val : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Y₂ ω₀) =
        p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, X₂ ω₀) *
        p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, Y₂ ω₀) := by
      have hcomp : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) (X₁ ω₀, X₂ ω₀, Y₁ ω₀, Y₂ ω₀) =
          p.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) ((X₁ ω₀, X₂ ω₀), (Y₁ ω₀, Y₂ ω₀)) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        have hiff : ((X₁ ω₀, X₂ ω₀, Y₁ ω₀, Y₂ ω₀) = (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) ↔
            (((X₁ ω₀, X₂ ω₀), (Y₁ ω₀, Y₂ ω₀)) = ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) := by
          simp [Prod.ext_iff, and_assoc]
        by_cases h1 : ((X₁ ω₀, X₂ ω₀), (Y₁ ω₀, Y₂ ω₀)) = ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)) <;>
          simp [hiff, h1]
      rw [hcomp, (mutualInfoBits_eq_zero_iff p (fun ω ↦ (X₁ ω, X₂ ω))
        (fun ω ↦ (Y₁ ω, Y₂ ω))).1 hMI_XY _ _]
    refine ⟨fun h ↦ hzne (by simpa using h), ?_, ?_, ?_⟩
    · intro t; constructor
      · rintro ⟨hT, hf⟩
        rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [f] using hf
        rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
        rcases (hzsupp c).1 hT.2 with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
          exact ⟨⟨hx12, hy12⟩, (hzsupp z₀).2 (Or.inl rfl)⟩
        · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
          exact ⟨⟨hx12, hy12⟩, (hzsupp z₁).2 (Or.inr rfl)⟩
    · rw [hprod, hE_val, hz₀v, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
    · rw [hprod, hE_val, hz₁v, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hSF11 : SplitsUniformly p T (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) 4 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₁ × γ₁ × αZ := fun t ↦ (t.1, t.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib4 f rfl
      (fun e ↦ (e.1, fwdX₂ e.1, e.2.1, fwdY₂ e.2.1, e.2.2))
      (fun e ↦ (e.1, fwdX₂ e.1, e.2.1, bwdY₂ e.2.1, e.2.2))
      (fun e ↦ (e.1, bwdX₂ e.1, e.2.1, fwdY₂ e.2.1, e.2.2))
      (fun e ↦ (e.1, bwdX₂ e.1, e.2.1, bwdY₂ e.2.1, e.2.2)) ?_
    rintro ⟨x₁, y₁, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx1 := support_map_of_mem_tori X₁ hω₀
    have hy1 := support_map_of_mem_tori Y₁ hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hxne := (hX1p _ hx1).2.2.1
    have hyne := (hY1p _ hy1).2.2.1
    have hE_val : p.map (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) (X₁ ω₀, Y₁ ω₀, Z ω₀) =
        p.map X₁ (X₁ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      rw [Finset.sum_eq_single (X₁ ω₀)]
      · have hs : (∑ x₂ : α₂, ∑ y₁' : γ₁, ∑ y₂ : γ₂, ∑ z' : αZ,
            if (X₁ ω₀, y₁', z') = (X₁ ω₀, Y₁ ω₀, Z ω₀) then
              p.map T (X₁ ω₀, x₂, y₁', y₂, z') else 0) =
            ∑ x₂ : α₂, ∑ y₂ : γ₂, p.map T (X₁ ω₀, x₂, Y₁ ω₀, y₂, Z ω₀) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_eq_single (Y₁ ω₀)]
            · exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_eq_single (Z ω₀)] <;> simp (config := { contextual := true })
            · intro y₁' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
            · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hs]; simp only [hprod]
        calc ∑ x₂ : α₂, ∑ y₂ : γ₂,
              p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂) *
                p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂) * p.map Z (Z ω₀)
            = (∑ x₂ : α₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂) *
                ∑ y₂ : γ₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂)) * p.map Z (Z ω₀) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [← Finset.sum_mul, Finset.mul_sum]
          _ = p.map X₁ (X₁ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
            simp_rw [hm_Y1_sum, ← Finset.sum_mul, hm_X1_sum]
      · intro x₁' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h4m : ∀ x₂' y₂', (x₂' = fwdX₂ (X₁ ω₀) ∨ x₂' = bwdX₂ (X₁ ω₀)) →
        (y₂' = fwdY₂ (Y₁ ω₀) ∨ y₂' = bwdY₂ (Y₁ ω₀)) →
        p.map T (X₁ ω₀, x₂', Y₁ ω₀, y₂', Z ω₀) * 4 =
          p.map (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) (X₁ ω₀, Y₁ ω₀, Z ω₀) := fun x₂' y₂' hx' hy' ↦ by
      rw [hprod, hE_val]
      calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂') *
            p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂') * p.map Z (Z ω₀)) * 4
          = (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂') * 2) *
            (p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂') * 2) * p.map Z (Z ω₀) := by ring
        _ = p.map X₁ (X₁ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
          rw [hm_X12_val _ _ ((hXsupp _ _).2 ⟨hx1, hx'⟩),
            hm_Y12_val _ _ ((hYsupp _ _).2 ⟨hy1, hy'⟩)]
    refine ⟨fun h ↦ hyne (congrArg (fun t ↦ t.2.2.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hyne (congrArg (fun t ↦ t.2.2.2.1) h), ?_,
      h4m _ _ (Or.inl rfl) (Or.inl rfl), h4m _ _ (Or.inl rfl) (Or.inr rfl),
      h4m _ _ (Or.inr rfl) (Or.inl rfl), h4m _ _ (Or.inr rfl) (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hXsupp _ a₂).1 hT.1.1 with ⟨_, rfl | rfl⟩ <;>
        rcases (hYsupp _ b₂).1 hT.1.2 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inl rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inl rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inr rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inr rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inr rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inr rfl⟩⟩, hz⟩
  have hSF12 : SplitsUniformly p T (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) 4 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₁ × γ₂ × αZ := fun t ↦ (t.1, t.2.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib4 f rfl
      (fun e ↦ (e.1, fwdX₂ e.1, fwdY₁ e.2.1, e.2.1, e.2.2))
      (fun e ↦ (e.1, fwdX₂ e.1, bwdY₁ e.2.1, e.2.1, e.2.2))
      (fun e ↦ (e.1, bwdX₂ e.1, fwdY₁ e.2.1, e.2.1, e.2.2))
      (fun e ↦ (e.1, bwdX₂ e.1, bwdY₁ e.2.1, e.2.1, e.2.2)) ?_
    rintro ⟨x₁, y₂, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx1 := support_map_of_mem_tori X₁ hω₀
    have hy2 := support_map_of_mem_tori Y₂ hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hxne := (hX1p _ hx1).2.2.1
    have hyne := (hY2p _ hy2).2.2.1
    have hE_val : p.map (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) (X₁ ω₀, Y₂ ω₀, Z ω₀) =
        p.map X₁ (X₁ ω₀) * p.map Y₂ (Y₂ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      rw [Finset.sum_eq_single (X₁ ω₀)]
      · have hs : (∑ x₂ : α₂, ∑ y₁ : γ₁, ∑ y₂' : γ₂, ∑ z' : αZ,
            if (X₁ ω₀, y₂', z') = (X₁ ω₀, Y₂ ω₀, Z ω₀) then
              p.map T (X₁ ω₀, x₂, y₁, y₂', z') else 0) =
            ∑ x₂ : α₂, ∑ y₁ : γ₁, p.map T (X₁ ω₀, x₂, y₁, Y₂ ω₀, Z ω₀) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_eq_single (Y₂ ω₀)]
            · rw [Finset.sum_eq_single (Z ω₀)] <;> simp (config := { contextual := true })
            · intro y₂' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
            · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hs]; simp only [hprod]
        calc ∑ x₂ : α₂, ∑ y₁ : γ₁,
              p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂) *
                p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, Y₂ ω₀) * p.map Z (Z ω₀)
            = (∑ x₂ : α₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂) *
                ∑ y₁ : γ₁, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁, Y₂ ω₀)) * p.map Z (Z ω₀) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [← Finset.sum_mul, Finset.mul_sum]
          _ = p.map X₁ (X₁ ω₀) * p.map Y₂ (Y₂ ω₀) * p.map Z (Z ω₀) := by
            simp_rw [hm_Y2_sum, ← Finset.sum_mul, hm_X1_sum]
      · intro x₁' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h4m : ∀ x₂' y₁', (x₂' = fwdX₂ (X₁ ω₀) ∨ x₂' = bwdX₂ (X₁ ω₀)) →
        (y₁' = fwdY₁ (Y₂ ω₀) ∨ y₁' = bwdY₁ (Y₂ ω₀)) →
        p.map T (X₁ ω₀, x₂', y₁', Y₂ ω₀, Z ω₀) * 4 =
          p.map (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) (X₁ ω₀, Y₂ ω₀, Z ω₀) := fun x₂' y₁' hx' hy' ↦ by
      rw [hprod, hE_val]
      calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂') *
            p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁', Y₂ ω₀) * p.map Z (Z ω₀)) * 4
          = (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, x₂') * 2) *
            (p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (y₁', Y₂ ω₀) * 2) * p.map Z (Z ω₀) := by ring
        _ = p.map X₁ (X₁ ω₀) * p.map Y₂ (Y₂ ω₀) * p.map Z (Z ω₀) := by
          rw [hm_X12_val _ _ ((hXsupp _ _).2 ⟨hx1, hx'⟩),
            hm_Y21_val _ _ ((hYsupp_sym _ _).2 ⟨hy2, hy'⟩)]
    refine ⟨fun h ↦ hyne (congrArg (fun t ↦ t.2.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hxne (congrArg (fun t ↦ t.2.1) h),
      fun h ↦ hyne (congrArg (fun t ↦ t.2.2.1) h), ?_,
      h4m _ _ (Or.inl rfl) (Or.inl rfl), h4m _ _ (Or.inl rfl) (Or.inr rfl),
      h4m _ _ (Or.inr rfl) (Or.inl rfl), h4m _ _ (Or.inr rfl) (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hXsupp _ a₂).1 hT.1.1 with ⟨_, rfl | rfl⟩ <;>
        rcases (hYsupp_sym b₁ _).1 hT.1.2 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inl rfl⟩, (hYsupp_sym _ _).2 ⟨hy2, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inl rfl⟩, (hYsupp_sym _ _).2 ⟨hy2, Or.inr rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inr rfl⟩, (hYsupp_sym _ _).2 ⟨hy2, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp _ _).2 ⟨hx1, Or.inr rfl⟩, (hYsupp_sym _ _).2 ⟨hy2, Or.inr rfl⟩⟩, hz⟩
  have hSF21 : SplitsUniformly p T (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) 4 := by
    let f : α₁ × α₂ × γ₁ × γ₂ × αZ → α₂ × γ₁ × αZ := fun t ↦ (t.2.1, t.2.2.1, t.2.2.2.2)
    refine splitsUniformly_of_fib4 f rfl
      (fun e ↦ (fwdX₁ e.1, e.1, e.2.1, fwdY₂ e.2.1, e.2.2))
      (fun e ↦ (fwdX₁ e.1, e.1, e.2.1, bwdY₂ e.2.1, e.2.2))
      (fun e ↦ (bwdX₁ e.1, e.1, e.2.1, fwdY₂ e.2.1, e.2.2))
      (fun e ↦ (bwdX₁ e.1, e.1, e.2.1, bwdY₂ e.2.1, e.2.2)) ?_
    rintro ⟨x₂, y₁, z⟩ he
    obtain ⟨ω₀, hω₀, hE0⟩ := (PMF.mem_support_map_iff _ p _).1 he
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using hE0.symm
    have hx2 := support_map_of_mem_tori X₂ hω₀
    have hy1 := support_map_of_mem_tori Y₁ hω₀
    have hz := support_map_of_mem_tori Z hω₀
    have hxne := (hX2p _ hx2).2.2.1
    have hyne := (hY1p _ hy1).2.2.1
    have hE_val : p.map (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) (X₂ ω₀, Y₁ ω₀, Z ω₀) =
        p.map X₂ (X₂ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
      rw [pmf_map_comp_sum p T (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) f rfl, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, f]
      have hs : (∑ x₁ : α₁, ∑ x₂' : α₂, ∑ y₁' : γ₁, ∑ y₂ : γ₂, ∑ z' : αZ,
          if (x₂', y₁', z') = (X₂ ω₀, Y₁ ω₀, Z ω₀) then
            p.map T (x₁, x₂', y₁', y₂, z') else 0) =
          ∑ x₁ : α₁, ∑ y₂ : γ₂, p.map T (x₁, X₂ ω₀, Y₁ ω₀, y₂, Z ω₀) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_eq_single (X₂ ω₀), Finset.sum_eq_single (Y₁ ω₀)]
          · exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_eq_single (Z ω₀)] <;> simp (config := { contextual := true })
          · intro y₁' _ hy'; refine Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hy']
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x₂' _ hx'; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hx']
          · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hs]; simp only [hprod]
      calc ∑ x₁ : α₁, ∑ y₂ : γ₂,
            p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, X₂ ω₀) *
              p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂) * p.map Z (Z ω₀)
          = (∑ x₁ : α₁, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, X₂ ω₀) *
              ∑ y₂ : γ₂, p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂)) * p.map Z (Z ω₀) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [← Finset.sum_mul, Finset.mul_sum]
        _ = p.map X₂ (X₂ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
          simp_rw [hm_Y1_sum, ← Finset.sum_mul, hm_X2_sum]
    have h4m : ∀ x₁' y₂', (x₁' = fwdX₁ (X₂ ω₀) ∨ x₁' = bwdX₁ (X₂ ω₀)) →
        (y₂' = fwdY₂ (Y₁ ω₀) ∨ y₂' = bwdY₂ (Y₁ ω₀)) →
        p.map T (x₁', X₂ ω₀, Y₁ ω₀, y₂', Z ω₀) * 4 =
          p.map (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) (X₂ ω₀, Y₁ ω₀, Z ω₀) := fun x₁' y₂' hx' hy' ↦ by
      rw [hprod, hE_val]
      calc (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁', X₂ ω₀) *
            p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂') * p.map Z (Z ω₀)) * 4
          = (p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁', X₂ ω₀) * 2) *
            (p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (Y₁ ω₀, y₂') * 2) * p.map Z (Z ω₀) := by ring
        _ = p.map X₂ (X₂ ω₀) * p.map Y₁ (Y₁ ω₀) * p.map Z (Z ω₀) := by
          rw [hm_X21_val _ _ ((hXsupp_sym _ _).2 ⟨hx2, hx'⟩),
            hm_Y12_val _ _ ((hYsupp _ _).2 ⟨hy1, hy'⟩)]
    refine ⟨fun h ↦ hyne (congrArg (fun t ↦ t.2.2.2.1) h),
      fun h ↦ hxne (congrArg Prod.fst h),
      fun h ↦ hxne (congrArg Prod.fst h),
      fun h ↦ hxne (congrArg Prod.fst h),
      fun h ↦ hxne (congrArg Prod.fst h),
      fun h ↦ hyne (congrArg (fun t ↦ t.2.2.2.1) h), ?_,
      h4m _ _ (Or.inl rfl) (Or.inl rfl), h4m _ _ (Or.inl rfl) (Or.inr rfl),
      h4m _ _ (Or.inr rfl) (Or.inl rfl), h4m _ _ (Or.inr rfl) (Or.inr rfl)⟩
    intro t; constructor
    · rintro ⟨hT, hf⟩
      rcases t with ⟨a₁, a₂, b₁, b₂, c⟩
      obtain ⟨rfl, rfl, rfl⟩ := by simpa [f] using hf
      rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff] at hT
      rcases (hXsupp_sym a₁ _).1 hT.1.1 with ⟨_, rfl | rfl⟩ <;>
        rcases (hYsupp _ b₂).1 hT.1.2 with ⟨_, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp_sym _ _).2 ⟨hx2, Or.inl rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp_sym _ _).2 ⟨hx2, Or.inl rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inr rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp_sym _ _).2 ⟨hx2, Or.inr rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inl rfl⟩⟩, hz⟩
      · refine ⟨?_, rfl⟩; rw [hprod, mul_ne_zero_iff, mul_ne_zero_iff]
        exact ⟨⟨(hXsupp_sym _ _).2 ⟨hx2, Or.inr rfl⟩, (hYsupp _ _).2 ⟨hy1, Or.inr rfl⟩⟩, hz⟩
  exact ⟨hX₁u, hX₂u, hY₁u, hY₂u, hZu, hZc, hcXeq, hXge2, hcYeq, hYge2, hZtwo, hprod,
    ⟨fwdX₂, bwdX₂, fwdX₁, bwdX₁, hX1p, hX2p, hXsupp, hXmass⟩,
    ⟨fwdY₂, bwdY₂, fwdY₁, bwdY₁, hY1p, hY2p, hYsupp, hYmass⟩,
    hS112Z, hS122Z, hS1Y12Z, hS2Y12Z, hSZ, hSF11, hSF12, hSF21⟩

end TorusSplitting

end Papers.arxiv_2408_02550
