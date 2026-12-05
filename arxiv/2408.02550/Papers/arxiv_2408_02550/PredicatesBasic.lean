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

public import Papers.arxiv_2408_02550.Defs
public import Papers.arxiv_2408_02550.EntropyTools

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic AEIP Predicates: Uniformity, Cardinality Arithmetic, and Cycle Graphs

Formalization of the foundational affine existential information predicates (AEIPs) from
Section 4.1 (`Preliminaries`) and Section 5 (`Construction of \pUnif_k predicates`) of
Michał Makowski's paper *On the Complexity of the Conditional Independence Implication Problem With
Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Three-variable & uniformity predicates (`Section 4.1`, `Section 5`)**: `predTriple`,
  `predTriple_def`, `lemma_triple`, `predUnif`, `predUnif_def`, `isUniformOnSupport_of_predUnif`,
  `predUnifEq`, `predUnifEq_def`, `predUnifEq_sound`.
- **Cardinality arithmetic & constant-uniformity predicates (`Section 5`)**: `predProd`,
  `predProd_def`, `predProd_sound`, `predPow`, `predPow_def`, `predPow_sound`, `predGesqrt`,
  `predGesqrt_def`, `predGesqrt_sound`, `predLe`, `predLe_def`, `predLe_sound`, `UnifRatParams`,
  `unifRat2`, `unifRat3`, `unifRat4`, `unifRat5`, `unifRat105`, `unifRat106`, `predUnifK`,
  `predUnifK_def`, `predUnifK_sound`, `predUnifLeK`, `predUnifLeK_def`, `predUnifLeK_sound`.
- **Disjoint simple cycles (`Section 4.1`)**: `predCycs`, `predCycs_def`, `predCycs_sound`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.1 (`Preliminaries`):
  $\mathrm{Triple}$, Lemma `\label{lemma:triple}`, $\mathrm{Unif}$, and $\mathrm{Cycs}$.
- `ci-conexptime.tex`, Section 5:
  $\mathrm{Unif}_=$, $\mathrm{Prod}$, $\mathrm{Pow}_l$, $\mathrm{Gesqrt}$, $\mathrm{Le}$,
  $\mathrm{Unif}_k$, and $\mathrm{Unif}'_k$.

## Formalization notes

- The constructive witness remark in Section 5 for $\mathrm{Gesqrt}$ writes
  `V = U_1 + U_2 \bmod l` in prose, whereas the construction requires modulus `k`
  (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Elementary Support, Independence, and Functional-Dependence Helpers -/

section Helpers

private lemma support_map_of_mem_support {Ω α : Type*} {p : PMF Ω} (X : Ω → α) {ω : Ω}
    (hω : ω ∈ p.support) : p.map X (X ω) ≠ 0 :=
  ((p.map X).mem_support_iff (X ω)).1 ((PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, hω, rfl⟩)

private lemma mem_support_of_map_ne_zero {Ω α : Type*} {p : PMF Ω} {X : Ω → α} {x : α}
    (hx : p.map X x ≠ 0) : ∃ ω ∈ p.support, X ω = x :=
  (PMF.mem_support_map_iff X p x).1 (((p.map X).mem_support_iff x).2 hx)

private lemma pmf_map_triple_eq_pair_left {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] {p : PMF Ω} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h1 : condEntropyBits p X (fun ω ↦ (Y ω, Z ω)) = 0)
    (h2 : condEntropyBits p Y (fun ω ↦ (X ω, Z ω)) = 0)
    {x : α} {y : β} {z : γ}
    (hxyz : p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) ≠ 0) :
    p.map (fun ω ↦ (X ω, Z ω)) (x, z) = p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) ∧
    p.map (fun ω ↦ (Y ω, Z ω)) (y, z) = p.map (fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) := by
  obtain ⟨gX, hgX⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X (fun ω ↦ (Y ω, Z ω))).1 h1
  obtain ⟨gY, hgY⟩ := (condEntropyBits_eq_zero_iff_exists_fun p Y (fun ω ↦ (X ω, Z ω))).1 h2
  obtain ⟨ω₀, hω₀, h₀⟩ := mem_support_of_map_ne_zero hxyz
  have hx₀ : X ω₀ = x := (Prod.mk.inj h₀).1
  have hy₀ : Y ω₀ = y := (Prod.mk.inj (Prod.mk.inj h₀).2).1
  have hz₀ : Z ω₀ = z := (Prod.mk.inj (Prod.mk.inj h₀).2).2
  have hY0 : y = gY (x, z) := by rw [← hy₀, hgY ω₀ hω₀, hx₀, hz₀]
  have hX0 : x = gX (y, z) := by rw [← hx₀, hgX ω₀ hω₀, hy₀, hz₀]
  refine ⟨?_, ?_⟩
  · rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : p ω = 0
    · simp [hω]
    · have hsupp : ω ∈ p.support := (p.mem_support_iff ω).2 hω
      by_cases h1' : (x, z) = (X ω, Z ω)
      · obtain ⟨hx1, hz1⟩ := Prod.mk.inj h1'
        have hy1 : y = Y ω := by rw [hY0, hx1, hz1, ← hgY ω hsupp]
        have htri : (x, y, z) = (X ω, Y ω, Z ω) := Prod.ext hx1 (Prod.ext hy1 hz1)
        simp [h1', htri]
      · have htri : (x, y, z) ≠ (X ω, Y ω, Z ω) := fun h ↦ h1'
          (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
        simp [h1', htri]
  · rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : p ω = 0
    · simp [hω]
    · have hsupp : ω ∈ p.support := (p.mem_support_iff ω).2 hω
      by_cases h1' : (y, z) = (Y ω, Z ω)
      · obtain ⟨hy1, hz1⟩ := Prod.mk.inj h1'
        have hx1 : x = X ω := by rw [hX0, hy1, hz1, ← hgX ω hsupp]
        have htri : (x, y, z) = (X ω, Y ω, Z ω) := Prod.ext hx1 (Prod.ext hy1 hz1)
        simp [h1', hx1]
      · have htri : (x, y, z) ≠ (X ω, Y ω, Z ω) := fun h ↦ h1'
          (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
        simp [h1', htri]

private lemma supportCardRV_eq_card_support {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    supportCardRV p X = (Finset.univ.filter fun x : α ↦ p.map X x ≠ 0).card := by
  classical
  rw [supportCardRV_def]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨ω, hω, hxeq⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hxeq; exact support_map_of_mem_support X ((p.mem_support_iff ω).2 hω)
  · obtain ⟨ω, hω, hxeq⟩ := mem_support_of_map_ne_zero hx
    exact ⟨ω, (p.mem_support_iff ω).1 hω, hxeq⟩

private lemma supportCardRV_prod_of_indep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : mutualInfoBits p X Y = 0) :
    supportCardRV p (fun ω ↦ (X ω, Y ω)) = supportCardRV p X * supportCardRV p Y := by
  classical
  rw [supportCardRV_eq_card_support, supportCardRV_eq_card_support, supportCardRV_eq_card_support,
    ← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [(mutualInfoBits_eq_zero_iff p X Y).1 h x y, ne_eq, mul_eq_zero]
  tauto

private lemma supportCardRV_eq_of_condEntropy_equiv {Ω α β : Type*} [Fintype Ω] [Fintype α]
    [Fintype β] {p : PMF Ω} {X : Ω → α} {Y : Ω → β}
    (hXY : condEntropyBits p X Y = 0) (hYX : condEntropyBits p Y X = 0) :
    supportCardRV p X = supportCardRV p Y :=
  le_antisymm (supportCardRV_le_of_condEntropyBits_eq_zero hXY)
    (supportCardRV_le_of_condEntropyBits_eq_zero hYX)

private lemma supportCardRV_prod_le {Ω α β : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    supportCardRV p (fun ω ↦ (X ω, Y ω)) ≤ supportCardRV p X * supportCardRV p Y := by
  classical
  rw [supportCardRV_def, supportCardRV_def, supportCardRV_def, ← Finset.card_product]
  refine Finset.card_le_card fun ⟨x, y⟩ hxy ↦ ?_
  rw [@Finset.mem_image Ω (α × β) (Classical.decEq (α × β))] at hxy
  obtain ⟨ω, hω, hωeq⟩ := hxy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hωeq
  exact Finset.mem_product.2
    ⟨(@Finset.mem_image Ω α (Classical.decEq α) _ _ _).2 ⟨ω, hω, rfl⟩,
     (@Finset.mem_image Ω β (Classical.decEq β) _ _ _).2 ⟨ω, hω, rfl⟩⟩

private lemma supportCardRV_comp_inj {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α)
    {f : α → β} (hf : Function.Injective f) : supportCardRV p (f ∘ X) = supportCardRV p X := by
  classical
  rw [supportCardRV_def, supportCardRV_def]
  convert Finset.card_image_of_injective _ hf using 2
  rw [← Finset.image_image]

private lemma isUniformOnSupport_of_comp_inj {Ω α β : Type*} {p : PMF Ω} {X : Ω → α}
    {f : α → β} (hf : Function.Injective f) (h : IsUniformOnSupport p (f ∘ X)) :
    IsUniformOnSupport p X := by
  rw [isUniformOnSupport_def] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun x hx ↦ ?_⟩
  have hmap : p.map (f ∘ X) (f x) = p.map X x := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : f x = f (X ω)
    · simp [hf hω]
    · have hxne : x ≠ X ω := fun h' ↦ hω (congrArg f h')
      simp [hω, hxne]
  rw [← hmap]
  exact hc (f x) (by rwa [hmap])

end Helpers

/-! ### Section 2: `predTriple`, `predUnif`, and `predUnifEq` (`Section 4.1` & `Section 5`) -/

section BasicUniformity

/-- Three-variable predicate $\mathrm{Triple}(Y_1, Y_2, Y_3)$ (`Section 4.1`): pairwise
independence together with two-from-one functional determination for each pair. -/
def predTriple {Ω α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (p : PMF Ω) (Y₁ : Ω → α₁) (Y₂ : Ω → α₂) (Y₃ : Ω → α₃) : Prop :=
  condEntropyBits p Y₁ (fun ω ↦ (Y₂ ω, Y₃ ω)) = 0 ∧
  condEntropyBits p Y₂ (fun ω ↦ (Y₁ ω, Y₃ ω)) = 0 ∧
  condEntropyBits p Y₃ (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0 ∧
  mutualInfoBits p Y₁ Y₂ = 0 ∧
  mutualInfoBits p Y₁ Y₃ = 0 ∧
  mutualInfoBits p Y₂ Y₃ = 0

/-- Definitional unfolding of `predTriple`. -/
lemma predTriple_def {Ω α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (p : PMF Ω) (Y₁ : Ω → α₁) (Y₂ : Ω → α₂) (Y₃ : Ω → α₃) :
    predTriple p Y₁ Y₂ Y₃ =
      (condEntropyBits p Y₁ (fun ω ↦ (Y₂ ω, Y₃ ω)) = 0 ∧
      condEntropyBits p Y₂ (fun ω ↦ (Y₁ ω, Y₃ ω)) = 0 ∧
      condEntropyBits p Y₃ (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0 ∧
      mutualInfoBits p Y₁ Y₂ = 0 ∧
      mutualInfoBits p Y₁ Y₃ = 0 ∧
      mutualInfoBits p Y₂ Y₃ = 0) := by
  unfold predTriple; rfl

private lemma triple_mass_eq_12 {Ω α₁ α₂ α₃ : Type*} [Fintype α₁]
    [Fintype α₂] [Fintype α₃] {p : PMF Ω} {Y₁ : Ω → α₁} {Y₂ : Ω → α₂} {Y₃ : Ω → α₃}
    (ht : predTriple p Y₁ Y₂ Y₃) {x : α₁} {y : α₂}
    (hx : p.map Y₁ x ≠ 0) (hy : p.map Y₂ y ≠ 0) :
    p.map Y₁ x = p.map Y₂ y := by
  rcases ht with ⟨h1, h2, _, hi12, hi13, hi23⟩
  have hxy : p.map (fun ω ↦ (Y₁ ω, Y₂ ω)) (x, y) ≠ 0 := by
    rw [(mutualInfoBits_eq_zero_iff p Y₁ Y₂).1 hi12 x y]
    exact mul_ne_zero hx hy
  obtain ⟨ω, hω, hωxy⟩ := mem_support_of_map_ne_zero hxy
  have hxω : Y₁ ω = x := (Prod.mk.inj hωxy).1
  have hyω : Y₂ ω = y := (Prod.mk.inj hωxy).2
  let z := Y₃ ω
  have hxyz : p.map (fun ω' ↦ (Y₁ ω', Y₂ ω', Y₃ ω')) (x, y, z) ≠ 0 := by
    have heq : (x, y, z) = (Y₁ ω, Y₂ ω, Y₃ ω) := Prod.ext hxω.symm (Prod.ext hyω.symm rfl)
    rw [heq]
    exact support_map_of_mem_support (fun ω' ↦ (Y₁ ω', Y₂ ω', Y₃ ω')) hω
  have ⟨hXZ, hYZ⟩ := pmf_map_triple_eq_pair_left h1 h2 hxyz
  have hz : p.map Y₃ z ≠ 0 := support_map_of_mem_support Y₃ hω
  have hz_pos : (0 : ℝ) < (p.map Y₃ z).toReal :=
    ENNReal.toReal_pos hz ((p.map Y₃).apply_ne_top z)
  have h13 : p.map Y₁ x * p.map Y₃ z = p.map (fun ω' ↦ (Y₁ ω', Y₃ ω')) (x, z) :=
    ((mutualInfoBits_eq_zero_iff p Y₁ Y₃).1 hi13 x z).symm
  have h23 : p.map Y₂ y * p.map Y₃ z = p.map (fun ω' ↦ (Y₂ ω', Y₃ ω')) (y, z) :=
    ((mutualInfoBits_eq_zero_iff p Y₂ Y₃).1 hi23 y z).symm
  have heq_mul : p.map Y₁ x * p.map Y₃ z = p.map Y₂ y * p.map Y₃ z := by
    rw [h13, h23, hXZ, hYZ]
  have heq_real : (p.map Y₁ x).toReal * (p.map Y₃ z).toReal =
      (p.map Y₂ y).toReal * (p.map Y₃ z).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, heq_mul]
  exact (ENNReal.toReal_eq_toReal_iff' ((p.map Y₁).apply_ne_top x)
    ((p.map Y₂).apply_ne_top y)).1 (mul_right_cancel₀ hz_pos.ne' heq_real)

private lemma predTriple_rot {Ω α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype α₃] {p : PMF Ω} {Y₁ : Ω → α₁} {Y₂ : Ω → α₂} {Y₃ : Ω → α₃}
    (ht : predTriple p Y₁ Y₂ Y₃) : predTriple p Y₂ Y₃ Y₁ := by
  rcases ht with ⟨h1, h2, h3, hi12, hi13, hi23⟩
  have hswap13 : condEntropyBits p Y₂ (fun ω ↦ (Y₃ ω, Y₁ ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p Y₂ _).2 <| by
      obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p Y₂ (fun ω ↦ (Y₁ ω, Y₃ ω))).1 h2
      exact ⟨g ∘ Prod.swap, fun ω hω ↦ hg ω hω⟩
  have hswap3 : condEntropyBits p Y₃ (fun ω ↦ (Y₂ ω, Y₁ ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p Y₃ _).2 <| by
      obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p Y₃ (fun ω ↦ (Y₁ ω, Y₂ ω))).1 h3
      exact ⟨g ∘ Prod.swap, fun ω hω ↦ hg ω hω⟩
  have hi21 : mutualInfoBits p Y₂ Y₁ = 0 := by
    rw [mutualInfoBits_def, condMutualInfoBits_comm, ← mutualInfoBits_def]; exact hi12
  have hi31 : mutualInfoBits p Y₃ Y₁ = 0 := by
    rw [mutualInfoBits_def, condMutualInfoBits_comm, ← mutualInfoBits_def]; exact hi13
  exact ⟨hswap13, hswap3, h1, hi23, hi21, hi31⟩

private lemma supportCardRV_eq_of_const_mass_eq {Ω α β : Type*} [Fintype Ω]
    {p : PMF Ω} {X : Ω → α} {Y : Ω → β}
    (hX : IsUniformOnSupport p X) (hY : IsUniformOnSupport p Y)
    (heq : ∀ x y, p.map X x ≠ 0 → p.map Y y ≠ 0 → p.map X x = p.map Y y) :
    supportCardRV p X = supportCardRV p Y := by
  obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
  have hx := support_map_of_mem_support X hω₀
  have hy := support_map_of_mem_support Y hω₀
  have hval := heq (X ω₀) (Y ω₀) hx hy
  have hvX := isUniformOnSupport_const_value hX hx
  have hvY := isUniformOnSupport_const_value hY hy
  have h1 : (1 : ℝ) / (supportCardRV p X : ℝ) = 1 / (supportCardRV p Y : ℝ) := by
    rw [← hvX, ← hvY, hval]
  have hpX : (0 : ℝ) < supportCardRV p X := Nat.cast_pos.2 (supportCardRV_pos p X)
  have hpY : (0 : ℝ) < supportCardRV p Y := Nat.cast_pos.2 (supportCardRV_pos p Y)
  have hcast : (supportCardRV p X : ℝ) = (supportCardRV p Y : ℝ) := by
    field_simp at h1; linarith
  exact Nat.cast_injective hcast

/-- Lemma `\label{lemma:triple}` (`Section 4.1`): if $\mathrm{Triple}(Y_1, Y_2, Y_3)$ holds,
then $Y_1, Y_2, Y_3$ are all uniformly distributed on their supports and have equal support
cardinalities. -/
theorem lemma_triple {Ω α₁ α₂ α₃ : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {p : PMF Ω} {Y₁ : Ω → α₁} {Y₂ : Ω → α₂} {Y₃ : Ω → α₃}
    (ht : predTriple p Y₁ Y₂ Y₃) :
    IsUniformOnSupport p Y₁ ∧ IsUniformOnSupport p Y₂ ∧ IsUniformOnSupport p Y₃ ∧
    supportCardRV p Y₁ = supportCardRV p Y₂ ∧ supportCardRV p Y₂ = supportCardRV p Y₃ := by
  have ht2 := predTriple_rot ht
  have ht3 := predTriple_rot ht2
  obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
  have hY₁ : IsUniformOnSupport p Y₁ := by
    rw [isUniformOnSupport_def]
    exact ⟨p.map Y₂ (Y₂ ω₀), fun x hx ↦ triple_mass_eq_12 ht hx (support_map_of_mem_support Y₂ hω₀)⟩
  have hY₂ : IsUniformOnSupport p Y₂ := by
    rw [isUniformOnSupport_def]
    exact ⟨p.map Y₃ (Y₃ ω₀), fun y hy ↦
      triple_mass_eq_12 ht2 hy (support_map_of_mem_support Y₃ hω₀)⟩
  have hY₃ : IsUniformOnSupport p Y₃ := by
    rw [isUniformOnSupport_def]
    exact ⟨p.map Y₁ (Y₁ ω₀), fun z hz ↦
      triple_mass_eq_12 ht3 hz (support_map_of_mem_support Y₁ hω₀)⟩
  have hc12 := supportCardRV_eq_of_const_mass_eq hY₁ hY₂ fun _ _ hx hy ↦
    triple_mass_eq_12 ht hx hy
  have hc23 := supportCardRV_eq_of_const_mass_eq hY₂ hY₃ fun _ _ hy hz ↦
    triple_mass_eq_12 ht2 hy hz
  exact ⟨hY₁, hY₂, hY₃, hc12, hc23⟩

/-- Single-variable uniformity predicate $\mathrm{Unif}(X)$ (`Section 4.1`): there exist `U₁, U₂`
with `card(U₁), card(U₂) ≤ card(X)` satisfying `predTriple p X U₁ U₂`. -/
def predUnif {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω) (X : Ω → α) : Prop :=
  ∃ U₁ U₂ : Ω → Fin (Fintype.card Ω),
    supportCardRV p U₁ ≤ supportCardRV p X ∧ supportCardRV p U₂ ≤ supportCardRV p X ∧
    predTriple p X U₁ U₂

/-- Definitional unfolding of `predUnif`. -/
lemma predUnif_def {Ω α : Type*} [Fintype Ω] [Fintype α] (p : PMF Ω) (X : Ω → α) :
    predUnif p X =
      (∃ U₁ U₂ : Ω → Fin (Fintype.card Ω),
        supportCardRV p U₁ ≤ supportCardRV p X ∧ supportCardRV p U₂ ≤ supportCardRV p X ∧
        predTriple p X U₁ U₂) := by
  unfold predUnif; rfl

/-- Soundness of $\mathrm{Unif}(X)$: if `predUnif p X` holds, then `X` is uniformly distributed on
its support. -/
theorem isUniformOnSupport_of_predUnif {Ω α : Type*} [Fintype Ω] [Fintype α] {p : PMF Ω}
    {X : Ω → α} (h : predUnif p X) : IsUniformOnSupport p X :=
  let ⟨_, _, _, _, ht⟩ := h; (lemma_triple ht).1

/-- Equal-cardinality uniformity predicate $\mathrm{Unif}_=(Y, Z)$ (`Section 5`). -/
def predUnifEq {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) : Prop :=
  ∃ U₁ U₂ U₃ : Ω → Fin (Fintype.card Ω),
    supportCardRV p U₁ ≤ supportCardRV p Y ∧
    supportCardRV p U₂ ≤ supportCardRV p Y ∧
    supportCardRV p U₃ ≤ supportCardRV p Y ∧
    predTriple p Y U₁ U₂ ∧ predTriple p Z U₁ U₃

/-- Definitional unfolding of `predUnifEq`. -/
lemma predUnifEq_def {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) :
    predUnifEq p Y Z =
      (∃ U₁ U₂ U₃ : Ω → Fin (Fintype.card Ω),
        supportCardRV p U₁ ≤ supportCardRV p Y ∧
        supportCardRV p U₂ ≤ supportCardRV p Y ∧
        supportCardRV p U₃ ≤ supportCardRV p Y ∧
        predTriple p Y U₁ U₂ ∧ predTriple p Z U₁ U₃) := by
  unfold predUnifEq; rfl

/-- Soundness of $\mathrm{Unif}_=(Y, Z)$ (`Section 5`): both `Y` and `Z` are uniform on their
supports and have equal support cardinalities. -/
theorem predUnifEq_sound {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} (h : predUnifEq p Y Z) :
    IsUniformOnSupport p Y ∧ IsUniformOnSupport p Z ∧ supportCardRV p Y = supportCardRV p Z := by
  rcases h with ⟨U₁, _, _, _, _, _, htY, htZ⟩
  obtain ⟨hY, _, _, hc1, _⟩ := lemma_triple htY
  obtain ⟨hZ, _, _, hc2, _⟩ := lemma_triple htZ
  exact ⟨hY, hZ, hc1.trans hc2.symm⟩

end BasicUniformity

/-! ### Section 3: Cardinality Multiplication, Comparison, and $\mathrm{Unif}_k$ (`Section 5`) -/

section CardArithmetic

/-- Product cardinality predicate $\mathrm{Prod}((Y_1, \dots, Y_l), G)$ (`Section 5`). -/
def predProd {Ω : Type*} [Fintype Ω] {l : ℕ} {α : Fin l → Type*} [∀ i, Fintype (α i)]
    {β : Type*} [Fintype β] (p : PMF Ω) (Y : ∀ i : Fin l, Ω → α i) (G : Ω → β) : Prop :=
  ∃ (Z : Fin l → Ω → Fin (Fintype.card Ω)) (U : Ω → Fin (Fintype.card Ω)),
    (∀ i, supportCardRV p (Z i) ≤ supportCardRV p (Y i)) ∧
    supportCardRV p U ≤ ∏ i : Fin l, supportCardRV p (Y i) ∧
    predUnifEq p G U ∧
    condEntropyBits p U (fun ω (i : Fin l) ↦ Z i ω) = 0 ∧
    condEntropyBits p (fun ω (i : Fin l) ↦ Z i ω) U = 0 ∧
    ∀ i : Fin l, predUnifEq p (Y i) (Z i) ∧
      mutualInfoBits p (Z i) (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω) = 0

/-- Definitional unfolding of `predProd`. -/
lemma predProd_def {Ω : Type*} [Fintype Ω] {l : ℕ} {α : Fin l → Type*} [∀ i, Fintype (α i)]
    {β : Type*} [Fintype β] (p : PMF Ω) (Y : ∀ i : Fin l, Ω → α i) (G : Ω → β) :
    predProd p Y G =
      (∃ (Z : Fin l → Ω → Fin (Fintype.card Ω)) (U : Ω → Fin (Fintype.card Ω)),
        (∀ i, supportCardRV p (Z i) ≤ supportCardRV p (Y i)) ∧
        supportCardRV p U ≤ ∏ i : Fin l, supportCardRV p (Y i) ∧
        predUnifEq p G U ∧
        condEntropyBits p U (fun ω (i : Fin l) ↦ Z i ω) = 0 ∧
        condEntropyBits p (fun ω (i : Fin l) ↦ Z i ω) U = 0 ∧
        ∀ i : Fin l, predUnifEq p (Y i) (Z i) ∧
          mutualInfoBits p (Z i) (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω) = 0) := by
  unfold predProd; rfl

private lemma prefixTuple_card_eq_prod {Ω : Type*} [Fintype Ω] {l : ℕ}
    {p : PMF Ω} (Z : Fin l → Ω → Fin (Fintype.card Ω))
    (hind : ∀ i : Fin l,
      mutualInfoBits p (Z i) (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω) = 0)
    (k : ℕ) (hk : k ≤ l) :
    supportCardRV p (fun ω (j : Fin k) ↦ Z ⟨j.1, by omega⟩ ω) =
      ∏ j : Fin k, supportCardRV p (Z ⟨j.1, by omega⟩) := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero, supportCardRV_eq_card_support]
    have huniq : (Finset.univ.filter fun x : Fin 0 → Fin (Fintype.card Ω) ↦
        p.map (fun ω (j : Fin 0) ↦ Z ⟨j.1, by omega⟩ ω) x ≠ 0).card = 1 := by
      have hsub : Subsingleton (Fin 0 → Fin (Fintype.card Ω)) :=
        ⟨fun a b ↦ funext fun j ↦ Fin.elim0 j⟩
      obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
      let x₀ : Fin 0 → Fin (Fintype.card Ω) := fun j ↦ Fin.elim0 j
      have hx₀ : p.map (fun ω (j : Fin 0) ↦ Z ⟨j.1, by omega⟩ ω) x₀ ≠ 0 := by
        have hfx : (fun (j : Fin 0) ↦ Z ⟨j.1, by omega⟩ ω₀) = x₀ := Subsingleton.elim _ _
        rw [← hfx]
        exact support_map_of_mem_support (fun ω (j : Fin 0) ↦ Z ⟨j.1, by omega⟩ ω) hω₀
      rw [Finset.card_eq_one]
      exact ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩,
          fun x _ ↦ Subsingleton.elim x _⟩⟩
    exact huniq
  | succ k ih =>
    have ih' := ih (by omega)
    let e : (Fin (k + 1) → Fin (Fintype.card Ω)) ≃
        Fin (Fintype.card Ω) × (Fin k → Fin (Fintype.card Ω)) :=
      { toFun := fun f ↦ (f ⟨k, Nat.lt_succ_self k⟩, fun j ↦ f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        invFun := fun q i ↦ if h : i.1 < k then q.2 ⟨i.1, h⟩ else q.1
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.1 < k
          · simp [h]
          · have heq : i = ⟨k, Nat.lt_succ_self k⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp h))
            simp [heq]
        right_inv := fun q ↦ Prod.ext (by simp) (funext fun j ↦ by simp) }
    have hcomp : (e ∘ fun ω (j : Fin (k + 1)) ↦ Z ⟨j.1, by omega⟩ ω) =
        fun ω ↦ (Z ⟨k, hk⟩ ω, fun j : Fin k ↦ Z ⟨j.1, by omega⟩ ω) := by
      ext ω
      · rfl
      · simp [e]
    rw [← supportCardRV_comp_equiv p (fun ω (j : Fin (k + 1)) ↦ Z ⟨j.1, by omega⟩ ω) e,
      hcomp, supportCardRV_prod_of_indep (hind ⟨k, hk⟩), ih', Fin.prod_univ_castSucc, mul_comm]
    congr 1

/-- Soundness of $\mathrm{Prod}((Y_1, \dots, Y_l), G)$ (`Section 5`): all `Y_i` and `G` are
uniform and $\mathrm{card}(G) = \prod_i \mathrm{card}(Y_i)$. -/
theorem predProd_sound {Ω : Type*} [Fintype Ω] {l : ℕ} {α : Fin l → Type*} [∀ i, Fintype (α i)]
    {β : Type*} [Fintype β] {p : PMF Ω} {Y : ∀ i : Fin l, Ω → α i} {G : Ω → β}
    (h : predProd p Y G) :
    (∀ i, IsUniformOnSupport p (Y i)) ∧ IsUniformOnSupport p G ∧
    supportCardRV p G = ∏ i : Fin l, supportCardRV p (Y i) := by
  rcases h with ⟨Z, U, _, _, hGU, hUZ, hZU, hYZ⟩
  obtain ⟨hG_unif, _, hcGU⟩ := predUnifEq_sound hGU
  have hcUZ := supportCardRV_eq_of_condEntropy_equiv hUZ hZU
  have hprod := prefixTuple_card_eq_prod Z (fun i ↦ (hYZ i).2) l le_rfl
  have hcomp : (fun ω (j : Fin l) ↦ Z ⟨j.1, by omega⟩ ω) = fun ω i ↦ Z i ω := rfl
  rw [hcomp] at hprod
  refine ⟨fun i ↦ (predUnifEq_sound (hYZ i).1).1, hG_unif, ?_⟩
  rw [hcGU, hcUZ, hprod]
  exact Finset.prod_congr rfl fun i _ ↦ (predUnifEq_sound (hYZ i).1).2.2.symm

/-- Power cardinality predicate $\mathrm{Pow}_l(Y, G)$ (`Section 5`). -/
def predPow {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (l : ℕ) (p : PMF Ω) (Y : Ω → α) (G : Ω → β) : Prop :=
  predProd p (fun _ : Fin l ↦ Y) G

/-- Definitional unfolding of `predPow`. -/
lemma predPow_def {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (l : ℕ) (p : PMF Ω) (Y : Ω → α) (G : Ω → β) :
    predPow l p Y G = predProd p (fun _ : Fin l ↦ Y) G := by
  unfold predPow; rfl

/-- Soundness of $\mathrm{Pow}_l(Y, G)$ for `0 < l` (`Section 5`). -/
theorem predPow_sound {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {l : ℕ} (hl : 0 < l) {p : PMF Ω} {Y : Ω → α} {G : Ω → β} (h : predPow l p Y G) :
    IsUniformOnSupport p Y ∧ IsUniformOnSupport p G ∧
    supportCardRV p G = supportCardRV p Y ^ l := by
  obtain ⟨hY_all, hG, hc⟩ := predProd_sound h
  rw [Finset.prod_const, Finset.card_fin] at hc
  exact ⟨hY_all ⟨0, hl⟩, hG, hc⟩

/-- Predicate $\mathrm{Gesqrt}(Y, G)$ (`Section 5`): `Y` and `G` are uniform, `card(Y) ∣ card(G)`,
and `card(G) ≤ card(Y)^2`. -/
def predGesqrt {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (Y : Ω → α) (G : Ω → β) : Prop :=
  ∃ W U V Z : Ω → Fin (Fintype.card Ω),
    supportCardRV p W ≤ supportCardRV p G ∧
    supportCardRV p U ≤ supportCardRV p G ∧
    supportCardRV p V ≤ supportCardRV p Y ∧
    supportCardRV p Z ≤ supportCardRV p Y ∧
    predUnifEq p Y Z ∧ predUnif p W ∧ mutualInfoBits p W Z = 0 ∧
    predUnifEq p G U ∧ condEntropyBits p U (fun ω ↦ (Z ω, W ω)) = 0 ∧
    condEntropyBits p (fun ω ↦ (Z ω, W ω)) U = 0 ∧
    predUnifEq p Z V ∧ condEntropyBits p U (fun ω ↦ (Z ω, V ω)) = 0

/-- Definitional unfolding of `predGesqrt`. -/
lemma predGesqrt_def {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (Y : Ω → α) (G : Ω → β) :
    predGesqrt p Y G =
      (∃ W U V Z : Ω → Fin (Fintype.card Ω),
        supportCardRV p W ≤ supportCardRV p G ∧
        supportCardRV p U ≤ supportCardRV p G ∧
        supportCardRV p V ≤ supportCardRV p Y ∧
        supportCardRV p Z ≤ supportCardRV p Y ∧
        predUnifEq p Y Z ∧ predUnif p W ∧ mutualInfoBits p W Z = 0 ∧
        predUnifEq p G U ∧ condEntropyBits p U (fun ω ↦ (Z ω, W ω)) = 0 ∧
        condEntropyBits p (fun ω ↦ (Z ω, W ω)) U = 0 ∧
        predUnifEq p Z V ∧ condEntropyBits p U (fun ω ↦ (Z ω, V ω)) = 0) := by
  unfold predGesqrt; rfl

/-- Soundness of $\mathrm{Gesqrt}(Y, G)$ (`Section 5`): `Y` and `G` are uniform,
`card(Y) ∣ card(G)`, and `card(G) ≤ card(Y)^2`. -/
theorem predGesqrt_sound {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {Y : Ω → α} {G : Ω → β} (h : predGesqrt p Y G) :
    IsUniformOnSupport p Y ∧ IsUniformOnSupport p G ∧
    supportCardRV p Y ∣ supportCardRV p G ∧ supportCardRV p G ≤ supportCardRV p Y ^ 2 := by
  rcases h with ⟨W, U, V, Z, _, _, _, _, hYZ, _, hWZ, hGU, hUZW, hZWU, hZV, hUZV⟩
  obtain ⟨hY_unif, _, hcYZ⟩ := predUnifEq_sound hYZ
  obtain ⟨hG_unif, _, hcGU⟩ := predUnifEq_sound hGU
  obtain ⟨_, _, hcZV⟩ := predUnifEq_sound hZV
  have hcUZW := supportCardRV_eq_of_condEntropy_equiv hUZW hZWU
  have hcZW := supportCardRV_prod_of_indep hWZ
  have hcZW_comm : supportCardRV p (fun ω ↦ (Z ω, W ω)) =
      supportCardRV p (fun ω ↦ (W ω, Z ω)) :=
    (supportCardRV_comp_equiv p (fun ω ↦ (Z ω, W ω)) (Equiv.prodComm _ _)).symm
  have hcU_eq : supportCardRV p G = supportCardRV p Y * supportCardRV p W := by
    rw [hcGU, hcUZW, hcZW_comm, hcZW, mul_comm, hcYZ]
  have hcU_le : supportCardRV p U ≤ supportCardRV p (fun ω ↦ (Z ω, V ω)) :=
    supportCardRV_le_of_condEntropyBits_eq_zero hUZV
  have hcZV_le : supportCardRV p (fun ω ↦ (Z ω, V ω)) ≤
      supportCardRV p Z * supportCardRV p V :=
    supportCardRV_prod_le p Z V
  have hle_sq : supportCardRV p G ≤ supportCardRV p Y ^ 2 := by
    rw [hcGU, sq, hcYZ]
    exact hcU_le.trans (by rwa [← hcZV] at hcZV_le)
  exact ⟨hY_unif, hG_unif, ⟨supportCardRV p W, hcU_eq⟩, hle_sq⟩

/-- Cardinality comparison predicate $\mathrm{Le}(Y, Z)$ (`Section 5`): `Y` and `Z` are uniform
with $\mathrm{card}(Y) \le \mathrm{card}(Z)$. -/
def predLe {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) : Prop :=
  ∃ U : Ω → Fin (Fintype.card Ω),
    supportCardRV p U ≤ supportCardRV p Y * supportCardRV p Z ∧
    predProd p (fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ Y else Sum.inr ∘ Z) U ∧
    predGesqrt p Z U

/-- Definitional unfolding of `predLe`. -/
lemma predLe_def {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (Y : Ω → α) (Z : Ω → β) :
    predLe p Y Z =
      (∃ U : Ω → Fin (Fintype.card Ω),
        supportCardRV p U ≤ supportCardRV p Y * supportCardRV p Z ∧
        predProd p (fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ Y else Sum.inr ∘ Z) U ∧
        predGesqrt p Z U) := by
  unfold predLe; rfl

/-- Soundness of $\mathrm{Le}(Y, Z)$ (`Section 5`). -/
theorem predLe_sound {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} (h : predLe p Y Z) :
    IsUniformOnSupport p Y ∧ IsUniformOnSupport p Z ∧ supportCardRV p Y ≤ supportCardRV p Z := by
  rcases h with ⟨U, _, hprod, hge⟩
  obtain ⟨hYZ_unif, _, hcU⟩ := predProd_sound hprod
  obtain ⟨hZ_unif, _, _, hle_sq⟩ := predGesqrt_sound hge
  have hY_unif : IsUniformOnSupport p Y :=
    isUniformOnSupport_of_comp_inj Sum.inl_injective (hYZ_unif ⟨0, by decide⟩)
  have hcY0 : supportCardRV p (Sum.inl ∘ Y : Ω → α ⊕ β) = supportCardRV p Y :=
    supportCardRV_comp_inj p Y Sum.inl_injective
  have hcZ1 : supportCardRV p (Sum.inr ∘ Z : Ω → α ⊕ β) = supportCardRV p Z :=
    supportCardRV_comp_inj p Z Sum.inr_injective
  rw [Fin.prod_univ_two] at hcU
  have h0eq : (if (0 : Fin 2).1 = 0 then Sum.inl ∘ Y else Sum.inr ∘ Z) = Sum.inl ∘ Y := rfl
  have h1eq : (if (1 : Fin 2).1 = 0 then Sum.inl ∘ Y else Sum.inr ∘ Z) = Sum.inr ∘ Z := rfl
  rw [h0eq, h1eq, hcY0, hcZ1] at hcU
  rw [hcU, sq] at hle_sq
  have hz_pos : 0 < supportCardRV p Z := supportCardRV_pos p Z
  exact ⟨hY_unif, hZ_unif, Nat.le_of_mul_le_mul_right hle_sq hz_pos⟩

/-- Witness of rational approximation `log_2(i - 1) < p / q < log_2 i` expressed equivalently in
natural-number arithmetic as `(i - 1)^q < 2^p < i^q` (`Section 5`, line 1213). -/
structure UnifRatParams (i : ℕ) where
  /-- Numerator exponent `p > 0`. -/
  p : ℕ
  /-- Denominator exponent `q > 0`. -/
  q : ℕ
  /-- Positivity of `p`. -/
  hp_pos : 0 < p
  /-- Positivity of `q`. -/
  hq_pos : 0 < q
  /-- Lower rational bound `(i - 1)^q < 2^p`. -/
  lower_lt : (i - 1) ^ q < 2 ^ p
  /-- Upper rational bound `2^p < i^q`. -/
  upper_lt : 2 ^ p < i ^ q

/-- Rational approximation `(1, 2)` for `k = 2` (`1^2 < 2^1 < 2^2`). -/
def unifRat2 : UnifRatParams 2 := ⟨1, 2, by decide, by decide, by decide, by decide⟩

/-- Rational approximation `(3, 2)` for `k = 3` (`2^2 < 2^3 < 3^2`). -/
def unifRat3 : UnifRatParams 3 := ⟨3, 2, by decide, by decide, by decide, by decide⟩

/-- Rational approximation `(5, 3)` for `k = 4` (`3^3 < 2^5 < 4^3`). -/
def unifRat4 : UnifRatParams 4 := ⟨5, 3, by decide, by decide, by decide, by decide⟩

/-- Rational approximation `(9, 4)` for `k = 5` (`4^4 < 2^9 < 5^4`). -/
def unifRat5 : UnifRatParams 5 := ⟨9, 4, by decide, by decide, by decide, by decide⟩

/-- Rational approximation `(114, 17)` for `k = 105` (`104^17 < 2^114 < 105^17`). -/
def unifRat105 : UnifRatParams 105 := ⟨114, 17, by decide, by decide, by norm_num, by norm_num⟩

/-- Rational approximation `(47, 7)` for `k = 106` (`105^7 < 2^47 < 106^7`). -/
def unifRat106 : UnifRatParams 106 := ⟨47, 7, by decide, by decide, by norm_num, by norm_num⟩

/-- Exact constant-cardinality uniformity predicate $\mathrm{Unif}_k(Y)$ relative to a reference
Bernoulli(1/2) variable `B` (`Section 5`, lines 1215–1220). -/
def predUnifK {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (B : Ω → β) (k : ℕ) (rk : UnifRatParams k) (rk1 : UnifRatParams (k + 1))
    (Y : Ω → α) : Prop :=
  ∃ U V₁ V₂ W₁ W₂ : Ω → Fin (Fintype.card Ω),
    supportCardRV p U ≤ 2 ∧
    supportCardRV p V₁ ≤ 2 ^ rk.p ∧
    supportCardRV p V₂ ≤ 2 ^ rk1.p ∧
    supportCardRV p W₁ ≤ supportCardRV p Y ^ rk.q ∧
    supportCardRV p W₂ ≤ supportCardRV p Y ^ rk1.q ∧
    predUnifEq p U B ∧ predUnif p Y ∧
    predPow rk.p p U V₁ ∧ predPow rk.q p Y W₁ ∧ predLe p V₁ W₁ ∧
    predPow rk1.p p U V₂ ∧ predPow rk1.q p Y W₂ ∧ predLe p W₂ V₂

/-- Definitional unfolding of `predUnifK`. -/
lemma predUnifK_def {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (B : Ω → β) (k : ℕ) (rk : UnifRatParams k) (rk1 : UnifRatParams (k + 1))
    (Y : Ω → α) :
    predUnifK p B k rk rk1 Y =
      (∃ U V₁ V₂ W₁ W₂ : Ω → Fin (Fintype.card Ω),
        supportCardRV p U ≤ 2 ∧
        supportCardRV p V₁ ≤ 2 ^ rk.p ∧
        supportCardRV p V₂ ≤ 2 ^ rk1.p ∧
        supportCardRV p W₁ ≤ supportCardRV p Y ^ rk.q ∧
        supportCardRV p W₂ ≤ supportCardRV p Y ^ rk1.q ∧
        predUnifEq p U B ∧ predUnif p Y ∧
        predPow rk.p p U V₁ ∧ predPow rk.q p Y W₁ ∧ predLe p V₁ W₁ ∧
        predPow rk1.p p U V₂ ∧ predPow rk1.q p Y W₂ ∧ predLe p W₂ V₂) := by
  unfold predUnifK; rfl

/-- Soundness of $\mathrm{Unif}_k(Y)$ (`Section 5`, line 1222): assuming `B ~ Bern(1/2)`,
`predUnifK p B k rk rk1 Y` implies `IsUniformOnSupport p Y` and `supportCardRV p Y = k`. -/
theorem predUnifK_sound {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {k : ℕ} {rk : UnifRatParams k} {rk1 : UnifRatParams (k + 1)} {Y : Ω → α}
    (h : predUnifK p B k rk rk1 Y) :
    IsUniformOnSupport p Y ∧ supportCardRV p Y = k := by
  rcases h with ⟨U, V₁, V₂, W₁, W₂, _, _, _, _, _, hUB, hY, hV₁, hW₁, hle₁, hV₂, hW₂, hle₂⟩
  obtain ⟨_, _, hcUB⟩ := predUnifEq_sound hUB
  have hcU : supportCardRV p U = 2 := hcUB.trans hBc
  have hcV₁ : supportCardRV p V₁ = 2 ^ rk.p := by
    have := (predPow_sound rk.hp_pos hV₁).2.2; rwa [hcU] at this
  have hcW₁ : supportCardRV p W₁ = supportCardRV p Y ^ rk.q :=
    (predPow_sound rk.hq_pos hW₁).2.2
  have hcV₂ : supportCardRV p V₂ = 2 ^ rk1.p := by
    have := (predPow_sound rk1.hp_pos hV₂).2.2; rwa [hcU] at this
  have hcW₂ : supportCardRV p W₂ = supportCardRV p Y ^ rk1.q :=
    (predPow_sound rk1.hq_pos hW₂).2.2
  have h1 : 2 ^ rk.p ≤ supportCardRV p Y ^ rk.q := by
    have := (predLe_sound hle₁).2.2; rwa [hcV₁, hcW₁] at this
  have h2 : supportCardRV p Y ^ rk1.q ≤ 2 ^ rk1.p := by
    have := (predLe_sound hle₂).2.2; rwa [hcW₂, hcV₂] at this
  have hlow : (k - 1) ^ rk.q < supportCardRV p Y ^ rk.q := rk.lower_lt.trans_le h1
  have hupp : supportCardRV p Y ^ rk1.q < (k + 1) ^ rk1.q := h2.trans_lt rk1.upper_lt
  have hlt1 : k - 1 < supportCardRV p Y := by
    by_contra hge
    exact absurd ((Nat.pow_le_pow_left (not_lt.mp hge) rk.q).trans_lt hlow) (lt_irrefl _)
  have hlt2 : supportCardRV p Y < k + 1 := by
    by_contra hge
    exact absurd ((Nat.pow_le_pow_left (not_lt.mp hge) rk1.q).trans_lt hupp) (lt_irrefl _)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0
    have := rk.upper_lt
    rw [Nat.zero_pow rk.hq_pos] at this
    omega
  exact ⟨isUniformOnSupport_of_predUnif hY, by omega⟩

/-- Bounded-cardinality uniformity predicate $\mathrm{Unif}'_k(Y)$ (`Section 5`, line 1229):
omits the lower bound `predLe V₁ W₁` so `Y` is uniform with `card(Y) ≤ k`. -/
def predUnifLeK {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (B : Ω → β) (k : ℕ) (rk1 : UnifRatParams (k + 1))
    (Y : Ω → α) : Prop :=
  ∃ U V₂ W₂ : Ω → Fin (Fintype.card Ω),
    supportCardRV p U ≤ 2 ∧
    supportCardRV p V₂ ≤ 2 ^ rk1.p ∧
    supportCardRV p W₂ ≤ supportCardRV p Y ^ rk1.q ∧
    predUnifEq p U B ∧ predUnif p Y ∧
    predPow rk1.p p U V₂ ∧ predPow rk1.q p Y W₂ ∧ predLe p W₂ V₂

/-- Definitional unfolding of `predUnifLeK`. -/
lemma predUnifLeK_def {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (p : PMF Ω) (B : Ω → β) (k : ℕ) (rk1 : UnifRatParams (k + 1))
    (Y : Ω → α) :
    predUnifLeK p B k rk1 Y =
      (∃ U V₂ W₂ : Ω → Fin (Fintype.card Ω),
        supportCardRV p U ≤ 2 ∧
        supportCardRV p V₂ ≤ 2 ^ rk1.p ∧
        supportCardRV p W₂ ≤ supportCardRV p Y ^ rk1.q ∧
        predUnifEq p U B ∧ predUnif p Y ∧
        predPow rk1.p p U V₂ ∧ predPow rk1.q p Y W₂ ∧ predLe p W₂ V₂) := by
  unfold predUnifLeK; rfl

/-- Soundness of $\mathrm{Unif}'_k(Y)$ (`Section 5`, line 1229): `Y` is uniform and
`supportCardRV p Y ≤ k`. -/
theorem predUnifLeK_sound {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {k : ℕ} {rk1 : UnifRatParams (k + 1)} {Y : Ω → α}
    (h : predUnifLeK p B k rk1 Y) :
    IsUniformOnSupport p Y ∧ supportCardRV p Y ≤ k := by
  rcases h with ⟨U, V₂, W₂, _, _, _, hUB, hY, hV₂, hW₂, hle₂⟩
  obtain ⟨_, _, hcUB⟩ := predUnifEq_sound hUB
  have hcU : supportCardRV p U = 2 := hcUB.trans hBc
  have hcV₂ : supportCardRV p V₂ = 2 ^ rk1.p := by
    have := (predPow_sound rk1.hp_pos hV₂).2.2; rwa [hcU] at this
  have hcW₂ : supportCardRV p W₂ = supportCardRV p Y ^ rk1.q :=
    (predPow_sound rk1.hq_pos hW₂).2.2
  have h2 : supportCardRV p Y ^ rk1.q ≤ 2 ^ rk1.p := by
    have := (predLe_sound hle₂).2.2; rwa [hcW₂, hcV₂] at this
  have hupp : supportCardRV p Y ^ rk1.q < (k + 1) ^ rk1.q := h2.trans_lt rk1.upper_lt
  have hlt2 : supportCardRV p Y < k + 1 := by
    by_contra hge
    exact absurd ((Nat.pow_le_pow_left (not_lt.mp hge) rk1.q).trans_lt hupp) (lt_irrefl _)
  exact ⟨isUniformOnSupport_of_predUnif hY, Nat.lt_succ_iff.mp hlt2⟩

end CardArithmetic

/-! ### Section 4: Disjoint Simple Cycles Predicate $\mathrm{Cycs}$ (`Section 4.1`) -/

section CycsPredicate

/-- Characteristic bipartite graph cycle predicate $\mathrm{Cycs}(X_1, X_2)$ (`Section 4.1`,
lines 494–498) parameterized by the Bernoulli(1/2) reference variable `B`. -/
def predCycs {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF Ω) (B : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂) : Prop :=
  ∃ U : Ω → Fin (Fintype.card Ω),
    supportCardRV p U ≤ 2 ∧
    predUnif p X₁ ∧ predUnif p X₂ ∧ predUnifK p B 2 unifRat2 unifRat3 U ∧
    mutualInfoBits p X₁ U = 0 ∧ mutualInfoBits p X₂ U = 0 ∧
    condEntropyBits p X₁ (fun ω ↦ (X₂ ω, U ω)) = 0 ∧
    condEntropyBits p X₂ (fun ω ↦ (X₁ ω, U ω)) = 0 ∧
    condEntropyBits p U (fun ω ↦ (X₁ ω, X₂ ω)) = 0

/-- Definitional unfolding of `predCycs`. -/
lemma predCycs_def {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    (p : PMF Ω) (B : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂) :
    predCycs p B X₁ X₂ =
      (∃ U : Ω → Fin (Fintype.card Ω),
        supportCardRV p U ≤ 2 ∧
        predUnif p X₁ ∧ predUnif p X₂ ∧ predUnifK p B 2 unifRat2 unifRat3 U ∧
        mutualInfoBits p X₁ U = 0 ∧ mutualInfoBits p X₂ U = 0 ∧
        condEntropyBits p X₁ (fun ω ↦ (X₂ ω, U ω)) = 0 ∧
        condEntropyBits p X₂ (fun ω ↦ (X₁ ω, U ω)) = 0 ∧
        condEntropyBits p U (fun ω ↦ (X₁ ω, X₂ ω)) = 0) := by
  unfold predCycs; rfl

/-- Soundness of $\mathrm{Cycs}(X_1, X_2)$ (`Section 4.1`, line 501): `X₁, X₂` are uniform of
equal support cardinality `≥ 2`, and their characteristic bipartite graph decomposes into
2-regular disjoint even cycles captured by deterministic bijective `fwd₂, bwd₂, step, prev` maps
on their supports. -/
theorem predCycs_sound {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} (h : predCycs p B X₁ X₂) :
    IsUniformOnSupport p X₁ ∧ IsUniformOnSupport p X₂ ∧
    supportCardRV p X₁ = supportCardRV p X₂ ∧ 2 ≤ supportCardRV p X₁ ∧
    ∃ (fwd₂ bwd₂ : α₁ → α₂) (fwd₁ bwd₁ : α₂ → α₁),
      (∀ x₁, p.map X₁ x₁ ≠ 0 →
        p.map X₂ (fwd₂ x₁) ≠ 0 ∧ p.map X₂ (bwd₂ x₁) ≠ 0 ∧ fwd₂ x₁ ≠ bwd₂ x₁ ∧
        bwd₁ (fwd₂ x₁) = x₁ ∧ fwd₁ (bwd₂ x₁) = x₁) ∧
      (∀ x₂, p.map X₂ x₂ ≠ 0 →
        p.map X₁ (bwd₁ x₂) ≠ 0 ∧ p.map X₁ (fwd₁ x₂) ≠ 0 ∧ fwd₁ x₂ ≠ bwd₁ x₂ ∧
        fwd₂ (bwd₁ x₂) = x₂ ∧ bwd₂ (fwd₁ x₂) = x₂) ∧
      (∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 ↔
        p.map X₁ x₁ ≠ 0 ∧ (x₂ = fwd₂ x₁ ∨ x₂ = bwd₂ x₁)) := by
  classical
  rcases h with ⟨U, _, hX₁, hX₂, hU, hi1, hi2, hX12U, hX21U, hU12⟩
  have hU1 := isUniformOnSupport_of_predUnif hX₁
  have hU2 := isUniformOnSupport_of_predUnif hX₂
  obtain ⟨_, hcU⟩ := predUnifK_sound hBc hU
  let SU := Finset.univ.filter fun u : Fin (Fintype.card Ω) ↦ p.map U u ≠ 0
  have hSU : SU.card = 2 := by rw [← supportCardRV_eq_card_support p U]; exact hcU
  obtain ⟨u₀, hu₀, u₁, hu₁, hu_ne⟩ := Finset.one_lt_card.1 (by omega : 1 < SU.card)
  have hu₀_nz : p.map U u₀ ≠ 0 := (Finset.mem_filter.1 hu₀).2
  have hu₁_nz : p.map U u₁ ≠ 0 := (Finset.mem_filter.1 hu₁).2
  have hu_mem : ∀ u, p.map U u ≠ 0 → u = u₀ ∨ u = u₁ := by
    intro u hu
    have hpair : ({u₀, u₁} : Finset (Fin (Fintype.card Ω))) = SU :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hu_ne, hSU])
    have hin : u ∈ ({u₀, u₁} : Finset (Fin (Fintype.card Ω))) := by
      rw [hpair]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
    simpa using hin
  obtain ⟨g₁, hg₁⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X₁ (fun ω ↦ (X₂ ω, U ω))).1 hX12U
  obtain ⟨g₂, hg₂⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X₂ (fun ω ↦ (X₁ ω, U ω))).1 hX21U
  obtain ⟨gU, hgU⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U (fun ω ↦ (X₁ ω, X₂ ω))).1 hU12
  let fwd₂ : α₁ → α₂ := fun x₁ ↦ g₂ (x₁, u₀)
  let bwd₂ : α₁ → α₂ := fun x₁ ↦ g₂ (x₁, u₁)
  let fwd₁ : α₂ → α₁ := fun x₂ ↦ g₁ (x₂, u₁)
  let bwd₁ : α₂ → α₁ := fun x₂ ↦ g₁ (x₂, u₀)
  have h1_prop : ∀ x₁, p.map X₁ x₁ ≠ 0 →
      p.map X₂ (fwd₂ x₁) ≠ 0 ∧ p.map X₂ (bwd₂ x₁) ≠ 0 ∧ fwd₂ x₁ ≠ bwd₂ x₁ ∧
      bwd₁ (fwd₂ x₁) = x₁ ∧ fwd₁ (bwd₂ x₁) = x₁ ∧
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, fwd₂ x₁) ≠ 0 ∧
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, bwd₂ x₁) ≠ 0 := by
    intro x₁ hx₁
    have hp0 : p.map (fun ω ↦ (X₁ ω, U ω)) (x₁, u₀) ≠ 0 := by
      rw [(mutualInfoBits_eq_zero_iff p X₁ U).1 hi1 x₁ u₀]; exact mul_ne_zero hx₁ hu₀_nz
    have hp1 : p.map (fun ω ↦ (X₁ ω, U ω)) (x₁, u₁) ≠ 0 := by
      rw [(mutualInfoBits_eq_zero_iff p X₁ U).1 hi1 x₁ u₁]; exact mul_ne_zero hx₁ hu₁_nz
    obtain ⟨ω₀, hω₀, h0eq⟩ := mem_support_of_map_ne_zero hp0
    obtain ⟨ω₁, hω₁, h1eq⟩ := mem_support_of_map_ne_zero hp1
    obtain ⟨rfl, hu0eq⟩ := Prod.mk.inj h0eq
    obtain ⟨hx1eq, hu1eq⟩ := Prod.mk.inj h1eq
    have h2_0 : X₂ ω₀ = fwd₂ (X₁ ω₀) := by dsimp [fwd₂]; rw [← hu0eq]; exact hg₂ ω₀ hω₀
    have h2_1 : X₂ ω₁ = bwd₂ (X₁ ω₀) := by dsimp [bwd₂]; rw [← hx1eq, ← hu1eq]; exact hg₂ ω₁ hω₁
    have h1_0 : bwd₁ (fwd₂ (X₁ ω₀)) = X₁ ω₀ := by
      dsimp [bwd₁]; rw [← h2_0, ← hu0eq]; exact (hg₁ ω₀ hω₀).symm
    have h1_1 : fwd₁ (bwd₂ (X₁ ω₀)) = X₁ ω₀ := by
      dsimp [fwd₁]; rw [← h2_1, ← hu1eq, ← hg₁ ω₁ hω₁, hx1eq]
    have hne : fwd₂ (X₁ ω₀) ≠ bwd₂ (X₁ ω₀) := by
      intro heq
      have hu0 : u₀ = gU (X₁ ω₀, fwd₂ (X₁ ω₀)) := by rw [← hu0eq, ← h2_0]; exact hgU ω₀ hω₀
      have hu1 : u₁ = gU (X₁ ω₀, bwd₂ (X₁ ω₀)) := by
        rw [← hu1eq, hgU ω₁ hω₁, hx1eq, h2_1]
      rw [heq] at hu0; exact hu_ne (hu0.trans hu1.symm)
    have hm0 : p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, fwd₂ (X₁ ω₀)) ≠ 0 := by
      rw [← h2_0]; exact support_map_of_mem_support (fun ω ↦ (X₁ ω, X₂ ω)) hω₀
    have hm1 : p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω₀, bwd₂ (X₁ ω₀)) ≠ 0 := by
      rw [← h2_1, ← hx1eq]; exact support_map_of_mem_support (fun ω ↦ (X₁ ω, X₂ ω)) hω₁
    exact ⟨h2_0 ▸ support_map_of_mem_support X₂ hω₀, h2_1 ▸ support_map_of_mem_support X₂ hω₁,
      hne, h1_0, h1_1, hm0, hm1⟩
  have h2_prop : ∀ x₂, p.map X₂ x₂ ≠ 0 →
      p.map X₁ (bwd₁ x₂) ≠ 0 ∧ p.map X₁ (fwd₁ x₂) ≠ 0 ∧ fwd₁ x₂ ≠ bwd₁ x₂ ∧
      fwd₂ (bwd₁ x₂) = x₂ ∧ bwd₂ (fwd₁ x₂) = x₂ := by
    intro x₂ hx₂
    have hp0 : p.map (fun ω ↦ (X₂ ω, U ω)) (x₂, u₀) ≠ 0 := by
      rw [(mutualInfoBits_eq_zero_iff p X₂ U).1 hi2 x₂ u₀]; exact mul_ne_zero hx₂ hu₀_nz
    have hp1 : p.map (fun ω ↦ (X₂ ω, U ω)) (x₂, u₁) ≠ 0 := by
      rw [(mutualInfoBits_eq_zero_iff p X₂ U).1 hi2 x₂ u₁]; exact mul_ne_zero hx₂ hu₁_nz
    obtain ⟨ω₀, hω₀, h0eq⟩ := mem_support_of_map_ne_zero hp0
    obtain ⟨ω₁, hω₁, h1eq⟩ := mem_support_of_map_ne_zero hp1
    obtain ⟨rfl, hu0eq⟩ := Prod.mk.inj h0eq
    obtain ⟨hx2eq, hu1eq⟩ := Prod.mk.inj h1eq
    have h1_0 : X₁ ω₀ = bwd₁ (X₂ ω₀) := by dsimp [bwd₁]; rw [← hu0eq]; exact hg₁ ω₀ hω₀
    have h1_1 : X₁ ω₁ = fwd₁ (X₂ ω₀) := by dsimp [fwd₁]; rw [← hx2eq, ← hu1eq]; exact hg₁ ω₁ hω₁
    have h2_0 : fwd₂ (bwd₁ (X₂ ω₀)) = X₂ ω₀ := by
      dsimp [fwd₂]; rw [← h1_0, ← hu0eq]; exact (hg₂ ω₀ hω₀).symm
    have h2_1 : bwd₂ (fwd₁ (X₂ ω₀)) = X₂ ω₀ := by
      dsimp [bwd₂]; rw [← h1_1, ← hu1eq, ← hg₂ ω₁ hω₁, hx2eq]
    have hne : fwd₁ (X₂ ω₀) ≠ bwd₁ (X₂ ω₀) := by
      intro heq
      have hu0 : u₀ = gU (bwd₁ (X₂ ω₀), X₂ ω₀) := by rw [← hu0eq, ← h1_0]; exact hgU ω₀ hω₀
      have hu1 : u₁ = gU (fwd₁ (X₂ ω₀), X₂ ω₀) := by
        rw [← hu1eq, hgU ω₁ hω₁, hx2eq, h1_1]
      rw [heq] at hu1; exact hu_ne (hu0.trans hu1.symm)
    exact ⟨h1_0 ▸ support_map_of_mem_support X₁ hω₀, h1_1 ▸ support_map_of_mem_support X₁ hω₁,
      hne, h2_0, h2_1⟩
  have hcard_eq : supportCardRV p X₁ = supportCardRV p X₂ := by
    rw [supportCardRV_eq_card_support, supportCardRV_eq_card_support]
    refine Finset.card_bij (fun x₁ _ ↦ fwd₂ x₁) (fun x₁ hx₁ ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun x₂ hx₂ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ ⊢
      exact (h1_prop x₁ hx₁).1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [← (h1_prop a ha).2.2.2.1, ← (h1_prop b hb).2.2.2.1, heq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
      exact ⟨bwd₁ x₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h2_prop x₂ hx₂).1⟩,
        (h2_prop x₂ hx₂).2.2.2.1⟩
  have hge2 : 2 ≤ supportCardRV p X₁ := by
    obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
    let x₁ := X₁ ω₀
    have hx₁ : p.map X₁ x₁ ≠ 0 := support_map_of_mem_support X₁ hω₀
    let x₁' := fwd₁ (fwd₂ x₁)
    have h2fwd := (h1_prop x₁ hx₁).1
    have hx₁' : p.map X₁ x₁' ≠ 0 := (h2_prop (fwd₂ x₁) h2fwd).2.1
    have hne : x₁' ≠ x₁ :=
      ne_of_ne_of_eq (h2_prop (fwd₂ x₁) h2fwd).2.2.1 (h1_prop x₁ hx₁).2.2.2.1
    rw [supportCardRV_eq_card_support]
    have hsub : ({x₁, x₁'} : Finset α₁) ⊆ Finset.univ.filter fun x ↦ p.map X₁ x ≠ 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({x₁, x₁'} : Finset α₁).card := (Finset.card_pair hne.symm).symm
      _ ≤ (Finset.univ.filter fun x ↦ p.map X₁ x ≠ 0).card := Finset.card_le_card hsub
  refine ⟨hU1, hU2, hcard_eq, hge2, fwd₂, bwd₂, fwd₁, bwd₁,
    fun x₁ hx₁ ↦ let p1 := h1_prop x₁ hx₁; ⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2.1, p1.2.2.2.2.1⟩,
    h2_prop, fun x₁ x₂ ↦ ⟨fun h12 ↦ ?_, fun ⟨hx₁, hcase⟩ ↦ ?_⟩⟩
  · obtain ⟨ω, hω, hωeq⟩ := mem_support_of_map_ne_zero h12
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hωeq
    refine ⟨support_map_of_mem_support X₁ hω, ?_⟩
    rcases hu_mem (U ω) (support_map_of_mem_support U hω) with hU0 | hU1
    · left; dsimp [fwd₂]; rw [← hU0]; exact hg₂ ω hω
    · right; dsimp [bwd₂]; rw [← hU1]; exact hg₂ ω hω
  · rcases hcase with rfl | rfl
    · exact (h1_prop x₁ hx₁).2.2.2.2.2.1
    · exact (h1_prop x₁ hx₁).2.2.2.2.2.2

end CycsPredicate

end Papers.arxiv_2408_02550
