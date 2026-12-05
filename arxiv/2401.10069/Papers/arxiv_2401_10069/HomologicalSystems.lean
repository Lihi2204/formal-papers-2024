module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, Luis Fernando
   Tzec Poot, "A second note on homological systems", arXiv:2401.10069,
   https://arxiv.org/abs/2401.10069. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.LocalRing.Basic
public import Papers.arxiv_2401_10069.Preorders

/-!
# Homological Systems and Total-Order Reformulation

Formalization of the b-homological system definition, its Noetherian constructor, and Remark
`\ref{alternativa}` from Section 2 of *A second note on homological systems* (`arXiv:2401.10069v1`):

* `HomologicalSystem` (axioms HS1–HS4, incorporating the sharp finite-presentation condition
  `Module.FinitePresentation R (Δ ω)` in HS2 required for direct-sum commutation of `Ext¹`
  over general rings);
* `HomologicalSystem.ofNoetherian`: constructor over left Noetherian rings where finite generation
  implies finite presentation;
* Equivalence with the total-order reformulation HS3'/HS4' (Remark `\ref{alternativa}`).

## Main declarations

* `Papers.«arxiv-2401.10069».HomologicalSystem`: structure bundling `(Δ; Ω, ≤)` satisfying HS1–HS4.
* `Papers.«arxiv-2401.10069».HomologicalSystem.ofNoetherian`: Noetherian finite-generation
  constructor.
* `Papers.«arxiv-2401.10069».HomologicalSystem.hom_eq_zero_of_not_le`,
  `Papers.«arxiv-2401.10069».HomologicalSystem.ext_eq_zero_of_not_lt`,
  `Papers.«arxiv-2401.10069».HomologicalSystem.hom_eq_zero_of_lt`,
  `Papers.«arxiv-2401.10069».HomologicalSystem.ext_eq_zero_of_le`,
  `Papers.«arxiv-2401.10069».homologicalSystem_iff_linearExtension`: equivalence with HS3'/HS4'.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Definition (b-homological system HS1–HS4): `HomologicalSystem`.
  - Remark `\ref{alternativa}`: `HomologicalSystem.hom_eq_zero_of_lt`,
    `HomologicalSystem.ext_eq_zero_of_le`, `homologicalSystem_iff_linearExtension`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10069

open CategoryTheory CategoryTheory.Abelian

universe u v w

/-- A b-homological system `(Δ; Ω, ≤)` of left `R`-modules in universe `v`, satisfying HS1–HS4
with the sharp finite-presentation condition in HS2. -/
structure HomologicalSystem (R : Type u) [Ring R] [Small.{v} R] (Ω : Type w)
    [Preorder Ω] where
  /-- The family of modules `{Δ ω | ω : Ω}`. -/
  Δ : Ω → Type v
  [addCommGroup : ∀ ω, AddCommGroup (Δ ω)]
  [module : ∀ ω, Module R (Δ ω)]
  /-- Each `Δ ω` is finitely presented (in particular finitely generated). -/
  [finitePresentation : ∀ ω, Module.FinitePresentation R (Δ ω)]
  /-- Each `Δ ω` has a local endomorphism ring. -/
  [localEnd : ∀ ω, IsLocalRing (Module.End R (Δ ω))]
  /-- Distinct indices carry non-isomorphic modules. -/
  noniso_of_ne : ∀ {ω ω' : Ω}, ω ≠ ω' → IsEmpty (Δ ω ≃ₗ[R] Δ ω')
  /-- HS3: `Hom_R(Δ ω, Δ ω') ≠ 0 → ω ≤ ω'`. -/
  hom_nonzero_le : ∀ {ω ω' : Ω}, Nontrivial (Δ ω →ₗ[R] Δ ω') → ω ≤ ω'
  /-- HS4: `Ext¹_R(Δ ω, Δ ω') ≠ 0 → ω ≤ ω' ∧ ¬ (ω' ≤ ω)`. -/
  ext_nonzero_lt :
    ∀ {ω ω' : Ω},
      Nontrivial (Ext.{v} (ModuleCat.of R (Δ ω)) (ModuleCat.of R (Δ ω')) 1) →
        ω ≤ ω' ∧ ¬ (ω' ≤ ω)

attribute [scoped instance] HomologicalSystem.addCommGroup HomologicalSystem.module
  HomologicalSystem.finitePresentation HomologicalSystem.localEnd

section HomologicalSystemAPI

variable {R : Type u} [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]

/-- Over a left Noetherian ring, finite generation of each `Δ ω` suffices to build a
`HomologicalSystem`. -/
def HomologicalSystem.ofNoetherian [IsNoetherianRing R]
    (Δ : Ω → Type v) [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)]
    [∀ ω, Module.Finite R (Δ ω)] [∀ ω, IsLocalRing (Module.End R (Δ ω))]
    (hnoniso : ∀ {ω ω' : Ω}, ω ≠ ω' → IsEmpty (Δ ω ≃ₗ[R] Δ ω'))
    (hhom : ∀ {ω ω' : Ω}, Nontrivial (Δ ω →ₗ[R] Δ ω') → ω ≤ ω')
    (hext : ∀ {ω ω' : Ω},
      Nontrivial (Ext.{v} (ModuleCat.of R (Δ ω)) (ModuleCat.of R (Δ ω')) 1) →
        ω ≤ ω' ∧ ¬ (ω' ≤ ω)) :
    HomologicalSystem.{u, v, w} R Ω where
  Δ := Δ
  finitePresentation ω := Module.finitePresentation_of_finite R (Δ ω)
  noniso_of_ne := hnoniso
  hom_nonzero_le := hhom
  ext_nonzero_lt := hext

lemma HomologicalSystem.hom_eq_zero_of_not_le (H : HomologicalSystem.{u, v, w} R Ω)
    {ω ω' : Ω} (h : ¬ (ω ≤ ω')) (f : H.Δ ω →ₗ[R] H.Δ ω') : f = 0 := by
  by_contra hne
  exact h (H.hom_nonzero_le ⟨⟨f, 0, hne⟩⟩)

lemma HomologicalSystem.ext_eq_zero_of_not_lt (H : HomologicalSystem.{u, v, w} R Ω)
    {ω ω' : Ω} (h : ¬ (ω ≤ ω' ∧ ¬ (ω' ≤ ω)))
    (e : Ext.{v} (ModuleCat.of R (H.Δ ω)) (ModuleCat.of R (H.Δ ω')) 1) : e = 0 := by
  by_contra hne
  exact h (H.ext_nonzero_lt ⟨⟨e, 0, hne⟩⟩)

/-- For any linear extension `r` of the induced partial order on `Ω / ~`, `π ω' ≺ π ω` implies
`Hom_R(Δ ω, Δ ω') = 0`. -/
theorem HomologicalSystem.hom_eq_zero_of_lt (H : HomologicalSystem.{u, v, w} R Ω)
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    {ω ω' : Ω}
    (hlt : r (toAntisymmetrization (· ≤ ·) ω') (toAntisymmetrization (· ≤ ·) ω) ∧
      ¬ r (toAntisymmetrization (· ≤ ·) ω) (toAntisymmetrization (· ≤ ·) ω'))
    (f : H.Δ ω →ₗ[R] H.Δ ω') : f = 0 := by
  refine H.hom_eq_zero_of_not_le ?_ f
  intro hle
  exact hlt.2 (hr_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr hle))

/-- For any linear extension `r` of the induced partial order on `Ω / ~`, `π ω' ⪯ π ω` implies
`Ext¹_R(Δ ω, Δ ω') = 0`. -/
theorem HomologicalSystem.ext_eq_zero_of_le (H : HomologicalSystem.{u, v, w} R Ω)
    {r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop}
    (hr_lin : IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r)
    (hr_ext : ∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b)
    {ω ω' : Ω}
    (hle : r (toAntisymmetrization (· ≤ ·) ω') (toAntisymmetrization (· ≤ ·) ω))
    (e : Ext.{v} (ModuleCat.of R (H.Δ ω)) (ModuleCat.of R (H.Δ ω')) 1) : e = 0 := by
  refine H.ext_eq_zero_of_not_lt ?_ e
  rintro ⟨h1, h2⟩
  have h1' := hr_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h1)
  have heq : toAntisymmetrization (· ≤ ·) ω = toAntisymmetrization (· ≤ ·) ω' :=
    hr_lin.antisymm _ _ h1' hle
  exact h2 (toAntisymmetrization_le_toAntisymmetrization_iff.mp heq.symm.le)

/-- Quantifying over all linear extensions `r` of the induced partial order on `Ω / ~`
characterizes the Hom and Ext¹ monotonicity axioms HS3 and HS4. -/
theorem homologicalSystem_iff_linearExtension
    (Δ : Ω → Type v) [∀ ω, AddCommGroup (Δ ω)] [∀ ω, Module R (Δ ω)] :
    ((∀ {ω ω' : Ω}, Nontrivial (Δ ω →ₗ[R] Δ ω') → ω ≤ ω') ∧
      (∀ {ω ω' : Ω},
        Nontrivial (Ext.{v} (ModuleCat.of R (Δ ω)) (ModuleCat.of R (Δ ω')) 1) →
          ω ≤ ω' ∧ ¬ (ω' ≤ ω))) ↔
    ∀ (r : Antisymmetrization Ω (· ≤ ·) → Antisymmetrization Ω (· ≤ ·) → Prop),
      IsLinearOrder (Antisymmetrization Ω (· ≤ ·)) r →
      (∀ a b : Antisymmetrization Ω (· ≤ ·), a ≤ b → r a b) →
      ((∀ {ω ω' : Ω}, Nontrivial (Δ ω →ₗ[R] Δ ω') →
        r (toAntisymmetrization (· ≤ ·) ω) (toAntisymmetrization (· ≤ ·) ω')) ∧
      (∀ {ω ω' : Ω},
        Nontrivial (Ext.{v} (ModuleCat.of R (Δ ω)) (ModuleCat.of R (Δ ω')) 1) →
          r (toAntisymmetrization (· ≤ ·) ω) (toAntisymmetrization (· ≤ ·) ω') ∧
          ¬ r (toAntisymmetrization (· ≤ ·) ω') (toAntisymmetrization (· ≤ ·) ω))) := by
  constructor
  · rintro ⟨hhom, hext⟩ r hr_lin hr_ext
    refine ⟨fun {ω ω'} h ↦ hr_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr
      (hhom h)), fun {ω ω'} h ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hext h
    refine ⟨hr_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h1), fun hrev ↦ ?_⟩
    have heq := hr_lin.antisymm _ _
      (hr_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h1)) hrev
    exact h2 (toAntisymmetrization_le_toAntisymmetrization_iff.mp heq.symm.le)
  · intro h
    constructor
    · intro ω ω' hhom
      by_contra hnot
      by_cases hrev : ω' ≤ ω
      · obtain ⟨r, hr_lin, hr_ext⟩ := exists_linearOrder_extension (C := Ω)
        have hlt : toAntisymmetrization (· ≤ ·) ω' ≤ toAntisymmetrization (· ≤ ·) ω :=
          toAntisymmetrization_le_toAntisymmetrization_iff.mpr hrev
        have hrω : r (toAntisymmetrization (· ≤ ·) ω') (toAntisymmetrization (· ≤ ·) ω) :=
          hr_ext _ _ hlt
        have hr_hom := (h r hr_lin hr_ext).1 hhom
        have heq := hr_lin.antisymm _ _ hr_hom hrω
        exact hnot (toAntisymmetrization_le_toAntisymmetrization_iff.mp heq.le)
      · obtain ⟨_, ⟨r₂, hr₂_lin, hr₂_ext, hr₂_pair⟩⟩ :=
          exists_linearOrder_extension_with_pair (C := Ω)
            (fun hle ↦ hnot (toAntisymmetrization_le_toAntisymmetrization_iff.mp hle))
            (fun hle ↦ hrev (toAntisymmetrization_le_toAntisymmetrization_iff.mp hle))
        have hr_hom := (h r₂ hr₂_lin hr₂_ext).1 hhom
        have heq := hr₂_lin.antisymm _ _ hr_hom hr₂_pair
        exact hnot (toAntisymmetrization_le_toAntisymmetrization_iff.mp heq.le)
    · intro ω ω' hext
      obtain ⟨r₀, hr₀_lin, hr₀_ext⟩ := exists_linearOrder_extension (C := Ω)
      have hr₀ := (h r₀ hr₀_lin hr₀_ext).2 hext
      by_contra hnot
      have hcases : ¬ (ω ≤ ω') ∨ (ω' ≤ ω) := by tauto
      rcases hcases with h1 | h2
      · by_cases hrev : ω' ≤ ω
        · have hle := hr₀_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr hrev)
          exact hr₀.2 hle
        · obtain ⟨_, ⟨r₂, hr₂_lin, hr₂_ext, hr₂_pair⟩⟩ :=
            exists_linearOrder_extension_with_pair (C := Ω)
              (fun hle ↦ h1 (toAntisymmetrization_le_toAntisymmetrization_iff.mp hle))
              (fun hle ↦ hrev (toAntisymmetrization_le_toAntisymmetrization_iff.mp hle))
          have hr₂ := (h r₂ hr₂_lin hr₂_ext).2 hext
          have heq := hr₂_lin.antisymm _ _ hr₂.1 hr₂_pair
          exact hr₂.2 (heq ▸ hr₂_lin.refl _)
      · exact hr₀.2 (hr₀_ext _ _ (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h2))

end HomologicalSystemAPI

end Papers.arxiv_2401_10069
