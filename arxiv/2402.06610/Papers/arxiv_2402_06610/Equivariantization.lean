module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Set.Basic

import Mathlib.Logic.Function.Basic

/-!
# Equivariantization of Group Actions

Formalization of the abstract group-action, invariance, equivariance, and equivariantization
machinery from Sections 2 (`def-act`, `def-orb`, `def-inv`, `def-eqv`) and 3.2 (`subs-equiv`)
of Hong and Kogan (`arXiv:2402.06610v2`).

## Main declarations

- `IsGroupAction`, `IsFreeAction`: group action and freeness predicates (`def-act`).
- `orbit`: the orbit of a point under a group action (`def-orb`).
- `IsInvariant`, `IsEquivariant`: invariance and equivariance of maps (`def-inv`, `def-eqv`).
- `IsEquivSection`, `canonMap`, `canonSet`: equivariant section, canonical map, and canonical set
  (`def-sect`).
- `exists_equivSection_iff_isFreeAction`: existence of an equivariant section iff freeness
  (`lem-free`).
- `canonMap_invariant`, `canonMap_idem`, `mem_canonSet_iff_section_eq_one`: properties of the
  canonical map and canonical set (`lem-pi`).
- `equivariantize`, `equivariantize_isEquivariant`, `equivariantize_unique`: unique
  equivariantization extending from the canonical set (`prop-eqv-map`, `cor-eqv`).
- `prod_isEquivSection_iff`, `canonMap_comm_of_invariant`, `twist_isEquivSection`,
  `inductive_isEquivSection`, `inductive_canonMap_eq`, `inductive_canonSet_eq`:
  direct-product equivariantization and inductive twisting (`lem-direct1`, `lem-direct2`,
  `lem-twist`, `prop-G1G2`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), `\label{def-act}`,
`\label{def-orb}`, `\label{def-inv}`, `\label{def-eqv}`, `\label{def-sect}`, `\label{lem-free}`,
`\label{lem-pi}`, `\label{prop-eqv-map}`, `\label{cor-eqv}`, `\label{lem-direct1}`,
`\label{lem-direct2}`, `\label{lem-twist}`, `\label{prop-G1G2}`.

-/

public section

namespace Papers.arxiv_2402_06610

section Actions

section Unbundled

variable {G Z Y : Type*}

/-- The orbit of `z : Z` under the action `α : G → Z → Z`. -/
def orbit (α : G → Z → Z) (z : Z) : Set Z :=
  { w : Z | ∃ g : G, α g z = w }

@[simp]
lemma mem_orbit_iff {α : G → Z → Z} {z w : Z} :
    w ∈ orbit α z ↔ ∃ g : G, α g z = w :=
  Iff.rfl

/-- A map `f : Z → Y` is invariant under `α` if `f (α g z) = f z` for all `g, z`. -/
def IsInvariant (α : G → Z → Z) (f : Z → Y) : Prop :=
  ∀ g z, f (α g z) = f z

theorem isInvariant_def (α : G → Z → Z) (f : Z → Y) :
    IsInvariant α f ↔ ∀ g z, f (α g z) = f z :=
  Iff.rfl

/-- A map `f : Z → Y` is equivariant with respect to `α` and `β` if
`f (α g z) = β g (f z)` for all `g, z`. -/
def IsEquivariant (α : G → Z → Z) (β : G → Y → Y) (f : Z → Y) : Prop :=
  ∀ g z, f (α g z) = β g (f z)

theorem isEquivariant_def (α : G → Z → Z) (β : G → Y → Y) (f : Z → Y) :
    IsEquivariant α β f ↔ ∀ g z, f (α g z) = β g (f z) :=
  Iff.rfl

end Unbundled

section ActionCore

variable {G Z Y : Type*} [Group G]

/-- An action of a group `G` on a set `Z` satisfies associativity and identity axioms. -/
def IsGroupAction (α : G → Z → Z) : Prop :=
  (∀ g₁ g₂ z, α (g₁ * g₂) z = α g₁ (α g₂ z)) ∧ (∀ z, α 1 z = z)

theorem isGroupAction_def (α : G → Z → Z) :
    IsGroupAction α ↔ (∀ g₁ g₂ z, α (g₁ * g₂) z = α g₁ (α g₂ z)) ∧ (∀ z, α 1 z = z) :=
  Iff.rfl

lemma IsGroupAction.mul {α : G → Z → Z} (hα : IsGroupAction α) (g₁ g₂ : G) (z : Z) :
    α (g₁ * g₂) z = α g₁ (α g₂ z) :=
  hα.1 g₁ g₂ z

lemma IsGroupAction.one {α : G → Z → Z} (hα : IsGroupAction α) (z : Z) :
    α 1 z = z :=
  hα.2 z

lemma IsGroupAction.inv_mul_cancel {α : G → Z → Z} (hα : IsGroupAction α) (g : G) (z : Z) :
    α g⁻¹ (α g z) = z := by
  rw [← hα.mul, _root_.inv_mul_cancel, hα.one]

lemma IsGroupAction.mul_inv_cancel {α : G → Z → Z} (hα : IsGroupAction α) (g : G) (z : Z) :
    α g (α g⁻¹ z) = z := by
  rw [← hα.mul, _root_.mul_inv_cancel, hα.one]

end ActionCore

/-- Left multiplication action of a group `G` on itself. -/
def selfAction (G : Type*) [Group G] (g₁ g₂ : G) : G := g₁ * g₂

@[simp]
lemma selfAction_apply (G : Type*) [Group G] (g₁ g₂ : G) :
    selfAction G g₁ g₂ = g₁ * g₂ := by
  unfold selfAction
  rfl

/-- Left multiplication of `G` on itself is a group action. -/
theorem isGroupAction_self (G : Type*) [Group G] : IsGroupAction (selfAction G) :=
  ⟨fun g₁ g₂ g₃ ↦ by simp only [selfAction_apply, mul_assoc],
    fun g ↦ by simp only [selfAction_apply, one_mul]⟩

variable {G Z Y : Type*} [Group G]

/-- An action `α` is free if `α g z = z ↔ g = 1` for all `g` and `z`. -/
def IsFreeAction (α : G → Z → Z) : Prop :=
  ∀ z g, α g z = z ↔ g = 1

theorem isFreeAction_def (α : G → Z → Z) :
    IsFreeAction α ↔ ∀ z g, α g z = z ↔ g = 1 :=
  Iff.rfl

/-- A map `ρ : Z → G` is a `G`-equivariant section for `α` if `ρ (α g z) = g * ρ z`. -/
def IsEquivSection (α : G → Z → Z) (ρ : Z → G) : Prop :=
  ∀ g z, ρ (α g z) = g * ρ z

theorem isEquivSection_def (α : G → Z → Z) (ρ : Z → G) :
    IsEquivSection α ρ ↔ ∀ g z, ρ (α g z) = g * ρ z :=
  Iff.rfl

theorem isEquivSection_iff_isEquivariant (α : G → Z → Z) (ρ : Z → G) :
    IsEquivSection α ρ ↔ IsEquivariant α (selfAction G) ρ := by
  simp only [isEquivSection_def, isEquivariant_def, selfAction_apply]

/-- The `ρ`-canonical map `π(z) = (ρ z)⁻¹ · z`. -/
def canonMap (α : G → Z → Z) (ρ : Z → G) (z : Z) : Z :=
  α (ρ z)⁻¹ z

@[simp]
lemma canonMap_apply (α : G → Z → Z) (ρ : Z → G) (z : Z) :
    canonMap α ρ z = α (ρ z)⁻¹ z := by
  unfold canonMap
  rfl

/-- The `ρ`-canonical set `K = Set.range (canonMap α ρ)`. -/
def canonSet (α : G → Z → Z) (ρ : Z → G) : Set Z :=
  Set.range (canonMap α ρ)

@[simp]
lemma mem_canonSet_iff (α : G → Z → Z) (ρ : Z → G) (w : Z) :
    w ∈ canonSet α ρ ↔ ∃ z, canonMap α ρ z = w :=
  Iff.rfl

/-- For a group action `α`, a `G`-equivariant section exists if and only if `α` is free. -/
theorem exists_equivSection_iff_isFreeAction {α : G → Z → Z} (hα : IsGroupAction α) :
    (∃ ρ : Z → G, IsEquivSection α ρ) ↔ IsFreeAction α := by
  classical
  constructor
  · rintro ⟨ρ, hρ⟩ z g
    constructor
    · intro hgz
      have h := congrArg ρ hgz
      rw [hρ g z] at h
      exact mul_eq_right.mp h
    · intro hg
      subst hg
      exact hα.one z
  · intro hfree
    let orbKey : Z → Z := fun z ↦
      Classical.choose (show ∃ w, orbit α w = orbit α z from ⟨z, rfl⟩)
    have horbKey : ∀ z, orbit α (orbKey z) = orbit α z :=
      fun z ↦ Classical.choose_spec (show ∃ w, orbit α w = orbit α z from ⟨z, rfl⟩)
    let π : Z → Z := fun z ↦ orbKey z
    have hπ_orb : ∀ z, π z ∈ orbit α z := by
      intro z
      have h1 : orbKey z ∈ orbit α (orbKey z) := ⟨1, hα.one _⟩
      rwa [horbKey z] at h1
    have hπ_inv : ∀ g z, π (α g z) = π z := by
      intro g z
      have horb_eq : orbit α (α g z) = orbit α z := by
        ext w
        simp only [mem_orbit_iff]
        constructor
        · rintro ⟨h, hh⟩
          exact ⟨h * g, by rw [hα.mul, hh]⟩
        · rintro ⟨h, hh⟩
          exact ⟨h * g⁻¹, by rw [hα.mul, hα.inv_mul_cancel, hh]⟩
      simp only [π, orbKey, horb_eq]
    have hρ_ex : ∀ z, ∃ g : G, α g (π z) = z := by
      intro z
      rcases hπ_orb z with ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hg, hα.inv_mul_cancel]
    let ρ : Z → G := fun z ↦ Classical.choose (hρ_ex z)
    have hρ_spec : ∀ z, α (ρ z) (π z) = z := fun z ↦ Classical.choose_spec (hρ_ex z)
    refine ⟨ρ, fun g z ↦ ?_⟩
    have h1 : α (ρ (α g z)) (π (α g z)) = α g z := hρ_spec (α g z)
    rw [hπ_inv g z] at h1
    have h2 : α g (α (ρ z) (π z)) = α g z := by rw [hρ_spec z]
    rw [← hα.mul] at h2
    have h3 : α ((g * ρ z)⁻¹ * ρ (α g z)) (π z) = π z := by
      rw [hα.mul, h1, ← h2, hα.inv_mul_cancel]
    have h4 : (g * ρ z)⁻¹ * ρ (α g z) = 1 := (hfree (π z) _).mp h3
    exact (inv_mul_eq_one.mp h4).symm

/-- The canonical map `π` is `G`-invariant. -/
theorem canonMap_invariant {α : G → Z → Z} (hα : IsGroupAction α) {ρ : Z → G}
    (hρ : IsEquivSection α ρ) :
    IsInvariant α (canonMap α ρ) := by
  intro g z
  simp only [canonMap_apply]
  rw [hρ g z, mul_inv_rev, hα.mul, hα.inv_mul_cancel]

/-- The canonical map `π` is idempotent (`π ∘ π = π`). -/
theorem canonMap_idem {α : G → Z → Z} (hα : IsGroupAction α) {ρ : Z → G}
    (hρ : IsEquivSection α ρ) (z : Z) :
    canonMap α ρ (canonMap α ρ z) = canonMap α ρ z := by
  conv_lhs => rw [canonMap_apply]
  exact canonMap_invariant hα hρ (ρ z)⁻¹ z

/-- `canonMap α ρ z` lies in `canonSet α ρ ∩ orbit α z`. -/
theorem canonMap_mem_canonSet_inter_orbit {α : G → Z → Z} {ρ : Z → G} (z : Z) :
    canonMap α ρ z ∈ canonSet α ρ ∩ orbit α z :=
  ⟨⟨z, rfl⟩, ⟨(ρ z)⁻¹, (canonMap_apply α ρ z).symm⟩⟩

/-- For `w ∈ canonSet α ρ`, `canonMap α ρ w = w`. -/
theorem canonMap_eq_self_of_mem {α : G → Z → Z} (hα : IsGroupAction α)
    {ρ : Z → G} (hρ : IsEquivSection α ρ) {w : Z} (hw : w ∈ canonSet α ρ) :
    canonMap α ρ w = w := by
  rcases hw with ⟨z, rfl⟩
  exact canonMap_idem hα hρ z

/-- Every point `w ∈ canonSet α ρ ∩ orbit α z` equals `canonMap α ρ z`. -/
theorem eq_canonMap_of_mem_canonSet_inter_orbit {α : G → Z → Z} (hα : IsGroupAction α)
    {ρ : Z → G} (hρ : IsEquivSection α ρ) {z w : Z}
    (hwK : w ∈ canonSet α ρ) (hwO : w ∈ orbit α z) :
    w = canonMap α ρ z := by
  have hself := canonMap_eq_self_of_mem hα hρ hwK
  rcases hwO with ⟨g, rfl⟩
  rw [← hself, canonMap_invariant hα hρ]

/-- `ρ z = 1` if and only if `z ∈ canonSet α ρ`. -/
theorem section_eq_one_iff_mem_canonSet {α : G → Z → Z} (hα : IsGroupAction α)
    {ρ : Z → G} (hρ : IsEquivSection α ρ) (z : Z) :
    ρ z = 1 ↔ z ∈ canonSet α ρ := by
  have hfree : IsFreeAction α :=
    (exists_equivSection_iff_isFreeAction hα).mp ⟨ρ, hρ⟩
  constructor
  · intro hz
    refine ⟨z, ?_⟩
    rw [canonMap_apply, hz, inv_one, hα.one]
  · rintro ⟨z₀, hz₀⟩
    have hfix : canonMap α ρ z = z := by
      rw [← hz₀]
      exact canonMap_idem hα hρ z₀
    rw [canonMap_apply] at hfix
    have hinv : (ρ z)⁻¹ = 1 := (hfree z (ρ z)⁻¹).mp hfix
    exact inv_eq_one.mp hinv

/-- Equivariantization of `f : Z → Y` along section `ρ` and action `β` on `Y`. -/
def equivariantize (α : G → Z → Z) (β : G → Y → Y) (ρ : Z → G) (f : Z → Y) (z : Z) : Y :=
  β (ρ z) (f (canonMap α ρ z))

@[simp]
lemma equivariantize_apply (α : G → Z → Z) (β : G → Y → Y) (ρ : Z → G) (f : Z → Y) (z : Z) :
    equivariantize α β ρ f z = β (ρ z) (f (canonMap α ρ z)) := by
  unfold equivariantize
  rfl

/-- The equivariantized map `equivariantize α β ρ f` is `G`-equivariant. -/
theorem equivariantize_isEquivariant {α : G → Z → Z} {β : G → Y → Y}
    (hα : IsGroupAction α) (hβ : IsGroupAction β) {ρ : Z → G} (hρ : IsEquivSection α ρ)
    (f : Z → Y) :
    IsEquivariant α β (equivariantize α β ρ f) := by
  intro g z
  simp only [equivariantize_apply]
  rw [hρ g z, canonMap_invariant hα hρ g z, hβ.mul]

/-- The equivariantized map agrees with `f` on `canonSet α ρ`. -/
theorem equivariantize_eq_on_canonSet {α : G → Z → Z} {β : G → Y → Y}
    (hα : IsGroupAction α) (hβ : IsGroupAction β) {ρ : Z → G} (hρ : IsEquivSection α ρ)
    (f : Z → Y) {w : Z} (hw : w ∈ canonSet α ρ) :
    equivariantize α β ρ f w = f w := by
  simp only [equivariantize_apply]
  rw [(section_eq_one_iff_mem_canonSet hα hρ w).mpr hw, hβ.one,
    canonMap_eq_self_of_mem hα hρ hw]

/-- Any `G`-equivariant map agreeing with `f` on `canonSet α ρ` equals
`equivariantize α β ρ f`. -/
theorem equivariantize_unique {α : G → Z → Z} {β : G → Y → Y}
    (hα : IsGroupAction α) {ρ : Z → G} (g : Z → Y) (f : Z → Y)
    (hg_eqv : IsEquivariant α β g)
    (hg_agree : ∀ w ∈ canonSet α ρ, g w = f w) (z : Z) :
    g z = equivariantize α β ρ f z := by
  have hz : α (ρ z) (canonMap α ρ z) = z := by
    rw [canonMap_apply, ← hα.mul, _root_.mul_inv_cancel, hα.one]
  calc
    g z = g (α (ρ z) (canonMap α ρ z)) := by rw [hz]
    _ = β (ρ z) (g (canonMap α ρ z)) := hg_eqv (ρ z) (canonMap α ρ z)
    _ = β (ρ z) (f (canonMap α ρ z)) := by rw [hg_agree _ ⟨z, rfl⟩]
    _ = equivariantize α β ρ f z := (equivariantize_apply α β ρ f z).symm

/-- Characterization of `G`-equivariance via the equivariantization formula. -/
theorem isEquivariant_iff_eq_equivariantize {α : G → Z → Z} {β : G → Y → Y}
    (hα : IsGroupAction α) (hβ : IsGroupAction β) {ρ : Z → G} (hρ : IsEquivSection α ρ)
    (f : Z → Y) :
    IsEquivariant α β f ↔ ∀ z, f z = equivariantize α β ρ f z := by
  constructor
  · intro hf z
    exact equivariantize_unique hα f f hf (fun _ _ ↦ rfl) z
  · intro hf g z
    have h1 := hf (α g z)
    have h2 := hf z
    have heqv := equivariantize_isEquivariant hα hβ hρ f g z
    rw [← h1, ← h2] at heqv
    exact heqv

/-- Characterization of `G`-invariance via the canonical map. -/
theorem isInvariant_iff_comp_canonMap {α : G → Z → Z} (hα : IsGroupAction α)
    {ρ : Z → G} (hρ : IsEquivSection α ρ) (f : Z → Y) :
    IsInvariant α f ↔ ∀ z, f z = f (canonMap α ρ z) := by
  constructor
  · intro hf z
    rw [canonMap_apply, hf]
  · intro hf g z
    rw [hf (α g z), hf z, canonMap_invariant hα hρ g z]

end Actions

section DirectProduct

section BasicProd

variable {G₁ G₂ Z : Type*}

/-- Direct-product action `(g₁, g₂) · z = α₁ g₁ (α₂ g₂ z)` of commuting actions. -/
def prodAction (α₁ : G₁ → Z → Z) (α₂ : G₂ → Z → Z) (g : G₁ × G₂) (z : Z) : Z :=
  α₁ g.1 (α₂ g.2 z)

@[simp]
lemma prodAction_apply (α₁ : G₁ → Z → Z) (α₂ : G₂ → Z → Z) (g : G₁ × G₂) (z : Z) :
    prodAction α₁ α₂ g z = α₁ g.1 (α₂ g.2 z) := by
  unfold prodAction
  rfl

/-- If `ρ₂` is `G₁`-invariant and the actions commute, `canonMap α₂ ρ₂` is `G₁`-equivariant
(`lem-twist` part 1). -/
theorem canonMap_isEquivariant_of_invariant [Group G₂]
    {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₂ : Z → G₂} (h21 : IsInvariant α₁ ρ₂) :
    IsEquivariant α₁ α₁ (canonMap α₂ ρ₂) := by
  intro g₁ z
  simp only [canonMap_apply, h21 g₁ z, hcomm]

/-- If `ρ₂` is `G₁`-invariant and the actions commute, `canonSet α₂ ρ₂` is `G₁`-invariant
(`lem-twist` part 2). -/
theorem canonSet_invariant_of_invariant [Group G₂]
    {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₂ : Z → G₂} (hρ₂ : IsEquivSection α₂ ρ₂) (h21 : IsInvariant α₁ ρ₂)
    (g₁ : G₁) {w : Z} (hw : w ∈ canonSet α₂ ρ₂) :
    α₁ g₁ w ∈ canonSet α₂ ρ₂ := by
  have hpi : canonMap α₂ ρ₂ w = w := canonMap_eq_self_of_mem hα₂ hρ₂ hw
  refine ⟨α₁ g₁ w, ?_⟩
  rw [canonMap_isEquivariant_of_invariant hcomm h21 g₁ w, hpi]

/-- The canonical map of the inductive product section equals `π₁ ∘ π₂` (`prop-G1G2` part 2a). -/
theorem inductive_canonMap_eq [Group G₁] [Group G₂]
    {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (ρ₁ : Z → G₁) (ρ₂ : Z → G₂) (z : Z) :
    canonMap (prodAction α₁ α₂) (fun w ↦ (ρ₁ (canonMap α₂ ρ₂ w), ρ₂ w)) z =
      canonMap α₁ ρ₁ (canonMap α₂ ρ₂ z) := by
  simp only [canonMap_apply, prodAction_apply, Prod.fst_inv, Prod.snd_inv]

end BasicProd

variable {G₁ G₂ Z : Type*} [Group G₁] [Group G₂]

/-- Commuting actions `α₁` and `α₂` induce a group action of `G₁ × G₂`. -/
theorem isGroupAction_prod {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₁ : IsGroupAction α₁) (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z)) :
    IsGroupAction (prodAction α₁ α₂) := by
  refine ⟨fun g a z ↦ ?_, fun z ↦ ?_⟩
  · simp only [prodAction_apply, Prod.fst_mul, Prod.snd_mul]
    rw [hα₁.mul, hα₂.mul, hcomm a.1 g.2 (α₂ a.2 z)]
  · simp only [prodAction_apply, Prod.fst_one, Prod.snd_one]
    rw [hα₂.one, hα₁.one]

/-- Pair `(ρ₁, ρ₂)` is a `G₁ × G₂`-equivariant section iff `ρ₁` is `G₂`-invariant and
`ρ₂` is `G₁`-invariant. -/
theorem prod_isEquivSection_iff {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₁ : IsGroupAction α₁) (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₁ : Z → G₁} {ρ₂ : Z → G₂}
    (hρ₁ : IsEquivSection α₁ ρ₁) (hρ₂ : IsEquivSection α₂ ρ₂) :
    IsEquivSection (prodAction α₁ α₂) (fun z ↦ (ρ₁ z, ρ₂ z)) ↔
      IsInvariant α₂ ρ₁ ∧ IsInvariant α₁ ρ₂ := by
  constructor
  · intro hprod
    refine ⟨fun g₂ z ↦ ?_, fun g₁ z ↦ ?_⟩
    · have h := congrArg Prod.fst (hprod (1, g₂) z)
      simp only [prodAction_apply, hα₁.one, Prod.fst_mul, one_mul] at h
      exact h
    · have h := congrArg Prod.snd (hprod (g₁, 1) z)
      simp only [prodAction_apply, hα₂.one, Prod.snd_mul, one_mul] at h
      exact h
  · rintro ⟨h12, h21⟩ ⟨g₁, g₂⟩ z
    simp only [prodAction_apply]
    ext
    · simp only [Prod.fst_mul, hρ₁ g₁ (α₂ g₂ z), h12 g₂ z]
    · simp only [Prod.snd_mul, hcomm g₁ g₂ z, hρ₂ g₂ (α₁ g₁ z), h21 g₁ z]

/-- Commutativity of canonical maps `π₁ ∘ π₂ = π₂ ∘ π₁` when `ρ₁` is `G₂`-invariant and `ρ₂`
is `G₁`-invariant (`lem-direct2` part 1). -/
theorem canonMap_comm_of_invariant {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₁ : IsGroupAction α₁) (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₁ : Z → G₁} {ρ₂ : Z → G₂}
    (hρ₁ : IsEquivSection α₁ ρ₁) (hρ₂ : IsEquivSection α₂ ρ₂)
    (h12 : IsInvariant α₂ ρ₁) (h21 : IsInvariant α₁ ρ₂) (z : Z) :
    canonMap α₁ ρ₁ (canonMap α₂ ρ₂ z) = canonMap α₂ ρ₂ (canonMap α₁ ρ₁ z) := by
  have hρ1_pi2 : ρ₁ (canonMap α₂ ρ₂ z) = ρ₁ z :=
    ((isInvariant_iff_comp_canonMap hα₂ hρ₂ ρ₁).mp h12 z).symm
  have hρ2_pi1 : ρ₂ (canonMap α₁ ρ₁ z) = ρ₂ z :=
    ((isInvariant_iff_comp_canonMap hα₁ hρ₁ ρ₂).mp h21 z).symm
  rw [canonMap_apply, hρ1_pi2, canonMap_apply, canonMap_apply, hρ2_pi1, canonMap_apply, hcomm]

/-- If the direct-product action is free, cross-invariance of `(ρ₁, ρ₂)` is equivalent to
commutativity of their canonical maps (`lem-direct2` part 2). -/
theorem invariant_iff_canonMap_comm_of_free {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₁ : IsGroupAction α₁) (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₁ : Z → G₁} {ρ₂ : Z → G₂}
    (hρ₁ : IsEquivSection α₁ ρ₁) (hρ₂ : IsEquivSection α₂ ρ₂)
    (hfree : IsFreeAction (prodAction α₁ α₂)) :
    (IsInvariant α₂ ρ₁ ∧ IsInvariant α₁ ρ₂) ↔
      ∀ z, canonMap α₁ ρ₁ (canonMap α₂ ρ₂ z) = canonMap α₂ ρ₂ (canonMap α₁ ρ₁ z) := by
  constructor
  · rintro ⟨h12, h21⟩ z
    exact canonMap_comm_of_invariant hα₁ hα₂ hcomm hρ₁ hρ₂ h12 h21 z
  · intro hpi
    have hprod := isGroupAction_prod hα₁ hα₂ hcomm
    have hinv : ∀ z, ρ₁ (canonMap α₂ ρ₂ z) = ρ₁ z ∧ ρ₂ (canonMap α₁ ρ₁ z) = ρ₂ z := by
      intro z
      have h1 : prodAction α₁ α₂ ((ρ₁ (canonMap α₂ ρ₂ z))⁻¹, (ρ₂ z)⁻¹) z =
          prodAction α₁ α₂ ((ρ₁ z)⁻¹, (ρ₂ (canonMap α₁ ρ₁ z))⁻¹) z := by
        calc
          prodAction α₁ α₂ ((ρ₁ (canonMap α₂ ρ₂ z))⁻¹, (ρ₂ z)⁻¹) z
              = canonMap α₁ ρ₁ (canonMap α₂ ρ₂ z) := by
                  simp only [prodAction_apply, canonMap_apply]
          _ = canonMap α₂ ρ₂ (canonMap α₁ ρ₁ z) := hpi z
          _ = α₂ (ρ₂ (canonMap α₁ ρ₁ z))⁻¹ (α₁ (ρ₁ z)⁻¹ z) := by
                  simp only [canonMap_apply]
          _ = prodAction α₁ α₂ ((ρ₁ z)⁻¹, (ρ₂ (canonMap α₁ ρ₁ z))⁻¹) z := by
                  rw [prodAction_apply, hcomm]
      have h2 : prodAction α₁ α₂
          (((ρ₁ z)⁻¹, (ρ₂ (canonMap α₁ ρ₁ z))⁻¹)⁻¹ *
            ((ρ₁ (canonMap α₂ ρ₂ z))⁻¹, (ρ₂ z)⁻¹)) z = z := by
        rw [hprod.mul, h1, hprod.inv_mul_cancel]
      have h3 := (hfree z _).mp h2
      have hfst := congrArg Prod.fst h3
      have hsnd := congrArg Prod.snd h3
      simp only [Prod.fst_mul, Prod.fst_inv, inv_inv, Prod.snd_mul, Prod.snd_inv,
        Prod.fst_one, Prod.snd_one] at hfst hsnd
      refine ⟨?_, ?_⟩
      · exact (mul_inv_eq_one.mp hfst).symm
      · exact mul_inv_eq_one.mp hsnd
    refine ⟨(isInvariant_iff_comp_canonMap hα₂ hρ₂ ρ₁).mpr (fun z ↦ (hinv z).1.symm),
      (isInvariant_iff_comp_canonMap hα₁ hρ₁ ρ₂).mpr (fun z ↦ (hinv z).2.symm)⟩

/-- Twisting `ρ₁` by `canonMap α₂ ρ₂` produces a `G₁`-equivariant section that is `G₂`-invariant
(`lem-twist` part 3). -/
theorem twist_isEquivSection {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₁ : Z → G₁} {ρ₂ : Z → G₂}
    (hρ₁ : IsEquivSection α₁ ρ₁) (hρ₂ : IsEquivSection α₂ ρ₂)
    (h21 : IsInvariant α₁ ρ₂) :
    IsEquivSection α₁ (fun z ↦ ρ₁ (canonMap α₂ ρ₂ z)) ∧
      IsInvariant α₂ (fun z ↦ ρ₁ (canonMap α₂ ρ₂ z)) := by
  refine ⟨fun g₁ z ↦ ?_, fun g₂ z ↦ ?_⟩
  · dsimp only
    rw [canonMap_isEquivariant_of_invariant hcomm h21 g₁ z, hρ₁ g₁ (canonMap α₂ ρ₂ z)]
  · dsimp only
    rw [canonMap_invariant hα₂ hρ₂ g₂ z]

/-- Inductive product section `z ↦ (ρ₁ (π₂ z), ρ₂ z)` is `G₁ × G₂`-equivariant (`prop-G1G2`
part 1). -/
theorem inductive_isEquivSection {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₁ : IsGroupAction α₁) (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₁ : Z → G₁} {ρ₂ : Z → G₂}
    (hρ₁ : IsEquivSection α₁ ρ₁) (hρ₂ : IsEquivSection α₂ ρ₂)
    (h21 : IsInvariant α₁ ρ₂) :
    IsEquivSection (prodAction α₁ α₂) (fun z ↦ (ρ₁ (canonMap α₂ ρ₂ z), ρ₂ z)) := by
  have htw := twist_isEquivSection hα₂ hcomm hρ₁ hρ₂ h21
  exact (prod_isEquivSection_iff hα₁ hα₂ hcomm htw.1 hρ₂).mpr ⟨htw.2, h21⟩

/-- The canonical set of the inductive product section equals `K₁ ∩ K₂` (`prop-G1G2` part 2b). -/
theorem inductive_canonSet_eq {α₁ : G₁ → Z → Z} {α₂ : G₂ → Z → Z}
    (hα₁ : IsGroupAction α₁) (hα₂ : IsGroupAction α₂)
    (hcomm : ∀ g₁ g₂ z, α₁ g₁ (α₂ g₂ z) = α₂ g₂ (α₁ g₁ z))
    {ρ₁ : Z → G₁} {ρ₂ : Z → G₂}
    (hρ₁ : IsEquivSection α₁ ρ₁) (hρ₂ : IsEquivSection α₂ ρ₂)
    (h21 : IsInvariant α₁ ρ₂) :
    canonSet (prodAction α₁ α₂) (fun w ↦ (ρ₁ (canonMap α₂ ρ₂ w), ρ₂ w)) =
      canonSet α₁ ρ₁ ∩ canonSet α₂ ρ₂ := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨canonMap α₂ ρ₂ z, rfl⟩, ?_⟩
    rw [inductive_canonMap_eq, canonMap_apply]
    exact canonSet_invariant_of_invariant hα₂ hcomm hρ₂ h21 _ ⟨z, rfl⟩
  · rintro ⟨hw₁, hw₂⟩
    refine ⟨w, ?_⟩
    rw [inductive_canonMap_eq, canonMap_eq_self_of_mem hα₂ hρ₂ hw₂,
      canonMap_eq_self_of_mem hα₁ hρ₁ hw₁]

end DirectProduct

end Papers.arxiv_2402_06610
