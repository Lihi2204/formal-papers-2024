module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Configuration Spaces and Local Observables

Foundational definitions for configuration spaces $S^X = \prod_{x \in X} S$, finitely-supported
configurations $S^X_*$, coordinate restriction $\eta|_\Lambda$, local observables
$C_{\mathrm{loc}}(S^X)$, and their quotient $C^0_{\mathrm{loc}}(S^X)$ modulo constant functions,
following Section 2 of Bannai and Sasada, *On Uniform Functions on Configuration Spaces of Large
Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.Config`, `Papers.arxiv_2408_12886.baseConfig`,
  `Papers.arxiv_2408_12886.FiniteSupportConfig`, `Papers.arxiv_2408_12886.configSupport`,
  `Papers.arxiv_2408_12886.restrictConfig`: configuration spaces $S^X$, finitely-supported
  configurations $S^X_*$, configuration support, and coordinate restriction.
- `Papers.arxiv_2408_12886.IsLocalOn`, `Papers.arxiv_2408_12886.IsLocal`,
  `Papers.arxiv_2408_12886.localFunctions`, `Papers.arxiv_2408_12886.localFunctionsModConst`:
  local observables $C_{\mathrm{loc}}(S^X)$ and their quotient $C^0_{\mathrm{loc}}(S^X)$ modulo
  constant functions.

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- Section 2 definitions (`S^X`, `S^X_*`, `\star`, `\eta|_\Lambda`, `\mathrm{Supp}`):
  `Config`, `FiniteSupportConfig`, `baseConfig`, `baseFiniteConfig`, `restrictConfig`,
  `configSupport`.
- Section 2 local function spaces (`C(S^\Lambda)`, `C_{\mathrm{loc}}(S^X)`,
  `C^0_{\mathrm{loc}}(S^X)`): `IsLocalOn`, `localOnSubmodule`, `IsLocal`, `localFunctions`,
  `LocalFunctionsModConst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section BasicConfig

variable {S X : Type*}

/-- The configuration space $S^X = \prod_{x \in X} S$ of local states $S$ on vertex set $X$. -/
abbrev Config (S X : Type*) := X → S

/-- The constant base configuration $\star \in S^X$ with all coordinates equal to $s_0$. -/
def baseConfig (s₀ : S) : Config S X := fun _ ↦ s₀

/-- Definitional unfolding of `baseConfig`. -/
lemma baseConfig_def (s₀ : S) : (baseConfig s₀ : Config S X) = fun _ ↦ s₀ := rfl

@[simp, grind =]
theorem baseConfig_apply (s₀ : S) (x : X) : (baseConfig s₀ : Config S X) x = s₀ := rfl

/-- The support $\mathrm{Supp}(\eta) = \{x \in X \mid \eta_x \neq s_0\}$ of a configuration
relative to base state $s_0$. -/
def configSupport (s₀ : S) (η : Config S X) : Set X := {x | η x ≠ s₀}

/-- Definitional unfolding of `configSupport`. -/
lemma configSupport_def (s₀ : S) (η : Config S X) :
    configSupport s₀ η = {x | η x ≠ s₀} := rfl

@[simp, grind =]
theorem mem_configSupport_iff {s₀ : S} {η : Config S X} {x : X} :
    x ∈ configSupport s₀ η ↔ η x ≠ s₀ := .rfl

@[simp]
theorem configSupport_baseConfig (s₀ : S) :
    configSupport s₀ (baseConfig s₀ : Config S X) = ∅ := by
  ext x
  simp

/-- The subtype $S^X_* \subset S^X$ of configurations agreeing with base state $s_0$ outside a
finite set of vertices. -/
def FiniteSupportConfig (S X : Type*) (s₀ : S) : Type _ :=
  {η : Config S X // (configSupport s₀ η).Finite}

/-- Definitional unfolding of `FiniteSupportConfig`. -/
lemma finiteSupportConfig_def (S X : Type*) (s₀ : S) :
    FiniteSupportConfig S X s₀ = {η : Config S X // (configSupport s₀ η).Finite} := rfl

instance (s₀ : S) : CoeFun (FiniteSupportConfig S X s₀) (fun _ ↦ X → S) where
  coe η := η.1

@[ext]
theorem FiniteSupportConfig.ext {s₀ : S} {η η' : FiniteSupportConfig S X s₀}
    (h : ∀ x, η.1 x = η'.1 x) : η = η' :=
  Subtype.ext (funext h)

/-- The finite support of a finitely-supported configuration as a `Finset X`. -/
noncomputable def FiniteSupportConfig.supp {s₀ : S} (η : FiniteSupportConfig S X s₀) : Finset X :=
  η.2.toFinset

/-- Definitional unfolding of `FiniteSupportConfig.supp`. -/
lemma FiniteSupportConfig.supp_def {s₀ : S} (η : FiniteSupportConfig S X s₀) :
    η.supp = η.2.toFinset := rfl

@[simp, grind =]
theorem FiniteSupportConfig.mem_supp_iff {s₀ : S} {η : FiniteSupportConfig S X s₀} {x : X} :
    x ∈ η.supp ↔ η.1 x ≠ s₀ := by
  simp [supp_def]

/-- The constant base configuration $\star$ viewed as an element of $S^X_*$. -/
def baseFiniteConfig (s₀ : S) : FiniteSupportConfig S X s₀ :=
  ⟨baseConfig s₀, by simp⟩

/-- Definitional unfolding of `baseFiniteConfig`. -/
lemma baseFiniteConfig_def (s₀ : S) :
    (baseFiniteConfig s₀ : FiniteSupportConfig S X s₀) = ⟨baseConfig s₀, by simp⟩ := rfl

@[simp, grind =]
theorem baseFiniteConfig_coe (s₀ : S) :
    ((baseFiniteConfig s₀ : FiniteSupportConfig S X s₀) : Config S X) = baseConfig s₀ := rfl

@[simp]
theorem baseFiniteConfig_supp (s₀ : S) :
    (baseFiniteConfig s₀ : FiniteSupportConfig S X s₀).supp = ∅ := by
  ext x
  simp

/-- Restrict a configuration $\eta \in S^X$ to a subset $\Lambda \subset X$, setting all
coordinates outside $\Lambda$ to the base state $s_0$. -/
noncomputable def restrictConfig (s₀ : S) (Λ : Set X) (η : Config S X) : Config S X := by
  classical exact fun x ↦ if x ∈ Λ then η x else s₀

/-- Definitional unfolding of `restrictConfig`. -/
lemma restrictConfig_def (s₀ : S) (Λ : Set X) (η : Config S X) :
    restrictConfig s₀ Λ η =
      fun x ↦ @ite _ (x ∈ Λ) (Classical.propDecidable (x ∈ Λ)) (η x) s₀ := rfl

@[simp, grind =]
theorem restrictConfig_of_mem {s₀ : S} {Λ : Set X} {η : Config S X} {x : X} (hx : x ∈ Λ) :
    restrictConfig s₀ Λ η x = η x := by
  simp [restrictConfig_def, hx]

@[simp, grind =]
theorem restrictConfig_of_notMem {s₀ : S} {Λ : Set X} {η : Config S X} {x : X} (hx : x ∉ Λ) :
    restrictConfig s₀ Λ η x = s₀ := by
  simp [restrictConfig_def, hx]

@[simp]
theorem restrictConfig_empty (s₀ : S) (η : Config S X) :
    restrictConfig s₀ ∅ η = baseConfig s₀ := by
  ext x
  simp

@[simp]
theorem restrictConfig_baseConfig (s₀ : S) (Λ : Set X) :
    restrictConfig s₀ Λ (baseConfig s₀) = baseConfig s₀ := by
  ext x
  by_cases hx : x ∈ Λ <;> simp [hx]

theorem restrictConfig_inter (s₀ : S) (Λ₁ Λ₂ : Set X) (η : Config S X) :
    restrictConfig s₀ Λ₁ (restrictConfig s₀ Λ₂ η) = restrictConfig s₀ (Λ₁ ∩ Λ₂) η := by
  ext x
  by_cases h1 : x ∈ Λ₁ <;> by_cases h2 : x ∈ Λ₂ <;> simp [h1, h2]

theorem configSupport_restrictConfig (s₀ : S) (Λ : Set X) (η : Config S X) :
    configSupport s₀ (restrictConfig s₀ Λ η) = Λ ∩ configSupport s₀ η := by
  ext x
  by_cases hx : x ∈ Λ <;> simp [hx]

theorem restrictConfig_eq_self_of_support_subset {s₀ : S} {Λ : Set X} {η : Config S X}
    (h : configSupport s₀ η ⊆ Λ) : restrictConfig s₀ Λ η = η := by
  ext x
  by_cases hx : x ∈ Λ
  · simp [hx]
  · have hne : ¬ (η x ≠ s₀) := fun hc ↦ hx (h hc)
    push Not at hne
    simp [hx, hne]

/-- Restrict a finitely-supported configuration to a subset $\Lambda \subset X$. -/
noncomputable def restrictFiniteConfig (s₀ : S) (Λ : Set X)
    (η : FiniteSupportConfig S X s₀) : FiniteSupportConfig S X s₀ :=
  ⟨restrictConfig s₀ Λ η.1, by
    rw [configSupport_restrictConfig]
    exact η.2.subset Set.inter_subset_right⟩

/-- Definitional unfolding of `restrictFiniteConfig`. -/
lemma restrictFiniteConfig_def (s₀ : S) (Λ : Set X) (η : FiniteSupportConfig S X s₀) :
    (restrictFiniteConfig s₀ Λ η).1 = restrictConfig s₀ Λ η.1 := rfl

@[simp, grind =]
theorem restrictFiniteConfig_coe (s₀ : S) (Λ : Set X) (η : FiniteSupportConfig S X s₀) :
    (restrictFiniteConfig s₀ Λ η : Config S X) = restrictConfig s₀ Λ η.1 := rfl

/-- Restrict any configuration $\eta \in S^X$ to a finite set $\Lambda \in \mathrm{Finset}\, X$,
producing a finitely-supported configuration in $S^X_*$. -/
noncomputable def restrictFinsetToFinite (s₀ : S) (Λ : Finset X) (η : Config S X) :
    FiniteSupportConfig S X s₀ :=
  ⟨restrictConfig s₀ (Λ : Set X) η, by
    rw [configSupport_restrictConfig]
    exact Λ.finite_toSet.subset Set.inter_subset_left⟩

/-- Definitional unfolding of `restrictFinsetToFinite`. -/
lemma restrictFinsetToFinite_def (s₀ : S) (Λ : Finset X) (η : Config S X) :
    (restrictFinsetToFinite s₀ Λ η).1 = restrictConfig s₀ (Λ : Set X) η := rfl

@[simp, grind =]
theorem restrictFinsetToFinite_coe (s₀ : S) (Λ : Finset X) (η : Config S X) :
    (restrictFinsetToFinite s₀ Λ η : Config S X) = restrictConfig s₀ (Λ : Set X) η := rfl

theorem restrictFiniteConfig_inter (s₀ : S) (Λ₁ Λ₂ : Set X) (η : FiniteSupportConfig S X s₀) :
    restrictFiniteConfig s₀ Λ₁ (restrictFiniteConfig s₀ Λ₂ η) =
      restrictFiniteConfig s₀ (Λ₁ ∩ Λ₂) η := by
  ext x
  exact congrFun (restrictConfig_inter s₀ Λ₁ Λ₂ η.1) x

@[simp]
theorem restrictFiniteConfig_empty (s₀ : S) (η : FiniteSupportConfig S X s₀) :
    restrictFiniteConfig s₀ ∅ η = baseFiniteConfig s₀ := by
  ext x
  simp

theorem restrictFiniteConfig_eq_self_of_supp_subset {s₀ : S} {Λ : Finset X}
    {η : FiniteSupportConfig S X s₀} (h : η.supp ⊆ Λ) :
    restrictFiniteConfig s₀ (Λ : Set X) η = η := by
  ext x
  have hsub : configSupport s₀ η.1 ⊆ (Λ : Set X) := by
    intro y hy
    exact h (FiniteSupportConfig.mem_supp_iff.mpr hy)
  exact congrFun (restrictConfig_eq_self_of_support_subset hsub) x

end BasicConfig

section LocalFunctions

variable {S X : Type*}

/-- A function $f : S^X \to \mathbb{R}$ depends only on the coordinates in $\Lambda \subset X$,
corresponding to $f \in C(S^\Lambda)$. -/
def IsLocalOn (Λ : Set X) (f : Config S X → ℝ) : Prop :=
  ∀ η η' : Config S X, (∀ x ∈ Λ, η x = η' x) → f η = f η'

/-- Definitional unfolding of `IsLocalOn`. -/
lemma isLocalOn_def (Λ : Set X) (f : Config S X → ℝ) :
    IsLocalOn Λ f = ∀ η η' : Config S X, (∀ x ∈ Λ, η x = η' x) → f η = f η' := rfl

@[grind =]
theorem isLocalOn_iff {Λ : Set X} {f : Config S X → ℝ} :
    IsLocalOn Λ f ↔ ∀ η η' : Config S X, (∀ x ∈ Λ, η x = η' x) → f η = f η' := .rfl

theorem IsLocalOn.mono {Λ₁ Λ₂ : Set X} {f : Config S X → ℝ} (hsub : Λ₁ ⊆ Λ₂)
    (hf : IsLocalOn Λ₁ f) : IsLocalOn Λ₂ f :=
  fun η η' h ↦ hf η η' (fun x hx ↦ h x (hsub hx))

theorem isLocalOn_const (Λ : Set X) (c : ℝ) : IsLocalOn Λ (fun _ : Config S X ↦ c) :=
  fun _ _ _ ↦ rfl

theorem IsLocalOn.zero (Λ : Set X) : IsLocalOn Λ (0 : Config S X → ℝ) :=
  isLocalOn_const Λ 0

theorem IsLocalOn.add {Λ : Set X} {f g : Config S X → ℝ} (hf : IsLocalOn Λ f)
    (hg : IsLocalOn Λ g) : IsLocalOn Λ (f + g) :=
  fun η η' h ↦ congrArg₂ (· + ·) (hf η η' h) (hg η η' h)

theorem IsLocalOn.smul {Λ : Set X} {f : Config S X → ℝ} (c : ℝ) (hf : IsLocalOn Λ f) :
    IsLocalOn Λ (c • f) :=
  fun η η' h ↦ congrArg (c * ·) (hf η η' h)

theorem IsLocalOn.sub {Λ : Set X} {f g : Config S X → ℝ} (hf : IsLocalOn Λ f)
    (hg : IsLocalOn Λ g) : IsLocalOn Λ (f - g) :=
  fun η η' h ↦ congrArg₂ (· - ·) (hf η η' h) (hg η η' h)

theorem IsLocalOn.finset_sum {ι : Type*} {Λ : Set X} (s : Finset ι)
    {f : ι → Config S X → ℝ} (hf : ∀ i ∈ s, IsLocalOn Λ (f i)) :
    IsLocalOn Λ (∑ i ∈ s, f i) := by
  intro η η' h
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi η η' h

/-- The $\mathbb{R}$-subspace $C(S^\Lambda) \subset C(S^X)$ of observables depending only on
$\Lambda$. -/
def localOnSubmodule (S X : Type*) (Λ : Set X) : Submodule ℝ (Config S X → ℝ) where
  carrier := {f | IsLocalOn Λ f}
  zero_mem' := IsLocalOn.zero Λ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_localOnSubmodule_iff {Λ : Set X} {f : Config S X → ℝ} :
    f ∈ localOnSubmodule S X Λ ↔ IsLocalOn Λ f := .rfl

/-- A function $f : S^X \to \mathbb{R}$ is local if it depends only on some finite subset
$\Lambda \subset X$. -/
def IsLocal (f : Config S X → ℝ) : Prop :=
  ∃ Λ : Finset X, IsLocalOn (Λ : Set X) f

/-- Definitional unfolding of `IsLocal`. -/
lemma isLocal_def (f : Config S X → ℝ) :
    IsLocal f = ∃ Λ : Finset X, IsLocalOn (Λ : Set X) f := rfl

@[grind =]
theorem isLocal_iff {f : Config S X → ℝ} :
    IsLocal f ↔ ∃ Λ : Finset X, IsLocalOn (Λ : Set X) f := .rfl

theorem isLocal_const (c : ℝ) : IsLocal (fun _ : Config S X ↦ c) :=
  ⟨∅, isLocalOn_const _ c⟩

/-- The $\mathbb{R}$-vector space $C_{\mathrm{loc}}(S^X)$ of local functions on $S^X$. -/
def localFunctions (S X : Type*) : Submodule ℝ (Config S X → ℝ) where
  carrier := {f | IsLocal f}
  zero_mem' := isLocal_const 0
  add_mem' := by
    classical
    rintro f g ⟨Λ₁, h₁⟩ ⟨Λ₂, h₂⟩
    exact ⟨Λ₁ ∪ Λ₂, (h₁.mono (by simp)).add (h₂.mono (by simp))⟩
  smul_mem' := by
    rintro c f ⟨Λ, h⟩
    exact ⟨Λ, h.smul c⟩

@[simp]
theorem mem_localFunctions_iff {f : Config S X → ℝ} :
    f ∈ localFunctions S X ↔ IsLocal f := .rfl

/-- The $\mathbb{R}$-subspace of constant functions on any type `α`. -/
def constSubmodule (α : Type*) : Submodule ℝ (α → ℝ) where
  carrier := {f | ∃ c : ℝ, f = fun _ ↦ c}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, rfl⟩
  smul_mem' := by
    rintro a _ ⟨c, rfl⟩
    exact ⟨a * c, rfl⟩

@[simp]
theorem mem_constSubmodule_iff {α : Type*} {f : α → ℝ} :
    f ∈ constSubmodule α ↔ ∃ c : ℝ, f = fun _ ↦ c := .rfl

/-- The quotient $C^0(S^X) = C(S^X) / \mathbb{R}$ of functions on $S^X$ modulo constant
functions. -/
abbrev FunctionsModConst (S X : Type*) :=
  (Config S X → ℝ) ⧸ constSubmodule (Config S X)

/-- The subspace of constant functions inside $C_{\mathrm{loc}}(S^X)$. -/
def constLocalSubmodule (S X : Type*) : Submodule ℝ (localFunctions S X) :=
  (constSubmodule (Config S X)).comap (localFunctions S X).subtype

@[simp]
theorem mem_constLocalSubmodule_iff {f : localFunctions S X} :
    f ∈ constLocalSubmodule S X ↔ ∃ c : ℝ, (f : Config S X → ℝ) = fun _ ↦ c := .rfl

/-- The quotient $C^0_{\mathrm{loc}}(S^X)$ of local functions modulo constant functions. -/
abbrev LocalFunctionsModConst (S X : Type*) :=
  localFunctions S X ⧸ constLocalSubmodule S X

/-- A function $f : S^X_* \to \mathbb{R}$ depends only on the coordinates in $\Lambda \subset X$,
corresponding to $C(S^\Lambda) \subset C(S^X_*)$. -/
def IsFiniteLocalOn {s₀ : S} (Λ : Set X) (f : FiniteSupportConfig S X s₀ → ℝ) : Prop :=
  ∀ η η' : FiniteSupportConfig S X s₀, (∀ x ∈ Λ, η.1 x = η'.1 x) → f η = f η'

/-- Definitional unfolding of `IsFiniteLocalOn`. -/
lemma isFiniteLocalOn_def {s₀ : S} (Λ : Set X) (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsFiniteLocalOn Λ f =
      ∀ η η' : FiniteSupportConfig S X s₀, (∀ x ∈ Λ, η.1 x = η'.1 x) → f η = f η' := rfl

@[grind =]
theorem isFiniteLocalOn_iff {s₀ : S} {Λ : Set X} {f : FiniteSupportConfig S X s₀ → ℝ} :
    IsFiniteLocalOn Λ f ↔
      ∀ η η' : FiniteSupportConfig S X s₀, (∀ x ∈ Λ, η.1 x = η'.1 x) → f η = f η' := .rfl

theorem IsFiniteLocalOn.mono {s₀ : S} {Λ₁ Λ₂ : Set X} {f : FiniteSupportConfig S X s₀ → ℝ}
    (hsub : Λ₁ ⊆ Λ₂) (hf : IsFiniteLocalOn Λ₁ f) : IsFiniteLocalOn Λ₂ f :=
  fun η η' h ↦ hf η η' (fun x hx ↦ h x (hsub hx))

/-- Extend a function $f \in C(S^X_*)$ depending only on a finite subset $\Lambda$ to all of
$S^X$ by evaluating at the finite restriction $\eta|_\Lambda \in S^X_*$. -/
noncomputable def extendLocalToConfig {s₀ : S} (Λ : Finset X)
    (f : FiniteSupportConfig S X s₀ → ℝ) (η : Config S X) : ℝ :=
  f (restrictFinsetToFinite s₀ Λ η)

/-- Definitional unfolding of `extendLocalToConfig`. -/
lemma extendLocalToConfig_def {s₀ : S} (Λ : Finset X)
    (f : FiniteSupportConfig S X s₀ → ℝ) (η : Config S X) :
    extendLocalToConfig Λ f η = f (restrictFinsetToFinite s₀ Λ η) := rfl

theorem extendLocalToConfig_isLocalOn {s₀ : S} (Λ : Finset X)
    (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsLocalOn (Λ : Set X) (extendLocalToConfig Λ f) := by
  intro η η' h
  simp only [extendLocalToConfig_def]
  congr 1
  ext x
  by_cases hx : x ∈ (Λ : Set X)
  · simp [hx, h x hx]
  · simp [hx]

theorem extendLocalToConfig_apply_finite {s₀ : S} {Λ : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsFiniteLocalOn (Λ : Set X) f)
    (η : FiniteSupportConfig S X s₀) :
    extendLocalToConfig Λ f η.1 = f η :=
  hf _ _ fun x hx ↦ by simp [hx]

/-- Restrict a global function $f : S^X \to \mathbb{R}$ to $S^X_*$. -/
def restrictToFiniteConfig (s₀ : S) : (Config S X → ℝ) →ₗ[ℝ] (FiniteSupportConfig S X s₀ → ℝ) where
  toFun f η := f η.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem restrictToFiniteConfig_apply (s₀ : S) (f : Config S X → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    restrictToFiniteConfig s₀ f η = f η.1 := rfl

theorem IsLocalOn.restrictToFiniteConfig {s₀ : S} {Λ : Set X} {f : Config S X → ℝ}
    (hf : IsLocalOn Λ f) : IsFiniteLocalOn Λ (restrictToFiniteConfig s₀ f) :=
  fun η η' h ↦ hf η.1 η'.1 h

end LocalFunctions

end Papers.arxiv_2408_12886
