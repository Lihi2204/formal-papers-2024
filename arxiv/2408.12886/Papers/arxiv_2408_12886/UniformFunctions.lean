module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_12886.ExactSupport
public import Papers.arxiv_2408_12886.GraphMetric

/-!
# Uniform Functions on Configuration Spaces

Defines the space $C_{\mathrm{unif}}(S^X_*)$ of uniform functions on $S^X_*$ and its quotient
$C^0_{\mathrm{unif}}(S^X_*)$ modulo constant functions, establishes normalized representatives at
the base configuration, and embeds local functions $C_{\mathrm{loc}}(S^X)$ and
$C^0_{\mathrm{loc}}(S^X)$ into $C_{\mathrm{unif}}(S^X_*)$ and $C^0_{\mathrm{unif}}(S^X_*)$.

## Main declarations

- `Papers.arxiv_2408_12886.IsUniform`, `Papers.arxiv_2408_12886.isUniform_iff_nat`:
  uniformity of a function in $C(S^X_*)$ via vanishing of exact-support components beyond a
  diameter bound (`def: uniform`).
- `Papers.arxiv_2408_12886.uniformFunctions`,
  `Papers.arxiv_2408_12886.constUniformSubmodule`,
  `Papers.arxiv_2408_12886.UniformFunctionsModConst`: the $\mathbb{R}$-vector space
  $C_{\mathrm{unif}}(S^X_*)$ and quotient $C^0_{\mathrm{unif}}(S^X_*)$ modulo constant functions.
- `Papers.arxiv_2408_12886.exists_normalized_rep_uniformFunctionsModConst`,
  `Papers.arxiv_2408_12886.eq_of_isNormalized_of_mk_eq`: unique normalized representative
  $f(\star) = 0$ in each class of $C^0_{\mathrm{unif}}(S^X_*)$.
- `Papers.arxiv_2408_12886.localToUniform`, `Papers.arxiv_2408_12886.localToUniform_injective`,
  `Papers.arxiv_2408_12886.localModConstToUniform`,
  `Papers.arxiv_2408_12886.localModConstToUniform_injective`: canonical embeddings of local
  functions into uniform functions.

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- `\label{def: uniform}`: `IsUniform`, `uniformFunctions`, `UniformFunctionsModConst`.
- Section 2 (`C_{\mathrm{loc}}(S^X) \subset C_{\mathrm{unif}}(S^X_*)` and
  `C^0_{\mathrm{loc}}(S^X) \hookrightarrow C^0_{\mathrm{unif}}(S^X_*)`): `IsLocal.isUniform`,
  `localToUniform`, `localModConstToUniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section UniformFunctions

variable {S X : Type*}

/-- A function $f \in C(S^X_*)$ is uniform (`def: uniform`) on a digraph $(X, E)$ if there
exists $R > 0$ such that $f^*_\Lambda = 0$ whenever $\mathrm{diam}(\Lambda) > R$. -/
def IsUniform (D : Digraph X) {s₀ : S} (f : FiniteSupportConfig S X s₀ → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ Λ : Finset X, R < (setDiam D Λ : ℝ) → exactSupportComponent s₀ f Λ = 0

/-- Definitional unfolding of `IsUniform`. -/
lemma isUniform_def (D : Digraph X) {s₀ : S} (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsUniform D f =
      ∃ R : ℝ, 0 < R ∧ ∀ Λ : Finset X, R < (setDiam D Λ : ℝ) → exactSupportComponent s₀ f Λ = 0 :=
  rfl

/-- An equivalent integer-radius characterization of `IsUniform`. -/
theorem isUniform_iff_nat (D : Digraph X) {s₀ : S} (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsUniform D f ↔
      ∃ k : ℕ, 0 < k ∧ ∀ Λ : Finset X, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0 := by
  constructor
  · rintro ⟨R, _, hf⟩
    refine ⟨Nat.ceil R + 1, Nat.succ_pos _, fun Λ hΛ ↦ hf Λ ?_⟩
    have h1 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h2 : (Nat.ceil R : ℝ) < (Nat.ceil R + 1 : ℕ) := by norm_cast; omega
    have h3 : ((Nat.ceil R + 1 : ℕ) : ℝ) < (setDiam D Λ : ℝ) := Nat.cast_lt.mpr hΛ
    exact lt_trans (lt_of_le_of_lt h1 h2) h3
  · rintro ⟨k, hk, hf⟩
    refine ⟨(k : ℝ), Nat.cast_pos.mpr hk, fun Λ hΛ ↦ hf Λ ?_⟩
    exact Nat.cast_lt.mp hΛ

theorem IsUniform.zero (D : Digraph X) (s₀ : S) :
    IsUniform D (0 : FiniteSupportConfig S X s₀ → ℝ) :=
  ⟨1, zero_lt_one, fun Λ _ ↦ exactSupportComponent_zero s₀ Λ⟩

theorem IsUniform.const (D : Digraph X) (s₀ : S) (c : ℝ) :
    IsUniform D (fun _ : FiniteSupportConfig S X s₀ ↦ c) := by
  refine ⟨1, zero_lt_one, fun Λ hΛ ↦ ?_⟩
  have hne : Λ ≠ ∅ := by
    rintro rfl
    simp [setDiam_def] at hΛ
    linarith
  have hsupp : IsExactSupport s₀ ∅ (fun _ : FiniteSupportConfig S X s₀ ↦ c) :=
    isExactSupport_empty_iff.mpr ⟨c, rfl⟩
  exact exactSupportComponent_of_isExactSupport_ne hsupp hne

theorem IsUniform.add {D : Digraph X} {s₀ : S} {f g : FiniteSupportConfig S X s₀ → ℝ}
    (hf : IsUniform D f) (hg : IsUniform D g) : IsUniform D (f + g) := by
  rcases hf with ⟨R₁, hR₁, hf⟩
  rcases hg with ⟨R₂, hR₂, hg⟩
  refine ⟨max R₁ R₂, lt_max_iff.mpr (Or.inl hR₁), fun Λ hΛ ↦ ?_⟩
  rw [exactSupportComponent_add, hf Λ (lt_of_le_of_lt (le_max_left _ _) hΛ),
    hg Λ (lt_of_le_of_lt (le_max_right _ _) hΛ), add_zero]

theorem IsUniform.smul {D : Digraph X} {s₀ : S} (c : ℝ) {f : FiniteSupportConfig S X s₀ → ℝ}
    (hf : IsUniform D f) : IsUniform D (c • f) := by
  rcases hf with ⟨R, hR, hf⟩
  refine ⟨R, hR, fun Λ hΛ ↦ ?_⟩
  rw [exactSupportComponent_smul, hf Λ hΛ, smul_zero]

/-- Any local function restricted to $S^X_*$ is uniform. -/
theorem IsLocal.isUniform {D : Digraph X} (hconn : D.IsStronglyConnected) (s₀ : S)
    {f : Config S X → ℝ} (hf : IsLocal f) :
    IsUniform D (restrictToFiniteConfig s₀ f) := by
  rcases hf with ⟨Λ₀, hΛ₀⟩
  let M : ℕ := setDiam D Λ₀
  refine ⟨(M : ℝ) + 1, by positivity, fun Λ hΛ ↦ ?_⟩
  have hnot : ¬ (Λ ⊆ Λ₀) := by
    intro hsub
    have hle : setDiam D Λ ≤ M := by
      rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hconn,
        natCast_setDiam_eq_setEdiam hconn]
      exact setEdiam_mono hsub
    have hle' : (setDiam D Λ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hle
    linarith
  exact exactSupportComponent_eq_zero_of_isFiniteLocalOn hΛ₀.restrictToFiniteConfig hnot

/-- The $\mathbb{R}$-vector space $C_{\mathrm{unif}}(S^X_*)$ of uniform functions on $S^X_*$. -/
def uniformFunctions (S X : Type*) (D : Digraph X) (s₀ : S) :
    Submodule ℝ (FiniteSupportConfig S X s₀ → ℝ) where
  carrier := {f | IsUniform D f}
  zero_mem' := IsUniform.zero D s₀
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_uniformFunctions_iff {D : Digraph X} {s₀ : S}
    {f : FiniteSupportConfig S X s₀ → ℝ} :
    f ∈ uniformFunctions S X D s₀ ↔ IsUniform D f := .rfl

/-- The subspace of constant functions inside $C_{\mathrm{unif}}(S^X_*)$. -/
def constUniformSubmodule (S X : Type*) (D : Digraph X) (s₀ : S) :
    Submodule ℝ (uniformFunctions S X D s₀) :=
  (constSubmodule (FiniteSupportConfig S X s₀)).comap (uniformFunctions S X D s₀).subtype

@[simp]
theorem mem_constUniformSubmodule_iff {D : Digraph X} {s₀ : S}
    {f : uniformFunctions S X D s₀} :
    f ∈ constUniformSubmodule S X D s₀ ↔
      ∃ c : ℝ, (f : FiniteSupportConfig S X s₀ → ℝ) = fun _ ↦ c := .rfl

/-- The quotient $C^0_{\mathrm{unif}}(S^X_*)$ of uniform functions modulo constant functions. -/
abbrev UniformFunctionsModConst (S X : Type*) (D : Digraph X) (s₀ : S) :=
  uniformFunctions S X D s₀ ⧸ constUniformSubmodule S X D s₀

/-- Every class in $C^0_{\mathrm{unif}}(S^X_*)$ has a unique representative $f$ normalized so
that $f(\star) = 0$. -/
theorem exists_normalized_rep_uniformFunctionsModConst {D : Digraph X} {s₀ : S}
    (F : UniformFunctionsModConst S X D s₀) :
    ∃ f : uniformFunctions S X D s₀,
      Submodule.Quotient.mk f = F ∧ f.1 (baseFiniteConfig s₀) = 0 := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  let c : ℝ := g.1 (baseFiniteConfig s₀)
  let gc : FiniteSupportConfig S X s₀ → ℝ := fun _ ↦ c
  have hgc_unif : IsUniform D gc := IsUniform.const D s₀ c
  have hsub_mem : (⟨gc, hgc_unif⟩ : uniformFunctions S X D s₀) ∈ constUniformSubmodule S X D s₀ :=
    ⟨c, rfl⟩
  refine ⟨g - ⟨gc, hgc_unif⟩, ?_, ?_⟩
  · rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    exact hsub_mem
  · simp [gc, c]

theorem eq_of_isNormalized_of_mk_eq {D : Digraph X} {s₀ : S}
    {f g : uniformFunctions S X D s₀}
    (hf : f.1 (baseFiniteConfig s₀) = 0) (hg : g.1 (baseFiniteConfig s₀) = 0)
    (heq : (Submodule.Quotient.mk f : UniformFunctionsModConst S X D s₀) =
      Submodule.Quotient.mk g) :
    f = g := by
  rw [Submodule.Quotient.eq, mem_constUniformSubmodule_iff] at heq
  obtain ⟨c, hc⟩ := heq
  have hval := congrFun hc (baseFiniteConfig s₀)
  simp only [Submodule.coe_sub, Pi.sub_apply, hf, hg, sub_zero] at hval
  have hzero : c = 0 := hval.symm
  subst hzero
  ext η
  have := congrFun hc η
  simp only [Submodule.coe_sub, Pi.sub_apply] at this
  linarith

/-- Canonical $\mathbb{R}$-linear embedding $C_{\mathrm{loc}}(S^X) \hookrightarrow
C_{\mathrm{unif}}(S^X_*)$ given by restriction to $S^X_*$. -/
def localToUniform (D : Digraph X) (hconn : D.IsStronglyConnected) (s₀ : S) :
    localFunctions S X →ₗ[ℝ] uniformFunctions S X D s₀ where
  toFun f := ⟨restrictToFiniteConfig s₀ f.1, f.2.isUniform hconn s₀⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem localToUniform_apply_coe (D : Digraph X) (hconn : D.IsStronglyConnected) (s₀ : S)
    (f : localFunctions S X) :
    ((localToUniform D hconn s₀ f : uniformFunctions S X D s₀) :
      FiniteSupportConfig S X s₀ → ℝ) = restrictToFiniteConfig s₀ f.1 := rfl

/-- Restriction of a local function to $S^X_*$ is injective. -/
theorem localToUniform_injective (D : Digraph X) (hconn : D.IsStronglyConnected) (s₀ : S) :
    Function.Injective (localToUniform D hconn s₀) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨Λ, hΛ⟩ := f.2
  ext η
  let η₀ : FiniteSupportConfig S X s₀ := restrictFinsetToFinite s₀ Λ η
  have hagree : ∀ x ∈ (Λ : Set X), η x = η₀.1 x := by
    intro x hx
    simp [η₀, hx]
  have hzero := congrFun (congrArg Subtype.val hf) η₀
  simp only [localToUniform_apply_coe, restrictToFiniteConfig_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply] at hzero
  exact (hΛ η η₀.1 hagree).trans hzero

theorem localToUniform_maps_const (D : Digraph X) (hconn : D.IsStronglyConnected) (s₀ : S)
    (f : localFunctions S X) (hf : f ∈ constLocalSubmodule S X) :
    localToUniform D hconn s₀ f ∈ constUniformSubmodule S X D s₀ := by
  rw [mem_constLocalSubmodule_iff] at hf
  rw [mem_constUniformSubmodule_iff]
  rcases hf with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  ext η
  simp [hc]

/-- Canonical $\mathbb{R}$-linear embedding $C^0_{\mathrm{loc}}(S^X) \hookrightarrow
C^0_{\mathrm{unif}}(S^X_*)$ induced on quotients modulo constant functions. -/
def localModConstToUniform (D : Digraph X) (hconn : D.IsStronglyConnected) (s₀ : S) :
    LocalFunctionsModConst S X →ₗ[ℝ] UniformFunctionsModConst S X D s₀ :=
  Submodule.mapQ (constLocalSubmodule S X) (constUniformSubmodule S X D s₀)
    (localToUniform D hconn s₀) (localToUniform_maps_const D hconn s₀)

@[simp]
theorem localModConstToUniform_mk (D : Digraph X) (hconn : D.IsStronglyConnected) (s₀ : S)
    (f : localFunctions S X) :
    localModConstToUniform D hconn s₀ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (localToUniform D hconn s₀ f) := rfl

/-- The quotient embedding $C^0_{\mathrm{loc}}(S^X) \hookrightarrow
C^0_{\mathrm{unif}}(S^X_*)$ is injective. -/
theorem localModConstToUniform_injective (D : Digraph X) (hconn : D.IsStronglyConnected)
    (s₀ : S) : Function.Injective (localModConstToUniform D hconn s₀) := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  rw [localModConstToUniform_mk, Submodule.Quotient.mk_eq_zero, mem_constUniformSubmodule_iff]
    at hF
  rcases hF with ⟨c, hc⟩
  obtain ⟨Λ, hΛ⟩ := f.2
  rw [Submodule.Quotient.mk_eq_zero, mem_constLocalSubmodule_iff]
  refine ⟨c, ?_⟩
  ext η
  let η₀ : FiniteSupportConfig S X s₀ := restrictFinsetToFinite s₀ Λ η
  have hagree : ∀ x ∈ (Λ : Set X), η x = η₀.1 x := by
    intro x hx
    simp [η₀, hx]
  have hval := congrFun hc η₀
  simp only [localToUniform_apply_coe, restrictToFiniteConfig_apply] at hval
  exact (hΛ η η₀.1 hagree).trans hval

end UniformFunctions

end Papers.arxiv_2408_12886
