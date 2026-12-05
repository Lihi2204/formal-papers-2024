module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.Real
public import Papers.arxiv_2408_12886.Basic

/-!
# Exact-Support Decomposition on Finitely-Supported Configurations

Restriction operators $\iota^\Lambda_*$, spaces $C_\Lambda(S^X_*)$ of local functions with exact
support $\Lambda$, well-definedness of exact-support sums (Lemma `lem: sum`), and existence and
uniqueness of the exact-support expansion (Proposition `prop: expansion`), following Section 2 of
Bannai and Sasada, *On Uniform Functions on Configuration Spaces of Large Scale Interacting
Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.restrictOp`, `Papers.arxiv_2408_12886.IsExactSupport`,
  `Papers.arxiv_2408_12886.exactSupportSubmodule`,
  `Papers.arxiv_2408_12886.isExactSupport_iff_vanish_on_base`: restriction operators
  $\iota^\Lambda_*$ and exact-support spaces $C_\Lambda(S^X_*)$.
- `Papers.arxiv_2408_12886.exactSupportSum`,
  `Papers.arxiv_2408_12886.exactSupportSum_eq_sum_powerset`,
  `Papers.arxiv_2408_12886.exactSupportSum_eq_tsum`: well-definedness of exact-support sums
  (Lemma `lem: sum`).
- `Papers.arxiv_2408_12886.exactSupportComponent`,
  `Papers.arxiv_2408_12886.exactSupportSum_component`,
  `Papers.arxiv_2408_12886.existsUnique_exactSupport_expansion`: Möbius construction, existence,
  and uniqueness of the exact-support expansion (Proposition `prop: expansion`).

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- Section 2 definitions (`\iota^\Lambda_*`, `C_\Lambda(S^X_*)`): `restrictOp`, `IsExactSupport`,
  `exactSupportSubmodule`, `isExactSupport_iff_vanish_on_base`.
- `\label{lem: sum}`: `exactSupportSum`, `exactSupportSum_eq_sum_powerset`,
  `exactSupportSum_eq_tsum`.
- `\label{prop: expansion}`: `exactSupportComponent`, `sum_exactSupportComponent_eq_restrictOp`,
  `exactSupportSum_component`, `existsUnique_exactSupport_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section ExactSupport

variable {S X : Type*}

/-- The linear restriction operator $\iota^\Lambda_* : C(S^X_*) \to C(S^X_*)$ given by
$(\iota^\Lambda_* f)(\eta) = f(\eta|_\Lambda)$. -/
noncomputable def restrictOp (s₀ : S) (Λ : Set X) :
    (FiniteSupportConfig S X s₀ → ℝ) →ₗ[ℝ] (FiniteSupportConfig S X s₀ → ℝ) where
  toFun f η := f (restrictFiniteConfig s₀ Λ η)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem restrictOp_apply (s₀ : S) (Λ : Set X) (f : FiniteSupportConfig S X s₀ → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    restrictOp s₀ Λ f η = f (restrictFiniteConfig s₀ Λ η) := rfl

theorem restrictOp_isFiniteLocalOn (s₀ : S) (Λ : Set X) (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsFiniteLocalOn Λ (restrictOp s₀ Λ f) := by
  intro η η' h
  simp only [restrictOp_apply]
  congr 1
  ext x
  by_cases hx : x ∈ Λ
  · simp [hx, h x hx]
  · simp [hx]

theorem restrictOp_comp (s₀ : S) (Λ₁ Λ₂ : Set X) (f : FiniteSupportConfig S X s₀ → ℝ) :
    restrictOp s₀ Λ₁ (restrictOp s₀ Λ₂ f) = restrictOp s₀ (Λ₂ ∩ Λ₁) f := by
  ext η
  simp only [restrictOp_apply, restrictFiniteConfig_inter]

theorem restrictOp_eq_self_of_isFiniteLocalOn {s₀ : S} {Λ : Set X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsFiniteLocalOn Λ f) :
    restrictOp s₀ Λ f = f := by
  ext η
  exact hf _ _ fun x hx ↦ by simp [hx]

theorem restrictOp_eq_self_iff {s₀ : S} {Λ : Set X} {f : FiniteSupportConfig S X s₀ → ℝ} :
    restrictOp s₀ Λ f = f ↔ IsFiniteLocalOn Λ f := by
  refine ⟨fun h ↦ h ▸ restrictOp_isFiniteLocalOn s₀ Λ f, restrictOp_eq_self_of_isFiniteLocalOn⟩

theorem restrictOp_empty (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    restrictOp s₀ ∅ f η = f (baseFiniteConfig s₀) := by
  simp

/-- A function $f \in C(S^X_*)$ has exact support $\Lambda \in \mathrm{Finset}\, X$ (i.e.,
$f \in C_\Lambda(S^X_*)$) if $f \in C(S^\Lambda)$ and $\iota^{\Lambda'}_* f = 0$ for every
finite subset $\Lambda'$ not containing $\Lambda$. -/
def IsExactSupport (s₀ : S) (Λ : Finset X) (f : FiniteSupportConfig S X s₀ → ℝ) : Prop :=
  IsFiniteLocalOn (Λ : Set X) f ∧
    ∀ Λ' : Finset X, ¬ (Λ ⊆ Λ') → restrictOp s₀ (Λ' : Set X) f = 0

/-- Definitional unfolding of `IsExactSupport`. -/
lemma isExactSupport_def (s₀ : S) (Λ : Finset X) (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsExactSupport s₀ Λ f =
      (IsFiniteLocalOn (Λ : Set X) f ∧
        ∀ Λ' : Finset X, ¬ (Λ ⊆ Λ') → restrictOp s₀ (Λ' : Set X) f = 0) := rfl

/-- Equivalent pointwise characterization of exact support: $f \in C_\Lambda(S^X_*)$ iff
$f \in C(S^\Lambda)$ and $f(\eta) = 0$ whenever $\eta_x = s_0$ for some $x \in \Lambda$. -/
theorem isExactSupport_iff_vanish_on_base {s₀ : S} {Λ : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} :
    IsExactSupport s₀ Λ f ↔
      IsFiniteLocalOn (Λ : Set X) f ∧
        ∀ η : FiniteSupportConfig S X s₀, (∃ x ∈ Λ, η.1 x = s₀) → f η = 0 := by
  classical
  constructor
  · rintro ⟨hloc, hvan⟩
    refine ⟨hloc, fun η ⟨x, hxΛ, hηx⟩ ↦ ?_⟩
    have hnot : ¬ (Λ ⊆ Λ.erase x) := fun hsub ↦ (Finset.notMem_erase x Λ) (hsub hxΛ)
    have hzero := congrFun (hvan (Λ.erase x) hnot) η
    simp only [restrictOp_apply, Pi.zero_apply] at hzero
    rw [← hzero]
    refine hloc η (restrictFiniteConfig s₀ ((Λ.erase x : Finset X) : Set X) η) ?_
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      simp [hηx]
    · have hyerase : y ∈ (Λ : Set X) \ {x} := ⟨hy, hyx⟩
      rw [Finset.coe_erase]
      simp [hyerase]
  · rintro ⟨hloc, hvan⟩
    refine ⟨hloc, fun Λ' hnot ↦ ?_⟩
    obtain ⟨x, hxΛ, hxΛ'⟩ := Finset.not_subset.mp hnot
    ext η
    simp only [restrictOp_apply, Pi.zero_apply]
    refine hvan (restrictFiniteConfig s₀ (Λ' : Set X) η) ⟨x, hxΛ, ?_⟩
    have hx' : x ∉ (Λ' : Set X) := hxΛ'
    simp [hx']

theorem IsExactSupport.apply_eq_zero_of_not_subset {s₀ : S} {Λ : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsExactSupport s₀ Λ f)
    {η : FiniteSupportConfig S X s₀} (h : ¬ (Λ ⊆ η.supp)) : f η = 0 := by
  obtain ⟨x, hxΛ, hxsupp⟩ := Finset.not_subset.mp h
  rw [FiniteSupportConfig.mem_supp_iff, not_not] at hxsupp
  exact (isExactSupport_iff_vanish_on_base.mp hf).2 η ⟨x, hxΛ, hxsupp⟩

theorem IsExactSupport.restrictOp_of_subset {s₀ : S} {Λ Λ' : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsExactSupport s₀ Λ f) (h : Λ ⊆ Λ') :
    restrictOp s₀ (Λ' : Set X) f = f :=
  restrictOp_eq_self_of_isFiniteLocalOn (hf.1.mono (Finset.coe_subset.mpr h))

theorem IsExactSupport.restrictOp_of_not_subset {s₀ : S} {Λ Λ' : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsExactSupport s₀ Λ f) (h : ¬ (Λ ⊆ Λ')) :
    restrictOp s₀ (Λ' : Set X) f = 0 :=
  hf.2 Λ' h

/-- The $\mathbb{R}$-subspace $C_\Lambda(S^X_*)$ of local functions with exact support $\Lambda$. -/
def exactSupportSubmodule (S X : Type*) (s₀ : S) (Λ : Finset X) :
    Submodule ℝ (FiniteSupportConfig S X s₀ → ℝ) where
  carrier := {f | IsExactSupport s₀ Λ f}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun Λ' _ ↦ map_zero _⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun η η' h ↦ congrArg₂ (· + ·) (hf1 η η' h) (hg1 η η' h), fun Λ' hnot ↦ ?_⟩
    rw [map_add, hf2 Λ' hnot, hg2 Λ' hnot, add_zero]
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun η η' h ↦ congrArg (c * ·) (hf1 η η' h), fun Λ' hnot ↦ ?_⟩
    rw [map_smul, hf2 Λ' hnot, smul_zero]

@[simp]
theorem mem_exactSupportSubmodule_iff {s₀ : S} {Λ : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} :
    f ∈ exactSupportSubmodule S X s₀ Λ ↔ IsExactSupport s₀ Λ f := .rfl

theorem isExactSupport_empty_iff {s₀ : S} {f : FiniteSupportConfig S X s₀ → ℝ} :
    IsExactSupport s₀ ∅ f ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  constructor
  · intro hf
    refine ⟨f (baseFiniteConfig s₀), ?_⟩
    ext η
    exact hf.1 η (baseFiniteConfig s₀) (fun _ hx ↦ by simp at hx)
  · rintro ⟨c, rfl⟩
    exact ⟨fun _ _ _ ↦ rfl, fun Λ' hnot ↦ False.elim (hnot (Finset.empty_subset Λ'))⟩

/-- The finite sum $\sum_{\Lambda \in \mathscr{I}} g_\Lambda(\eta)
= \sum_{\Lambda \subseteq \mathrm{Supp}(\eta)} g_\Lambda(\eta)$ of a family of exact-support
functions on $S^X_*$ (Lemma `lem: sum`). -/
noncomputable def exactSupportSum {s₀ : S} (g : Finset X → FiniteSupportConfig S X s₀ → ℝ)
    (η : FiniteSupportConfig S X s₀) : ℝ :=
  ∑ Λ ∈ η.supp.powerset, g Λ η

/-- Definitional unfolding of `exactSupportSum`. -/
lemma exactSupportSum_def {s₀ : S} (g : Finset X → FiniteSupportConfig S X s₀ → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    exactSupportSum g η = ∑ Λ ∈ η.supp.powerset, g Λ η := rfl

/-- Lemma `lem: sum`: For a family $(g_\Lambda)_{\Lambda \in \mathscr{I}}$ with
$g_\Lambda \in C_\Lambda(S^X_*)$, the formal sum over all finite subsets $\Lambda$ has finite
support at every $\eta \in S^X_*$ and agrees with the finite sum over
$\Lambda \subseteq \mathrm{Supp}(\eta)$ as well as over any finite set $\Lambda_0 \supseteq
\mathrm{Supp}(\eta)$. -/
theorem exactSupportSum_eq_sum_powerset {s₀ : S}
    {g : Finset X → FiniteSupportConfig S X s₀ → ℝ}
    (hg : ∀ Λ, IsExactSupport s₀ Λ (g Λ)) (η : FiniteSupportConfig S X s₀)
    {Λ₀ : Finset X} (hsub : η.supp ⊆ Λ₀) :
    exactSupportSum g η = ∑ Λ ∈ Λ₀.powerset, g Λ η := by
  rw [exactSupportSum_def]
  refine Finset.sum_subset (Finset.powerset_mono.mpr hsub) ?_
  intro Λ _ hnot
  rw [Finset.mem_powerset] at hnot
  exact (hg Λ).apply_eq_zero_of_not_subset hnot

/-- The formal sum $\sum_{\Lambda \in \mathscr{I}} g_\Lambda(\eta)$ has finite support in
$\mathrm{Finset}\, X$ and coincides with `tsum`. -/
theorem exactSupportSum_eq_tsum {s₀ : S}
    {g : Finset X → FiniteSupportConfig S X s₀ → ℝ}
    (hg : ∀ Λ, IsExactSupport s₀ Λ (g Λ)) (η : FiniteSupportConfig S X s₀) :
    exactSupportSum g η = ∑' Λ : Finset X, g Λ η := by
  rw [exactSupportSum_def, tsum_eq_sum]
  intro Λ hnot
  rw [Finset.mem_powerset] at hnot
  exact (hg Λ).apply_eq_zero_of_not_subset hnot

theorem exactSupportSum_restrictOp {s₀ : S}
    {g : Finset X → FiniteSupportConfig S X s₀ → ℝ}
    (hg : ∀ Λ, IsExactSupport s₀ Λ (g Λ)) (Λ₀ : Finset X) :
    restrictOp s₀ (Λ₀ : Set X) (exactSupportSum g) = ∑ Λ ∈ Λ₀.powerset, g Λ := by
  ext η
  simp only [restrictOp_apply, Finset.sum_apply]
  have hsupp : (restrictFiniteConfig s₀ (Λ₀ : Set X) η).supp ⊆ Λ₀ := by
    intro x hx
    rw [FiniteSupportConfig.mem_supp_iff, restrictFiniteConfig_coe] at hx
    by_contra hnot
    have hnot' : x ∉ (Λ₀ : Set X) := hnot
    exact hx (restrictConfig_of_notMem hnot')
  rw [exactSupportSum_eq_sum_powerset hg _ hsupp]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hsub : Λ ⊆ Λ₀ := Finset.mem_powerset.mp hΛ
  have hfix := congrFun ((hg Λ).restrictOp_of_subset hsub) η
  simpa [restrictOp_apply] using hfix

/-- The exact-support component $f^*_\Lambda \in C_\Lambda(S^X_*)$ of $f \in C(S^X_*)$,
constructed by inclusion-exclusion (Möbius inversion on the Boolean lattice of subsets of
$\Lambda$):
$$f^*_\Lambda = \sum_{\Lambda' \subseteq \Lambda} (-1)^{|\Lambda| - |\Lambda'|}
\iota^{\Lambda'}_* f.$$ -/
noncomputable def exactSupportComponent (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ)
    (Λ : Finset X) : FiniteSupportConfig S X s₀ → ℝ :=
  ∑ Λ' ∈ Λ.powerset, ((-1 : ℝ) ^ (Λ.card - Λ'.card)) • restrictOp s₀ (Λ' : Set X) f

/-- Definitional unfolding of `exactSupportComponent`. -/
lemma exactSupportComponent_def (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (Λ : Finset X) :
    exactSupportComponent s₀ f Λ =
      ∑ Λ' ∈ Λ.powerset, ((-1 : ℝ) ^ (Λ.card - Λ'.card)) • restrictOp s₀ (Λ' : Set X) f := rfl

@[simp]
theorem exactSupportComponent_empty (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    exactSupportComponent s₀ f ∅ η = f (baseFiniteConfig s₀) := by
  simp [exactSupportComponent_def]

@[simp]
theorem exactSupportComponent_zero (s₀ : S) (Λ : Finset X) :
    exactSupportComponent s₀ (0 : FiniteSupportConfig S X s₀ → ℝ) Λ = 0 := by
  simp [exactSupportComponent_def]

theorem exactSupportComponent_add (s₀ : S) (f g : FiniteSupportConfig S X s₀ → ℝ) (Λ : Finset X) :
    exactSupportComponent s₀ (f + g) Λ =
      exactSupportComponent s₀ f Λ + exactSupportComponent s₀ g Λ := by
  simp only [exactSupportComponent_def, map_add, smul_add, Finset.sum_add_distrib]

theorem exactSupportComponent_smul (s₀ : S) (c : ℝ) (f : FiniteSupportConfig S X s₀ → ℝ)
    (Λ : Finset X) :
    exactSupportComponent s₀ (c • f) Λ = c • exactSupportComponent s₀ f Λ := by
  simp only [exactSupportComponent_def, map_smul, Finset.smul_sum, smul_comm c]

/-- `exactSupportComponent` as an $\mathbb{R}$-linear map $C(S^X_*) \to C(S^X_*)$. -/
noncomputable def exactSupportComponentLinear (s₀ : S) (Λ : Finset X) :
    (FiniteSupportConfig S X s₀ → ℝ) →ₗ[ℝ] (FiniteSupportConfig S X s₀ → ℝ) where
  toFun f := exactSupportComponent s₀ f Λ
  map_add' f g := exactSupportComponent_add s₀ f g Λ
  map_smul' c f := exactSupportComponent_smul s₀ c f Λ

@[simp]
theorem exactSupportComponentLinear_apply (s₀ : S) (Λ : Finset X)
    (f : FiniteSupportConfig S X s₀ → ℝ) :
    exactSupportComponentLinear s₀ Λ f = exactSupportComponent s₀ f Λ := rfl

/-- Alternating sum over the powerset of a nonempty finite set vanishes. -/
private theorem sum_powerset_neg_one_pow_card_eq_zero {α : Type*} (s : Finset α)
    (hs : s.Nonempty) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  let u := s.erase a
  have hnot : a ∉ u := Finset.notMem_erase a s
  have hs_eq : s = insert a u := (Finset.insert_erase ha).symm
  rw [hs_eq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hat : a ∉ t := fun h ↦ hnot (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hat, pow_succ]
      ring
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : a ∉ t₁ := fun h ↦ hnot (Finset.mem_powerset.mp ht₁ h)
      have h2 : a ∉ t₂ := fun h ↦ hnot (Finset.mem_powerset.mp ht₂ h)
      have := congrArg (fun w ↦ w.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro t ht hmem
    rcases Finset.mem_image.mp hmem with ⟨t', _, rfl⟩
    exact hnot (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))

/-- The component $f^*_\Lambda$ belongs to $C_\Lambda(S^X_*)$. -/
theorem exactSupportComponent_isExactSupport (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ)
    (Λ : Finset X) : IsExactSupport s₀ Λ (exactSupportComponent s₀ f Λ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro η η' h
    simp only [exactSupportComponent_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun Λ' hΛ' ↦ ?_
    congr 1
    exact (restrictOp_isFiniteLocalOn s₀ (Λ' : Set X) f).mono
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hΛ')) η η' h
  · intro Λ' hnot
    obtain ⟨x, hxΛ, hxΛ'⟩ := Finset.not_subset.mp hnot
    ext η
    simp only [exactSupportComponent_def, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    have hrewrite : ∀ A ∈ Λ.powerset,
        restrictOp s₀ (Λ' : Set X) (restrictOp s₀ (A : Set X) f) η =
          restrictOp s₀ ((A ∩ Λ' : Finset X) : Set X) f η := by
      intro A _
      rw [restrictOp_comp]
      simp [Finset.coe_inter]
    trans ∑ A ∈ Λ.powerset, (-1 : ℝ) ^ (Λ.card - A.card) *
        restrictOp s₀ ((A ∩ Λ' : Finset X) : Set X) f η
    · exact Finset.sum_congr rfl fun A hA ↦ by rw [hrewrite A hA]
    let u := Λ.erase x
    have hxu : x ∉ u := Finset.notMem_erase x Λ
    have hΛeq : Λ = insert x u := (Finset.insert_erase hxΛ).symm
    rw [hΛeq, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        have hxA : x ∉ A := fun h ↦ hxu (Finset.mem_powerset.mp hA h)
        have hAsub : A ⊆ u := Finset.mem_powerset.mp hA
        have hcard1 : (insert x u).card - A.card = (u.card - A.card) + 1 := by
          rw [Finset.card_insert_of_notMem hxu]
          have hle : A.card ≤ u.card := Finset.card_le_card hAsub
          omega
        have hcard2 : (insert x u).card - (insert x A).card = u.card - A.card := by
          rw [Finset.card_insert_of_notMem hxu, Finset.card_insert_of_notMem hxA]
          omega
        have hinter : (insert x A) ∩ Λ' = A ∩ Λ' := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyA, hy'⟩
            · exact False.elim (hxΛ' hy')
            · exact ⟨hyA, hy'⟩
          · rintro ⟨hyA, hy'⟩
            exact ⟨Or.inr hyA, hy'⟩
        rw [hinter, hcard1, hcard2, pow_succ]
        ring
      · intro A₁ hA₁ A₂ hA₂ heq
        have h1 : x ∉ A₁ := fun h ↦ hxu (Finset.mem_powerset.mp hA₁ h)
        have h2 : x ∉ A₂ := fun h ↦ hxu (Finset.mem_powerset.mp hA₂ h)
        have := congrArg (fun w ↦ w.erase x) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro A hA hmem
      rcases Finset.mem_image.mp hmem with ⟨A', _, rfl⟩
      exact hxu (Finset.mem_powerset.mp hA (Finset.mem_insert_self x A'))

/-- Inversion identity (equation `eq: induction`): $\iota^\Lambda_* f =
\sum_{\Lambda'' \subseteq \Lambda} f^*_{\Lambda''}$. -/
theorem sum_exactSupportComponent_eq_restrictOp (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ)
    (Λ : Finset X) :
    ∑ Λ'' ∈ Λ.powerset, exactSupportComponent s₀ f Λ'' = restrictOp s₀ (Λ : Set X) f := by
  classical
  simp only [exactSupportComponent_def]
  rw [Finset.sum_sigma']
  let P := Λ.powerset.sigma fun Λ'' ↦ Λ''.powerset
  have hswap :
      ∑ x ∈ P, (-1 : ℝ) ^ (x.1.card - x.2.card) • restrictOp s₀ (x.2 : Set X) f =
        ∑ Λ' ∈ Λ.powerset,
          (∑ Λ'' ∈ Λ.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ''), (-1 : ℝ) ^ (Λ''.card - Λ'.card)) •
            restrictOp s₀ (Λ' : Set X) f := by
    have hinner : ∀ Λ' ∈ Λ.powerset,
        (∑ Λ'' ∈ Λ.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ''), (-1 : ℝ) ^ (Λ''.card - Λ'.card)) •
          restrictOp s₀ (Λ' : Set X) f =
        ∑ Λ'' ∈ Λ.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ''),
          (-1 : ℝ) ^ (Λ''.card - Λ'.card) • restrictOp s₀ (Λ' : Set X) f :=
      fun _ _ ↦ Finset.sum_smul
    rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.1, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rfl
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter]
        at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨hq.2.1, hq.2.2⟩
    · intro _ _
      rfl
  rw [hswap]
  have hterm : ∀ Λ' ∈ Λ.powerset,
      (∑ Λ'' ∈ Λ.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ''), (-1 : ℝ) ^ (Λ''.card - Λ'.card)) •
        restrictOp s₀ (Λ' : Set X) f =
      if Λ' = Λ then restrictOp s₀ (Λ : Set X) f else 0 := by
    intro Λ' hΛ'
    by_cases heq : Λ' = Λ
    · subst heq
      have hfilt : Λ'.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ'') = {Λ'} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
          fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
      simp only [ite_true]
      rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_smul]
    · simp only [heq, ite_false]
      have hsub : Λ' ⊆ Λ := Finset.mem_powerset.mp hΛ'
      have hvan :
          ∑ Λ'' ∈ Λ.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ''), (-1 : ℝ) ^ (Λ''.card - Λ'.card) = 0 := by
        have hbij :
            ∑ Λ'' ∈ Λ.powerset.filter (fun Λ'' ↦ Λ' ⊆ Λ''), (-1 : ℝ) ^ (Λ''.card - Λ'.card) =
              ∑ D ∈ (Λ \ Λ').powerset, (-1 : ℝ) ^ D.card := by
          refine Finset.sum_nbij (fun Λ'' ↦ Λ'' \ Λ') ?_ ?_ ?_ ?_
          · intro Λ'' hΛ''
            simp only [Finset.mem_filter, Finset.mem_powerset] at hΛ'' ⊢
            exact Finset.sdiff_subset_sdiff hΛ''.1 Finset.Subset.rfl
          · intro A₁ hA₁ A₂ hA₂ heq'
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
            dsimp only at heq'
            have h1 := Finset.sdiff_union_of_subset hA₁.2
            have h2 := Finset.sdiff_union_of_subset hA₂.2
            rw [← h1, ← h2, heq']
          · intro D hD
            simp only [Finset.mem_coe, Finset.mem_powerset] at hD
            refine ⟨D ∪ Λ', ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (hD.trans Finset.sdiff_subset) hsub,
                Finset.subset_union_right⟩
            · have hdisj : Disjoint D Λ' :=
                Finset.disjoint_of_subset_left hD Finset.sdiff_disjoint
              exact Finset.union_sdiff_cancel_right hdisj
          · intro Λ'' hΛ''
            simp only [Finset.mem_filter, Finset.mem_powerset] at hΛ''
            rw [Finset.card_sdiff_of_subset hΛ''.2]
        rw [hbij]
        exact sum_powerset_neg_one_pow_card_eq_zero (Λ \ Λ')
          (Finset.sdiff_nonempty.mpr fun h ↦ heq (Finset.Subset.antisymm hsub h))
      rw [hvan, zero_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- The exact-support expansion of $f \in C(S^X_*)$ recovers $f$ on $S^X_*$. -/
theorem exactSupportSum_component (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) :
    exactSupportSum (exactSupportComponent s₀ f) = f := by
  ext η
  have h1 := congrFun (sum_exactSupportComponent_eq_restrictOp s₀ f η.supp) η
  simp only [Finset.sum_apply, restrictOp_apply] at h1
  rw [exactSupportSum_def, h1, restrictFiniteConfig_eq_self_of_supp_subset Finset.Subset.rfl]

/-- Uniqueness of the exact-support components: if $f = \sum_\Lambda g_\Lambda$ with each
$g_\Lambda \in C_\Lambda(S^X_*)$, then $g_\Lambda = f^*_\Lambda$ for every $\Lambda \in
\mathrm{Finset}\, X$. -/
theorem exactSupportComponent_eq_of_sum_eq {s₀ : S} {f : FiniteSupportConfig S X s₀ → ℝ}
    {g : Finset X → FiniteSupportConfig S X s₀ → ℝ}
    (hg : ∀ Λ, IsExactSupport s₀ Λ (g Λ)) (hsum : exactSupportSum g = f) (Λ : Finset X) :
    g Λ = exactSupportComponent s₀ f Λ := by
  classical
  have hrec : ∀ A : Finset X, restrictOp s₀ (A : Set X) f = ∑ B ∈ A.powerset, g B := by
    intro A
    rw [← hsum]
    exact exactSupportSum_restrictOp hg A
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    have h1 := hrec Λ
    have h2 := sum_exactSupportComponent_eq_restrictOp s₀ f Λ
    have h3 : ∑ B ∈ Λ.powerset, g B = ∑ B ∈ Λ.powerset, exactSupportComponent s₀ f B :=
      h1.symm.trans h2.symm
    have hss : ∀ B ∈ Λ.ssubsets, g B = exactSupportComponent s₀ f B :=
      fun B hB ↦ ih B (Finset.mem_ssubsets.mp hB)
    have hsplit1 : ∑ B ∈ Λ.powerset, g B = g Λ + ∑ B ∈ Λ.ssubsets, g B := by
      have hins : Λ.powerset = insert Λ Λ.ssubsets := by
        ext B
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h ↦ eq_or_ssubset_of_subset h,
          fun h ↦ h.elim (fun e ↦ e ▸ Finset.Subset.rfl) le_of_lt⟩
      rw [hins, Finset.sum_insert (by simp)]
    have hsplit2 : ∑ B ∈ Λ.powerset, exactSupportComponent s₀ f B =
        exactSupportComponent s₀ f Λ + ∑ B ∈ Λ.ssubsets, exactSupportComponent s₀ f B := by
      have hins : Λ.powerset = insert Λ Λ.ssubsets := by
        ext B
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
        exact ⟨fun h ↦ eq_or_ssubset_of_subset h,
          fun h ↦ h.elim (fun e ↦ e ▸ Finset.Subset.rfl) le_of_lt⟩
      rw [hins, Finset.sum_insert (by simp)]
    rw [hsplit1, hsplit2, Finset.sum_congr rfl hss] at h3
    exact add_right_cancel h3

/-- Proposition `prop: expansion`: Every function $f \in C(S^X_*)$ has a unique family of
exact-support components $(f^*_\Lambda)_{\Lambda \in \mathscr{I}}$ with
$f^*_\Lambda \in C_\Lambda(S^X_*)$ whose exact-support sum equals $f$. -/
theorem existsUnique_exactSupport_expansion (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) :
    ∃! g : Finset X → FiniteSupportConfig S X s₀ → ℝ,
      (∀ Λ, IsExactSupport s₀ Λ (g Λ)) ∧ exactSupportSum g = f := by
  refine ⟨exactSupportComponent s₀ f,
    ⟨exactSupportComponent_isExactSupport s₀ f, exactSupportSum_component s₀ f⟩, ?_⟩
  rintro g ⟨hg, hsum⟩
  funext Λ
  exact exactSupportComponent_eq_of_sum_eq hg hsum Λ

/-- For a function $f$ already having exact support $\Lambda$, its own exact-support expansion has
only the $\Lambda$-component nonzero. -/
theorem exactSupportComponent_of_isExactSupport {s₀ : S} {Λ : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsExactSupport s₀ Λ f) (Λ' : Finset X) :
    exactSupportComponent s₀ f Λ' =
      @ite _ (Λ' = Λ) (Classical.propDecidable (Λ' = Λ)) f 0 := by
  classical
  let g : Finset X → FiniteSupportConfig S X s₀ → ℝ := fun A ↦ if A = Λ then f else 0
  have hg : ∀ A, IsExactSupport s₀ A (g A) := by
    intro A
    by_cases hA : A = Λ
    · subst hA
      simpa [g] using hf
    · simp only [g, hA, ite_false]
      exact (exactSupportSubmodule S X s₀ A).zero_mem
  have hsum : exactSupportSum g = f := by
    ext η
    rw [exactSupportSum_def]
    by_cases hsub : Λ ⊆ η.supp
    · have hmem : Λ ∈ η.supp.powerset := Finset.mem_powerset.mpr hsub
      rw [Finset.sum_eq_single Λ]
      · simp [g]
      · intro A _ hne
        simp [g, hne]
      · intro hnot
        exact False.elim (hnot hmem)
    · have hzero : f η = 0 := hf.apply_eq_zero_of_not_subset hsub
      rw [hzero]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hne : A ≠ Λ := fun heq ↦ hsub (heq ▸ Finset.mem_powerset.mp hA)
      simp [g, hne]
  have heq := (exactSupportComponent_eq_of_sum_eq hg hsum Λ').symm
  by_cases h : Λ' = Λ
  · simp only [g, h, ite_true] at heq ⊢
    exact heq
  · simp only [g, h, ite_false] at heq ⊢
    exact heq

theorem exactSupportComponent_of_isExactSupport_self {s₀ : S} {Λ : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsExactSupport s₀ Λ f) :
    exactSupportComponent s₀ f Λ = f := by
  simpa using exactSupportComponent_of_isExactSupport hf Λ

theorem exactSupportComponent_of_isExactSupport_ne {s₀ : S} {Λ Λ' : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsExactSupport s₀ Λ f) (hne : Λ' ≠ Λ) :
    exactSupportComponent s₀ f Λ' = 0 := by
  simpa [hne] using exactSupportComponent_of_isExactSupport hf Λ'

/-- If $f \in C(S^\Lambda)$, then $f^*_{\Lambda'} = 0$ whenever $\Lambda' \not\subseteq \Lambda$. -/
theorem exactSupportComponent_eq_zero_of_isFiniteLocalOn {s₀ : S} {Λ Λ' : Finset X}
    {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsFiniteLocalOn (Λ : Set X) f)
    (hnot : ¬ (Λ' ⊆ Λ)) : exactSupportComponent s₀ f Λ' = 0 := by
  classical
  let g : Finset X → FiniteSupportConfig S X s₀ → ℝ :=
    fun A ↦ if A ⊆ Λ then exactSupportComponent s₀ f A else 0
  have hg : ∀ A, IsExactSupport s₀ A (g A) := by
    intro A
    by_cases hA : A ⊆ Λ
    · simp only [g, hA, ite_true]
      exact exactSupportComponent_isExactSupport s₀ f A
    · simp only [g, hA, ite_false]
      exact (exactSupportSubmodule S X s₀ A).zero_mem
  have hsum : exactSupportSum g = f := by
    ext η
    have h1 := congrFun (sum_exactSupportComponent_eq_restrictOp s₀ f Λ) η
    rw [restrictOp_eq_self_of_isFiniteLocalOn hf] at h1
    simp only [Finset.sum_apply] at h1
    rw [← h1]
    have hpow := exactSupportSum_eq_sum_powerset hg η (Λ₀ := η.supp ∪ Λ) Finset.subset_union_left
    rw [hpow]
    have hsub : ∑ A ∈ Λ.powerset, g A η = ∑ A ∈ (η.supp ∪ Λ).powerset, g A η := by
      refine Finset.sum_subset (Finset.powerset_mono.mpr Finset.subset_union_right) ?_
      intro A _ hnotA
      rw [Finset.mem_powerset] at hnotA
      simp [g, hnotA]
    rw [← hsub]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    simp [g, Finset.mem_powerset.mp hA]
  have heq := exactSupportComponent_eq_of_sum_eq hg hsum Λ'
  simpa [g, hnot] using heq.symm

end ExactSupport

end Papers.arxiv_2408_12886
