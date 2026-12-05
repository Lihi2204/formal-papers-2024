module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.NoncommRing

/-!
# Cultured Sets, the Truncated Free Algebra, and the Jet Group

This module formalizes §§5–6 of Part II of S. S. Podkorytov, *Homotopy similarity of maps. Maps of
the circle* (`arXiv:2406.02526`), under standard Lean axioms.

## Main declarations

- `Culture`, `Culture.ofWeighted`, `Culture.prod`: filtered $\mathbb{Q}$-subalgebras
  $\Phi = (\Phi_s)_{s \ge 0}$ of $\mathbb{Q}^E$, weighted generation, and categorical products.
- `IsCulturalMorphism`, `IsCulturalImmersion`: cultural morphisms and cultural immersions, descent,
  and retraction criteria (`isCulturalImmersion_of_comp_eq_intToRatVec`).
- `ratWeightedCulture`, `intWeightedCulture`, `ratSingleCulture`, `intSingleCulture`,
  `weightedPolySubmodule`: weighted coordinate cultures $\mathbb{Q}^m_{s_1\dots s_m}$ and
  $\mathbb{Z}^m_{s_1\dots s_m}$, polynomial characterization, infinite-grid uniqueness
  (`mvPolynomial_eq_of_eval_eq_on_infinite_grid`), and unique rational extension
  (`existsUnique_ratExtension_of_intToRat`, `existsUnique_ratExtension_of_int`).
- `freeAlgHomogeneous`, `freeAlgIdeal`, `TruncFreeAlg`, `truncWordCoeff`, `truncHomogeneousProj`:
  the free $\mathbb{Q}$-algebra $\boldsymbol{A} = \mathbb{Q}\langle T_1, \dots, T_n\rangle$, its
  homogeneous pieces $\boldsymbol{A}_s$, ideals $\boldsymbol{A}^{(s)}$, and quotient
  $\boldsymbol{A}/\boldsymbol{A}^{(r+1)}$.
- `JetGroup`, `jetFiltration`, `jetCulture`, `isCulturalMorphism_jetMul`, `jetRatPow`,
  `isCulturalMorphism_jetZPow`, `exists_jetRatPow_isCulturalMorphism`: the unipotent jet group
  $\mathscr{U}$, filtration $\mathscr{U}^{(s)}$, coordinate culture, and cultural regularity of
  multiplication and integer / rational exponentiation.

## Source correspondence

- §5 (lines 831–951 of `sim-1.tex`): `Culture`, `IsCulturalMorphism`, `IsCulturalImmersion`,
  `ratWeightedCulture`, `intWeightedCulture`, `isCulturalMorphism_ratWeightedCulture_iff`,
  `isCulturalMorphism_intWeightedCulture_iff`, `isCulturalMorphism_of_comp_isCulturalImmersion`.
- §6 (lines 954–1181 of `sim-1.tex`): `TruncFreeAlg`, `JetGroup`, `jetFiltration`,
  `commutator_jetFiltration_le`, `lowerCentralSeries_jetGroup_le`, `jetCulture`;
  Lemma 6.1 (`isCulturalMorphism_jetMul`); Lemma 6.2 (`isCulturalMorphism_jetZPow`,
  `jetRatPow`, `exists_jetRatPow_isCulturalMorphism`).

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2406_02526

/-! ### 1. Cultured Sets, Categorical Operations, and Cultural Immersions -/

/-- A culture $\Phi = (\Phi_s)_{s \ge 0}$ on a type $E$ is a monotone $\mathbb{N}$-indexed
filtration of the $\mathbb{Q}$-algebra $E \to \mathbb{Q}$ by $\mathbb{Q}$-submodules containing $1$
in degree $0$ and closed under pointwise multiplication across degrees. -/
structure Culture (E : Type*) where
  /-- The degree-$s$ $\mathbb{Q}$-submodule $\Phi_s \subseteq (E \to \mathbb{Q})$. -/
  submodule : ℕ → Submodule ℚ (E → ℚ)
  /-- Monotonicity $\Phi_s \subseteq \Phi_t$ for $s \le t$. -/
  mono : Monotone submodule
  /-- Inclusion of the constant function $1$ in $\Phi_0$. -/
  one_mem : (1 : E → ℚ) ∈ submodule 0
  /-- Multiplicative grading $\Phi_s \cdot \Phi_t \subseteq \Phi_{s + t}$. -/
  mul_mem : ∀ {s t : ℕ} {f g : E → ℚ},
    f ∈ submodule s → g ∈ submodule t → f * g ∈ submodule (s + t)

namespace Culture

variable {E F : Type*}

@[ext] theorem ext {Φ₁ Φ₂ : Culture E} (h : ∀ s, Φ₁.submodule s = Φ₂.submodule s) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; congr; exact funext h

theorem one_mem_of_zero (Φ : Culture E) (s : ℕ) : (1 : E → ℚ) ∈ Φ.submodule s :=
  Φ.mono (Nat.zero_le s) Φ.one_mem

theorem const_mem (Φ : Culture E) (c : ℚ) (s : ℕ) : Function.const E c ∈ Φ.submodule s := by
  have heq : Function.const E c = c • (1 : E → ℚ) := by ext; simp
  rw [heq]; exact (Φ.submodule s).smul_mem c (Φ.one_mem_of_zero s)

theorem list_prod_mem (Φ : Culture E) {ι : Type*} (u : ι → (E → ℚ)) (w : ι → ℕ)
    (hu : ∀ i, u i ∈ Φ.submodule (w i)) :
    ∀ l : List ι, (l.map u).prod ∈ Φ.submodule (l.map w).sum
  | [] => by simpa using Φ.one_mem
  | i :: l => by
    simpa [List.map_cons, List.prod_cons, List.sum_cons] using
      Φ.mul_mem (hu i) (Φ.list_prod_mem u w hu l)

/-- The culture on $E$ generated by functions $u_i : E \to \mathbb{Q}$ of weights $w_i$. -/
def ofWeighted {ι : Type*} (u : ι → (E → ℚ)) (w : ι → ℕ) : Culture E where
  submodule s := Submodule.span ℚ
    {f : E → ℚ | ∃ l : List ι, (l.map w).sum ≤ s ∧ f = (l.map u).prod}
  mono s t hst := Submodule.span_mono fun _ ⟨l, hl, hf⟩ ↦ ⟨l, hl.trans hst, hf⟩
  one_mem := Submodule.subset_span ⟨[], le_rfl, rfl⟩
  mul_mem {s t f g} hf hg := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (Submodule.span ℚ {h : E → ℚ | ∃ l : List ι, (l.map w).sum ≤ s + t ∧ h = (l.map u).prod})
      _ _ (LinearMap.mul ℚ (E → ℚ)) ?_ f g hf hg
    rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
    exact Submodule.subset_span ⟨l₁ ++ l₂,
      by simp only [List.map_append, List.sum_append]; omega,
      by simp only [List.map_append, List.prod_append, LinearMap.mul_apply']⟩

theorem ofWeighted_submodule_def {ι : Type*} (u : ι → (E → ℚ)) (w : ι → ℕ) (s : ℕ) :
    (ofWeighted u w).submodule s = Submodule.span ℚ
      {f : E → ℚ | ∃ l : List ι, (l.map w).sum ≤ s ∧ f = (l.map u).prod} := by rw [ofWeighted]

theorem generator_mem_ofWeighted {ι : Type*} (u : ι → (E → ℚ)) (w : ι → ℕ) (i : ι) {s : ℕ}
    (hi : w i ≤ s) : u i ∈ (ofWeighted u w).submodule s := by
  rw [ofWeighted_submodule_def]; exact Submodule.subset_span ⟨[i], by simpa using hi, by simp⟩

/-- The categorical product culture on $E \times F$. -/
def prod (ΦE : Culture E) (ΦF : Culture F) : Culture (E × F) where
  submodule s := Submodule.span ℚ
    {h : E × F → ℚ | ∃ a b : ℕ, a + b ≤ s ∧
      ∃ u ∈ ΦE.submodule a, ∃ v ∈ ΦF.submodule b, h = fun p ↦ u p.1 * v p.2}
  mono s t hst := Submodule.span_mono fun _ ⟨a, b, hab, rest⟩ ↦ ⟨a, b, hab.trans hst, rest⟩
  one_mem := Submodule.subset_span ⟨0, 0, le_rfl, 1, ΦE.one_mem, 1, ΦF.one_mem, by ext; simp⟩
  mul_mem {s t f g} hf hg := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (Submodule.span ℚ {h : E × F → ℚ | ∃ a b : ℕ, a + b ≤ s + t ∧
        ∃ u ∈ ΦE.submodule a, ∃ v ∈ ΦF.submodule b, h = fun p ↦ u p.1 * v p.2})
      _ _ (LinearMap.mul ℚ (E × F → ℚ)) ?_ f g hf hg
    rintro _ ⟨a₁, b₁, h₁, u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨a₂, b₂, h₂, u₂, hu₂, v₂, hv₂, rfl⟩
    refine Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, by omega,
      u₁ * u₂, ΦE.mul_mem hu₁ hu₂, v₁ * v₂, ΦF.mul_mem hv₁ hv₂, ?_⟩
    ext p; simp only [LinearMap.mul_apply', Pi.mul_apply]; ring

theorem prod_submodule_def (ΦE : Culture E) (ΦF : Culture F) (s : ℕ) :
    (ΦE.prod ΦF).submodule s = Submodule.span ℚ
      {h : E × F → ℚ | ∃ a b : ℕ, a + b ≤ s ∧
        ∃ u ∈ ΦE.submodule a, ∃ v ∈ ΦF.submodule b, h = fun p ↦ u p.1 * v p.2} := by rw [prod]

end Culture

private def compRightLinearMap {E F : Type*} (g : E → F) : (F → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun u := u ∘ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma compRightLinearMap_list_prod {E F ι : Type*} (g : E → F) (u : ι → (F → ℚ)) :
    ∀ l : List ι, compRightLinearMap g (l.map u).prod = (l.map fun i ↦ u i ∘ g).prod
  | [] => rfl
  | i :: l => by
    ext x; have ih := congrFun (compRightLinearMap_list_prod g u l) x
    change (l.map u).prod (g x) = (l.map fun j ↦ u j ∘ g).prod x at ih
    change u i (g x) * (l.map u).prod (g x) = u i (g x) * (l.map fun j ↦ u j ∘ g).prod x; rw [ih]

/-- A map $g : E \to F$ between cultured sets is a cultural morphism if precomposition with $g$
maps $\Phi^F_s$ into $\Phi^E_s$ for every degree $s \ge 0$. -/
def IsCulturalMorphism {E F : Type*} (ΦE : Culture E) (ΦF : Culture F) (g : E → F) : Prop :=
  ∀ s : ℕ, ∀ u ∈ ΦF.submodule s, (u ∘ g) ∈ ΦE.submodule s

theorem isCulturalMorphism_def {E F : Type*} (ΦE : Culture E) (ΦF : Culture F) (g : E → F) :
    IsCulturalMorphism ΦE ΦF g = (∀ s : ℕ, ∀ u ∈ ΦF.submodule s, (u ∘ g) ∈ ΦE.submodule s) := by
  rw [IsCulturalMorphism]

@[simp, grind =] theorem isCulturalMorphism_iff {E F : Type*} (ΦE : Culture E) (ΦF : Culture F)
    (g : E → F) : IsCulturalMorphism ΦE ΦF g ↔
      ∀ s : ℕ, ∀ u ∈ ΦF.submodule s, (u ∘ g) ∈ ΦE.submodule s := by rw [IsCulturalMorphism]

/-- A cultural immersion $g : E \to F$ is a cultural morphism whose induced pullback maps
$\Phi^F_s$ surjectively onto $\Phi^E_s$ in every degree $s \ge 0$. -/
def IsCulturalImmersion {E F : Type*} (ΦE : Culture E) (ΦF : Culture F) (g : E → F) : Prop :=
  IsCulturalMorphism ΦE ΦF g ∧ ∀ s : ℕ, ∀ v ∈ ΦE.submodule s, ∃ u ∈ ΦF.submodule s, u ∘ g = v

theorem isCulturalImmersion_def {E F : Type*} (ΦE : Culture E) (ΦF : Culture F) (g : E → F) :
    IsCulturalImmersion ΦE ΦF g = (IsCulturalMorphism ΦE ΦF g ∧
      ∀ s : ℕ, ∀ v ∈ ΦE.submodule s, ∃ u ∈ ΦF.submodule s, u ∘ g = v) := by
  rw [IsCulturalImmersion]

@[simp, grind =] theorem isCulturalImmersion_iff {E F : Type*} (ΦE : Culture E) (ΦF : Culture F)
    (g : E → F) : IsCulturalImmersion ΦE ΦF g ↔ IsCulturalMorphism ΦE ΦF g ∧
      ∀ s : ℕ, ∀ v ∈ ΦE.submodule s, ∃ u ∈ ΦF.submodule s, u ∘ g = v := by
  rw [IsCulturalImmersion]

section CategoricalProperties

variable {D E F G E₁ E₂ F₁ F₂ : Type*}

theorem isCulturalMorphism_id (Φ : Culture E) : IsCulturalMorphism Φ Φ id := fun _ _ hu ↦ hu
theorem IsCulturalMorphism.comp {ΦD : Culture D} {ΦE : Culture E} {ΦF : Culture F}
    {g : E → F} {f : D → E} (hg : IsCulturalMorphism ΦE ΦF g)
    (hf : IsCulturalMorphism ΦD ΦE f) : IsCulturalMorphism ΦD ΦF (g ∘ f) :=
  fun s u hu ↦ hf s (u ∘ g) (hg s u hu)
theorem isCulturalMorphism_const (ΦE : Culture E) (ΦF : Culture F) (y₀ : F) :
    IsCulturalMorphism ΦE ΦF (fun _ ↦ y₀) := fun s u _ ↦ ΦE.const_mem (u y₀) s

theorem isCulturalMorphism_ofWeighted_iff {ι : Type*} (ΦE : Culture E)
    (u : ι → (F → ℚ)) (w : ι → ℕ) (g : E → F) :
    IsCulturalMorphism ΦE (Culture.ofWeighted u w) g ↔
      ∀ i : ι, (u i ∘ g) ∈ ΦE.submodule (w i) := by
  refine ⟨fun hg i ↦ hg (w i) (u i) (Culture.generator_mem_ofWeighted u w i le_rfl),
    fun h s v hv ↦ ?_⟩
  rw [Culture.ofWeighted_submodule_def] at hv
  change compRightLinearMap g v ∈ ΦE.submodule s
  rw [← Submodule.mem_comap]; refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨l, hl, rfl⟩; change compRightLinearMap g (l.map u).prod ∈ ΦE.submodule s
  rw [compRightLinearMap_list_prod]
  exact ΦE.mono hl (ΦE.list_prod_mem (fun i ↦ u i ∘ g) w h l)

theorem isCulturalMorphism_fst (ΦE : Culture E) (ΦF : Culture F) :
    IsCulturalMorphism (ΦE.prod ΦF) ΦE Prod.fst := fun s u hu ↦ by
  rw [Culture.prod_submodule_def]
  exact Submodule.subset_span ⟨s, 0, by omega, u, hu, 1, ΦF.one_mem, by ext; simp⟩
theorem isCulturalMorphism_snd (ΦE : Culture E) (ΦF : Culture F) :
    IsCulturalMorphism (ΦE.prod ΦF) ΦF Prod.snd := fun s v hv ↦ by
  rw [Culture.prod_submodule_def]
  exact Submodule.subset_span ⟨0, s, by omega, 1, ΦE.one_mem, v, hv, by ext; simp⟩

theorem IsCulturalMorphism.prodMk {ΦD : Culture D} {ΦE : Culture E} {ΦF : Culture F}
    {f : D → E} {g : D → F} (hf : IsCulturalMorphism ΦD ΦE f)
    (hg : IsCulturalMorphism ΦD ΦF g) :
    IsCulturalMorphism ΦD (ΦE.prod ΦF) (fun d ↦ (f d, g d)) := by
  intro s h hh; rw [Culture.prod_submodule_def] at hh
  change compRightLinearMap (fun d ↦ (f d, g d)) h ∈ ΦD.submodule s
  rw [← Submodule.mem_comap]; refine (Submodule.span_le.mpr ?_) hh
  rintro _ ⟨a, b, hab, u, hu, v, hv, rfl⟩
  exact ΦD.mono hab (ΦD.mul_mem (hf a u hu) (hg b v hv))

theorem isCulturalMorphism_prodMk_iff {ΦD : Culture D} {ΦE : Culture E} {ΦF : Culture F}
    {f : D → E} {g : D → F} :
    IsCulturalMorphism ΦD (ΦE.prod ΦF) (fun d ↦ (f d, g d)) ↔
      IsCulturalMorphism ΦD ΦE f ∧ IsCulturalMorphism ΦD ΦF g :=
  ⟨fun h ↦ ⟨(isCulturalMorphism_fst ΦE ΦF).comp h, (isCulturalMorphism_snd ΦE ΦF).comp h⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

theorem IsCulturalMorphism.prodMap {ΦE₁ : Culture E₁} {ΦE₂ : Culture E₂}
    {ΦF₁ : Culture F₁} {ΦF₂ : Culture F₂} {f : E₁ → F₁} {g : E₂ → F₂}
    (hf : IsCulturalMorphism ΦE₁ ΦF₁ f) (hg : IsCulturalMorphism ΦE₂ ΦF₂ g) :
    IsCulturalMorphism (ΦE₁.prod ΦE₂) (ΦF₁.prod ΦF₂) (Prod.map f g) :=
  (hf.comp (isCulturalMorphism_fst ΦE₁ ΦE₂)).prodMk (hg.comp (isCulturalMorphism_snd ΦE₁ ΦE₂))

theorem IsCulturalImmersion.isCulturalMorphism {ΦE : Culture E} {ΦF : Culture F} {g : E → F}
    (hg : IsCulturalImmersion ΦE ΦF g) : IsCulturalMorphism ΦE ΦF g := hg.1
theorem isCulturalImmersion_id (Φ : Culture E) : IsCulturalImmersion Φ Φ id :=
  ⟨isCulturalMorphism_id Φ, fun _ v hv ↦ ⟨v, hv, rfl⟩⟩
theorem IsCulturalImmersion.comp {ΦD : Culture D} {ΦE : Culture E} {ΦF : Culture F}
    {g : E → F} {f : D → E} (hg : IsCulturalImmersion ΦE ΦF g)
    (hf : IsCulturalImmersion ΦD ΦE f) : IsCulturalImmersion ΦD ΦF (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun s w hw ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := hf.2 s w hw; obtain ⟨u, hu, rfl⟩ := hg.2 s v hv; exact ⟨u, hu, rfl⟩

/-- Descent along a cultural immersion. -/
theorem isCulturalMorphism_of_comp_isCulturalImmersion {ΦD : Culture D} {ΦE : Culture E}
    {ΦF : Culture F} {g : E → F} {f : D → E} (hg : IsCulturalImmersion ΦE ΦF g)
    (hgf : IsCulturalMorphism ΦD ΦF (g ∘ f)) : IsCulturalMorphism ΦD ΦE f := by
  intro s v hv; obtain ⟨u, hu, rfl⟩ := hg.2 s v hv; exact hgf s u hu

/-- First-factor immersion law for compositions. -/
theorem isCulturalImmersion_of_comp {ΦE : Culture E} {ΦF : Culture F} {ΦG : Culture G}
    {g : E → F} {h : F → G} (hg : IsCulturalMorphism ΦE ΦF g)
    (hh : IsCulturalMorphism ΦF ΦG h) (hhg : IsCulturalImmersion ΦE ΦG (h ∘ g)) :
    IsCulturalImmersion ΦE ΦF g := by
  refine ⟨hg, fun s v hv ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hhg.2 s v hv; exact ⟨w ∘ h, hh s w hw, rfl⟩

end CategoricalProperties

/-! ### 2. Standard Weighted Coordinate Cultures and Polynomial Characterization -/

/-- The standard weighted coordinate culture $\mathbb{Q}^m_{s_1\dots s_m}$ on `Fin m → ℚ`. -/
def ratWeightedCulture {m : ℕ} (s : Fin m → ℕ) : Culture (Fin m → ℚ) :=
  Culture.ofWeighted (fun i x ↦ x i) s
/-- The standard weighted coordinate culture $\mathbb{Z}^m_{s_1\dots s_m}$ on `Fin m → ℤ`. -/
def intWeightedCulture {m : ℕ} (s : Fin m → ℕ) : Culture (Fin m → ℤ) :=
  Culture.ofWeighted (fun i x ↦ (x i : ℚ)) s
/-- The single-coordinate weighted culture $\mathbb{Q}_s$ on `ℚ`. -/
def ratSingleCulture (s : ℕ) : Culture ℚ :=
  Culture.ofWeighted (fun _ : Unit ↦ id) (fun _ ↦ s)
/-- The single-coordinate weighted culture $\mathbb{Z}_s$ on `ℤ`. -/
def intSingleCulture (s : ℕ) : Culture ℤ :=
  Culture.ofWeighted (fun _ : Unit ↦ fun x : ℤ ↦ (x : ℚ)) (fun _ ↦ s)

theorem isCulturalMorphism_into_ratWeightedCulture_iff {E : Type*} {n : ℕ} (ΦE : Culture E)
    (t : Fin n → ℕ) (g : E → (Fin n → ℚ)) :
    IsCulturalMorphism ΦE (ratWeightedCulture t) g ↔
      ∀ j : Fin n, (fun e ↦ g e j) ∈ ΦE.submodule (t j) := by
  (conv_lhs => rw [ratWeightedCulture]); exact isCulturalMorphism_ofWeighted_iff ΦE _ t g
theorem isCulturalMorphism_into_intWeightedCulture_iff {E : Type*} {n : ℕ} (ΦE : Culture E)
    (t : Fin n → ℕ) (g : E → (Fin n → ℤ)) :
    IsCulturalMorphism ΦE (intWeightedCulture t) g ↔
      ∀ j : Fin n, (fun e ↦ (g e j : ℚ)) ∈ ΦE.submodule (t j) := by
  (conv_lhs => rw [intWeightedCulture]); exact isCulturalMorphism_ofWeighted_iff ΦE _ t g
theorem isCulturalMorphism_into_ratSingleCulture_iff {E : Type*} (ΦE : Culture E)
    (s : ℕ) (g : E → ℚ) : IsCulturalMorphism ΦE (ratSingleCulture s) g ↔ g ∈ ΦE.submodule s := by
  (conv_lhs => rw [ratSingleCulture])
  rw [isCulturalMorphism_ofWeighted_iff]; exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
theorem isCulturalMorphism_into_intSingleCulture_iff {E : Type*} (ΦE : Culture E)
    (s : ℕ) (g : E → ℤ) :
    IsCulturalMorphism ΦE (intSingleCulture s) g ↔ (fun e ↦ (g e : ℚ)) ∈ ΦE.submodule s := by
  (conv_lhs => rw [intSingleCulture])
  rw [isCulturalMorphism_ofWeighted_iff]; exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem ratCoord_mem {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (fun x : Fin m → ℚ ↦ x i) ∈ (ratWeightedCulture s).submodule (s i) := by
  rw [ratWeightedCulture]; exact Culture.generator_mem_ofWeighted _ s i le_rfl
theorem intCoord_mem {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    (fun x : Fin m → ℤ ↦ (x i : ℚ)) ∈ (intWeightedCulture s).submodule (s i) := by
  rw [intWeightedCulture]; exact Culture.generator_mem_ofWeighted _ s i le_rfl
theorem ratId_mem (s : ℕ) : (id : ℚ → ℚ) ∈ (ratSingleCulture s).submodule s := by
  rw [ratSingleCulture]; exact Culture.generator_mem_ofWeighted _ _ () le_rfl
theorem intId_mem (s : ℕ) : (fun x : ℤ ↦ (x : ℚ)) ∈ (intSingleCulture s).submodule s := by
  rw [intSingleCulture]; exact Culture.generator_mem_ofWeighted _ _ () le_rfl

/-- Coordinatewise inclusion $\mathbb{Z}^m \hookrightarrow \mathbb{Q}^m$. -/
def intToRatVec {m : ℕ} (x : Fin m → ℤ) : Fin m → ℚ := fun i ↦ (x i : ℚ)
@[simp] theorem intToRatVec_apply {m : ℕ} (x : Fin m → ℤ) (i : Fin m) :
    intToRatVec x i = (x i : ℚ) := by rw [intToRatVec]

theorem isCulturalMorphism_intToRatVec {m : ℕ} (s : Fin m → ℕ) :
    IsCulturalMorphism (intWeightedCulture s) (ratWeightedCulture s) intToRatVec :=
  (isCulturalMorphism_into_ratWeightedCulture_iff _ s _).mpr fun i ↦ by
    simpa [intToRatVec_apply] using intCoord_mem s i

/-- The inclusion $\mathbb{Z}^m_s \to \mathbb{Q}^m_s$ is a cultural immersion. -/
theorem isCulturalImmersion_intToRatVec {m : ℕ} (s : Fin m → ℕ) :
    IsCulturalImmersion (intWeightedCulture s) (ratWeightedCulture s) intToRatVec := by
  refine ⟨isCulturalMorphism_intToRatVec s, fun d v hv ↦ ?_⟩
  let S := ((ratWeightedCulture s).submodule d).map (compRightLinearMap intToRatVec)
  have hle : (intWeightedCulture s).submodule d ≤ S := by
    rw [intWeightedCulture, Culture.ofWeighted_submodule_def, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map fun i (y : Fin m → ℚ) ↦ y i).prod,
      by rw [ratWeightedCulture, Culture.ofWeighted_submodule_def]
         exact Submodule.subset_span ⟨l, hl, rfl⟩, ?_⟩
    have hfun : (fun i ↦ (fun y : Fin m → ℚ ↦ y i) ∘ intToRatVec) =
        fun i (x : Fin m → ℤ) ↦ (x i : ℚ) := by ext i x; simp
    rw [compRightLinearMap_list_prod, hfun]
  obtain ⟨u, hu, heq⟩ := hle hv; exact ⟨u, hu, heq⟩

/-- Retraction criterion for cultural immersions out of $\mathbb{Z}^m_s$. -/
theorem isCulturalImmersion_of_comp_eq_intToRatVec {E : Type*} {m : ℕ} {s : Fin m → ℕ}
    {ΦE : Culture E} {η : (Fin m → ℤ) → E} {θ : E → (Fin m → ℚ)}
    (hη : IsCulturalMorphism (intWeightedCulture s) ΦE η)
    (hθ : IsCulturalMorphism ΦE (ratWeightedCulture s) θ)
    (hcomp : θ ∘ η = intToRatVec) :
    IsCulturalImmersion (intWeightedCulture s) ΦE η :=
  isCulturalImmersion_of_comp hη hθ (hcomp ▸ isCulturalImmersion_intToRatVec s)

theorem isCulturalMorphism_intCast_single (s : ℕ) :
    IsCulturalMorphism (intSingleCulture s) (ratSingleCulture s) (Int.cast : ℤ → ℚ) :=
  (isCulturalMorphism_into_ratSingleCulture_iff _ s _).mpr (intId_mem s)

theorem isCulturalImmersion_intCast_single (s : ℕ) :
    IsCulturalImmersion (intSingleCulture s) (ratSingleCulture s) (Int.cast : ℤ → ℚ) := by
  refine ⟨isCulturalMorphism_intCast_single s, fun d v hv ↦ ?_⟩
  let S := ((ratSingleCulture s).submodule d).map (compRightLinearMap (Int.cast : ℤ → ℚ))
  have hle : (intSingleCulture s).submodule d ≤ S := by
    rw [intSingleCulture, Culture.ofWeighted_submodule_def, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map fun _ ↦ (id : ℚ → ℚ)).prod,
      by rw [ratSingleCulture, Culture.ofWeighted_submodule_def]
         exact Submodule.subset_span ⟨l, hl, rfl⟩,
      compRightLinearMap_list_prod (Int.cast : ℤ → ℚ) (fun _ ↦ id) l⟩
  obtain ⟨u, hu, heq⟩ := hle hv; exact ⟨u, hu, heq⟩

theorem isCulturalMorphism_affine_ratSingleCulture (s : ℕ) (a b : ℚ) :
    IsCulturalMorphism (ratSingleCulture s) (ratSingleCulture s) (fun x ↦ a * x + b) := by
  rw [isCulturalMorphism_into_ratSingleCulture_iff]
  have hlin : (fun x : ℚ ↦ a * x + b) = a • id + Function.const ℚ b := by ext x; simp
  rw [hlin]
  exact add_mem (((ratSingleCulture s).submodule s).smul_mem a (ratId_mem s))
    ((ratSingleCulture s).const_mem b s)

section CoordinateBridges

theorem isCulturalMorphism_finOneEval_rat (s : ℕ) :
    IsCulturalMorphism (ratWeightedCulture ![s]) (ratSingleCulture s) (fun x : Fin 1 → ℚ ↦ x 0) :=
  (isCulturalMorphism_into_ratSingleCulture_iff _ s _).mpr (ratCoord_mem ![s] 0)
theorem isCulturalMorphism_finOneConst_rat (s : ℕ) :
    IsCulturalMorphism (ratSingleCulture s) (ratWeightedCulture ![s]) (fun q _ ↦ q) :=
  (isCulturalMorphism_into_ratWeightedCulture_iff _ ![s] _).mpr fun i ↦
    Fin.eq_zero i ▸ ratId_mem s
theorem isCulturalMorphism_head_rat {m : ℕ} (s : Fin (m + 1) → ℕ) :
    IsCulturalMorphism (ratWeightedCulture s) (ratSingleCulture (s 0)) (fun x ↦ x 0) :=
  (isCulturalMorphism_into_ratSingleCulture_iff _ (s 0) _).mpr (ratCoord_mem s 0)
theorem isCulturalMorphism_tail_rat {m : ℕ} (s : Fin (m + 1) → ℕ) :
    IsCulturalMorphism (ratWeightedCulture s) (ratWeightedCulture (Fin.tail s)) Fin.tail :=
  (isCulturalMorphism_into_ratWeightedCulture_iff _ _ _).mpr fun i ↦ ratCoord_mem s i.succ
theorem isCulturalMorphism_head_int {m : ℕ} (s : Fin (m + 1) → ℕ) :
    IsCulturalMorphism (intWeightedCulture s) (intSingleCulture (s 0)) (fun x ↦ x 0) :=
  (isCulturalMorphism_into_intSingleCulture_iff _ (s 0) _).mpr (intCoord_mem s 0)
theorem isCulturalMorphism_tail_int {m : ℕ} (s : Fin (m + 1) → ℕ) :
    IsCulturalMorphism (intWeightedCulture s) (intWeightedCulture (Fin.tail s)) Fin.tail :=
  (isCulturalMorphism_into_intWeightedCulture_iff _ _ _).mpr fun i ↦ intCoord_mem s i.succ
theorem isCulturalMorphism_cons_rat {m : ℕ} (s₀ : ℕ) (s : Fin m → ℕ) :
    IsCulturalMorphism ((ratSingleCulture s₀).prod (ratWeightedCulture s))
      (ratWeightedCulture (Fin.cons s₀ s)) (fun p ↦ Fin.cons p.1 p.2) :=
  (isCulturalMorphism_into_ratWeightedCulture_iff _ _ _).mpr <| Fin.cases
    (isCulturalMorphism_fst _ _ s₀ id (ratId_mem s₀))
    (fun j ↦ isCulturalMorphism_snd _ _ (s j) (fun x : Fin m → ℚ ↦ x j) (ratCoord_mem s j))
theorem isCulturalMorphism_uncons_rat {m : ℕ} (s : Fin (m + 1) → ℕ) :
    IsCulturalMorphism (ratWeightedCulture s)
      ((ratSingleCulture (s 0)).prod (ratWeightedCulture (Fin.tail s)))
      (fun x ↦ (x 0, Fin.tail x)) :=
  (isCulturalMorphism_head_rat s).prodMk (isCulturalMorphism_tail_rat s)
theorem isCulturalMorphism_cons_int {m : ℕ} (s₀ : ℕ) (s : Fin m → ℕ) :
    IsCulturalMorphism ((intSingleCulture s₀).prod (intWeightedCulture s))
      (intWeightedCulture (Fin.cons s₀ s)) (fun p ↦ Fin.cons p.1 p.2) :=
  (isCulturalMorphism_into_intWeightedCulture_iff _ _ _).mpr <| Fin.cases
    (isCulturalMorphism_fst _ _ s₀ (fun x : ℤ ↦ (x : ℚ)) (intId_mem s₀))
    (fun j ↦ isCulturalMorphism_snd _ _ (s j) (fun x : Fin m → ℤ ↦ (x j : ℚ)) (intCoord_mem s j))
theorem isCulturalMorphism_uncons_int {m : ℕ} (s : Fin (m + 1) → ℕ) :
    IsCulturalMorphism (intWeightedCulture s)
      ((intSingleCulture (s 0)).prod (intWeightedCulture (Fin.tail s)))
      (fun x ↦ (x 0, Fin.tail x)) :=
  (isCulturalMorphism_head_int s).prodMk (isCulturalMorphism_tail_int s)

theorem isCulturalMorphism_append_rat {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ) :
    IsCulturalMorphism ((ratWeightedCulture s).prod (ratWeightedCulture t))
      (ratWeightedCulture (Fin.append s t)) (fun p ↦ Fin.append p.1 p.2) := by
  rw [isCulturalMorphism_into_ratWeightedCulture_iff]; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
  · have heq : (fun e : (Fin m → ℚ) × (Fin n → ℚ) ↦ Fin.append e.1 e.2 (Fin.castAdd n i)) =
        (fun x : Fin m → ℚ ↦ x i) ∘ Prod.fst := funext fun e ↦ Fin.append_left e.1 e.2 i
    rw [Fin.append_left, heq]; exact isCulturalMorphism_fst _ _ (s i) _ (ratCoord_mem s i)
  · have heq : (fun e : (Fin m → ℚ) × (Fin n → ℚ) ↦ Fin.append e.1 e.2 (Fin.natAdd m j)) =
        (fun y : Fin n → ℚ ↦ y j) ∘ Prod.snd := funext fun e ↦ Fin.append_right e.1 e.2 j
    rw [Fin.append_right, heq]; exact isCulturalMorphism_snd _ _ (t j) _ (ratCoord_mem t j)

theorem isCulturalMorphism_unappend_rat {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ) :
    IsCulturalMorphism (ratWeightedCulture (Fin.append s t))
      ((ratWeightedCulture s).prod (ratWeightedCulture t))
      (fun x ↦ (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j))) :=
  IsCulturalMorphism.prodMk
    ((isCulturalMorphism_into_ratWeightedCulture_iff _ _ _).mpr fun i ↦ by
      have h := ratCoord_mem (Fin.append s t) (Fin.castAdd n i); rwa [Fin.append_left] at h)
    ((isCulturalMorphism_into_ratWeightedCulture_iff _ _ _).mpr fun j ↦ by
      have h := ratCoord_mem (Fin.append s t) (Fin.natAdd m j); rwa [Fin.append_right] at h)

theorem isCulturalMorphism_append_int {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ) :
    IsCulturalMorphism ((intWeightedCulture s).prod (intWeightedCulture t))
      (intWeightedCulture (Fin.append s t)) (fun p ↦ Fin.append p.1 p.2) := by
  rw [isCulturalMorphism_into_intWeightedCulture_iff]; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
  · have heq : (fun e : (Fin m → ℤ) × (Fin n → ℤ) ↦
        ((Fin.append e.1 e.2 (Fin.castAdd n i) : ℤ) : ℚ)) =
        (fun x : Fin m → ℤ ↦ (x i : ℚ)) ∘ Prod.fst :=
      funext fun e ↦ congrArg Int.cast (Fin.append_left e.1 e.2 i)
    rw [Fin.append_left, heq]; exact isCulturalMorphism_fst _ _ (s i) _ (intCoord_mem s i)
  · have heq : (fun e : (Fin m → ℤ) × (Fin n → ℤ) ↦
        ((Fin.append e.1 e.2 (Fin.natAdd m j) : ℤ) : ℚ)) =
        (fun y : Fin n → ℤ ↦ (y j : ℚ)) ∘ Prod.snd :=
      funext fun e ↦ congrArg Int.cast (Fin.append_right e.1 e.2 j)
    rw [Fin.append_right, heq]; exact isCulturalMorphism_snd _ _ (t j) _ (intCoord_mem t j)

theorem isCulturalMorphism_unappend_int {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ) :
    IsCulturalMorphism (intWeightedCulture (Fin.append s t))
      ((intWeightedCulture s).prod (intWeightedCulture t))
      (fun x ↦ (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd m j))) :=
  IsCulturalMorphism.prodMk
    ((isCulturalMorphism_into_intWeightedCulture_iff _ _ _).mpr fun i ↦ by
      have h := intCoord_mem (Fin.append s t) (Fin.castAdd n i); rwa [Fin.append_left] at h)
    ((isCulturalMorphism_into_intWeightedCulture_iff _ _ _).mpr fun j ↦ by
      have h := intCoord_mem (Fin.append s t) (Fin.natAdd m j); rwa [Fin.append_right] at h)

theorem isCulturalMorphism_finCast_rat {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : Fin m₂ → ℕ) :
    IsCulturalMorphism (ratWeightedCulture (s ∘ Fin.cast h)) (ratWeightedCulture s)
      (fun x i ↦ x (Fin.cast h.symm i)) := by subst h; exact isCulturalMorphism_id _
theorem isCulturalMorphism_finCast_int {m₁ m₂ : ℕ} (h : m₁ = m₂) (s : Fin m₂ → ℕ) :
    IsCulturalMorphism (intWeightedCulture (s ∘ Fin.cast h)) (intWeightedCulture s)
      (fun x i ↦ x (Fin.cast h.symm i)) := by subst h; exact isCulturalMorphism_id _

end CoordinateBridges

section WeightedPolynomials

/-- Polynomials in `MvPolynomial (Fin m) ℚ` of weighted degree $\le d$ under weights $s$. -/
def weightedPolySubmodule {m : ℕ} (s : Fin m → ℕ) (d : ℕ) :
    Submodule ℚ (MvPolynomial (Fin m) ℚ) where
  carrier := {P : MvPolynomial (Fin m) ℚ | ∀ μ ∈ P.support, (∑ i : Fin m, μ i * s i) ≤ d}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ μ hμ :=
    (Finset.mem_union.mp (MvPolynomial.support_add hμ)).elim (hP μ) (hQ μ)
  smul_mem' _ _ hP μ hμ := hP μ (MvPolynomial.support_smul hμ)

@[simp, grind =]
theorem mem_weightedPolySubmodule_iff {m : ℕ} {s : Fin m → ℕ} {d : ℕ}
    {P : MvPolynomial (Fin m) ℚ} :
    P ∈ weightedPolySubmodule s d ↔ ∀ μ ∈ P.support, (∑ i : Fin m, μ i * s i) ≤ d := by
  rw [weightedPolySubmodule]; rfl

theorem weightedPolySubmodule_mono {m : ℕ} (s : Fin m → ℕ) :
    Monotone (weightedPolySubmodule s) :=
  fun _ _ hd _ hP μ hμ ↦ ((mem_weightedPolySubmodule_iff.mp hP) μ hμ).trans hd

theorem C_mem_weightedPolySubmodule {m : ℕ} (s : Fin m → ℕ) (d : ℕ) (c : ℚ) :
    MvPolynomial.C c ∈ weightedPolySubmodule s d := by
  rw [mem_weightedPolySubmodule_iff]; intro μ hμ; rw [MvPolynomial.support_C] at hμ
  split_ifs at hμ <;> [simp at hμ; (rw [Finset.mem_singleton.mp hμ]; simp)]
theorem one_mem_weightedPolySubmodule {m : ℕ} (s : Fin m → ℕ) (d : ℕ) :
    (1 : MvPolynomial (Fin m) ℚ) ∈ weightedPolySubmodule s d := by
  rw [← MvPolynomial.C_1]; exact C_mem_weightedPolySubmodule s d 1
theorem X_mem_weightedPolySubmodule {m : ℕ} (s : Fin m → ℕ) (i : Fin m) :
    MvPolynomial.X i ∈ weightedPolySubmodule s (s i) := by
  classical
  rw [mem_weightedPolySubmodule_iff]; intro μ hμ
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at hμ; split_ifs at hμ with h10
  · exact (one_ne_zero h10).elim
  · rw [Finset.mem_singleton.mp hμ]; simp [Finsupp.single_apply]

theorem mul_mem_weightedPolySubmodule {m : ℕ} {s : Fin m → ℕ} {d₁ d₂ : ℕ}
    {P Q : MvPolynomial (Fin m) ℚ} (hP : P ∈ weightedPolySubmodule s d₁)
    (hQ : Q ∈ weightedPolySubmodule s d₂) :
    P * Q ∈ weightedPolySubmodule s (d₁ + d₂) := by
  classical
  rw [mem_weightedPolySubmodule_iff] at hP hQ ⊢; intro μ hμ
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ)
  have hsum : (∑ i : Fin m, (α + β) i * s i) =
      (∑ i : Fin m, α i * s i) + (∑ i : Fin m, β i * s i) := by
    simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  exact hsum ▸ Nat.add_le_add (hP α hα) (hQ β hβ)

theorem mem_weightedPolySubmodule_const_one_iff_totalDegree {m d : ℕ}
    {P : MvPolynomial (Fin m) ℚ} :
    P ∈ weightedPolySubmodule (fun _ : Fin m ↦ 1) d ↔ P.totalDegree ≤ d := by
  rw [mem_weightedPolySubmodule_iff, MvPolynomial.totalDegree, Finset.sup_le_iff]
  refine forall_congr' fun μ ↦ imp_congr_right fun _ ↦ ?_; simp [Finsupp.sum_fintype]

/-- Evaluation of multivariate polynomials on $\mathbb{Q}^m$ as a $\mathbb{Q}$-linear map. -/
def evalRatLinearMap (m : ℕ) : MvPolynomial (Fin m) ℚ →ₗ[ℚ] ((Fin m → ℚ) → ℚ) where
  toFun P x := MvPolynomial.eval x P; map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
/-- Evaluation of multivariate polynomials on $\mathbb{Z}^m$ as a $\mathbb{Q}$-linear map. -/
def evalIntLinearMap (m : ℕ) : MvPolynomial (Fin m) ℚ →ₗ[ℚ] ((Fin m → ℤ) → ℚ) where
  toFun P x := MvPolynomial.eval (intToRatVec x) P; map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem list_X_prod_mem_weightedPolySubmodule {m : ℕ} (s : Fin m → ℕ) :
    ∀ l : List (Fin m), (l.map (MvPolynomial.X : Fin m → MvPolynomial (Fin m) ℚ)).prod ∈
      weightedPolySubmodule s (l.map s).sum
  | [] => one_mem_weightedPolySubmodule s 0
  | i :: l => by
    simpa [List.map_cons, List.prod_cons, List.sum_cons] using mul_mem_weightedPolySubmodule
      (X_mem_weightedPolySubmodule s i) (list_X_prod_mem_weightedPolySubmodule s l)

private theorem evalRatLinearMap_list_X_prod {m : ℕ} :
    ∀ l : List (Fin m),
      evalRatLinearMap m (l.map MvPolynomial.X).prod = (l.map fun i (x : Fin m → ℚ) ↦ x i).prod
  | [] => by ext x; rw [evalRatLinearMap]; simp
  | i :: l => by
    ext x; rw [evalRatLinearMap]
    change MvPolynomial.eval x (MvPolynomial.X i * (l.map MvPolynomial.X).prod) =
      x i * (l.map fun j (y : Fin m → ℚ) ↦ y j).prod x
    rw [map_mul, MvPolynomial.eval_X]
    exact congrArg (x i * ·) (congrFun (evalRatLinearMap_list_X_prod l) x)

private theorem monomial_evalRat_mem {m : ℕ} (s : Fin m → ℕ) (μ : Fin m →₀ ℕ) :
    (fun x : Fin m → ℚ ↦ ∏ i : Fin m, x i ^ μ i) ∈
      (ratWeightedCulture s).submodule (∑ i : Fin m, μ i * s i) := by
  have hpow : ∀ (i : Fin m) (k : ℕ),
      (fun x : Fin m → ℚ ↦ x i ^ k) ∈ (ratWeightedCulture s).submodule (k * s i) := fun i k ↦ by
    induction k with
    | zero =>
      have h1 : (fun x : Fin m → ℚ ↦ x i ^ 0) = (1 : (Fin m → ℚ) → ℚ) := by ext; simp
      rw [h1, Nat.zero_mul]; exact (ratWeightedCulture s).one_mem
    | succ k ih =>
      have heq : (fun x : Fin m → ℚ ↦ x i ^ (k + 1)) = (fun x ↦ x i ^ k) * (fun x ↦ x i) := by
        ext x; rw [pow_succ, Pi.mul_apply]
      rw [heq, Nat.succ_mul]; exact (ratWeightedCulture s).mul_mem ih (ratCoord_mem s i)
  have hfin : ∀ L : List (Fin m), (fun x : Fin m → ℚ ↦ (L.map fun i ↦ x i ^ μ i).prod) ∈
      (ratWeightedCulture s).submodule (L.map fun i ↦ μ i * s i).sum := fun L ↦ by
    induction L with
    | nil => exact (ratWeightedCulture s).one_mem
    | cons i L ih =>
      have heq : (fun x : Fin m → ℚ ↦ ((i :: L).map fun j ↦ x j ^ μ j).prod) =
          (fun x ↦ x i ^ μ i) * (fun x ↦ (L.map fun j ↦ x j ^ μ j).prod) := by ext x; simp
      rw [heq, List.map_cons, List.sum_cons]
      exact (ratWeightedCulture s).mul_mem (hpow i (μ i)) ih
  simpa [Fin.prod_univ_def, Fin.sum_univ_def] using hfin (List.finRange m)

theorem ratWeightedCulture_submodule_eq {m : ℕ} (s : Fin m → ℕ) (d : ℕ) :
    (ratWeightedCulture s).submodule d =
      (weightedPolySubmodule s d).map (evalRatLinearMap m) := by
  apply le_antisymm
  · rw [ratWeightedCulture, Culture.ofWeighted_submodule_def, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨(l.map MvPolynomial.X).prod,
      weightedPolySubmodule_mono s hl (list_X_prod_mem_weightedPolySubmodule s l),
      evalRatLinearMap_list_X_prod l⟩
  · rintro _ ⟨P, hP, rfl⟩; have hP' := mem_weightedPolySubmodule_iff.mp hP
    rw [P.as_sum, map_sum]; refine sum_mem fun μ hμ ↦ ?_
    have heq : evalRatLinearMap m (MvPolynomial.monomial μ (P.coeff μ)) =
        P.coeff μ • fun x : Fin m → ℚ ↦ ∏ i : Fin m, x i ^ μ i := by
      ext x; rw [evalRatLinearMap]; simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    rw [heq]; exact ((ratWeightedCulture s).submodule d).smul_mem _
      ((ratWeightedCulture s).mono (hP' μ hμ) (monomial_evalRat_mem s μ))

theorem intWeightedCulture_submodule_eq {m : ℕ} (s : Fin m → ℕ) (d : ℕ) :
    (intWeightedCulture s).submodule d =
      (weightedPolySubmodule s d).map (evalIntLinearMap m) := by
  have hcomp : evalIntLinearMap m = (compRightLinearMap intToRatVec).comp (evalRatLinearMap m) := by
    ext P x; rw [evalIntLinearMap, evalRatLinearMap, compRightLinearMap]; rfl
  rw [hcomp, Submodule.map_comp, ← ratWeightedCulture_submodule_eq]; apply le_antisymm
  · rintro v hv; obtain ⟨u, hu, rfl⟩ := (isCulturalImmersion_intToRatVec s).2 d v hv
    exact ⟨u, hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩; exact isCulturalMorphism_intToRatVec s d u hu

/-- **Polynomial characterization of cultural morphisms $\mathbb{Q}^m_s \to \mathbb{Q}^n_t$**. -/
theorem isCulturalMorphism_ratWeightedCulture_iff {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ)
    (g : (Fin m → ℚ) → (Fin n → ℚ)) :
    IsCulturalMorphism (ratWeightedCulture s) (ratWeightedCulture t) g ↔
      ∀ j : Fin n, ∃ P ∈ weightedPolySubmodule s (t j),
        ∀ x : Fin m → ℚ, g x j = MvPolynomial.eval x P := by
  rw [isCulturalMorphism_into_ratWeightedCulture_iff]; refine forall_congr' fun j ↦ ?_
  rw [ratWeightedCulture_submodule_eq, Submodule.mem_map]
  exact ⟨fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, fun x ↦ by rw [← congrFun heq x, evalRatLinearMap]; rfl⟩,
    fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, funext fun x ↦ by rw [heq x, evalRatLinearMap]; rfl⟩⟩

/-- **Polynomial characterization of cultural morphisms $\mathbb{Z}^m_s \to \mathbb{Q}^n_t$**. -/
theorem isCulturalMorphism_intToRatWeightedCulture_iff {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ)
    (g : (Fin m → ℤ) → (Fin n → ℚ)) :
    IsCulturalMorphism (intWeightedCulture s) (ratWeightedCulture t) g ↔
      ∀ j : Fin n, ∃ P ∈ weightedPolySubmodule s (t j),
        ∀ x : Fin m → ℤ, g x j = MvPolynomial.eval (intToRatVec x) P := by
  rw [isCulturalMorphism_into_ratWeightedCulture_iff]; refine forall_congr' fun j ↦ ?_
  rw [intWeightedCulture_submodule_eq, Submodule.mem_map]
  exact ⟨fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, fun x ↦ by rw [← congrFun heq x, evalIntLinearMap]; rfl⟩,
    fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, funext fun x ↦ by rw [heq x, evalIntLinearMap]; rfl⟩⟩

/-- **Polynomial characterization of cultural morphisms $\mathbb{Z}^m_s \to \mathbb{Z}^n_t$**. -/
theorem isCulturalMorphism_intWeightedCulture_iff {m n : ℕ} (s : Fin m → ℕ) (t : Fin n → ℕ)
    (g : (Fin m → ℤ) → (Fin n → ℤ)) :
    IsCulturalMorphism (intWeightedCulture s) (intWeightedCulture t) g ↔
      ∀ j : Fin n, ∃ P ∈ weightedPolySubmodule s (t j),
        ∀ x : Fin m → ℤ, (g x j : ℚ) = MvPolynomial.eval (intToRatVec x) P := by
  rw [isCulturalMorphism_into_intWeightedCulture_iff]; refine forall_congr' fun j ↦ ?_
  rw [intWeightedCulture_submodule_eq, Submodule.mem_map]
  exact ⟨fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, fun x ↦ by rw [← congrFun heq x, evalIntLinearMap]; rfl⟩,
    fun ⟨P, hP, heq⟩ ↦ ⟨P, hP, funext fun x ↦ by rw [heq x, evalIntLinearMap]; rfl⟩⟩

/-- **Uniqueness of multivariate polynomials on infinite grids**. -/
theorem mvPolynomial_eq_of_eval_eq_on_infinite_grid {m : ℕ} (S : Fin m → Set ℚ)
    (hS : ∀ i : Fin m, (S i).Infinite) {P Q : MvPolynomial (Fin m) ℚ}
    (heval : ∀ x : Fin m → ℚ, (∀ i : Fin m, x i ∈ S i) →
      MvPolynomial.eval x P = MvPolynomial.eval x Q) : P = Q :=
  MvPolynomial.funext_set S hS fun x hx ↦ heval x fun i ↦ hx i trivial

theorem infinite_ratScaledIntSet {d : ℚ} (hd : d ≠ 0) :
    {q : ℚ | ∃ z : ℤ, q = d * (z : ℚ)}.Infinite := by
  have heq : {q : ℚ | ∃ z : ℤ, q = d * (z : ℚ)} = Set.range (fun z : ℤ ↦ d * (z : ℚ)) := by
    ext q; simp [eq_comm]
  rw [heq]; exact Set.infinite_range_of_injective fun _ _ h ↦
    Int.cast_injective (mul_left_cancel₀ hd h)
private lemma infinite_intCastSet : (Set.range (Int.cast : ℤ → ℚ)).Infinite :=
  Set.infinite_range_of_injective Int.cast_injective

theorem culturalMorphism_eq_of_eq_on_infinite_grid {m n : ℕ} {s : Fin m → ℕ} {t : Fin n → ℕ}
    {f₁ f₂ : (Fin m → ℚ) → (Fin n → ℚ)}
    (hf₁ : IsCulturalMorphism (ratWeightedCulture s) (ratWeightedCulture t) f₁)
    (hf₂ : IsCulturalMorphism (ratWeightedCulture s) (ratWeightedCulture t) f₂)
    (S : Fin m → Set ℚ) (hS : ∀ i : Fin m, (S i).Infinite)
    (heq : ∀ x : Fin m → ℚ, (∀ i : Fin m, x i ∈ S i) → f₁ x = f₂ x) : f₁ = f₂ := by
  obtain ⟨P₁, hP₁⟩ := Classical.axiomOfChoice
    ((isCulturalMorphism_ratWeightedCulture_iff s t f₁).mp hf₁)
  obtain ⟨P₂, hP₂⟩ := Classical.axiomOfChoice
    ((isCulturalMorphism_ratWeightedCulture_iff s t f₂).mp hf₂)
  ext x j
  have hPj : P₁ j = P₂ j := mvPolynomial_eq_of_eval_eq_on_infinite_grid S hS fun y hy ↦ by
    rw [← (hP₁ j).2 y, ← (hP₂ j).2 y, heq y hy]
  rw [(hP₁ j).2 x, (hP₂ j).2 x, hPj]

/-- **Automatic unique rational extension ($\mathbb{Z}^m_s \to \mathbb{Q}^n_t$)**. -/
theorem existsUnique_ratExtension_of_intToRat {m n : ℕ} {s : Fin m → ℕ} {t : Fin n → ℕ}
    {g : (Fin m → ℤ) → (Fin n → ℚ)}
    (hg : IsCulturalMorphism (intWeightedCulture s) (ratWeightedCulture t) g) :
    ∃! ĝ : (Fin m → ℚ) → (Fin n → ℚ),
      IsCulturalMorphism (ratWeightedCulture s) (ratWeightedCulture t) ĝ ∧
        ∀ x : Fin m → ℤ, ĝ (intToRatVec x) = g x := by
  choose P hP_deg hP_eval using (isCulturalMorphism_intToRatWeightedCulture_iff s t g).mp hg
  refine ⟨fun x j ↦ MvPolynomial.eval x (P j), ⟨?_, fun x ↦ ?_⟩, fun f ⟨hf_mor, hf_eq⟩ ↦ ?_⟩
  · exact (isCulturalMorphism_ratWeightedCulture_iff s t _).mpr
      fun j ↦ ⟨P j, hP_deg j, fun _ ↦ rfl⟩
  · ext j; exact (hP_eval j x).symm
  · refine culturalMorphism_eq_of_eq_on_infinite_grid hf_mor
      ((isCulturalMorphism_ratWeightedCulture_iff s t _).mpr
        fun j ↦ ⟨P j, hP_deg j, fun _ ↦ rfl⟩)
      (fun _ ↦ Set.range (Int.cast : ℤ → ℚ)) (fun _ ↦ infinite_intCastSet) fun y hy ↦ ?_
    choose z hz using hy
    have hyz : y = intToRatVec z := funext fun i ↦ by rw [intToRatVec_apply, hz i]
    rw [hyz, hf_eq z]; ext j; exact hP_eval j z

/-- **Automatic unique rational extension ($\mathbb{Z}^m_s \to \mathbb{Z}^n_t$)**. -/
theorem existsUnique_ratExtension_of_int {m n : ℕ} {s : Fin m → ℕ} {t : Fin n → ℕ}
    {g : (Fin m → ℤ) → (Fin n → ℤ)}
    (hg : IsCulturalMorphism (intWeightedCulture s) (intWeightedCulture t) g) :
    ∃! ĝ : (Fin m → ℚ) → (Fin n → ℚ),
      IsCulturalMorphism (ratWeightedCulture s) (ratWeightedCulture t) ĝ ∧
        ∀ x : Fin m → ℤ, ĝ (intToRatVec x) = intToRatVec (g x) :=
  existsUnique_ratExtension_of_intToRat ((isCulturalMorphism_intToRatVec t).comp hg)

/-- **Automatic unique rational extension ($\mathbb{Z}_{s_0} \to \mathbb{Z}^n_t$)**. -/
theorem existsUnique_singleRatExtension_of_int {n : ℕ} {s₀ : ℕ} {t : Fin n → ℕ}
    {g : ℤ → (Fin n → ℤ)}
    (hg : IsCulturalMorphism (intSingleCulture s₀) (intWeightedCulture t) g) :
    ∃! ĝ : ℚ → (Fin n → ℚ),
      IsCulturalMorphism (ratSingleCulture s₀) (ratWeightedCulture t) ĝ ∧
        ∀ z : ℤ, ĝ (z : ℚ) = intToRatVec (g z) := by
  have hg1 : IsCulturalMorphism (intWeightedCulture ![s₀]) (intWeightedCulture t)
      (fun x ↦ g (x 0)) :=
    hg.comp ((isCulturalMorphism_into_intSingleCulture_iff _ s₀ _).mpr (intCoord_mem ![s₀] 0))
  obtain ⟨F, ⟨hF_mor, hF_eq⟩, hF_uniq⟩ := existsUnique_ratExtension_of_int hg1
  refine ⟨fun q ↦ F (fun _ ↦ q), ⟨hF_mor.comp (isCulturalMorphism_finOneConst_rat s₀),
    fun z ↦ ?_⟩, fun G ⟨hG_mor, hG_eq⟩ ↦ ?_⟩
  · have hconst : (fun _ : Fin 1 ↦ (z : ℚ)) = intToRatVec (fun _ : Fin 1 ↦ z) := by ext; simp
    change F (fun _ ↦ (z : ℚ)) = intToRatVec (g z); rw [hconst, hF_eq]
  · have hGF : (fun x : Fin 1 → ℚ ↦ G (x 0)) = F := hF_uniq (fun x ↦ G (x 0))
      ⟨hG_mor.comp (isCulturalMorphism_finOneEval_rat s₀), fun x ↦ hG_eq (x 0)⟩
    ext q j; exact congrFun (congrFun hGF (fun _ ↦ q)) j

/-- **Automatic unique rational extension ($\mathbb{Z}^m_s \times \mathbb{Z}^m_s \to
\mathbb{Z}^m_s$)**. -/
theorem existsUnique_prodRatExtension_of_int {m : ℕ} {s : Fin m → ℕ}
    {g : (Fin m → ℤ) × (Fin m → ℤ) → (Fin m → ℤ)}
    (hg : IsCulturalMorphism ((intWeightedCulture s).prod (intWeightedCulture s))
      (intWeightedCulture s) g) :
    ∃! ĝ : (Fin m → ℚ) × (Fin m → ℚ) → (Fin m → ℚ),
      IsCulturalMorphism ((ratWeightedCulture s).prod (ratWeightedCulture s))
        (ratWeightedCulture s) ĝ ∧
        ∀ x y : Fin m → ℤ, ĝ (intToRatVec x, intToRatVec y) = intToRatVec (g (x, y)) := by
  let splitZ : (Fin (m + m) → ℤ) → (Fin m → ℤ) × (Fin m → ℤ) :=
    fun z ↦ (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd m j))
  let splitQ : (Fin (m + m) → ℚ) → (Fin m → ℚ) × (Fin m → ℚ) :=
    fun z ↦ (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd m j))
  obtain ⟨F, ⟨hF_mor, hF_eq⟩, hF_uniq⟩ :=
    existsUnique_ratExtension_of_int (hg.comp (isCulturalMorphism_unappend_int s s))
  refine ⟨fun p ↦ F (Fin.append p.1 p.2),
    ⟨hF_mor.comp (isCulturalMorphism_append_rat s s), fun x y ↦ ?_⟩,
    fun G ⟨hG_mor, hG_eq⟩ ↦ ?_⟩
  · have happ : Fin.append (intToRatVec x) (intToRatVec y) = intToRatVec (Fin.append x y) := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · rw [Fin.append_left, intToRatVec_apply, intToRatVec_apply, Fin.append_left]
      · rw [Fin.append_right, intToRatVec_apply, intToRatVec_apply, Fin.append_right]
    have hsp : splitZ (Fin.append x y) = (x, y) :=
      Prod.ext (funext fun i ↦ Fin.append_left x y i) (funext fun j ↦ Fin.append_right x y j)
    change F (Fin.append (intToRatVec x) (intToRatVec y)) = intToRatVec (g (x, y))
    rw [happ, hF_eq]; change intToRatVec (g (splitZ (Fin.append x y))) = _; rw [hsp]
  · have hGF : G ∘ splitQ = F := hF_uniq (G ∘ splitQ)
      ⟨hG_mor.comp (isCulturalMorphism_unappend_rat s s), fun z ↦ by
        simp only [Function.comp_apply, splitQ]
        exact hG_eq (fun i ↦ z (Fin.castAdd m i)) (fun j ↦ z (Fin.natAdd m j))⟩
    ext ⟨x, y⟩ j
    have hsp : splitQ (Fin.append x y) = (x, y) :=
      Prod.ext (funext fun i ↦ Fin.append_left x y i) (funext fun l ↦ Fin.append_right x y l)
    have hev := congrFun hGF (Fin.append x y)
    rw [Function.comp_apply, hsp] at hev; exact congrFun hev j

end WeightedPolynomials

/-! ### 3. The Free Algebra and Truncated Free Algebra -/

/-- Monomial word evaluation in `FreeAlgebra R (Fin n)`. -/
noncomputable def freeAlgWord (R : Type*) [CommSemiring R] {n : ℕ}
    (w : FreeMonoid (Fin n)) : FreeAlgebra R (Fin n) := FreeMonoid.lift (FreeAlgebra.ι R) w

theorem freeAlgWord_def (R : Type*) [CommSemiring R] {n : ℕ} (w : FreeMonoid (Fin n)) :
    freeAlgWord R w = FreeMonoid.lift (FreeAlgebra.ι R) w := by rw [freeAlgWord]
@[simp] theorem freeAlgWord_one (R : Type*) [CommSemiring R] {n : ℕ} :
    freeAlgWord R (1 : FreeMonoid (Fin n)) = 1 := by rw [freeAlgWord_def, map_one]
@[simp] theorem freeAlgWord_of (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) :
    freeAlgWord R (FreeMonoid.of i) = FreeAlgebra.ι R i := by
  rw [freeAlgWord_def, FreeMonoid.lift_eval_of]
@[simp] theorem freeAlgWord_mul (R : Type*) [CommSemiring R] {n : ℕ} (u v : FreeMonoid (Fin n)) :
    freeAlgWord R (u * v) = freeAlgWord R u * freeAlgWord R v := by
  rw [freeAlgWord_def, freeAlgWord_def, freeAlgWord_def, map_mul]

private theorem equivMonoidAlgebra_freeAlgWord (R : Type*) [CommSemiring R] {n : ℕ}
    (w : FreeMonoid (Fin n)) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeAlgWord R w) = MonoidAlgebra.single w 1 := by
  suffices ∀ l : List (Fin n),
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeAlgWord R (FreeMonoid.ofList l)) =
        MonoidAlgebra.single (FreeMonoid.ofList l) 1 by
    simpa [FreeMonoid.ofList_toList] using this w.toList
  intro l; induction l with
  | nil => simp [FreeMonoid.ofList_nil, MonoidAlgebra.one_def]
  | cons i l ih =>
    rw [FreeMonoid.ofList_cons, freeAlgWord_mul, map_mul, freeAlgWord_of, ih]
    have hi : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R i) =
        MonoidAlgebra.single (FreeMonoid.of i) 1 := by
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    rw [hi, MonoidAlgebra.single_mul_single, mul_one]

/-- The $R$-linear functional extracting the coefficient of $w$ in `FreeAlgebra R (Fin n)`. -/
noncomputable def freeAlgWordCoeff (R : Type*) [CommSemiring R] (n : ℕ)
    (w : FreeMonoid (Fin n)) : FreeAlgebra R (Fin n) →ₗ[R] R :=
  (Finsupp.lapply w).comp
    ((MonoidAlgebra.coeffLinearEquiv (R := R) (S := R) (M := FreeMonoid (Fin n))).toLinearMap.comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := Fin n)).toLinearMap)

theorem freeAlgWordCoeff_def (R : Type*) [CommSemiring R] (n : ℕ) (w : FreeMonoid (Fin n))
    (a : FreeAlgebra R (Fin n)) :
    freeAlgWordCoeff R n w a = (FreeAlgebra.equivMonoidAlgebraFreeMonoid a).coeff w := by
  rw [freeAlgWordCoeff]; rfl

@[simp] theorem freeAlgWordCoeff_word (R : Type*) [CommSemiring R] {n : ℕ}
    (w u : FreeMonoid (Fin n)) :
    freeAlgWordCoeff R n w (freeAlgWord R u) = if u.toList = w.toList then 1 else 0 := by
  classical
  rw [freeAlgWordCoeff_def, equivMonoidAlgebra_freeAlgWord, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, FreeMonoid.ext_iff]; congr

@[simp] theorem freeAlgWordCoeff_algebraMap (R : Type*) [CommSemiring R] {n : ℕ}
    (w : FreeMonoid (Fin n)) (c : R) :
    freeAlgWordCoeff R n w (algebraMap R (FreeAlgebra R (Fin n)) c) =
      if w.toList = [] then c else 0 := by
  classical
  rw [freeAlgWordCoeff_def, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
    MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, FreeMonoid.ext_iff, FreeMonoid.toList_one]
  by_cases hw : w.toList = [] <;> [simp [hw]; simp [hw, Ne.symm hw]]

theorem freeAlg_ext {R : Type*} [CommSemiring R] {n : ℕ} {a b : FreeAlgebra R (Fin n)}
    (h : ∀ w : FreeMonoid (Fin n), freeAlgWordCoeff R n w a = freeAlgWordCoeff R n w b) : a = b :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective <|
    MonoidAlgebra.ext (Finsupp.ext fun w ↦ by simpa [freeAlgWordCoeff_def] using h w)

private lemma freeAlg_span_words (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule.span R (Set.range (freeAlgWord R : FreeMonoid (Fin n) → _)) = ⊤ := by
  rw [eq_top_iff]; intro x _; let m := FreeAlgebra.equivMonoidAlgebraFreeMonoid x
  have hx : x = m.coeff.sum (fun u c ↦ c • freeAlgWord R u) := by
    apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective; rw [map_finsuppSum]
    conv_lhs => change m; rw [← MonoidAlgebra.sum_coeff_single m]
    refine Finsupp.sum_congr fun u _ ↦ ?_
    rw [map_smul, equivMonoidAlgebra_freeAlgWord, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hx, Finsupp.sum]
  exact sum_mem fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

/-- Explicit finite-prefix convolution formula for word coefficients of a product. -/
theorem freeAlgWordCoeff_mul (R : Type*) [CommSemiring R] {n : ℕ}
    (w : FreeMonoid (Fin n)) (a b : FreeAlgebra R (Fin n)) :
    freeAlgWordCoeff R n w (a * b) =
      ∑ k : Fin (w.toList.length + 1),
        freeAlgWordCoeff R n (FreeMonoid.ofList (w.toList.take k.val)) a *
          freeAlgWordCoeff R n (FreeMonoid.ofList (w.toList.drop k.val)) b := by
  let L : FreeAlgebra R (Fin n) →ₗ[R] FreeAlgebra R (Fin n) →ₗ[R] R :=
    LinearMap.mk₂ R (fun x y ↦ freeAlgWordCoeff R n w (x * y))
      (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
      (fun c x y ↦ by rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul])
      (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
      (fun c x y ↦ by rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul])
  let M : FreeAlgebra R (Fin n) →ₗ[R] FreeAlgebra R (Fin n) →ₗ[R] R :=
    LinearMap.mk₂ R
      (fun x y ↦ ∑ k : Fin (w.toList.length + 1),
        freeAlgWordCoeff R n (FreeMonoid.ofList (w.toList.take k.val)) x *
          freeAlgWordCoeff R n (FreeMonoid.ofList (w.toList.drop k.val)) y)
      (fun x₁ x₂ y ↦ by simp only [map_add, add_mul, Finset.sum_add_distrib])
      (fun c x y ↦ by simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
      (fun x y₁ y₂ ↦ by simp only [map_add, mul_add, Finset.sum_add_distrib])
      (fun c x y ↦ by
        simp only [map_smul, smul_eq_mul]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring)
  suffices hLM : L = M from DFunLike.congr_fun (DFunLike.congr_fun hLM a) b
  have hspan := freeAlg_span_words R n
  refine LinearMap.ext_on hspan fun _ hu ↦ ?_; obtain ⟨u, rfl⟩ := hu
  refine LinearMap.ext_on hspan fun _ hv ↦ ?_; obtain ⟨v, rfl⟩ := hv
  simp only [L, M, LinearMap.mk₂_apply, ← freeAlgWord_mul, freeAlgWordCoeff_word,
    FreeMonoid.toList_mul]
  split_ifs with huv
  · have hlen : u.toList.length ≤ w.toList.length := by rw [← huv, List.length_append]; omega
    let k₀ : Fin (w.toList.length + 1) := ⟨u.toList.length, Nat.lt_succ_of_le hlen⟩
    have hk₀_val : k₀.val = u.toList.length := rfl
    rw [eq_comm, Finset.sum_eq_single k₀]
    · have htake : w.toList.take k₀.val = u.toList := by rw [hk₀_val, ← huv, List.take_left]
      have hdrop : w.toList.drop k₀.val = v.toList := by rw [hk₀_val, ← huv, List.drop_left]
      simp [htake, hdrop]
    · intro k _ hk
      have hne : u.toList ≠ w.toList.take k.val := fun heq ↦ hk <| Fin.ext <| by
        have hl := congrArg List.length heq; simp only [List.length_take] at hl
        have hkle : k.val ≤ w.toList.length := Nat.le_of_lt_succ k.isLt; omega
      simp [hne]
    · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
  · rw [eq_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hu' : u.toList = w.toList.take k.val
    · have hv' : v.toList ≠ w.toList.drop k.val := fun hv' ↦ huv <| by
        rw [hu', hv', List.take_append_drop]
      simp [hu', hv']
    · simp [hu']

/-- Word in `FreeMonoid (Fin n)` formed from a length-$s$ tuple `Fin s → Fin n`. -/
def wordOfTuple {n s : ℕ} (f : Fin s → Fin n) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList (List.ofFn f)
@[simp] theorem toList_wordOfTuple {n s : ℕ} (f : Fin s → Fin n) :
    (wordOfTuple f).toList = List.ofFn f := by rw [wordOfTuple, FreeMonoid.toList_ofList]
theorem length_wordOfTuple {n s : ℕ} (f : Fin s → Fin n) :
    (wordOfTuple f).toList.length = s := by simp

/-- The degree-$s$ homogeneous $\mathbb{Q}$-submodule $\boldsymbol{A}_s$. -/
noncomputable def freeAlgHomogeneous (n s : ℕ) : Submodule ℚ (FreeAlgebra ℚ (Fin n)) :=
  Submodule.span ℚ {a | ∃ w : FreeMonoid (Fin n), w.toList.length = s ∧ a = freeAlgWord ℚ w}
theorem freeAlgHomogeneous_def (n s : ℕ) :
    freeAlgHomogeneous n s =
      Submodule.span ℚ {a | ∃ w : FreeMonoid (Fin n), w.toList.length = s ∧ a = freeAlgWord ℚ w} :=
  by rw [freeAlgHomogeneous]
theorem word_mem_freeAlgHomogeneous {n s : ℕ} {w : FreeMonoid (Fin n)}
    (hw : w.toList.length = s) : freeAlgWord ℚ w ∈ freeAlgHomogeneous n s := by
  rw [freeAlgHomogeneous_def]; exact Submodule.subset_span ⟨w, hw, rfl⟩

theorem freeAlgWordCoeff_eq_zero_of_mem_homogeneous {n s : ℕ} {a : FreeAlgebra ℚ (Fin n)}
    (ha : a ∈ freeAlgHomogeneous n s) {w : FreeMonoid (Fin n)} (hw : w.toList.length ≠ s) :
    freeAlgWordCoeff ℚ n w a = 0 := by
  rw [freeAlgHomogeneous_def] at ha; change a ∈ LinearMap.ker (freeAlgWordCoeff ℚ n w)
  refine (Submodule.span_le.mpr ?_) ha; rintro _ ⟨u, rfl, rfl⟩
  have hne : u.toList ≠ w.toList := fun h ↦ hw (congrArg List.length h.symm)
  simp [LinearMap.mem_ker, hne]

theorem eq_sum_wordOfTuple_of_mem_homogeneous {n s : ℕ} {a : FreeAlgebra ℚ (Fin n)}
    (ha : a ∈ freeAlgHomogeneous n s) :
    a = ∑ f : Fin s → Fin n,
      freeAlgWordCoeff ℚ n (wordOfTuple f) a • freeAlgWord ℚ (wordOfTuple f) := by
  apply freeAlg_ext; intro w; rw [map_sum]
  by_cases hw : w.toList.length = s
  · let f₀ : Fin s → Fin n := fun i ↦ w.toList[i.val]'(by omega)
    have hf₀ : List.ofFn f₀ = w.toList := by subst hw; exact List.ofFn_getElem
    have hw₀ : wordOfTuple f₀ = w := FreeMonoid.ext (by simpa using hf₀)
    rw [Finset.sum_eq_single f₀]
    · simp [hw₀]
    · intro f _ hff₀
      have hne : List.ofFn f ≠ w.toList := fun heq ↦ hff₀ (List.ofFn_injective (heq.trans hf₀.symm))
      simp [toList_wordOfTuple, hne]
    · intro hnot; exact (hnot (Finset.mem_univ f₀)).elim
  · rw [freeAlgWordCoeff_eq_zero_of_mem_homogeneous ha hw, eq_comm]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hne : List.ofFn f ≠ w.toList := fun h ↦ hw ((congrArg List.length h).symm.trans (by simp))
    simp [toList_wordOfTuple, hne]

theorem mul_mem_freeAlgHomogeneous {n s t : ℕ} {a b : FreeAlgebra ℚ (Fin n)}
    (ha : a ∈ freeAlgHomogeneous n s) (hb : b ∈ freeAlgHomogeneous n t) :
    a * b ∈ freeAlgHomogeneous n (s + t) := by
  rw [freeAlgHomogeneous_def] at ha hb
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (freeAlgHomogeneous n (s + t)) _ _ (LinearMap.mul ℚ (FreeAlgebra ℚ (Fin n))) ?_ a b ha hb
  rintro _ ⟨u, rfl, rfl⟩ _ ⟨v, rfl, rfl⟩
  rw [LinearMap.mul_apply', ← freeAlgWord_mul]
  exact word_mem_freeAlgHomogeneous (by simp [FreeMonoid.toList_mul])

/-- The two-sided degree ideal $\boldsymbol{A}^{(s)} \subseteq
\mathrm{FreeAlgebra}\,\mathbb{Q}\,(\mathrm{Fin}\,n)$. -/
noncomputable def freeAlgIdeal (n s : ℕ) : Ideal (FreeAlgebra ℚ (Fin n)) where
  carrier := {a | ∀ w : FreeMonoid (Fin n), w.toList.length < s → freeAlgWordCoeff ℚ n w a = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {a b} ha hb w hw := by rw [map_add, ha w hw, hb w hw, add_zero]
  smul_mem' x {a} ha w hw := by
    rw [smul_eq_mul, freeAlgWordCoeff_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdrop : (FreeMonoid.ofList (w.toList.drop k.val)).toList.length < s := by
      change (w.toList.drop k.val).length < s; rw [List.length_drop]; omega
    rw [ha _ hdrop, mul_zero]

@[simp, grind =] theorem mem_freeAlgIdeal_iff {n s : ℕ} {a : FreeAlgebra ℚ (Fin n)} :
    a ∈ freeAlgIdeal n s ↔
      ∀ w : FreeMonoid (Fin n), w.toList.length < s → freeAlgWordCoeff ℚ n w a = 0 := by
  rw [freeAlgIdeal]; rfl
@[simp] theorem freeAlgIdeal_zero (n : ℕ) : freeAlgIdeal n 0 = ⊤ := by ext a; simp
theorem freeAlgIdeal_antitone (n : ℕ) : Antitone (freeAlgIdeal n) :=
  fun _ _ hst _ ha ↦ mem_freeAlgIdeal_iff.mpr fun w hw ↦
    (mem_freeAlgIdeal_iff.mp ha) w (hw.trans_le hst)

theorem mul_mem_freeAlgIdeal {n s t : ℕ} {a b : FreeAlgebra ℚ (Fin n)}
    (ha : a ∈ freeAlgIdeal n s) (hb : b ∈ freeAlgIdeal n t) :
    a * b ∈ freeAlgIdeal n (s + t) := by
  rw [mem_freeAlgIdeal_iff] at ha hb ⊢; intro w hw; rw [freeAlgWordCoeff_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.val < s
  · rw [ha _ (by change (w.toList.take k.val).length < s; rw [List.length_take]; omega), zero_mul]
  · rw [hb _ (by change (w.toList.drop k.val).length < t; rw [List.length_drop]; omega), mul_zero]

instance instIsTwoSidedFreeAlgIdeal (n s : ℕ) : (freeAlgIdeal n s).IsTwoSided where
  mul_mem_of_left {a} b ha := by simpa using mul_mem_freeAlgIdeal (s := s) (t := 0) ha (by simp)

/-- The truncated free $\mathbb{Q}$-algebra $\boldsymbol{A}/\boldsymbol{A}^{(r+1)}$. -/
abbrev TruncFreeAlg (n r : ℕ) : Type := FreeAlgebra ℚ (Fin n) ⧸ freeAlgIdeal n (r + 1)
/-- Quotient map $\boldsymbol{A} \twoheadrightarrow \boldsymbol{A}/\boldsymbol{A}^{(r+1)}$. -/
noncomputable def truncMk (n r : ℕ) : FreeAlgebra ℚ (Fin n) →ₐ[ℚ] TruncFreeAlg n r :=
  Ideal.Quotient.mkₐ ℚ (freeAlgIdeal n (r + 1))
theorem truncMk_def (n r : ℕ) :
    truncMk n r = Ideal.Quotient.mkₐ ℚ (freeAlgIdeal n (r + 1)) := by rw [truncMk]
/-- Truncated free-algebra generator $\bar{T}_i \in \boldsymbol{A}/\boldsymbol{A}^{(r+1)}$. -/
noncomputable def truncGen (n r : ℕ) (i : Fin n) : TruncFreeAlg n r :=
  truncMk n r (FreeAlgebra.ι ℚ i)
@[simp] theorem truncGen_def (n r : ℕ) (i : Fin n) :
    truncGen n r i = truncMk n r (FreeAlgebra.ι ℚ i) := by rw [truncGen]

/-- Coefficient extraction of a word $w$ of length $\le r$ on `TruncFreeAlg n r`. -/
noncomputable def truncWordCoeff (n r : ℕ) (w : FreeMonoid (Fin n))
    (hw : w.toList.length ≤ r) : TruncFreeAlg n r →ₗ[ℚ] ℚ :=
  Submodule.liftQ ((freeAlgIdeal n (r + 1)).restrictScalars ℚ) (freeAlgWordCoeff ℚ n w)
    fun _ ha ↦ (mem_freeAlgIdeal_iff.mp ha) w (Nat.lt_succ_of_le hw)

@[simp] theorem truncWordCoeff_mk (n r : ℕ) (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r)
    (a : FreeAlgebra ℚ (Fin n)) :
    truncWordCoeff n r w hw (truncMk n r a) = freeAlgWordCoeff ℚ n w a := by
  rw [truncWordCoeff, truncMk]; rfl

theorem truncFreeAlg_ext {n r : ℕ} {x y : TruncFreeAlg n r}
    (h : ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
      truncWordCoeff n r w hw x = truncWordCoeff n r w hw y) : x = y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, mem_freeAlgIdeal_iff]
  intro w hw; rw [map_sub, sub_eq_zero]; exact h w (Nat.le_of_lt_succ hw)

@[simp] theorem truncWordCoeff_one (n r : ℕ) (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r) :
    truncWordCoeff n r w hw 1 = if w.toList = [] then 1 else 0 := by
  change truncWordCoeff n r w hw (truncMk n r (algebraMap ℚ _ 1)) = _
  rw [truncWordCoeff_mk, freeAlgWordCoeff_algebraMap]

theorem truncWordCoeff_mul (n r : ℕ) (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r)
    (x y : TruncFreeAlg n r) :
    truncWordCoeff n r w hw (x * y) =
      ∑ k : Fin (w.toList.length + 1),
        truncWordCoeff n r (FreeMonoid.ofList (w.toList.take k.val))
          (by change (w.toList.take k.val).length ≤ r; rw [List.length_take]; omega) x *
        truncWordCoeff n r (FreeMonoid.ofList (w.toList.drop k.val))
          (by change (w.toList.drop k.val).length ≤ r; rw [List.length_drop]; omega) y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  change truncWordCoeff n r w hw (truncMk n r (a * b)) = _
  rw [truncWordCoeff_mk, freeAlgWordCoeff_mul]; rfl

@[simp] theorem truncWordCoeff_one_mul (n r : ℕ) (x y : TruncFreeAlg n r) :
    truncWordCoeff n r 1 (by simp) (x * y) =
      truncWordCoeff n r 1 (by simp) x * truncWordCoeff n r 1 (by simp) y := by
  rw [truncWordCoeff_mul]; simp [FreeMonoid.toList_one]

theorem truncWordCoeff_mul_eq_zero_of_lt {n r s t : ℕ} {x y : TruncFreeAlg n r}
    (hx : ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
      w.toList.length < s → truncWordCoeff n r w hw x = 0)
    (hy : ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
      w.toList.length < t → truncWordCoeff n r w hw y = 0)
    (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r) (hlt : w.toList.length < s + t) :
    truncWordCoeff n r w hw (x * y) = 0 := by
  rw [truncWordCoeff_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.val < s
  · rw [hx _ _ (by change (w.toList.take k.val).length < s; rw [List.length_take]; omega),
      zero_mul]
  · rw [hy _ _ (by change (w.toList.drop k.val).length < t; rw [List.length_drop]; omega),
      mul_zero]

theorem truncWordCoeff_pow_eq_zero_of_lt {n r s : ℕ} {x : TruncFreeAlg n r}
    (hx : ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
      w.toList.length < s → truncWordCoeff n r w hw x = 0) :
    ∀ (p : ℕ) (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
      w.toList.length < p * s → truncWordCoeff n r w hw (x ^ p) = 0
  | 0, w, _, hlt => by simp at hlt
  | p + 1, w, hw, hlt => by
    rw [pow_succ]
    exact truncWordCoeff_mul_eq_zero_of_lt
      (truncWordCoeff_pow_eq_zero_of_lt hx p) hx w hw (by simpa [Nat.succ_mul] using hlt)

theorem pow_succ_eq_zero_of_const_eq_zero {n r : ℕ} {x : TruncFreeAlg n r}
    (hx : truncWordCoeff n r 1 (by simp) x = 0) : x ^ (r + 1) = 0 := by
  apply truncFreeAlg_ext; intro w hw; rw [map_zero]
  refine truncWordCoeff_pow_eq_zero_of_lt (s := 1) (fun u _ hlt ↦ ?_) (r + 1) w hw (by omega)
  have hul : u.toList.length = 0 := by omega
  have hu1 : u = 1 := FreeMonoid.ext (List.eq_nil_iff_length_eq_zero.mpr hul)
  subst hu1; exact hx

/-- Degree-$s$ homogeneous projection $\mathrm{pr}_s : \boldsymbol{A}/\boldsymbol{A}^{(r+1)}
\to_{\mathbb{Q}} \boldsymbol{A}_s$ for $s \le r$. -/
noncomputable def truncHomogeneousProj (n r s : ℕ) (hs : s ≤ r) :
    TruncFreeAlg n r →ₗ[ℚ] freeAlgHomogeneous n s where
  toFun x := ∑ f : Fin s → Fin n,
    truncWordCoeff n r (wordOfTuple f) (by simpa using hs) x •
      ⟨freeAlgWord ℚ (wordOfTuple f), word_mem_freeAlgHomogeneous (length_wordOfTuple f)⟩
  map_add' _ _ := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

theorem truncHomogeneousProj_apply (n r s : ℕ) (hs : s ≤ r) (x : TruncFreeAlg n r) :
    truncHomogeneousProj n r s hs x = ∑ f : Fin s → Fin n,
      truncWordCoeff n r (wordOfTuple f) (by simpa using hs) x •
        ⟨freeAlgWord ℚ (wordOfTuple f), word_mem_freeAlgHomogeneous (length_wordOfTuple f)⟩ := by
  rw [truncHomogeneousProj]; rfl

@[simp] theorem freeAlgWordCoeff_truncHomogeneousProj (n r s : ℕ) (hs : s ≤ r)
    (x : TruncFreeAlg n r) (w : FreeMonoid (Fin n)) :
    freeAlgWordCoeff ℚ n w (truncHomogeneousProj n r s hs x).1 =
      if hw : w.toList.length = s then truncWordCoeff n r w (hw ▸ hs) x else 0 := by
  rw [truncHomogeneousProj_apply, Submodule.coe_sum, map_sum]
  simp only [Submodule.coe_smul_of_tower, map_smul, freeAlgWordCoeff_word, toList_wordOfTuple,
    smul_eq_mul]
  split_ifs with hw
  · let f₀ : Fin s → Fin n := fun i ↦ w.toList[i.val]'(by omega)
    have hf₀ : List.ofFn f₀ = w.toList := by subst hw; exact List.ofFn_getElem
    have hw₀ : wordOfTuple f₀ = w := FreeMonoid.ext (by simpa using hf₀)
    have hcongr : ∀ (u₁ u₂ : FreeMonoid (Fin n)) (h₁ : u₁.toList.length ≤ r)
        (h₂ : u₂.toList.length ≤ r), u₁ = u₂ →
        truncWordCoeff n r u₁ h₁ x = truncWordCoeff n r u₂ h₂ x := by rintro u _ _ _ rfl; rfl
    rw [Finset.sum_eq_single f₀]
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hf₀).elim), mul_one]; exact hcongr _ _ _ _ hw₀
    · intro f _ hff₀
      have hne : List.ofFn f ≠ w.toList := fun heq ↦ hff₀ (List.ofFn_injective (heq.trans hf₀.symm))
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ f₀)).elim
  · refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hne : List.ofFn f ≠ w.toList := fun h ↦ hw ((congrArg List.length h).symm.trans (by simp))
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]

@[simp] theorem truncHomogeneousProj_mk_of_mem (n r s : ℕ) (hs : s ≤ r)
    {a : FreeAlgebra ℚ (Fin n)} (ha : a ∈ freeAlgHomogeneous n s) :
    truncHomogeneousProj n r s hs (truncMk n r a) = ⟨a, ha⟩ := by
  ext1; rw [truncHomogeneousProj_apply, Submodule.coe_sum]
  simpa using (eq_sum_wordOfTuple_of_mem_homogeneous ha).symm

/-! ### 4. The Unipotent Jet Group, Filtration, and Lemmas 6.1–6.2 -/

/-- The unipotent jet group $\mathscr{U} = 1 + \boldsymbol{A}^{(1)}/\boldsymbol{A}^{(r+1)}$. -/
structure JetGroup (n r : ℕ) where
  /-- Underlying element in $\boldsymbol{A}/\boldsymbol{A}^{(r+1)}$. -/
  val : TruncFreeAlg n r
  /-- Constant-term condition $u^{(0)} = 1$. -/
  const_eq_one : truncWordCoeff n r 1 (by simp) val = 1

namespace JetGroup

@[ext] theorem ext {n r : ℕ} {u v : JetGroup n r} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr
noncomputable instance instOne (n r : ℕ) : One (JetGroup n r) := ⟨⟨1, by simp⟩⟩
noncomputable instance instMul (n r : ℕ) : Mul (JetGroup n r) where
  mul u v := ⟨u.val * v.val,
    by rw [truncWordCoeff_one_mul, u.const_eq_one, v.const_eq_one, mul_one]⟩
noncomputable instance instInv (n r : ℕ) : Inv (JetGroup n r) where
  inv u := ⟨∑ k ∈ Finset.range (r + 1), (-(u.val - 1)) ^ k, by
    rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have h0 : truncWordCoeff n r 1 (by simp) (-(u.val - 1)) = 0 := by simp [u.const_eq_one]
      rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m, rfl⟩
      rw [pow_succ, truncWordCoeff_one_mul, h0, mul_zero]
    · simp⟩

@[simp] theorem val_one (n r : ℕ) : (1 : JetGroup n r).val = 1 := rfl
@[simp] theorem val_mul {n r : ℕ} (u v : JetGroup n r) : (u * v).val = u.val * v.val := rfl
theorem val_inv {n r : ℕ} (u : JetGroup n r) :
    u⁻¹.val = ∑ k ∈ Finset.range (r + 1), (-(u.val - 1)) ^ k := rfl

noncomputable instance instGroup (n r : ℕ) : Group (JetGroup n r) where
  mul_assoc u v w := ext (mul_assoc u.val v.val w.val)
  one_mul u := ext (one_mul u.val)
  mul_one u := ext (mul_one u.val)
  inv_mul_cancel u := ext <| by
    let x := u.val - 1
    have hu : u.val = 1 + x := by simp [x]
    have hpow : (-x) ^ (r + 1) = 0 :=
      pow_succ_eq_zero_of_const_eq_zero (by simp [x, u.const_eq_one])
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, (-x) ^ k) * (1 + x) = 1 - (-x) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; noncomm_ring
    change (∑ k ∈ Finset.range (r + 1), (-x) ^ k) * u.val = 1
    rw [hu, hgeom (r + 1), hpow, sub_zero]

@[simp] theorem mul_inv_val {n r : ℕ} (u : JetGroup n r) : u.val * u⁻¹.val = 1 :=
  congrArg JetGroup.val (mul_inv_cancel u)
@[simp] theorem inv_mul_val {n r : ℕ} (u : JetGroup n r) : u⁻¹.val * u.val = 1 :=
  congrArg JetGroup.val (inv_mul_cancel u)

end JetGroup

/-- Standard Magnus generator $1 + \bar{T}_i \in \mathscr{U}$. -/
noncomputable def jetGen (n r : ℕ) (i : Fin n) : JetGroup n r where
  val := 1 + truncGen n r i
  const_eq_one := by
    rw [map_add, truncWordCoeff_one]
    have h1 : (1 : FreeMonoid (Fin n)).toList = [] := rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
    have hi : truncWordCoeff n r 1 (by simp) (truncGen n r i) = 0 := by
      rw [truncGen, truncWordCoeff_mk, ← freeAlgWord_of, freeAlgWordCoeff_word]
      simp [FreeMonoid.toList_of, FreeMonoid.toList_one]
    rw [hi, add_zero]

@[simp] theorem jetGen_val (n r : ℕ) (i : Fin n) : (jetGen n r i).val = 1 + truncGen n r i := by
  rw [jetGen]

/-- The degree filtration $\mathscr{U}^{(s)} \le \mathscr{U}$ (`jetFiltration n r s`). -/
noncomputable def jetFiltration (n r s : ℕ) : Subgroup (JetGroup n r) where
  carrier := {u | ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
    w.toList.length < s → truncWordCoeff n r w hw (u.val - 1) = 0}
  one_mem' _ _ _ := by simp
  mul_mem' {u v} hu hv w hw hlt := by
    have hmul : (u * v).val - 1 = (u.val - 1) + (v.val - 1) + (u.val - 1) * (v.val - 1) := by
      rw [JetGroup.val_mul]; noncomm_ring
    rw [hmul, map_add, map_add, hu w hw hlt, hv w hw hlt, zero_add, zero_add]
    exact truncWordCoeff_mul_eq_zero_of_lt hu hv w hw (by omega)
  inv_mem' {u} hu w hw hlt := by
    have hinv : u⁻¹.val - 1 = ∑ k ∈ Finset.range r, (-(u.val - 1)) ^ (k + 1) := by
      rw [JetGroup.val_inv, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    rw [hinv, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    refine truncWordCoeff_pow_eq_zero_of_lt (s := s)
      (fun v hv hvlt ↦ by rw [map_neg, hu v hv hvlt, neg_zero]) (k + 1) w hw ?_
    calc w.toList.length < 1 * s := by simpa using hlt
      _ ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.succ_pos k)

@[simp, grind =] theorem mem_jetFiltration_iff {n r s : ℕ} {u : JetGroup n r} :
    u ∈ jetFiltration n r s ↔
      ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ r),
        w.toList.length < s → truncWordCoeff n r w hw (u.val - 1) = 0 := by
  rw [jetFiltration]; rfl
@[simp] theorem jetFiltration_zero (n r : ℕ) : jetFiltration n r 0 = ⊤ := by ext u; simp
@[simp] theorem jetFiltration_one (n r : ℕ) : jetFiltration n r 1 = ⊤ := by
  ext u; simp only [mem_jetFiltration_iff, Subgroup.mem_top, iff_true]; intro w _ hlt
  have hwlen : w.toList.length = 0 := by omega
  have hw1 : w = 1 := FreeMonoid.ext (List.eq_nil_iff_length_eq_zero.mpr hwlen)
  subst hw1; simp [u.const_eq_one]
theorem jetFiltration_antitone (n r : ℕ) : Antitone (jetFiltration n r) :=
  fun _ _ hst _ hu ↦ mem_jetFiltration_iff.mpr fun w hw hlt ↦
    (mem_jetFiltration_iff.mp hu) w hw (hlt.trans_le hst)
@[simp] theorem jetFiltration_eq_bot_of_lt {n r s : ℕ} (hs : r < s) : jetFiltration n r s = ⊥ := by
  ext u; simp only [mem_jetFiltration_iff, Subgroup.mem_bot]
  refine ⟨fun hu ↦ JetGroup.ext ?_, by rintro rfl; simp⟩
  apply truncFreeAlg_ext; intro w hw
  have hsub := hu w hw (Nat.lt_of_le_of_lt hw hs); rwa [map_sub, sub_eq_zero] at hsub

theorem jetCommutator_val_sub_one {n r : ℕ} (u v : JetGroup n r) :
    ⁅u, v⁆.val - 1 =
      ((u.val - 1) * (v.val - 1) - (v.val - 1) * (u.val - 1)) * (u⁻¹.val * v⁻¹.val) := by
  have hcomm : ⁅u, v⁆.val = u.val * v.val * u⁻¹.val * v⁻¹.val := by
    simp [commutatorElement_def, mul_assoc]
  calc
    ⁅u, v⁆.val - 1 = u.val * v.val * u⁻¹.val * v⁻¹.val -
        v.val * (u.val * u⁻¹.val) * v⁻¹.val := by
      rw [hcomm, u.mul_inv_val, mul_one, v.mul_inv_val]
    _ = ((u.val - 1) * (v.val - 1) - (v.val - 1) * (u.val - 1)) * (u⁻¹.val * v⁻¹.val) := by
      noncomm_ring

theorem commutator_jetFiltration_le (n r s t : ℕ) :
    ⁅jetFiltration n r s, jetFiltration n r t⁆ ≤ jetFiltration n r (s + t) := by
  rw [Subgroup.commutator_le]; intro u hu v hv
  have hu' : u ∈ jetFiltration n r (max s 1) := by
    rcases le_total 1 s with hs | hs <;> [rwa [max_eq_left hs]; (rw [max_eq_right hs]; simp)]
  have hv' : v ∈ jetFiltration n r (max t 1) := by
    rcases le_total 1 t with ht | ht <;> [rwa [max_eq_left ht]; (rw [max_eq_right ht]; simp)]
  rw [mem_jetFiltration_iff] at hu' hv' ⊢; intro w hw hlt; rw [jetCommutator_val_sub_one]
  refine truncWordCoeff_mul_eq_zero_of_lt (s := max s 1 + max t 1) (t := 0) ?_
    (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) w hw (by omega)
  intro z hz hzlt; rw [map_sub, truncWordCoeff_mul_eq_zero_of_lt hu' hv' z hz hzlt,
    truncWordCoeff_mul_eq_zero_of_lt hv' hu' z hz (by omega), sub_zero]

instance instNormalJetFiltration (n r s : ℕ) : (jetFiltration n r s).Normal where
  conj_mem u hu g := by
    have hcomm : ⁅g, u⁆ ∈ jetFiltration n r s := (jetFiltration_antitone n r (Nat.le_add_left s 0))
      (commutator_jetFiltration_le n r 0 s (Subgroup.commutator_mem_commutator (by simp) hu))
    rw [show g * u * g⁻¹ = ⁅g, u⁆ * u by simp [commutatorElement_def, mul_assoc]]
    exact mul_mem hcomm hu

theorem lowerCentralSeries_jetGroup_le (n r : ℕ) :
    ∀ s, (⊤ : Subgroup (JetGroup n r)).lowerCentralSeries s ≤ jetFiltration n r (s + 1)
  | 0 => by rw [Subgroup.lowerCentralSeries_zero, jetFiltration_one]
  | s + 1 => by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    exact (Subgroup.commutator_mono (jetFiltration_one n r).ge
      (lowerCentralSeries_jetGroup_le n r s)).trans
      ((commutator_jetFiltration_le n r 1 (s + 1)).trans_eq (by ring_nf))

@[simp] theorem lowerCentralSeries_jetGroup_eq_bot (n r : ℕ) :
    (⊤ : Subgroup (JetGroup n r)).lowerCentralSeries r = ⊥ :=
  le_bot_iff.mp <| (lowerCentralSeries_jetGroup_le n r r).trans
    (jetFiltration_eq_bot_of_lt (Nat.lt_succ_self r)).le

/-- Nonempty words of length $\le r$ indexing the coordinates of `JetGroup n r`. -/
abbrev JetWordIndex (n r : ℕ) : Type :=
  {w : FreeMonoid (Fin n) // 1 ≤ w.toList.length ∧ w.toList.length ≤ r}

/-- The coordinate culture on $\mathscr{U}$ (`JetGroup n r`). -/
noncomputable def jetCulture (n r : ℕ) : Culture (JetGroup n r) :=
  Culture.ofWeighted
    (fun (idx : JetWordIndex n r) (u : JetGroup n r) ↦ truncWordCoeff n r idx.1 idx.2.2 u.val)
    (fun idx ↦ idx.1.toList.length)

theorem truncWordCoeff_mem_jetCulture {n r : ℕ} (w : FreeMonoid (Fin n))
    (hw1 : 1 ≤ w.toList.length) (hwr : w.toList.length ≤ r) :
    (fun u : JetGroup n r ↦ truncWordCoeff n r w hwr u.val) ∈
      (jetCulture n r).submodule w.toList.length := by
  rw [jetCulture]
  exact Culture.generator_mem_ofWeighted _ _ (⟨w, hw1, hwr⟩ : JetWordIndex n r) le_rfl

theorem isCulturalMorphism_into_jetCulture_iff {E : Type*} {n r : ℕ} (ΦE : Culture E)
    (g : E → JetGroup n r) :
    IsCulturalMorphism ΦE (jetCulture n r) g ↔
      ∀ idx : JetWordIndex n r,
        (fun e ↦ truncWordCoeff n r idx.1 idx.2.2 (g e).val) ∈
          ΦE.submodule idx.1.toList.length := by
  (conv_lhs => rw [jetCulture]); exact isCulturalMorphism_ofWeighted_iff ΦE _ _ g

/-- Group multiplication $M_{\mathscr{U}} : \mathscr{U} \times \mathscr{U} \to \mathscr{U}$ is a
cultural morphism. -/
theorem isCulturalMorphism_jetMul (n r : ℕ) :
    IsCulturalMorphism ((jetCulture n r).prod (jetCulture n r)) (jetCulture n r)
      (fun p : JetGroup n r × JetGroup n r ↦ p.1 * p.2) := by
  rw [isCulturalMorphism_into_jetCulture_iff]; intro ⟨w, hw1, hwr⟩; dsimp only
  have hconv : (fun p : JetGroup n r × JetGroup n r ↦ truncWordCoeff n r w hwr (p.1 * p.2).val) =
      ∑ k : Fin (w.toList.length + 1),
        fun p : JetGroup n r × JetGroup n r ↦
          truncWordCoeff n r (FreeMonoid.ofList (w.toList.take k.val))
            (by change (w.toList.take k.val).length ≤ r; rw [List.length_take]; omega) p.1.val *
          truncWordCoeff n r (FreeMonoid.ofList (w.toList.drop k.val))
            (by change (w.toList.drop k.val).length ≤ r; rw [List.length_drop]; omega) p.2.val :=
    by ext ⟨u, v⟩; simp only [JetGroup.val_mul, truncWordCoeff_mul, Finset.sum_apply]
  rw [hconv]; refine sum_mem fun k _ ↦ ?_
  let w₁ := FreeMonoid.ofList (w.toList.take k.val)
  let w₂ := FreeMonoid.ofList (w.toList.drop k.val)
  have hlen1 : w₁.toList.length = k.val := by
    change (w.toList.take k.val).length = k.val; rw [List.length_take]; omega
  have hlen2 : w₂.toList.length = w.toList.length - k.val := List.length_drop
  have hw₁_mem : (fun u : JetGroup n r ↦ truncWordCoeff n r w₁ (by omega) u.val) ∈
      (jetCulture n r).submodule w₁.toList.length := by
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · have hw₁_one : w₁ = 1 := by simp [w₁, hk0, FreeMonoid.ofList_nil]
      have hconst : (fun u : JetGroup n r ↦ truncWordCoeff n r w₁ (by omega) u.val) = 1 := by
        ext u; simp [hw₁_one, u.const_eq_one]
      rw [hconst, hlen1, hk0]; exact (jetCulture n r).one_mem
    · let idx₁ : JetWordIndex n r := ⟨w₁, by omega, by omega⟩
      rw [jetCulture]; exact Culture.generator_mem_ofWeighted _ _ idx₁ le_rfl
  have hw₂_mem : (fun v : JetGroup n r ↦ truncWordCoeff n r w₂ (by omega) v.val) ∈
      (jetCulture n r).submodule w₂.toList.length := by
    rcases eq_or_ne k.val w.toList.length with hkw | hkw
    · have hw₂_one : w₂ = 1 := by simp [w₂, hkw, FreeMonoid.ofList_nil]
      have hconst : (fun v : JetGroup n r ↦ truncWordCoeff n r w₂ (by omega) v.val) = 1 := by
        ext v; simp [hw₂_one, v.const_eq_one]
      rw [hconst, hlen2, hkw, Nat.sub_self]; exact (jetCulture n r).one_mem
    · let idx₂ : JetWordIndex n r := ⟨w₂, by omega, by omega⟩
      rw [jetCulture]; exact Culture.generator_mem_ofWeighted _ _ idx₂ le_rfl
  rw [Culture.prod_submodule_def]
  exact Submodule.subset_span ⟨w₁.toList.length, w₂.toList.length, by omega,
    _, hw₁_mem, _, hw₂_mem, rfl⟩

/-- Rational binomial polynomial $\binom{q}{p} = \frac{q(q - 1)\cdots(q - p + 1)}{p!}$. -/
def ratBinom (q : ℚ) (p : ℕ) : ℚ :=
  (∏ i ∈ Finset.range p, (q - (i : ℚ))) / (p.factorial : ℚ)
@[simp] theorem ratBinom_zero (q : ℚ) : ratBinom q 0 = 1 := by simp [ratBinom]
@[simp] theorem ratBinom_zero_left (p : ℕ) : ratBinom 0 p = if p = 0 then 1 else 0 := by
  rcases p with _ | p
  · simp
  · rw [ratBinom]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos p)) (by simp), zero_div]
theorem ratBinom_succ (q : ℚ) (p : ℕ) :
    ratBinom q (p + 1) = ratBinom q p * (q - (p : ℚ)) / ((p + 1 : ℕ) : ℚ) := by
  simp only [ratBinom, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]; ring

theorem ratBinom_add_one (q : ℚ) (p : ℕ) :
    ratBinom (q + 1) (p + 1) = ratBinom q (p + 1) + ratBinom q p := by
  have hp1 : ((p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hfac : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hprod : ∏ i ∈ Finset.range (p + 1), (q + 1 - (i : ℚ)) =
      (q + 1) * ∏ j ∈ Finset.range p, (q - (j : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [ratBinom, hprod, Nat.factorial_succ, Nat.cast_mul, ratBinom_succ, ratBinom]
  field_simp; push_cast; ring

theorem ratBinom_mem_culture {E : Type*} (Φ : Culture E) {s : ℕ} {f : E → ℚ}
    (hf : f ∈ Φ.submodule s) :
    ∀ p : ℕ, (fun e ↦ ratBinom (f e) p) ∈ Φ.submodule (p * s)
  | 0 => by
    have h1 : (fun e : E ↦ ratBinom (f e) 0) = (1 : E → ℚ) := by ext; simp
    rw [h1, Nat.zero_mul]; exact Φ.one_mem
  | p + 1 => by
    have hsub : (fun e ↦ f e - (p : ℚ)) ∈ Φ.submodule s := sub_mem hf (Φ.const_mem (p : ℚ) s)
    have hmul := Φ.mul_mem (ratBinom_mem_culture Φ hf p) hsub
    have heq : (fun e ↦ ratBinom (f e) (p + 1)) =
        (((p + 1 : ℕ) : ℚ)⁻¹) • ((fun e ↦ ratBinom (f e) p) * (fun e ↦ f e - (p : ℚ))) := by
      ext e; simp only [ratBinom_succ, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    rw [heq, Nat.succ_mul]; exact (Φ.submodule (p * s + s)).smul_mem _ hmul

/-- Explicit rational binomial power $\hat{E}_u(q) = \sum_{p=0}^r \binom{q}{p} (u - 1)^p \in
\mathscr{U}$. -/
noncomputable def jetRatPow {n r : ℕ} (u : JetGroup n r) (q : ℚ) : JetGroup n r where
  val := ∑ p ∈ Finset.range (r + 1), ratBinom q p • (u.val - 1) ^ p
  const_eq_one := by
    rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro p _ hp0; rcases p with _ | m
      · exact (hp0 rfl).elim
      · rw [map_smul, pow_succ, truncWordCoeff_one_mul]; simp [u.const_eq_one]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos r))).elim

@[simp] theorem jetRatPow_coe_val {n r : ℕ} (u : JetGroup n r) (q : ℚ) :
    (jetRatPow u q).val = ∑ p ∈ Finset.range (r + 1), ratBinom q p • (u.val - 1) ^ p := by
  rw [jetRatPow]

theorem jetRatPow_val {n r : ℕ} (u : JetGroup n r) (q : ℚ) :
    (jetRatPow u q).val = 1 + ∑ p ∈ Finset.Icc 1 r, ratBinom q p • (u.val - 1) ^ p := by
  rw [jetRatPow_coe_val, Finset.sum_range_succ', ratBinom_zero, pow_zero, one_smul, add_comm]
  congr 1; have hbij : Finset.Icc 1 r = (Finset.range r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, hr⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
  rw [hbij, Finset.sum_map]; rfl

@[simp] theorem jetRatPow_zero {n r : ℕ} (u : JetGroup n r) : jetRatPow u 0 = 1 := by
  ext; rw [jetRatPow_val, JetGroup.val_one]; simp only [ratBinom_zero_left]
  rw [Finset.sum_eq_zero fun p hp ↦ by simp [show p ≠ 0 by have := (Finset.mem_Icc.mp hp).1; omega]]
  exact add_zero 1

theorem jetRatPow_add_one {n r : ℕ} (u : JetGroup n r) (q : ℚ) :
    jetRatPow u (q + 1) = jetRatPow u q * u := by
  ext; let x := u.val - 1; have hu : u.val = 1 + x := by simp [x]
  have hx_nil : x ^ (r + 1) = 0 := pow_succ_eq_zero_of_const_eq_zero (by simp [x, u.const_eq_one])
  rw [jetRatPow_coe_val, JetGroup.val_mul, jetRatPow_coe_val]
  change ∑ p ∈ Finset.range (r + 1), ratBinom (q + 1) p • x ^ p =
    (∑ p ∈ Finset.range (r + 1), ratBinom q p • x ^ p) * u.val
  rw [hu, mul_add, mul_one, Finset.sum_mul]
  have hshift : (∑ p ∈ Finset.range (r + 1), ratBinom q p • x ^ p * x) =
      ∑ p ∈ Finset.range r, ratBinom q p • x ^ (p + 1) := by
    rw [Finset.sum_range_succ, show ratBinom q r • x ^ r * x = 0 by
      rw [Algebra.smul_mul_assoc, ← pow_succ, hx_nil, smul_zero], add_zero]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Algebra.smul_mul_assoc, ← pow_succ]
  rw [hshift]; (conv_lhs => rw [Finset.sum_range_succ'])
  (conv_rhs => arg 1; rw [Finset.sum_range_succ']); simp only [ratBinom_zero, pow_zero, one_smul]
  have hsum_eq : ∑ k ∈ Finset.range r, ratBinom (q + 1) (k + 1) • x ^ (k + 1) =
      ∑ k ∈ Finset.range r, ratBinom q (k + 1) • x ^ (k + 1) +
        ∑ p ∈ Finset.range r, ratBinom q p • x ^ (p + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [ratBinom_add_one, add_smul]
  rw [hsum_eq]; abel

@[simp] theorem jetRatPow_intCast {n r : ℕ} (u : JetGroup n r) (z : ℤ) :
    jetRatPow u (z : ℚ) = u ^ z := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, jetRatPow_add_one, ih, zpow_add_one]
  | pred k ih =>
    let m : ℤ := -(k : ℤ) - 1; have hm1 : (m : ℚ) + 1 = ((-(k : ℤ) : ℤ) : ℚ) := by simp [m]
    have hstep := jetRatPow_add_one u (m : ℚ); rw [hm1, ih] at hstep
    calc
      jetRatPow u (m : ℚ) = jetRatPow u (m : ℚ) * u * u⁻¹ := by rw [mul_inv_cancel_right]
      _ = u ^ (-(k : ℤ)) * u⁻¹ := by rw [← hstep]
      _ = u ^ m := by simp [m, zpow_sub_one]

theorem isCulturalMorphism_jetRatPow {n r s : ℕ} {u : JetGroup n r}
    (hu : u ∈ jetFiltration n r s) :
    IsCulturalMorphism (ratSingleCulture s) (jetCulture n r) (jetRatPow u) := by
  rw [mem_jetFiltration_iff] at hu; rw [isCulturalMorphism_into_jetCulture_iff]
  intro ⟨w, _, hwr⟩; let x := u.val - 1
  have hfun : (fun q : ℚ ↦ truncWordCoeff n r w hwr (jetRatPow u q).val) =
      ∑ p ∈ Finset.range (r + 1),
        truncWordCoeff n r w hwr (x ^ p) • (fun q : ℚ ↦ ratBinom q p) := by
    ext q; rw [jetRatPow_coe_val, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hfun]; refine sum_mem fun p _ ↦ ?_
  by_cases hlt : w.toList.length < p * s
  · rw [truncWordCoeff_pow_eq_zero_of_lt hu p w hwr hlt, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ ((ratSingleCulture s).mono (Nat.le_of_not_lt hlt)
      (ratBinom_mem_culture (ratSingleCulture s) (ratId_mem s) p))

/-- For $u \in \mathscr{U}^{(s)}$, integer powering $E_u : \mathbb{Z}_s \to \mathscr{U}$
($z \mapsto u^z$) is a cultural morphism. -/
theorem isCulturalMorphism_jetZPow {n r s : ℕ} {u : JetGroup n r}
    (hu : u ∈ jetFiltration n r s) :
    IsCulturalMorphism (intSingleCulture s) (jetCulture n r) (fun z : ℤ ↦ u ^ z) := by
  have heq : (fun z : ℤ ↦ u ^ z) = jetRatPow u ∘ (Int.cast : ℤ → ℚ) :=
    funext fun z ↦ (jetRatPow_intCast u z).symm
  rw [heq]; exact (isCulturalMorphism_jetRatPow hu).comp (isCulturalMorphism_intCast_single s)

/-- Existence of a cultural extension $\hat{E}_u : \mathbb{Q}_s \to \mathscr{U}$ of $z \mapsto u^z$
for $u \in \mathscr{U}^{(s)}$. -/
theorem exists_jetRatPow_isCulturalMorphism {n r s : ℕ} {u : JetGroup n r}
    (hu : u ∈ jetFiltration n r s) :
    ∃ Ehat : ℚ → JetGroup n r,
      IsCulturalMorphism (ratSingleCulture s) (jetCulture n r) Ehat ∧
        ∀ z : ℤ, Ehat (z : ℚ) = u ^ z :=
  ⟨jetRatPow u, isCulturalMorphism_jetRatPow hu, jetRatPow_intCast u⟩

end Papers.arxiv_2406_02526
