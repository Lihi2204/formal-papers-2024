module

/- Source paper attribution (adapted work):
   Adapted from: Hongsheng Hu, "On exterior powers of reflection representations, II",
   arXiv:2401.08215, https://arxiv.org/abs/2401.08215 (also published in Canadian Journal of
   Mathematics, 2025, DOI: https://doi.org/10.4153/s0008414x25000215).
   Copyright (c) 2025 Hongsheng Hu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Combinatorics.Digraph.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Generalized Reflections, Digraphs, and Binomial Identities

This module formalizes the preliminary definitions and lemmas from Section 2 of Hongsheng Hu,
"On exterior powers of reflection representations, II" (`arXiv:2401.08215`):

1. **Reflections and reflection representations**:
   generalized reflections (`Papers.arxiv_2401_08215.IsGeneralizedReflection`), reflection
   hyperplanes (`Papers.arxiv_2401_08215.reflectionHyperplane`), reflection vectors
   (`Papers.arxiv_2401_08215.IsReflectionVector`), non-unit reflection eigenvalues
   (`Papers.arxiv_2401_08215.IsGeneralizedReflection.eigenvalue`), the associated linear
   functional (`Papers.arxiv_2401_08215.IsGeneralizedReflection.dual`), conjugation invariance,
   and reflection representations of a group endowed with a finite generating set
   (`Papers.arxiv_2401_08215.IsReflectionRep`).
2. **Digraphs and associated digraphs**:
   weak and strong connectivity (`Papers.arxiv_2401_08215.IsWeaklyConnected`,
   `Papers.arxiv_2401_08215.IsStronglyConnected`) on `Digraph.toSimpleGraphInclusive` and
   `Digraph.IsStronglyConnected`, vertex-subset moves (`Papers.arxiv_2401_08215.IsMoveForward`,
   `Papers.arxiv_2401_08215.IsMove`), reachability between equal-cardinality subsets in a weakly
   connected digraph (`Papers.arxiv_2401_08215.reflTransGen_isMove_of_isWeaklyConnected`),
   associated digraphs of reflection representations (`Papers.arxiv_2401_08215.assocDigraph`),
   induced subdigraph compatibility along `Digraph.induce`, and subrepresentation propagation along
   arrows (`Papers.arxiv_2401_08215.mem_subrep_of_assocDigraph_adj`).
3. **Numerical binomial lemmas**:
   uniqueness of `(n, d)` from `d / n` and `n.choose d`
   (`Papers.arxiv_2401_08215.eq_of_mul_eq_of_choose_eq`,
   `Papers.arxiv_2401_08215.eq_of_div_eq_of_choose_eq`) and from the pair
   `((n - 1).choose d, (n - 1).choose (d - 1))`
   (`Papers.arxiv_2401_08215.eq_of_choose_pred_eq`).

## Main declarations

- `Papers.arxiv_2401_08215.IsGeneralizedReflection`,
  `Papers.arxiv_2401_08215.reflectionHyperplane`,
  `Papers.arxiv_2401_08215.IsReflectionVector`,
  `Papers.arxiv_2401_08215.IsGeneralizedReflection.eigenvalue`,
  `Papers.arxiv_2401_08215.IsGeneralizedReflection.dual`,
  `Papers.arxiv_2401_08215.isGeneralizedReflection_iff_exists_dual`,
  `Papers.arxiv_2401_08215.isGeneralizedReflection_conj`,
  `Papers.arxiv_2401_08215.IsReflectionRep`
- `Papers.arxiv_2401_08215.IsWeaklyConnected`,
  `Papers.arxiv_2401_08215.IsStronglyConnected`,
  `Papers.arxiv_2401_08215.IsMoveForward`, `Papers.arxiv_2401_08215.IsMove`,
  `Papers.arxiv_2401_08215.reflTransGen_isMove_of_isWeaklyConnected`,
  `Papers.arxiv_2401_08215.assocDigraph`,
  `Papers.arxiv_2401_08215.mem_subrep_of_assocDigraph_adj`
- `Papers.arxiv_2401_08215.eq_of_mul_eq_of_choose_eq`,
  `Papers.arxiv_2401_08215.eq_of_div_eq_of_choose_eq`,
  `Papers.arxiv_2401_08215.eq_of_choose_pred_eq`

## Source correspondence

- `ext-powers-II.tex`:
  - `\label{def-refl}`: `Papers.arxiv_2401_08215.IsGeneralizedReflection`,
    `Papers.arxiv_2401_08215.reflectionHyperplane`,
    `Papers.arxiv_2401_08215.IsReflectionVector`,
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.eigenvalue`,
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.eigenvalue_ne_zero`.
  - `\label{lem-refl}`: `Papers.arxiv_2401_08215.IsGeneralizedReflection.existsUnique_dual`,
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.dual`,
    `Papers.arxiv_2401_08215.IsGeneralizedReflection.apply_eq_add_dual_smul`.
  - `\label{def-refl-rep}`: `Papers.arxiv_2401_08215.IsReflectionRep`.
  - `\label{def-move}`: `Papers.arxiv_2401_08215.IsMoveForward`,
    `Papers.arxiv_2401_08215.IsMove`.
  - `\label{lem-move}`: `Papers.arxiv_2401_08215.reflTransGen_isMove_of_isWeaklyConnected`.
  - `\label{def-assoc-digr}`: `Papers.arxiv_2401_08215.assocDigraph`,
    `Papers.arxiv_2401_08215.assocDigraph_induce_eq`.
  - `\label{lem-assoc-digr}`: `Papers.arxiv_2401_08215.mem_subrep_of_assocDigraph_adj`.
  - `\label{lem-binom1}`: `Papers.arxiv_2401_08215.eq_of_mul_eq_of_choose_eq`,
    `Papers.arxiv_2401_08215.eq_of_div_eq_of_choose_eq`.
  - `\label{lem-binom2}`: `Papers.arxiv_2401_08215.eq_of_choose_pred_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08215

/-! ### Reflections and reflection representations -/

section Reflections

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A linear endomorphism `s` of `V` is a generalized reflection if it is diagonalizable (its
eigenspaces span `V`) and the linear map `s - id` has rank `1`. -/
def IsGeneralizedReflection (s : Module.End F V) : Prop :=
  (⨆ μ : F, s.eigenspace μ) = ⊤ ∧ Module.finrank F (LinearMap.range (s - LinearMap.id)) = 1

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsGeneralizedReflection`. -/
lemma isGeneralizedReflection_def (s : Module.End F V) :
    IsGeneralizedReflection s =
      ((⨆ μ : F, s.eigenspace μ) = ⊤ ∧
        Module.finrank F (LinearMap.range (s - LinearMap.id)) = 1) := rfl

/-- The reflection hyperplane of a linear endomorphism `s`, defined as `ker (s - id)`. -/
def reflectionHyperplane (s : Module.End F V) : Submodule F V :=
  LinearMap.ker (s - LinearMap.id)

/-- Definitional unfolding of `Papers.arxiv_2401_08215.reflectionHyperplane`. -/
lemma reflectionHyperplane_def (s : Module.End F V) :
    reflectionHyperplane s = LinearMap.ker (s - LinearMap.id) := rfl

/-- A vector `α` is a reflection vector of `s` if it is nonzero and lies in `range (s - id)`. -/
def IsReflectionVector (s : Module.End F V) (α : V) : Prop :=
  α ≠ 0 ∧ α ∈ LinearMap.range (s - LinearMap.id)

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsReflectionVector`. -/
lemma isReflectionVector_def (s : Module.End F V) (α : V) :
    IsReflectionVector s α = (α ≠ 0 ∧ α ∈ LinearMap.range (s - LinearMap.id)) := rfl

@[simp]
lemma mem_reflectionHyperplane_iff {s : Module.End F V} {v : V} :
    v ∈ reflectionHyperplane s ↔ s v = v := by
  simp [reflectionHyperplane, sub_eq_zero]

lemma eigenspace_one_eq_reflectionHyperplane (s : Module.End F V) :
    s.eigenspace 1 = reflectionHyperplane s := by
  ext v
  simp

/-- Scaling a reflection vector by a nonzero scalar gives a reflection vector. -/
theorem isReflectionVector_smul {s : Module.End F V} {α : V} {c : F}
    (hc : c ≠ 0) (hα : IsReflectionVector s α) :
    IsReflectionVector s (c • α) :=
  ⟨smul_ne_zero hc hα.1, Submodule.smul_mem _ c hα.2⟩

namespace IsGeneralizedReflection

variable {s : Module.End F V}

/-- Every generalized reflection admits a reflection vector. -/
theorem exists_reflectionVector (hs : IsGeneralizedReflection s) :
    ∃ α : V, IsReflectionVector s α := by
  obtain ⟨⟨α, hα_mem⟩, hα_ne, -⟩ :=
    (finrank_eq_one_iff' (K := F) (V := LinearMap.range (s - LinearMap.id))).mp hs.2
  exact ⟨α, fun h0 ↦ hα_ne (Subtype.ext h0), hα_mem⟩

/-- The range of `s - id` is spanned by any reflection vector of `s`. -/
theorem range_sub_id_eq_span (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) :
    LinearMap.range (s - LinearMap.id) = Submodule.span F {α} := by
  have hne : (⟨α, hα.2⟩ : LinearMap.range (s - LinearMap.id)) ≠ 0 :=
    fun h ↦ hα.1 (congrArg Subtype.val h)
  have hspan :=
    (finrank_eq_one_iff_of_ne_zero' (⟨α, hα.2⟩ : LinearMap.range (s - LinearMap.id)) hne).mp hs.2
  ext v
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := hspan ⟨v, hv⟩
    rw [show v = c • α from (congrArg Subtype.val hc).symm]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton α))
  · intro hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact Submodule.smul_mem _ c hα.2

/-- The reflection hyperplane has codimension `1` in a finite-dimensional ambient space. -/
theorem finrank_reflectionHyperplane [FiniteDimensional F V]
    (hs : IsGeneralizedReflection s) :
    Module.finrank F (reflectionHyperplane s) + 1 = Module.finrank F V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (s - LinearMap.id)
  rw [hs.2, add_comm] at hrn
  exact hrn

private lemma range_sub_id_eq_iSup_eigenspace_ne_one (hs : IsGeneralizedReflection s) :
    LinearMap.range (s - LinearMap.id) = ⨆ μ : {μ : F // μ ≠ 1}, s.eigenspace μ.1 := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : v ∈ ⨆ μ : F, s.eigenspace μ := by
      rw [hs.1]
      trivial
    induction hv using Submodule.iSup_induction' with
    | mem μ x hx =>
      have hxs : (s - LinearMap.id : Module.End F V) x = (μ - 1) • x := by
        rw [LinearMap.sub_apply, LinearMap.id_apply, Module.End.mem_eigenspace_iff.mp hx, sub_smul,
          one_smul]
      rw [hxs]
      by_cases hμ : μ = 1
      · subst hμ
        simp
      · exact Submodule.mem_iSup_of_mem ⟨μ, hμ⟩ (Submodule.smul_mem _ _ hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · refine iSup_le fun ⟨μ, hμ⟩ v hv ↦ ⟨(μ - 1)⁻¹ • v, ?_⟩
    have hsv : s v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    have hμ0 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hsv]
    have hsub : μ • v - v = (μ - 1) • v := by rw [sub_smul, one_smul]
    rw [hsub, smul_smul, inv_mul_cancel₀ hμ0, one_smul]

/-- The reflection hyperplane and `range (s - id)` are complementary subspaces of `V`. -/
theorem isCompl_reflectionHyperplane_range (hs : IsGeneralizedReflection s) :
    IsCompl (reflectionHyperplane s) (LinearMap.range (s - LinearMap.id)) := by
  rw [← eigenspace_one_eq_reflectionHyperplane s, hs.range_sub_id_eq_iSup_eigenspace_ne_one]
  constructor
  · rw [disjoint_iff_inf_le]
    have hdisj : Disjoint (s.eigenspace 1) (⨆ (μ : F) (_ : μ ≠ 1), s.eigenspace μ) :=
      s.eigenspaces_iSupIndep 1
    have hle : (⨆ μ : {μ : F // μ ≠ 1}, s.eigenspace μ.1) ≤
        ⨆ (μ : F) (_ : μ ≠ 1), s.eigenspace μ :=
      iSup_le fun ⟨μ, hμ⟩ ↦ le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)
    exact (hdisj.mono_right hle).le_bot
  · rw [codisjoint_iff_le_sup, ← hs.1]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ = 1
    · subst hμ; exact le_sup_left
    · exact le_trans (le_iSup (fun x : {μ : F // μ ≠ 1} ↦ s.eigenspace x.1) ⟨μ, hμ⟩) le_sup_right

/-- Every reflection vector of a generalized reflection is an eigenvector with a unique
eigenvalue, which is distinct from `1`. -/
theorem existsUnique_eigenvalue (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) :
    ∃! lam : F, lam ≠ 1 ∧ s α = lam • α := by
  have hne_bot : (⨆ μ : {μ : F // μ ≠ 1}, s.eigenspace μ.1) ≠ ⊥ := by
    rw [← hs.range_sub_id_eq_iSup_eigenspace_ne_one]
    intro hbot; exact hα.1 ((Submodule.mem_bot F).mp (hbot ▸ hα.2))
  have hex : ∃ μ : {μ : F // μ ≠ 1}, s.eigenspace μ.1 ≠ ⊥ := by
    by_contra hall; push Not at hall; exact hne_bot (iSup_eq_bot.mpr hall)
  obtain ⟨⟨lam, hlam_ne⟩, hlam_bot⟩ := hex
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_bot
  have hv_range : v ∈ LinearMap.range (s - LinearMap.id) := by
    rw [hs.range_sub_id_eq_iSup_eigenspace_ne_one]
    exact Submodule.mem_iSup_of_mem ⟨lam, hlam_ne⟩ hv_mem
  rw [hs.range_sub_id_eq_span hα, Submodule.mem_span_singleton] at hv_range
  obtain ⟨c, hcv⟩ := hv_range
  have hc0 : c ≠ 0 := fun hc ↦ hv_ne (by rw [hc, zero_smul] at hcv; exact hcv.symm)
  have hα_eig : s α = lam • α := by
    have hsv : s v = lam • v := Module.End.mem_eigenspace_iff.mp hv_mem
    rw [← hcv, map_smul, smul_comm] at hsv
    exact smul_right_injective V hc0 hsv
  refine ⟨lam, ⟨hlam_ne, hα_eig⟩, ?_⟩
  rintro μ ⟨-, hμ⟩
  have hsub : (μ - lam) • α = 0 := by rw [sub_smul, ← hμ, ← hα_eig, sub_self]
  exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun h0 ↦ absurd h0 hα.1

/-- The unique non-unit eigenvalue of a generalized reflection `s`, independent of the choice of
reflection vector. -/
noncomputable def eigenvalue (hs : IsGeneralizedReflection s) : F :=
  (hs.existsUnique_eigenvalue hs.exists_reflectionVector.choose_spec).choose

/-- The reflection eigenvalue is not equal to `1`. -/
theorem eigenvalue_ne_one (hs : IsGeneralizedReflection s) : hs.eigenvalue ≠ 1 :=
  (hs.existsUnique_eigenvalue hs.exists_reflectionVector.choose_spec).choose_spec.1.1

/-- Every reflection vector is scaled by `hs.eigenvalue` under `s`. -/
theorem apply_reflectionVector (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : s α = hs.eigenvalue • α := by
  let α₀ := hs.exists_reflectionVector.choose
  have hα₀ := hs.exists_reflectionVector.choose_spec
  have hα₀_eig : s α₀ = hs.eigenvalue • α₀ := (hs.existsUnique_eigenvalue hα₀).choose_spec.1.2
  have hmem : α ∈ Submodule.span F {α₀} := by rw [← hs.range_sub_id_eq_span hα₀]; exact hα.2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  rw [map_smul, hα₀_eig, smul_comm]

/-- Any scalar `lam` such that `s α = lam • α` for a reflection vector `α` equals
`hs.eigenvalue`. -/
theorem eigenvalue_eq_of_apply (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) {lam : F} (h : s α = lam • α) : lam = hs.eigenvalue := by
  have hsub : (lam - hs.eigenvalue) • α = 0 := by
    rw [sub_smul, ← h, ← hs.apply_reflectionVector hα, sub_self]
  exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun h0 ↦ absurd h0 hα.1

/-- The reflection eigenvalue of an invertible generalized reflection is nonzero. -/
theorem eigenvalue_ne_zero (hs : IsGeneralizedReflection s) (hbij : Function.Bijective s) :
    hs.eigenvalue ≠ 0 := by
  obtain ⟨α, hα⟩ := hs.exists_reflectionVector
  intro h0
  have hsα : s α = 0 := by rw [hs.apply_reflectionVector hα, h0, zero_smul]
  exact hα.1 (hbij.1 (by rw [hsα, map_zero]))

/-- The reflection eigenvalue of a generalized reflection coming from a group representation is
nonzero. -/
theorem eigenvalue_ne_zero_of_rep {W : Type*} [Group W] (ρ : Representation F W V) {w : W}
    (hs : IsGeneralizedReflection (ρ w)) : hs.eigenvalue ≠ 0 :=
  hs.eigenvalue_ne_zero (ρ.apply_bijective w)

/-- The eigenspace for `hs.eigenvalue` coincides with `range (s - id)`. -/
theorem eigenspace_eigenvalue_eq_range (hs : IsGeneralizedReflection s) :
    s.eigenspace hs.eigenvalue = LinearMap.range (s - LinearMap.id) := by
  obtain ⟨α, hα⟩ := hs.exists_reflectionVector
  apply le_antisymm
  · rw [hs.range_sub_id_eq_iSup_eigenspace_ne_one]
    exact le_iSup (fun x : {μ : F // μ ≠ 1} ↦ s.eigenspace x.1)
      ⟨hs.eigenvalue, hs.eigenvalue_ne_one⟩
  · rw [hs.range_sub_id_eq_span hα, Submodule.span_singleton_le_iff_mem,
      Module.End.mem_eigenspace_iff]
    exact hs.apply_reflectionVector hα

/-- The eigenspace for `hs.eigenvalue` is spanned by any reflection vector. -/
theorem eigenspace_eigenvalue_eq_span (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : s.eigenspace hs.eigenvalue = Submodule.span F {α} := by
  rw [hs.eigenspace_eigenvalue_eq_range, hs.range_sub_id_eq_span hα]

/-- A vector is a reflection vector of `s` if and only if it is a nonzero eigenvector for
`hs.eigenvalue`. -/
theorem isReflectionVector_iff_mem_eigenspace (hs : IsGeneralizedReflection s) {α : V} :
    IsReflectionVector s α ↔ α ≠ 0 ∧ α ∈ s.eigenspace hs.eigenvalue := by
  rw [isReflectionVector_def, hs.eigenspace_eigenvalue_eq_range]

/-- Every eigenspace of `s` for an eigenvalue distinct from `1` and `hs.eigenvalue` is trivial. -/
theorem eigenspace_eq_bot_of_ne (hs : IsGeneralizedReflection s) {μ : F}
    (h1 : μ ≠ 1) (h2 : μ ≠ hs.eigenvalue) : s.eigenspace μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv_range : v ∈ s.eigenspace hs.eigenvalue := by
    rw [hs.eigenspace_eigenvalue_eq_range, hs.range_sub_id_eq_iSup_eigenspace_ne_one]
    exact Submodule.mem_iSup_of_mem ⟨μ, h1⟩ hv
  have hsub : (μ - hs.eigenvalue) • v = 0 := by
    rw [sub_smul, ← Module.End.mem_eigenspace_iff.mp hv,
      ← Module.End.mem_eigenspace_iff.mp hv_range, sub_self]
  exact (smul_eq_zero.mp hsub).elim (fun h0 ↦ absurd (sub_eq_zero.mp h0) h2) id

/-- The reflection hyperplane and the span of any reflection vector are complementary subspaces. -/
theorem isCompl_reflectionHyperplane_span (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) :
    IsCompl (reflectionHyperplane s) (Submodule.span F {α}) := by
  rw [← hs.range_sub_id_eq_span hα]
  exact hs.isCompl_reflectionHyperplane_range

/-- Given a reflection vector `α` of a generalized reflection `s`, there is a unique nonzero
linear functional `f` such that `s v = v + f v • α` for every `v : V`. -/
theorem existsUnique_dual (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) :
    ∃! f : Module.Dual F V, f ≠ 0 ∧ ∀ v : V, s v = v + f v • α := by
  let e : F ≃ₗ[F] Submodule.span F {α} := LinearEquiv.toSpanNonzeroSingleton F V α hα.1
  let cod : V →ₗ[F] Submodule.span F {α} :=
    LinearMap.codRestrict (Submodule.span F {α}) (s - LinearMap.id) fun v ↦ by
      rw [← hs.range_sub_id_eq_span hα]; exact LinearMap.mem_range_self _ v
  let f : Module.Dual F V := e.symm.toLinearMap.comp cod
  have hf_eq : ∀ v : V, s v = v + f v • α := fun v ↦ by
    have hsmul : f v • α = (s - LinearMap.id : Module.End F V) v :=
      LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul F V α hα.1 (cod v)
    rw [LinearMap.sub_apply, LinearMap.id_apply] at hsmul
    rw [hsmul, add_sub_cancel]
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hα_fix : s α = α := by simpa [h0] using hf_eq α
    exact hs.eigenvalue_ne_one (hs.eigenvalue_eq_of_apply hα (by rw [hα_fix, one_smul])).symm
  refine ⟨f, ⟨hf_ne, hf_eq⟩, ?_⟩
  rintro g ⟨-, hg_eq⟩
  ext v
  have hsmul : (g v - f v) • α = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (by rw [← hg_eq v, ← hf_eq v])
  exact (smul_eq_zero.mp hsmul).elim sub_eq_zero.mp fun h0 ↦ absurd h0 hα.1

/-- The unique nonzero linear functional `f : Module.Dual F V` satisfying
`s v = v + f v • α` for a generalized reflection `s` and reflection vector `α`. -/
noncomputable def dual (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : Module.Dual F V :=
  (hs.existsUnique_dual hα).choose

/-- The defining action formula `s v = v + hs.dual hα v • α`. -/
theorem apply_eq_add_dual_smul (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) (v : V) : s v = v + hs.dual hα v • α :=
  (hs.existsUnique_dual hα).choose_spec.1.2 v

/-- The dual functional attached to a generalized reflection and reflection vector is nonzero. -/
theorem dual_ne_zero (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : hs.dual hα ≠ 0 :=
  (hs.existsUnique_dual hα).choose_spec.1.1

/-- Uniqueness characterization of `hs.dual hα`. -/
theorem dual_eq_of_apply (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) {f : Module.Dual F V}
    (hf : ∀ v : V, s v = v + f v • α) : f = hs.dual hα := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hfix : s α = α := by simpa [h0] using hf α
    exact hs.eigenvalue_ne_one (hs.eigenvalue_eq_of_apply hα (by rw [hfix, one_smul])).symm
  exact (hs.existsUnique_dual hα).choose_spec.2 f ⟨hf_ne, hf⟩

/-- A vector lies in the kernel of `hs.dual hα` if and only if it is fixed by `s`. -/
theorem dual_apply_eq_zero_iff (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) (v : V) : hs.dual hα v = 0 ↔ s v = v := by
  rw [hs.apply_eq_add_dual_smul hα v, add_eq_left, smul_eq_zero]
  exact ⟨Or.inl, fun h ↦ h.resolve_right hα.1⟩

/-- The kernel of `hs.dual hα` coincides with the reflection hyperplane of `s`. -/
theorem ker_dual (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : LinearMap.ker (hs.dual hα) = reflectionHyperplane s := by
  ext v; simp [hs.dual_apply_eq_zero_iff hα]

/-- Evaluating `hs.dual hα` at `α` satisfies `1 + hs.dual hα α = hs.eigenvalue`. -/
theorem dual_self (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : 1 + hs.dual hα α = hs.eigenvalue := by
  have hsub : (1 + hs.dual hα α - hs.eigenvalue) • α = 0 := by
    rw [sub_smul, add_smul, one_smul, ← hs.apply_eq_add_dual_smul hα α,
      ← hs.apply_reflectionVector hα, sub_self]
  exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun h0 ↦ absurd h0 hα.1

/-- The dual functional does not vanish on its reflection vector `α`. -/
theorem dual_self_ne_zero (hs : IsGeneralizedReflection s) {α : V}
    (hα : IsReflectionVector s α) : hs.dual hα α ≠ 0 := fun h0 ↦
  hs.eigenvalue_ne_one (by simpa [h0] using (hs.dual_self hα).symm)

end IsGeneralizedReflection

/-- A linear endomorphism `s` is a generalized reflection if and only if it has the form
`v ↦ v + f v • α` for a nonzero vector `α` and a nonzero functional `f` with `f α ≠ 0`. -/
theorem isGeneralizedReflection_iff_exists_dual {s : Module.End F V} :
    IsGeneralizedReflection s ↔
      ∃ (α : V) (f : Module.Dual F V), α ≠ 0 ∧ f ≠ 0 ∧ f α ≠ 0 ∧ ∀ v : V, s v = v + f v • α := by
  constructor
  · intro hs
    obtain ⟨α, hα⟩ := hs.exists_reflectionVector
    exact ⟨α, hs.dual hα, hα.1, hs.dual_ne_zero hα, hs.dual_self_ne_zero hα,
      hs.apply_eq_add_dual_smul hα⟩
  · rintro ⟨α, f, hα, hf, hfα, hs_eq⟩
    have hsub : ∀ v : V, (s - LinearMap.id : Module.End F V) v = f v • α := by
      intro v
      rw [LinearMap.sub_apply, LinearMap.id_apply, hs_eq v, add_sub_cancel_left]
    have hrange : LinearMap.range (s - LinearMap.id) = Submodule.span F {α} := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        rw [hsub x, Submodule.mem_span_singleton]
        exact ⟨f x, rfl⟩
      · intro hv
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨c, rfl⟩ := hv
        refine ⟨(c * (f α)⁻¹) • α, ?_⟩
        rw [hsub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfα, mul_one]
    constructor
    · rw [eq_top_iff]
      intro v _
      let c : F := f v * (f α)⁻¹
      let h : V := v - c • α
      have hh_ker : f h = 0 := by
        simp [h, c, mul_assoc, inv_mul_cancel₀ hfα]
      have hh_eig : h ∈ s.eigenspace 1 := by
        rw [Module.End.mem_eigenspace_iff, hs_eq h, hh_ker, zero_smul, add_zero, one_smul]
      have hα_eig : c • α ∈ s.eigenspace (1 + f α) := by
        rw [Module.End.mem_eigenspace_iff, map_smul, hs_eq α, add_smul, one_smul, smul_add,
          smul_comm]
      have hv_eq : v = h + c • α := by
        simp [h]
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 1 hh_eig)
        (Submodule.mem_iSup_of_mem (1 + f α) hα_eig)
    · rw [hrange, finrank_span_singleton hα]

section Conjugation

variable {W' : Type*} [AddCommGroup W'] [Module F W']

/-- Conjugation by a linear equivalence preserves generalized reflections. -/
theorem isGeneralizedReflection_conj (e : V ≃ₗ[F] W') {s : Module.End F V}
    (hs : IsGeneralizedReflection s) :
    IsGeneralizedReflection (e.conj s) := by
  rw [isGeneralizedReflection_iff_exists_dual] at hs ⊢
  obtain ⟨α, f, hα, hf, hfα, hseq⟩ := hs
  refine ⟨e α, f.comp e.symm.toLinearMap, ?_, ?_, ?_, ?_⟩
  · exact fun h0 ↦ hα (e.injective (by simpa using h0))
  · intro h0
    apply hf
    ext v
    have := LinearMap.congr_fun h0 (e v)
    simpa using this
  · simpa using hfα
  · intro w
    simp [LinearEquiv.conj_apply_apply, hseq (e.symm w)]

/-- Conjugation by a linear equivalence commutes with `reflectionHyperplane`. -/
theorem reflectionHyperplane_conj (e : V ≃ₗ[F] W') (s : Module.End F V) :
    reflectionHyperplane (e.conj s) = (reflectionHyperplane s).map e.toLinearMap := by
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hw
    rw [mem_reflectionHyperplane_iff, LinearEquiv.conj_apply_apply] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_reflectionHyperplane_iff]
    exact e.injective (by simpa using hw)
  · rintro ⟨v, hv, rfl⟩
    rw [mem_reflectionHyperplane_iff] at hv ⊢
    simp [LinearEquiv.conj_apply_apply, hv]

/-- Conjugation by a linear equivalence sends reflection vectors to reflection vectors. -/
theorem isReflectionVector_conj (e : V ≃ₗ[F] W') {s : Module.End F V} {α : V}
    (hα : IsReflectionVector s α) :
    IsReflectionVector (e.conj s) (e α) := by
  refine ⟨fun h0 ↦ hα.1 (e.injective (by simpa using h0)), ?_⟩
  obtain ⟨v, hv⟩ := hα.2
  refine ⟨e v, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply] at hv ⊢
  rw [← map_sub, hv]

/-- Conjugation by a linear equivalence preserves the reflection eigenvalue. -/
theorem eigenvalue_conj (e : V ≃ₗ[F] W') {s : Module.End F V}
    (hs : IsGeneralizedReflection s) :
    (isGeneralizedReflection_conj e hs).eigenvalue = hs.eigenvalue := by
  obtain ⟨α, hα⟩ := hs.exists_reflectionVector
  have heα := isReflectionVector_conj e hα
  have happly : e.conj s (e α) = hs.eigenvalue • e α := by
    simp [LinearEquiv.conj_apply_apply, hs.apply_reflectionVector hα]
  exact ((isGeneralizedReflection_conj e hs).eigenvalue_eq_of_apply heα happly).symm

end Conjugation

/-- A representation `ρ` of a group `W` on `V` is a reflection representation with respect to a
finite subset `S ⊆ W` if `ρ s` is a generalized reflection for every `s ∈ S`. -/
def IsReflectionRep {W : Type*} [Group W] (S : Finset W) (ρ : Representation F W V) : Prop :=
  ∀ s ∈ S, IsGeneralizedReflection (ρ s)

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsReflectionRep`. -/
lemma isReflectionRep_def {W : Type*} [Group W] (S : Finset W) (ρ : Representation F W V) :
    IsReflectionRep S ρ = ∀ s ∈ S, IsGeneralizedReflection (ρ s) := rfl

namespace IsReflectionRep

variable {W : Type*} [Group W] {S : Finset W} {ρ : Representation F W V}

/-- Every reflection representation admits a family of reflection vectors indexed by `S`. -/
theorem exists_reflectionVectors (hρ : IsReflectionRep S ρ) :
    ∃ α : S → V, ∀ i : S, IsReflectionVector (ρ i.1) (α i) :=
  ⟨fun i ↦ (hρ i.1 i.2).exists_reflectionVector.choose,
    fun i ↦ (hρ i.1 i.2).exists_reflectionVector.choose_spec⟩

/-- Every generator in a reflection representation has a nonzero reflection eigenvalue. -/
theorem eigenvalue_ne_zero (hρ : IsReflectionRep S ρ) (i : S) :
    (hρ i.1 i.2).eigenvalue ≠ 0 :=
  (hρ i.1 i.2).eigenvalue_ne_zero_of_rep ρ

end IsReflectionRep

end Reflections

/-! ### Digraphs, moves, and associated digraphs -/

section Digraphs

variable {ι : Type*}

/-- A digraph `G` is weakly connected if its underlying undirected simple graph
`G.toSimpleGraphInclusive` is connected. -/
def IsWeaklyConnected (G : Digraph ι) : Prop :=
  G.toSimpleGraphInclusive.Connected

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsWeaklyConnected`. -/
lemma isWeaklyConnected_def (G : Digraph ι) :
    IsWeaklyConnected G = G.toSimpleGraphInclusive.Connected := rfl

/-- A digraph `G` is strongly connected if its vertex type is nonempty and every pair of vertices
is joined by a directed walk (`Digraph.IsStronglyConnected G`). -/
def IsStronglyConnected (G : Digraph ι) : Prop :=
  Nonempty ι ∧ Digraph.IsStronglyConnected G

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsStronglyConnected`. -/
lemma isStronglyConnected_def (G : Digraph ι) :
    IsStronglyConnected G = (Nonempty ι ∧ Digraph.IsStronglyConnected G) := rfl

/-- Every strongly connected digraph is weakly connected. -/
theorem IsStronglyConnected.isWeaklyConnected {G : Digraph ι} (hG : IsStronglyConnected G) :
    IsWeaklyConnected G := by
  have : Nonempty ι := hG.1
  exact ⟨hG.2.preconnected⟩

/-- `J'` is obtained from `J` by a move-forward along an arrow `i → j` in `G` if `i ∈ J`,
`j ∈ J'`, `G.Adj i j`, and `J.erase i = J'.erase j`. -/
def IsMoveForward (G : Digraph ι) (J J' : Finset ι) : Prop :=
  ∃ i ∈ J, ∃ j ∈ J', G.Adj i j ∧
    let := Classical.decEq ι
    J.erase i = J'.erase j

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsMoveForward`. -/
lemma isMoveForward_def [DecidableEq ι] (G : Digraph ι) (J J' : Finset ι) :
    IsMoveForward G J J' ↔ ∃ i ∈ J, ∃ j ∈ J', G.Adj i j ∧ J.erase i = J'.erase j := by
  simp only [IsMoveForward]
  convert Iff.rfl

/-- `J'` is obtained from `J` by a move in `G` if it is obtained by a move-forward or a
move-back. -/
def IsMove (G : Digraph ι) (J J' : Finset ι) : Prop :=
  IsMoveForward G J J' ∨ IsMoveForward G J' J

/-- Definitional unfolding of `Papers.arxiv_2401_08215.IsMove`. -/
lemma isMove_def (G : Digraph ι) (J J' : Finset ι) :
    IsMove G J J' = (IsMoveForward G J J' ∨ IsMoveForward G J' J) := rfl

/-- A move-forward preserves subset cardinality. -/
theorem IsMoveForward.card_eq {G : Digraph ι} {J J' : Finset ι}
    (h : IsMoveForward G J J') : J.card = J'.card := by
  classical
  obtain ⟨i, hi, j, hj, -, herase⟩ := h
  have h1 : (J.erase i).card + 1 = J.card := Finset.card_erase_add_one hi
  have h2 : (J'.erase j).card + 1 = J'.card := Finset.card_erase_add_one hj
  rw [← h1, ← h2, herase]

/-- Moves are symmetric. -/
theorem IsMove.symm {G : Digraph ι} {J J' : Finset ι} (h : IsMove G J J') :
    IsMove G J' J :=
  Or.symm h

/-- A move preserves subset cardinality. -/
theorem IsMove.card_eq {G : Digraph ι} {J J' : Finset ι} (h : IsMove G J J') :
    J.card = J'.card :=
  h.elim IsMoveForward.card_eq fun h' ↦ h'.card_eq.symm

/-- Replacing `i ∈ J` by an adjacent vertex `j ∉ J` along either direction of an arrow is a
move. -/
theorem isMove_of_adj_insert_erase [DecidableEq ι] {G : Digraph ι} {J : Finset ι} {i j : ι}
    (hi : i ∈ J) (hj : j ∉ J) (hadj : G.toSimpleGraphInclusive.Adj i j) :
    IsMove G J (insert j (J.erase i)) := by
  have hadj' := (SimpleGraph.fromRel_adj G.Adj i j).mp hadj
  have hj_not_erase : j ∉ J.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have herase : (insert j (J.erase i)).erase j = J.erase i :=
    Finset.erase_insert hj_not_erase
  rcases hadj'.2 with hij | hji
  · exact Or.inl ⟨i, hi, j, Finset.mem_insert_self j _, hij, by
      convert herase.symm⟩
  · exact Or.inr ⟨j, Finset.mem_insert_self j _, i, hi, hji, by
      convert herase⟩

private lemma reflTransGen_isMove_walk [DecidableEq ι] {G : Digraph ι} {u v : ι}
    (p : G.toSimpleGraphInclusive.Walk u v) :
    ∀ J : Finset ι, u ∈ J → v ∉ J →
      Relation.ReflTransGen (IsMove G) J (insert v (J.erase u)) := by
  induction p with
  | nil =>
    intro J hu hnu
    exact absurd hu hnu
  | @cons a b c hab p ih =>
    intro J ha hnc
    by_cases hb : b ∈ J
    · have h1 := ih J hb hnc
      have hne_ac : a ≠ c := fun h ↦ hnc (h ▸ ha)
      have hne_ab : a ≠ b := hab.ne
      have hne_bc : b ≠ c := fun h ↦ hnc (h ▸ hb)
      have ha_in : a ∈ insert c (J.erase b) := by
        simp [hne_ab, ha]
      have hb_not_in : b ∉ insert c (J.erase b) := by
        simp [hne_bc]
      have hstep : IsMove G (insert c (J.erase b))
          (insert b ((insert c (J.erase b)).erase a)) :=
        isMove_of_adj_insert_erase ha_in hb_not_in hab
      have hset : insert b ((insert c (J.erase b)).erase a) = insert c (J.erase a) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [hne_ab, hne_ac]
        · by_cases hxb : x = b
          · subst hxb; simp [hb, hne_ab.symm]
          · by_cases hxc : x = c
            · subst hxc; simp [hne_ac.symm]
            · simp [hxa, hxb, hxc]
      rw [hset] at hstep
      exact h1.tail hstep
    · have hstep : IsMove G J (insert b (J.erase a)) :=
        isMove_of_adj_insert_erase ha hb hab
      by_cases hbc : b = c
      · subst hbc; exact Relation.ReflTransGen.single hstep
      · have hb_in : b ∈ insert b (J.erase a) := Finset.mem_insert_self b _
        have hc_not_in : c ∉ insert b (J.erase a) := by simp [Ne.symm hbc, hnc]
        have h2 := ih (insert b (J.erase a)) hb_in hc_not_in
        have hset : insert c ((insert b (J.erase a)).erase b) = insert c (J.erase a) := by
          rw [Finset.erase_insert (fun h ↦ hb (Finset.mem_of_mem_erase h))]
        rw [hset] at h2
        exact Relation.ReflTransGen.head hstep h2

/-- In a weakly connected digraph `G`, any two finite vertex subsets of the same
cardinality are connected by a finite sequence of moves. -/
theorem reflTransGen_isMove_of_isWeaklyConnected {G : Digraph ι}
    (hconn : IsWeaklyConnected G)
    {J J' : Finset ι} (hcard : J.card = J'.card) :
    Relation.ReflTransGen (IsMove G) J J' := by
  classical
  have hmain : ∀ k : ℕ, ∀ J : Finset ι, J.card = J'.card → (J \ J').card = k →
      Relation.ReflTransGen (IsMove G) J J' := by
    intro k
    induction k with
    | zero =>
      intro J hJ hdiff
      have hsub : J ⊆ J' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      rw [Finset.eq_of_subset_of_card_le hsub hJ.ge]
    | succ k ih =>
      intro J hJ hdiff
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (J \ J').card by omega)
      rw [Finset.mem_sdiff] at hu
      have hcard_sdiff : (J' \ J).card = (J \ J').card := by
        have h1 := Finset.card_sdiff_add_card_inter J J'
        have h2 := Finset.card_sdiff_add_card_inter J' J
        rw [Finset.inter_comm] at h2; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (J' \ J).card by omega)
      rw [Finset.mem_sdiff] at hv
      obtain ⟨p⟩ := hconn.preconnected u v
      have hmove := reflTransGen_isMove_walk p J hu.1 hv.2
      let J₁ : Finset ι := insert v (J.erase u)
      have hv_not_erase : v ∉ J.erase u := fun h ↦ hv.2 (Finset.mem_of_mem_erase h)
      have hJ₁_card : J₁.card = J'.card := by
        dsimp [J₁]
        rw [Finset.card_insert_of_notMem hv_not_erase, Finset.card_erase_of_mem hu.1]
        have hpos : 0 < J.card := Finset.card_pos.mpr ⟨u, hu.1⟩
        omega
      have hJ₁_sdiff : J₁ \ J' = (J \ J').erase u := by
        ext x
        simp only [J₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hxv : x = v
        · subst hxv; simp [hv.1]
        · by_cases hxu : x = u
          · subst hxu; simp [hxv]
          · simp [hxv, hxu]
      have hJ₁_diff_card : (J₁ \ J').card = k := by
        rw [hJ₁_sdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu), hdiff]; omega
      exact hmove.trans (ih J₁ hJ₁_card hJ₁_diff_card)
  exact hmain (J \ J').card J hcard rfl

section AssociatedDigraph

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V]

/-- The digraph associated to a representation `ρ`, a family of group elements `s : ι → W`, and a
family of vectors `α : ι → V`: there is an arrow `i → j` if `i ≠ j` and `ρ (s j) (α i) ≠ α i`. -/
def assocDigraph (ρ : Representation F W V) (s : ι → W) (α : ι → V) : Digraph ι where
  Adj i j := i ≠ j ∧ ρ (s j) (α i) ≠ α i

/-- Definitional unfolding of `Papers.arxiv_2401_08215.assocDigraph`. -/
lemma assocDigraph_def (ρ : Representation F W V) (s : ι → W) (α : ι → V) :
    assocDigraph ρ s α = ⟨fun i j ↦ i ≠ j ∧ ρ (s j) (α i) ≠ α i⟩ := rfl

@[simp]
lemma assocDigraph_adj_iff (ρ : Representation F W V) (s : ι → W) (α : ι → V) {i j : ι} :
    (assocDigraph ρ s α).Adj i j ↔ i ≠ j ∧ ρ (s j) (α i) ≠ α i := Iff.rfl

/-- The associated digraph has no self-loops. -/
theorem assocDigraph_loopless (ρ : Representation F W V) (s : ι → W) (α : ι → V) (i : ι) :
    ¬ (assocDigraph ρ s α).Adj i i :=
  fun h ↦ h.1 rfl

/-- Scaling each reflection vector by a nonzero scalar leaves the associated digraph unchanged. -/
theorem assocDigraph_independent_of_smul (ρ : Representation F W V) (s : ι → W) (α : ι → V)
    (c : ι → F) (hc : ∀ i : ι, c i ≠ 0) :
    assocDigraph ρ s (fun i ↦ c i • α i) = assocDigraph ρ s α := by
  ext i j
  simp only [assocDigraph_adj_iff, map_smul, ne_eq]
  constructor <;> rintro ⟨hij, hne⟩
  · refine ⟨hij, fun h ↦ hne (by rw [h])⟩
  · refine ⟨hij, fun h ↦ hne (smul_right_injective V (hc i) h)⟩

/-- Restricting the index family of an associated digraph to a subset `I : Set ι` yields the
induced subdigraph `(assocDigraph ρ s α).induce I`. -/
theorem assocDigraph_induce_eq (ρ : Representation F W V) (s : ι → W) (α : ι → V) (I : Set ι) :
    assocDigraph ρ (fun i : I ↦ s i.1) (fun i : I ↦ α i.1) =
      (assocDigraph ρ s α).induce I := by
  ext i j
  simp [Subtype.ext_iff]

/-- If `i → j` is an arrow in the associated digraph and `ρ (s j)` is a generalized reflection with
reflection vector `α j`, then every subrepresentation containing `α i` also contains `α j`. -/
theorem mem_subrep_of_assocDigraph_adj {ρ : Representation F W V} {s : ι → W} {α : ι → V}
    {i j : ι} (hadj : (assocDigraph ρ s α).Adj i j)
    (hs : IsGeneralizedReflection (ρ (s j)))
    (hα : IsReflectionVector (ρ (s j)) (α j))
    (T : Subrepresentation ρ) (hi : α i ∈ T) :
    α j ∈ T := by
  have hact := hs.apply_eq_add_dual_smul hα (α i)
  have hdual_ne : hs.dual hα (α i) ≠ 0 :=
    fun h0 ↦ hadj.2 ((hs.dual_apply_eq_zero_iff hα (α i)).mp h0)
  have hdiff : ρ (s j) (α i) - α i ∈ T :=
    T.toSubmodule.sub_mem (T.apply_mem_toSubmodule (s j) hi) hi
  have hsmul : hs.dual hα (α i) • α j ∈ T := by
    have hEq : hs.dual hα (α i) • α j = ρ (s j) (α i) - α i := by rw [hact, add_sub_cancel_left]
    rwa [hEq]
  have hinv := T.toSubmodule.smul_mem (hs.dual hα (α i))⁻¹ hsmul
  rwa [smul_smul, inv_mul_cancel₀ hdual_ne, one_smul] at hinv

/-- Propagation along directed paths in the associated digraph: if `j` is reachable from `i` in
`assocDigraph ρ s α` and every `ρ (s k)` is a generalized reflection with reflection vector `α k`,
then any subrepresentation containing `α i` also contains `α j`. -/
theorem mem_subrep_of_assocDigraph_reflTransGen {ρ : Representation F W V} {s : ι → W} {α : ι → V}
    (hs : ∀ k : ι, IsGeneralizedReflection (ρ (s k)))
    (hα : ∀ k : ι, IsReflectionVector (ρ (s k)) (α k))
    {i j : ι} (hreach : Relation.ReflTransGen (assocDigraph ρ s α).Adj i j)
    (T : Subrepresentation ρ) (hi : α i ∈ T) :
    α j ∈ T := by
  induction hreach with
  | refl => exact hi
  | @tail b c _ hbc ih => exact mem_subrep_of_assocDigraph_adj hbc (hs c) (hα c) T ih

end AssociatedDigraph

end Digraphs

/-! ### Numerical binomial lemmas -/

section BinomialLemmas

private lemma choose_lt_choose_left {a b k : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  have hstep : a.choose k < (a + 1).choose k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.choose_succ_succ]
    have hpos : 0 < a.choose m := Nat.choose_pos (by omega)
    exact Nat.lt_add_of_pos_left hpos
  exact lt_of_lt_of_le hstep (Nat.choose_le_choose k (by omega))

private lemma choose_lt_choose_right {n r₁ r₂ : ℕ} (hr : r₁ < r₂) (hr₂ : 2 * r₂ ≤ n) :
    n.choose r₁ < n.choose r₂ := by
  have hstep : ∀ r : ℕ, 2 * (r + 1) ≤ n → n.choose r < n.choose (r + 1) := by
    intro r hr'
    have hmul := Nat.choose_succ_right_eq n r
    have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
    have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [← hmul] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hchain : ∀ k : ℕ, 2 * (r₁ + k + 1) ≤ n → n.choose r₁ < n.choose (r₁ + k + 1) := by
    intro k
    induction k with
    | zero =>
      intro h
      exact hstep r₁ h
    | succ k ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hstep (r₁ + k + 1) (by omega)
      exact h1.trans h2
  have hk : r₁ + (r₂ - r₁ - 1) + 1 = r₂ := by omega
  rw [← hk]
  exact hchain (r₂ - r₁ - 1) (by omega)

private lemma eq_of_mul_eq_of_choose_eq_aux {n₁ n₂ d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁_half : 2 * d₁ ≤ n₁)
    (hd₂ : 1 ≤ d₂) (hd₂_half : 2 * d₂ ≤ n₂)
    (hn : n₁ ≤ n₂)
    (hratio : d₁ * n₂ = d₂ * n₁)
    (hchoose : n₁.choose d₁ = n₂.choose d₂) :
    n₁ = n₂ ∧ d₁ = d₂ := by
  have hn_eq : n₁ = n₂ := by
    by_contra hne
    have hlt : n₁ < n₂ := lt_of_le_of_ne hn hne
    have hd_lt : d₁ < d₂ := by nlinarith
    have h1 : n₁.choose d₁ < n₂.choose d₁ :=
      choose_lt_choose_left hd₁ (by omega) hlt
    have h2 : n₂.choose d₁ < n₂.choose d₂ :=
      choose_lt_choose_right hd_lt hd₂_half
    omega
  refine ⟨hn_eq, ?_⟩
  subst hn_eq
  have hn_pos : 0 < n₁ := by omega
  exact Nat.eq_of_mul_eq_mul_right hn_pos hratio

/-- If `1 ≤ dᵢ ≤ nᵢ - 1`, `d₁ * n₂ = d₂ * n₁`, and `n₁.choose d₁ = n₂.choose d₂`, then
`n₁ = n₂` and `d₁ = d₂`. -/
theorem eq_of_mul_eq_of_choose_eq {n₁ n₂ d₁ d₂ : ℕ}
    (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ ≤ n₁ - 1)
    (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ ≤ n₂ - 1)
    (hratio : d₁ * n₂ = d₂ * n₁)
    (hchoose : n₁.choose d₁ = n₂.choose d₂) :
    n₁ = n₂ ∧ d₁ = d₂ := by
  have hhalf_iff : 2 * d₁ ≤ n₁ ↔ 2 * d₂ ≤ n₂ := by
    constructor <;> intro h <;> nlinarith
  by_cases hhalf : 2 * d₁ ≤ n₁
  · have hhalf₂ : 2 * d₂ ≤ n₂ := hhalf_iff.mp hhalf
    rcases le_total n₁ n₂ with hn | hn
    · exact eq_of_mul_eq_of_choose_eq_aux hd₁_lo hhalf hd₂_lo hhalf₂ hn hratio hchoose
    · have h := eq_of_mul_eq_of_choose_eq_aux hd₂_lo hhalf₂ hd₁_lo hhalf hn hratio.symm hchoose.symm
      exact ⟨h.1.symm, h.2.symm⟩
  · have hhalf₁' : 2 * (n₁ - d₁) ≤ n₁ := by omega
    have hhalf₂' : 2 * (n₂ - d₂) ≤ n₂ := by
      have : ¬ 2 * d₂ ≤ n₂ := fun h ↦ hhalf (hhalf_iff.mpr h)
      omega
    have hratio' : (n₁ - d₁) * n₂ = (n₂ - d₂) * n₁ := by
      zify [show d₁ ≤ n₁ by omega, show d₂ ≤ n₂ by omega]
      have hz : (d₁ : ℤ) * n₂ = d₂ * n₁ := by exact_mod_cast hratio
      linarith
    have hchoose' : n₁.choose (n₁ - d₁) = n₂.choose (n₂ - d₂) := by
      rw [Nat.choose_symm (by omega), Nat.choose_symm (by omega)]
      exact hchoose
    rcases le_total n₁ n₂ with hn | hn
    · have ⟨hn_eq, hd_eq⟩ := eq_of_mul_eq_of_choose_eq_aux (by omega) hhalf₁' (by omega) hhalf₂'
        hn hratio' hchoose'
      exact ⟨hn_eq, by omega⟩
    · have ⟨hn_eq, hd_eq⟩ := eq_of_mul_eq_of_choose_eq_aux (by omega) hhalf₂' (by omega) hhalf₁'
        hn hratio'.symm hchoose'.symm
      exact ⟨hn_eq.symm, by omega⟩

/-- Rational-ratio version: if `1 ≤ dᵢ ≤ nᵢ - 1`, `(d₁ : ℚ) / n₁ = (d₂ : ℚ) / n₂`, and
`n₁.choose d₁ = n₂.choose d₂`, then `n₁ = n₂` and `d₁ = d₂`. -/
theorem eq_of_div_eq_of_choose_eq {n₁ n₂ d₁ d₂ : ℕ}
    (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ ≤ n₁ - 1)
    (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ ≤ n₂ - 1)
    (hratio : (d₁ : ℚ) / (n₁ : ℚ) = (d₂ : ℚ) / (n₂ : ℚ))
    (hchoose : n₁.choose d₁ = n₂.choose d₂) :
    n₁ = n₂ ∧ d₁ = d₂ := by
  have hn₁ : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂ : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_q : (d₁ : ℚ) * (n₂ : ℚ) = (d₂ : ℚ) * (n₁ : ℚ) := by
    field_simp [hn₁, hn₂] at hratio
    linarith
  have hmul : d₁ * n₂ = d₂ * n₁ := by
    exact_mod_cast hmul_q
  exact eq_of_mul_eq_of_choose_eq hd₁_lo hd₁_hi hd₂_lo hd₂_hi hmul hchoose

/-- If `1 ≤ dᵢ ≤ nᵢ - 1`, `(n₁ - 1).choose d₁ = (n₂ - 1).choose d₂`, and
`(n₁ - 1).choose (d₁ - 1) = (n₂ - 1).choose (d₂ - 1)`, then `n₁ = n₂` and `d₁ = d₂`. -/
theorem eq_of_choose_pred_eq {n₁ n₂ d₁ d₂ : ℕ}
    (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ ≤ n₁ - 1)
    (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ ≤ n₂ - 1)
    (h1 : (n₁ - 1).choose d₁ = (n₂ - 1).choose d₂)
    (h2 : (n₁ - 1).choose (d₁ - 1) = (n₂ - 1).choose (d₂ - 1)) :
    n₁ = n₂ ∧ d₁ = d₂ := by
  have hchoose_eq : n₁.choose d₁ = n₂.choose d₂ := by
    have hp₁ : n₁.choose d₁ = (n₁ - 1).choose (d₁ - 1) + (n₁ - 1).choose d₁ := by
      obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n₁ by omega)
      obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁_lo
      simp [Nat.choose_succ_succ]
    have hp₂ : n₂.choose d₂ = (n₂ - 1).choose (d₂ - 1) + (n₂ - 1).choose d₂ := by
      obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n₂ by omega)
      obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂_lo
      simp [Nat.choose_succ_succ]
    rw [hp₁, hp₂, h1, h2]
  have hmul_id : ∀ n d : ℕ, 1 ≤ d → d ≤ n - 1 →
      n * (n - 1).choose (d - 1) = d * n.choose d := by
    intro n d hd_lo hd_hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd_lo
    simpa [Nat.add_comm, Nat.mul_comm] using Nat.add_one_mul_choose_eq m k
  have hid₁ := hmul_id n₁ d₁ hd₁_lo hd₁_hi
  have hid₂ := hmul_id n₂ d₂ hd₂_lo hd₂_hi
  have hc_pos : 0 < n₁.choose d₁ := Nat.choose_pos (by omega)
  have hratio : d₁ * n₂ = d₂ * n₁ := by
    have hprod : d₁ * n₂ * n₁.choose d₁ = d₂ * n₁ * n₁.choose d₁ := by
      calc
        d₁ * n₂ * n₁.choose d₁ = n₂ * (d₁ * n₁.choose d₁) := by ring
        _ = n₂ * (n₁ * (n₁ - 1).choose (d₁ - 1)) := by rw [hid₁]
        _ = n₁ * (n₂ * (n₂ - 1).choose (d₂ - 1)) := by rw [h2]; ring
        _ = n₁ * (d₂ * n₂.choose d₂) := by rw [hid₂]
        _ = d₂ * n₁ * n₁.choose d₁ := by rw [← hchoose_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right hc_pos hprod
  exact eq_of_mul_eq_of_choose_eq hd₁_lo hd₁_hi hd₂_lo hd₂_hi hratio hchoose_eq

end BinomialLemmas

end Papers.arxiv_2401_08215
