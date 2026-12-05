module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi Zhang, Yingpu Deng, "An Explicit
   Construction of Orthogonal Basis in $p$-adic Fields", arXiv:2410.17982v1,
   https://arxiv.org/abs/2410.17982v1, DOI: https://doi.org/10.4208/cmr.2025-0025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# Preliminaries for Orthogonal Bases in $p$-adic Fields

This module formalizes Section 2 of Chi Zhang and Yingpu Deng,
*An Explicit Construction of Orthogonal Basis in $p$-adic Fields* (`arXiv:2410.17982`):

* Section 2.1: Orthogonal bases and orthogonal subspaces in finite-dimensional ultrametric
  normed vector spaces over `ℚ_[p]` (Definition 2.2), including the observation that directness
  of the sum follows from the norm identity.
* Section 2.2: Bridges between the unique extended $p$-adic norm on a finite extension `K/ℚ_[p]`
  (`padicExtension_norm_eq_spectralNorm`) and `TauCeti`'s canonical local-field valuation ring
  `𝒪[K]`, maximal ideal `𝓂[K]`, residue field `𝓀[K]` (`residue_eq_zero_iff_norm_lt_one`),
  uniformizer `TauCeti.IsUniformizer`, residue degree `TauCeti.inertiaDegree ℚ_[p] K` and
  ramification index `TauCeti.ramificationIndex ℚ_[p] K` (Definition 2.3), and the fundamental
  identity `e * f = [K : ℚ_[p]]` (Theorem 2.4 / `th-0.4`).
* Section 2.3: $p$-adic lattices `padicLattice` and full-rank lattices in `K`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_17982

open scoped ValuativeRel NNReal
open Polynomial

/-! ### Section 2.1: Orthogonal Bases and Orthogonal Subspaces -/

section OrthogonalDefs

variable (p : ℕ) [Fact p.Prime]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]

/-- A finite indexed family `α : ι → V` is an orthogonal family over `ℚ_[p]` if it is
`ℚ_[p]`-linearly independent and the norm of every `ℚ_[p]`-linear combination equals the
maximum of the norms of its terms. -/
def IsOrthogonalFamily {ι : Type*} [Fintype ι] (α : ι → V) : Prop :=
  LinearIndependent ℚ_[p] α ∧
    ∀ a : ι → ℚ_[p], ‖∑ i, a i • α i‖ = ((Finset.univ.sup (fun i => ‖a i • α i‖₊) : ℝ≥0) : ℝ)

/-- Definition 2.2 (orthogonal basis): a finite indexed family `α : ι → V` is an orthogonal
basis of `V` over `ℚ_[p]` if it is a `ℚ_[p]`-basis of `V` (linearly independent and spanning)
such that `‖∑ i, a i • α i‖ = max_i ‖a i • α i‖` for all `a : ι → ℚ_[p]`. -/
def IsOrthogonalBasis {ι : Type*} [Fintype ι] (α : ι → V) : Prop :=
  LinearIndependent ℚ_[p] α ∧
    Submodule.span ℚ_[p] (Set.range α) = ⊤ ∧
    ∀ a : ι → ℚ_[p], ‖∑ i, a i • α i‖ = ((Finset.univ.sup (fun i => ‖a i • α i‖₊) : ℝ≥0) : ℝ)

/-- Definition 2.2 (orthogonal subspaces): two `ℚ_[p]`-subspaces `U, W` of `V` are orthogonal
if their sum is direct (`Disjoint U W`) and `‖u + w‖ = max ‖u‖ ‖w‖` for all `u ∈ U`, `w ∈ W`. -/
def IsOrthogonalSubspaces (U W : Submodule ℚ_[p] V) : Prop :=
  Disjoint U W ∧ ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖

/-- A finite family of `ℚ_[p]`-subspaces `U : ι → Submodule ℚ_[p] V` is orthogonal if the
subspaces are independent (`iSupIndep U`) and `‖∑ i, v i‖ = max_i ‖v i‖` for all
`v i ∈ U i`. -/
def IsOrthogonalSubspaceFamily {ι : Type*} [Fintype ι] (U : ι → Submodule ℚ_[p] V) : Prop :=
  iSupIndep U ∧
    ∀ v : ∀ i, U i, ‖∑ i, (v i : V)‖ = ((Finset.univ.sup (fun i => ‖(v i : V)‖₊) : ℝ≥0) : ℝ)

theorem isOrthogonalFamily_def {ι : Type*} [Fintype ι] (α : ι → V) :
    IsOrthogonalFamily p α ↔
      LinearIndependent ℚ_[p] α ∧
        ∀ a : ι → ℚ_[p],
          ‖∑ i, a i • α i‖ = ((Finset.univ.sup (fun i => ‖a i • α i‖₊) : ℝ≥0) : ℝ) :=
  Iff.rfl

theorem isOrthogonalBasis_def {ι : Type*} [Fintype ι] (α : ι → V) :
    IsOrthogonalBasis p α ↔
      LinearIndependent ℚ_[p] α ∧
        Submodule.span ℚ_[p] (Set.range α) = ⊤ ∧
        ∀ a : ι → ℚ_[p],
          ‖∑ i, a i • α i‖ = ((Finset.univ.sup (fun i => ‖a i • α i‖₊) : ℝ≥0) : ℝ) :=
  Iff.rfl

theorem isOrthogonalSubspaces_def (U W : Submodule ℚ_[p] V) :
    IsOrthogonalSubspaces p U W ↔ Disjoint U W ∧ ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖ :=
  Iff.rfl

theorem isOrthogonalSubspaceFamily_def {ι : Type*} [Fintype ι] (U : ι → Submodule ℚ_[p] V) :
    IsOrthogonalSubspaceFamily p U ↔
      iSupIndep U ∧
        ∀ v : ∀ i, U i,
          ‖∑ i, (v i : V)‖ = ((Finset.univ.sup (fun i => ‖(v i : V)‖₊) : ℝ≥0) : ℝ) :=
  Iff.rfl

/-- Convert `Finset.univ.sup` of `NNReal` norms to `Finset.univ.sup'` of `ℝ` norms on a nonempty
index type. -/
theorem coe_sup_nnnorm_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → V) :
    ((Finset.univ.sup (fun i => ‖f i‖₊) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖f i‖) := by
  apply le_antisymm
  · have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ‖f i‖) := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (norm_nonneg (f i₀))
        (Finset.le_sup' (f := fun j => ‖f j‖) (Finset.mem_univ i₀))
    rw [← Real.coe_toNNReal _ hnonneg, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
    exact Finset.le_sup' (f := fun j => ‖f j‖) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ => ?_
    exact_mod_cast Finset.le_sup (f := fun j => ‖f j‖₊) (Finset.mem_univ i)

/-- On a nonempty index type, `IsOrthogonalBasis` equivalently uses `Finset.univ.sup'` in `ℝ`. -/
theorem isOrthogonalBasis_iff_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → V) :
    IsOrthogonalBasis p α ↔
      LinearIndependent ℚ_[p] α ∧
        Submodule.span ℚ_[p] (Set.range α) = ⊤ ∧
        ∀ a : ι → ℚ_[p],
          ‖∑ i, a i • α i‖ = Finset.univ.sup' Finset.univ_nonempty (fun i => ‖a i • α i‖) := by
  simp only [isOrthogonalBasis_def, coe_sup_nnnorm_eq_sup']

/-- Remark in Definition 2.2: the direct-sum condition (`Disjoint U W`) follows automatically
from the ultrametric orthogonality identity `‖u + w‖ = max ‖u‖ ‖w‖`. -/
theorem isOrthogonalSubspaces_of_norm_add_eq_max {U W : Submodule ℚ_[p] V}
    (h : ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖) :
    IsOrthogonalSubspaces p U W := by
  refine ⟨?_, h⟩
  rw [Submodule.disjoint_def]
  intro x hxU hxW
  have h0 := h x hxU (-x) (W.neg_mem hxW)
  rw [add_neg_cancel, norm_zero, norm_neg, max_self] at h0
  exact norm_eq_zero.mp h0.symm

/-- Reindexing an orthogonal basis along an equivalence preserves orthogonality. -/
theorem IsOrthogonalBasis.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → V}
    (hα : IsOrthogonalBasis p α) (e : κ ≃ ι) :
    IsOrthogonalBasis p (α ∘ e) := by
  refine ⟨hα.1.comp e e.injective, ?_, fun a => ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hα.2.1
  · have hsum : ∑ k, a k • α (e k) = ∑ i, a (e.symm i) • α i :=
      Fintype.sum_equiv e _ _ fun k => by simp
    dsimp only [Function.comp_apply]
    rw [hsum, hα.2.2]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun k => ‖a k • α (e k)‖₊) (Finset.mem_univ (e.symm i))
      simpa using this
    · refine Finset.sup_le fun k _ => ?_
      have := Finset.le_sup (f := fun i => ‖a (e.symm i) • α i‖₊) (Finset.mem_univ (e k))
      simpa using this

/-- An orthogonal family is an orthogonal basis of its span. -/
theorem IsOrthogonalFamily.isOrthogonalBasis_span {ι : Type*} [Fintype ι] {α : ι → V}
    (hα : IsOrthogonalFamily p α) :
    IsOrthogonalBasis p (fun i => (⟨α i, Submodule.subset_span (Set.mem_range_self i)⟩ :
      Submodule.span ℚ_[p] (Set.range α))) := by
  set S := Submodule.span ℚ_[p] (Set.range α)
  set β : ι → S := fun i => ⟨α i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨?_, ?_, fun a => ?_⟩
  · exact hα.1.of_comp S.subtype
  · rw [eq_top_iff]
    intro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.map S.subtype (Submodule.span ℚ_[p] (Set.range β)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hx
    rcases hx' with ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← this]
  · change ‖((∑ i, a i • β i : S) : V)‖ = _
    rw [Submodule.coe_sum]
    have hcoe : (∑ i, ((a i • β i : S) : V)) = ∑ i, a i • α i := rfl
    rw [hcoe, hα.2 a]
    rfl

/-- Conversely, an orthogonal basis of a subspace `W ⊆ V` is an orthogonal family in `V`. -/
theorem IsOrthogonalBasis.isOrthogonalFamily_coe {ι : Type*} [Fintype ι]
    {W : Submodule ℚ_[p] V} {α : ι → W} (hα : IsOrthogonalBasis p α) :
    IsOrthogonalFamily p (fun i => (α i : V)) := by
  refine ⟨hα.1.map' W.subtype (Submodule.ker_subtype W), fun a => ?_⟩
  have hcoe : ∑ i, a i • (α i : V) = ((∑ i, a i • α i : W) : V) := by
    rw [Submodule.coe_sum]
    rfl
  rw [hcoe]
  exact hα.2.2 a

/-- Equivalence with the paper's Definition 2.2 direct-sum-of-lines formulation:
`α : ι → V` is an orthogonal basis iff `V` is the direct sum of the 1-dimensional subspaces
`V_i = ℚ_[p] ∙ α i` and `‖∑ i, v i‖ = max_i ‖v i‖` for all `v i ∈ V_i`. -/
theorem isOrthogonalBasis_iff_directSum_lines {ι : Type*} [Fintype ι] (α : ι → V) :
    IsOrthogonalBasis p α ↔
      (∀ i, α i ≠ 0) ∧
      IsOrthogonalSubspaceFamily p (fun i => Submodule.span ℚ_[p] {α i}) ∧
      (⨆ i, Submodule.span ℚ_[p] {α i}) = ⊤ := by
  constructor
  · intro hα
    have hne : ∀ i, α i ≠ 0 := hα.1.ne_zero
    have hspan : (⨆ i, Submodule.span ℚ_[p] {α i}) = ⊤ := by
      rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range]
      exact hα.2.1
    refine ⟨hne, ⟨?_, ?_⟩, hspan⟩
    · exact hα.1.iSupIndep_span_singleton
    · intro v
      have hv : ∀ i, ∃ a : ℚ_[p], a • α i = (v i : V) := fun i =>
        Submodule.mem_span_singleton.mp (v i).2
      choose a ha using hv
      simpa [ha] using hα.2.2 a
  · rintro ⟨hne, ⟨hindep, hnorm⟩, hsup⟩
    have hli : LinearIndependent ℚ_[p] α := by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hdisj : Disjoint (Submodule.span ℚ_[p] {α i})
          (⨆ j ∈ (Finset.univ.erase i : Set ι), Submodule.span ℚ_[p] {α j}) :=
        hindep.disjoint_biSup (by simp)
      have hmem1 : c i • α i ∈ Submodule.span ℚ_[p] {α i} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hsum_eq : c i • α i = - ∑ j ∈ Finset.univ.erase i, c j • α j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
        exact eq_neg_of_add_eq_zero_left hc
      have hmem2 : c i • α i ∈
          ⨆ j ∈ (Finset.univ.erase i : Set ι), Submodule.span ℚ_[p] {α j} := by
        rw [hsum_eq]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
        refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hzero : c i • α i = 0 := Submodule.disjoint_def.mp hdisj _ hmem1 hmem2
      exact (smul_eq_zero.mp hzero).resolve_right (hne i)
    have hspan : Submodule.span ℚ_[p] (Set.range α) = ⊤ := by
      rw [← Set.iUnion_singleton_eq_range, Submodule.span_iUnion]
      exact hsup
    refine ⟨hli, hspan, fun a => ?_⟩
    exact hnorm fun i =>
      ⟨a i • α i, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩

/-- Every orthogonal basis has all basis vectors nonzero. -/
theorem IsOrthogonalBasis.ne_zero {ι : Type*} [Fintype ι] {α : ι → V}
    (hα : IsOrthogonalBasis p α) (i : ι) : α i ≠ 0 :=
  hα.1.ne_zero i

/-- Every orthogonal basis yields a `Module.Basis`. -/
def IsOrthogonalBasis.toBasis {ι : Type*} [Fintype ι] {α : ι → V}
    (hα : IsOrthogonalBasis p α) : Module.Basis ι ℚ_[p] V :=
  Module.Basis.mk hα.1 (le_of_eq hα.2.1.symm)

@[simp]
theorem IsOrthogonalBasis.coe_toBasis {ι : Type*} [Fintype ι] {α : ι → V}
    (hα : IsOrthogonalBasis p α) : ⇑(hα.toBasis p) = α := by
  simp [IsOrthogonalBasis.toBasis]

/-- For an ultrametric normed space, the norm of a finite sum is bounded above by the maximum
of the norms of the summands. -/
theorem norm_sum_le_sup_nnnorm [IsUltrametricDist V] {ι : Type*} (s : Finset ι) (f : ι → V) :
    ‖∑ i ∈ s, f i‖ ≤ ((s.sup (fun i => ‖f i‖₊) : ℝ≥0) : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, NNReal.coe_max]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max_left _ ih)

/-- In an ultrametric normed group, when two vectors have distinct norms, the norm of their sum
equals the maximum of their norms. -/
theorem norm_add_eq_max_of_norm_ne [IsUltrametricDist V] {u w : V} (hne : ‖u‖ ≠ ‖w‖) :
    ‖u + w‖ = max ‖u‖ ‖w‖ := by
  apply le_antisymm (IsUltrametricDist.norm_add_le_max u w)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    by_contra hnot
    push Not at hnot
    have h1 : ‖w‖ = ‖(u + w) + (-u)‖ := by rw [add_comm u w, add_neg_cancel_right]
    have h2 : ‖w‖ ≤ max ‖u + w‖ ‖-u‖ := h1 ▸ IsUltrametricDist.norm_add_le_max (u + w) (-u)
    rw [norm_neg] at h2
    linarith [max_lt hnot hlt]
  · rw [max_eq_left hgt.le]
    by_contra hnot
    push Not at hnot
    have h1 : ‖u‖ = ‖(u + w) + (-w)‖ := by rw [add_neg_cancel_right]
    have h2 : ‖u‖ ≤ max ‖u + w‖ ‖-w‖ := h1 ▸ IsUltrametricDist.norm_add_le_max (u + w) (-w)
    rw [norm_neg] at h2
    linarith [max_lt hnot hgt]

/-- Any single nonzero vector forms a 1-element orthogonal family over `ℚ_[p]`. -/
theorem isOrthogonalFamily_unique {ι : Type*} [Unique ι] {v : V} (hv : v ≠ 0) :
    IsOrthogonalFamily p (fun _ : ι => v) := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg i => ?_, fun a => ?_⟩
  · rw [Subsingleton.elim i default]
    rw [Fintype.sum_unique] at hg
    exact (smul_eq_zero.mp hg).resolve_right hv
  · rw [Fintype.sum_unique]
    have hsup : Finset.univ.sup (fun i : ι => ‖a i • v‖₊) = ‖a default • v‖₊ := by
      rw [Finset.univ_unique, Finset.sup_singleton]
    rw [hsup, coe_nnNorm]

/-- Two subspaces whose nonzero vectors have disjoint sets of norms are orthogonal. -/
theorem isOrthogonalSubspaces_of_disjoint_norms [IsUltrametricDist V]
    {U W : Submodule ℚ_[p] V}
    (hdisj : ∀ u ∈ U, ∀ w ∈ W, ‖u‖ = ‖w‖ → u = 0) :
    IsOrthogonalSubspaces p U W := by
  refine isOrthogonalSubspaces_of_norm_add_eq_max p fun u hu w hw => ?_
  by_cases hne : ‖u‖ = ‖w‖
  · have hu0 : u = 0 := hdisj u hu w hw hne
    subst hu0
    rw [norm_zero] at hne
    have hw0 : w = 0 := norm_eq_zero.mp hne.symm
    subst hw0
    simp
  · exact norm_add_eq_max_of_norm_ne hne

end OrthogonalDefs

/-! ### Section 2.2: Extended $p$-adic Absolute Value, Valuation Ring, and `ef = n` -/

section ResidueZMod

/-- The canonical ring isomorphism `𝓀[ℚ_[p]] ≃+* ZMod p` identifying the residue field of `ℚ_[p]`
with `𝔽_p = ZMod p`. -/
def padicResidueEquivZMod (p : ℕ) [Fact p.Prime] : 𝓀[ℚ_[p]] ≃+* ZMod p :=
  (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField

/-- The reduction homomorphism `ℤ_[p] →+* 𝓀[ℚ_[p]]` compatible with `PadicInt.toZMod`. -/
theorem padicResidueEquivZMod_residue {p : ℕ} [Fact p.Prime] (x : 𝒪[ℚ_[p]]) :
    padicResidueEquivZMod p (IsLocalRing.residue 𝒪[ℚ_[p]] x) =
      PadicInt.toZMod (Padic.integerRingEquiv p x) := by
  simp only [padicResidueEquivZMod, RingEquiv.trans_apply,
    IsLocalRing.ResidueField.mapEquiv_apply]
  rfl

/-- Compatibility of `padicResidueEquivZMod` with `Padic.integerRingEquiv.symm`. -/
theorem padicResidueEquivZMod_residue_symm {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    padicResidueEquivZMod p (IsLocalRing.residue 𝒪[ℚ_[p]] ((Padic.integerRingEquiv p).symm a)) =
      PadicInt.toZMod a := by
  rw [padicResidueEquivZMod_residue, RingEquiv.apply_symm_apply]

/-- The `ZMod p`-algebra structure on the residue field `𝓀[K]` induced by `padicResidueEquivZMod`.
Defined explicitly (not a global instance) to avoid instance diamonds. -/
@[instance_reducible]
def residueFieldAlgebraZMod (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] : Algebra (ZMod p) 𝓀[K] :=
  RingHom.toAlgebra ((algebraMap 𝓀[ℚ_[p]] 𝓀[K]).comp (padicResidueEquivZMod p).symm.toRingHom)

end ResidueZMod

section LocalFieldBridges

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- On any finite extension `K/ℚ_[p]` with a `NormedAlgebra ℚ_[p] K` structure, the norm equals
the spectral norm `spectralNorm ℚ_[p] K` (the unique extension of the $p$-adic absolute value). -/
theorem padicExtension_norm_eq_spectralNorm (x : K) :
    ‖x‖ = spectralNorm ℚ_[p] K x :=
  NormedAlgebra.norm_eq_spectralNorm (K := ℚ_[p]) x

/-- The extended $p$-adic norm on `K` agrees with
`TauCeti.algebraicExtensionNormedField ℚ_[p] K`. -/
theorem padicExtension_norm_eq_algebraicExtension (x : K) :
    ‖x‖ = @Norm.norm K (TauCeti.algebraicExtensionNormedField ℚ_[p] K).toNorm x := by
  let f : AbsoluteValue K ℝ :=
    { toFun := fun y => ‖y‖
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ => norm_eq_zero
      add_le' := norm_add_le }
  have hf : ∀ a : ℚ_[p], f (algebraMap ℚ_[p] K a) = TauCeti.normalizedAbsoluteValue ℚ_[p] a := by
    intro a
    change ‖algebraMap ℚ_[p] K a‖ = ((TauCeti.normalizedAbsoluteValue ℚ_[p] a : ℝ≥0) : ℝ)
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one,
      Padic.normalizedAbsoluteValue_eq_nnnorm]
    rfl
  exact TauCeti.algebraicExtensionNormedField_norm_unique (K := ℚ_[p]) hf x

variable (p) (K) in
include p in
/-- The unique extended $p$-adic norm on a finite extension `K/ℚ_[p]` is ultrametric. -/
theorem isUltrametricDist_of_padicExtension : IsUltrametricDist K := by
  have hult := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] K
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  rw [padicExtension_norm_eq_algebraicExtension (p := p),
    padicExtension_norm_eq_algebraicExtension (p := p),
    padicExtension_norm_eq_algebraicExtension (p := p)]
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  have _ := hult
  exact IsUltrametricDist.norm_add_le_max x y

/-- Every finite extension `K/ℚ_[p]` with `[ValuativeRel K] [ValuativeExtension ℚ_[p] K]` has
valuative comparison `x ≤ᵥ y` equivalent to `‖x‖ ≤ ‖y‖`. -/
theorem vle_iff_norm_le [ValuativeRel K] [ValuativeExtension ℚ_[p] K] (x y : K) :
    x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [padicExtension_norm_eq_algebraicExtension (p := p),
    padicExtension_norm_eq_algebraicExtension (p := p)]
  exact TauCeti.vle_iff_algebraicExtensionNormedField_norm_le (K := ℚ_[p]) x y

/-- Membership in the valuation ring `𝒪[K]` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_integerRing_iff_norm_le_one [ValuativeRel K] [ValuativeExtension ℚ_[p] K] (x : K) :
    x ∈ 𝒪[K] ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation K),
    ← Valuation.vle_iff_le (ValuativeRel.valuation K), vle_iff_norm_le (p := p), norm_one]

/-- Membership in the maximal ideal `𝓂[K]` is equivalent to `‖(x : K)‖ < 1`. -/
theorem mem_maximalIdeal_iff_norm_lt_one [ValuativeRel K] [ValuativeExtension ℚ_[p] K] (x : 𝒪[K]) :
    x ∈ 𝓂[K] ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)]
  have hval_le : ValuativeRel.valuation K (x : K) ≤ 1 := x.2
  constructor
  · intro hne
    have hlt : ValuativeRel.valuation K (x : K) < 1 := lt_of_le_of_ne hval_le hne
    by_contra hnot
    push Not at hnot
    have hv : (1 : K) ≤ᵥ (x : K) := (vle_iff_norm_le (p := p) 1 (x : K)).mpr (by simpa using hnot)
    have h1le : 1 ≤ ValuativeRel.valuation K (x : K) := by
      simpa [map_one] using (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).mp hv
    exact not_lt_of_ge h1le hlt
  · intro hlt heq
    have hv : (1 : K) ≤ᵥ (x : K) :=
      (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).mpr (by
        rw [map_one]
        exact le_of_eq heq.symm)
    have hge : 1 ≤ ‖(x : K)‖ := by
      simpa [norm_one] using (vle_iff_norm_le (p := p) 1 (x : K)).mp hv
    linarith

/-- An element of `𝒪[K]` has zero residue iff its norm is strictly less than `1`. -/
theorem residue_eq_zero_iff_norm_lt_one [ValuativeRel K] [ValuativeExtension ℚ_[p] K] (x : 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] x = 0 ↔ ‖(x : K)‖ < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_residue, mem_maximalIdeal_iff_norm_lt_one (p := p)]

/-- An element of `𝒪[K]` is a unit iff its norm equals `1`. -/
theorem isUnit_integerRing_iff_norm_eq_one [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    (x : 𝒪[K]) : IsUnit x ↔ ‖(x : K)‖ = 1 := by
  have hle : ‖(x : K)‖ ≤ 1 := (mem_integerRing_iff_norm_le_one (p := p) _).mp x.2
  rw [← not_iff_not, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    mem_maximalIdeal_iff_norm_lt_one (p := p)]
  exact ⟨fun h => ne_of_lt h, fun h => lt_of_le_of_ne hle h⟩

/-- For a finite extension `K/ℚ_[p]`, the norm of a uniformizer `π` is `p ^ (-1 / e)`, where
`e = TauCeti.ramificationIndex ℚ_[p] K`. -/
theorem norm_uniformizer_eq [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] {π : Kˣ} (hπ : TauCeti.IsUniformizer (K := K) π) :
    ‖(π : K)‖ = (p : ℝ) ^ (-(1 : ℝ) / (TauCeti.ramificationIndex ℚ_[p] K : ℝ)) := by
  set e := TauCeti.ramificationIndex ℚ_[p] K
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos (K := ℚ_[p]) (L := K)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨ϖ, hϖ, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := K) π).mp hπ
  have hp_irr : Irreducible (p : 𝒪[ℚ_[p]]) := TauCeti.Padic.irreducible_natCast_self p
  have hval := TauCeti.valuation_algebraMap_irreducible (K := ℚ_[p]) (L := K) hp_irr hϖ
  have hnorm_pow : ‖(π : K)‖ ^ e = (p : ℝ)⁻¹ := by
    have hnorm_eq : ‖algebraMap ℚ_[p] K (p : ℚ_[p])‖ = ‖(π : K) ^ e‖ := by
      have hval' : ValuativeRel.valuation K (algebraMap ℚ_[p] K (p : ℚ_[p])) =
          ValuativeRel.valuation K ((π : K) ^ e) := by
        rw [← hϖ_eq, map_pow]
        simpa using hval
      have hv1 : algebraMap ℚ_[p] K (p : ℚ_[p]) ≤ᵥ (π : K) ^ e :=
        (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).mpr (le_of_eq hval')
      have hv2 : (π : K) ^ e ≤ᵥ algebraMap ℚ_[p] K (p : ℚ_[p]) :=
        (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).mpr (le_of_eq hval'.symm)
      exact le_antisymm ((vle_iff_norm_le (p := p) _ _).mp hv1)
        ((vle_iff_norm_le (p := p) _ _).mp hv2)
    rw [norm_pow] at hnorm_eq
    have hp_norm : ‖algebraMap ℚ_[p] K (p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
      rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one, Padic.norm_p]
    linarith
  have hπ_pos : 0 < ‖(π : K)‖ := norm_pos_iff.mpr π.ne_zero
  have h1 : (‖(π : K)‖ ^ e) ^ ((e : ℝ)⁻¹) = ((p : ℝ)⁻¹) ^ ((e : ℝ)⁻¹) := by
    rw [hnorm_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hπ_pos.le,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr he_pos.ne'), Real.rpow_one] at h1
  rw [h1, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_mul hp_pos.le]
  congr 1

/-- For a uniformizer `π` of `K` and any `s : ℤ`, `‖(π : K) ^ s‖ = p ^ (-s / e)`. -/
theorem norm_uniformizer_zpow_eq [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] {π : Kˣ} (hπ : TauCeti.IsUniformizer (K := K) π) (s : ℤ) :
    ‖(π : K) ^ s‖ = (p : ℝ) ^ (-(s : ℝ) / (TauCeti.ramificationIndex ℚ_[p] K : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [norm_zpow, norm_uniformizer_eq (p := p) hπ, ← Real.rpow_intCast, ← Real.rpow_mul hp_pos.le]
  congr 1
  ring

/-- Every nonzero element of `K` has the same norm as some integer power of a uniformizer `π`. -/
theorem exists_zpow_uniformizer_norm_eq [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] {π : Kˣ} (hπ : TauCeti.IsUniformizer (K := K) π)
    {x : K} (hx : x ≠ 0) :
    ∃ s : ℤ, ‖(π : K) ^ s‖ = ‖x‖ := by
  obtain ⟨ϖ, hϖ, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := K) π).mp hπ
  obtain ⟨u, s, hu, hxs⟩ := TauCeti.exists_eq_mul_zpow_of_irreducible hϖ (Units.mk0 x hx)
  refine ⟨s, ?_⟩
  have hx_eq : x = (u : K) * (π : K) ^ s := by
    have := congrArg Units.val hxs
    simpa [hϖ_eq] using this
  have hu_norm : ‖(u : K)‖ = 1 := by
    have hval : ValuativeRel.valuation K (u : K) = ValuativeRel.valuation K (1 : K) := by
      rw [map_one]
      exact hu
    have hv1 : (u : K) ≤ᵥ (1 : K) :=
      (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).mpr (le_of_eq hval)
    have hv2 : (1 : K) ≤ᵥ (u : K) :=
      (Valuation.vle_iff_le (v := ValuativeRel.valuation K)).mpr (le_of_eq hval.symm)
    exact le_antisymm
      (by simpa [norm_one] using (vle_iff_norm_le (p := p) (u : K) 1).mp hv1)
      (by simpa [norm_one] using (vle_iff_norm_le (p := p) 1 (u : K)).mp hv2)
  rw [hx_eq, norm_mul, hu_norm, one_mul]

omit [FiniteDimensional ℚ_[p] K] in
/-- Theorem 2.4 (`th-0.4`, Robert [ref-4] p. 99): for every finite extension `K` of `ℚ_[p]`,
`e * f = [K : ℚ_[p]]`. -/
theorem ramificationIndex_mul_inertiaDegree_eq_finrank [ValuativeRel K]
    [ValuativeExtension ℚ_[p] K] [IsNonarchimedeanLocalField K] :
    TauCeti.ramificationIndex ℚ_[p] K * TauCeti.inertiaDegree ℚ_[p] K =
      Module.finrank ℚ_[p] K :=
  TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] K

/-- Definition 2.3 (ramification index): `e = TauCeti.ramificationIndex ℚ_[p] K` equals the
subgroup index `[|Kˣ| : |ℚ_[p]ˣ|]` of the image of `ℚ_[p]ˣ` in the normalized value
group `Multiplicative ℤ` of `Kˣ`, and matches the norm value-group scaling on `ℚ_[p]ˣ`. -/
theorem ramificationIndex_eq_valueGroup_index [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] :
    TauCeti.ramificationIndex ℚ_[p] K =
      ((TauCeti.normalizedValuation K).comp
        (Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K))).range.index ∧
      (∀ u : ℚ_[p]ˣ,
        TauCeti.normalizedValuation K (Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) u) =
          TauCeti.normalizedValuation ℚ_[p] u ^ TauCeti.ramificationIndex ℚ_[p] K) :=
  ⟨TauCeti.ramificationIndex_def, fun u => TauCeti.normalizedValuation_algebraMap u⟩

omit [FiniteDimensional ℚ_[p] K] in
/-- For `x : 𝒪[K]` and `a : ℤ_[p]`, the residue of `(a : ℚ_[p]) • (x : K)` equals the
`(PadicInt.toZMod a)`-multiple of the residue of `x` in `𝓀[K]`. -/
theorem residue_smul_padicInt [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    (a : ℤ_[p]) (x : 𝒪[K])
    (hmem : (a : ℚ_[p]) • (x : K) ∈ 𝒪[K]) :
    let _ := residueFieldAlgebraZMod p K
    IsLocalRing.residue 𝒪[K] ⟨(a : ℚ_[p]) • (x : K), hmem⟩ =
      PadicInt.toZMod a • IsLocalRing.residue 𝒪[K] x := by
  dsimp only
  let _ := residueFieldAlgebraZMod p K
  set aO : 𝒪[ℚ_[p]] := (Padic.integerRingEquiv p).symm a
  have haO : (⟨(a : ℚ_[p]) • (x : K), hmem⟩ : 𝒪[K]) = algebraMap 𝒪[ℚ_[p]] 𝒪[K] aO * x := by
    apply Subtype.ext
    change (a : ℚ_[p]) • (x : K) = algebraMap ℚ_[p] K (aO : ℚ_[p]) * (x : K)
    rw [Padic.coe_integerRingEquiv_symm_apply, Algebra.smul_def]
  rw [haO, map_mul, Algebra.smul_def]
  congr 1
  change IsLocalRing.residue 𝒪[K] (algebraMap 𝒪[ℚ_[p]] 𝒪[K] aO) =
    algebraMap 𝓀[ℚ_[p]] 𝓀[K] ((padicResidueEquivZMod p).symm (PadicInt.toZMod a))
  rw [← padicResidueEquivZMod_residue_symm a, RingEquiv.symm_apply_apply]
  rfl

/-- Linear independence over `ZMod p` (via `residueFieldAlgebraZMod`) agrees with linear
independence over `𝓀[ℚ_[p]]`. -/
theorem linearIndependent_zmod_iff_residueField {ι : Type*} [ValuativeRel K]
    [ValuativeExtension ℚ_[p] K] (v : ι → 𝓀[K]) :
    (let _ := residueFieldAlgebraZMod p K
     LinearIndependent (ZMod p) v) ↔
      LinearIndependent 𝓀[ℚ_[p]] v := by
  dsimp only
  let _ := residueFieldAlgebraZMod p K
  rw [linearIndependent_iff', linearIndependent_iff']
  constructor
  · intro h s g hsum
    have hsum' : ∑ i ∈ s, padicResidueEquivZMod p (g i) • v i = 0 := by
      convert hsum using 2 with i
      change algebraMap 𝓀[ℚ_[p]] 𝓀[K]
        ((padicResidueEquivZMod p).symm (padicResidueEquivZMod p (g i))) * v i =
        g i • v i
      rw [RingEquiv.symm_apply_apply, Algebra.smul_def]
    intro i hi
    exact (padicResidueEquivZMod p).injective (by simpa using h s _ hsum' i hi)
  · intro h s g hsum
    have hsum' : ∑ i ∈ s, (padicResidueEquivZMod p).symm (g i) • v i = 0 := by
      convert hsum using 2 with i
      change ((padicResidueEquivZMod p).symm (g i)) • v i =
        algebraMap 𝓀[ℚ_[p]] 𝓀[K] ((padicResidueEquivZMod p).symm (g i)) * v i
      rw [Algebra.smul_def]
    intro i hi
    exact (padicResidueEquivZMod p).symm.injective (by simpa using h s _ hsum' i hi)

/-- Definition 2.3 (residue degree): the `ZMod p`-dimension `[k : 𝔽_p] = dim_{𝔽_p}(k)` of the
residue field `𝓀[K]` equals `TauCeti.inertiaDegree ℚ_[p] K`. -/
theorem finrank_zmod_residueField [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] :
    (let _ := residueFieldAlgebraZMod p K
     Module.finrank (ZMod p) 𝓀[K]) =
      TauCeti.inertiaDegree ℚ_[p] K := by
  dsimp only
  let _ := residueFieldAlgebraZMod p K
  rw [TauCeti.inertiaDegree_def]
  have _ : Module.Finite 𝓀[ℚ_[p]] 𝓀[K] := Module.Finite.of_finite
  let b := Module.finBasis 𝓀[ℚ_[p]] 𝓀[K]
  have hli : LinearIndependent (ZMod p) b :=
    (linearIndependent_zmod_iff_residueField (p := p) (K := K) b).mpr b.linearIndependent
  have hspan : Submodule.span (ZMod p) (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span 𝓀[ℚ_[p]] (Set.range b) := by
      rw [b.span_eq]
      trivial
    exact Submodule.span_induction (p := fun y _ => y ∈ Submodule.span (ZMod p) (Set.range b))
      (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _)
      (fun y z _ _ hy hz => Submodule.add_mem _ hy hz)
      (fun a y _ hy => by
        have hsmul : a • y = (padicResidueEquivZMod p a) • y := by
          change a • y = algebraMap 𝓀[ℚ_[p]] 𝓀[K]
            ((padicResidueEquivZMod p).symm (padicResidueEquivZMod p a)) * y
          rw [RingEquiv.symm_apply_apply, Algebra.smul_def]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hy)
      hx
  let b' : Module.Basis (Fin (Module.finrank 𝓀[ℚ_[p]] 𝓀[K])) (ZMod p) 𝓀[K] :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  simpa using Module.finrank_eq_card_basis b'

/-- Given `θ : K` with `‖θ‖ ≤ 1`, its minimal polynomial over `ℚ_[p]` has all coefficients in
`ℤ_[p]`; this defines its reduction modulo `p` in `(ZMod p)[X]`. -/
def minpolyModP [ValuativeRel K] [ValuativeExtension ℚ_[p] K] (θ : K) : (ZMod p)[X] :=
  if hθ : ‖θ‖ ≤ 1 then
    (minpoly 𝒪[ℚ_[p]] (⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩ : 𝒪[K])).map
      ((padicResidueEquivZMod p).toRingHom.comp (IsLocalRing.residue 𝒪[ℚ_[p]]))
  else 0

/-- For `‖θ‖ ≤ 1`, the integral minimal polynomial of `θ` over `𝒪[ℚ_[p]]` maps to
`minpoly ℚ_[p] θ`. -/
theorem minpoly_integerRing_map [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] {θ : K} (hθ : ‖θ‖ ≤ 1) :
    (minpoly 𝒪[ℚ_[p]] (⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩ : 𝒪[K])).map
      (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) = minpoly ℚ_[p] θ := by
  set θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩
  have hintO : IsIntegral 𝒪[ℚ_[p]] θO := IsIntegral.of_finite 𝒪[ℚ_[p]] θO
  have hint : IsIntegral 𝒪[ℚ_[p]] θ :=
    hintO.map (IsScalarTower.toAlgHom 𝒪[ℚ_[p]] 𝒪[K] K)
  have hmap_eq := minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ_[p]) hint
  have hmp_eq : minpoly 𝒪[ℚ_[p]] θO = minpoly 𝒪[ℚ_[p]] θ :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom 𝒪[ℚ_[p]] 𝒪[K] K) Subtype.val_injective θO).symm
  rw [hmp_eq, hmap_eq]

/-- `minpolyModP` is monic whenever `‖θ‖ ≤ 1`. -/
theorem minpolyModP_monic [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] {θ : K} (hθ : ‖θ‖ ≤ 1) : (minpolyModP (p := p) θ).Monic := by
  simp only [minpolyModP, hθ, ↓reduceDIte]
  have hintO : IsIntegral 𝒪[ℚ_[p]]
      (⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩ : 𝒪[K]) :=
    IsIntegral.of_finite 𝒪[ℚ_[p]] _
  exact (minpoly.monic hintO).map _

/-- `minpolyModP θ` has the same `natDegree` as `minpoly ℚ_[p] θ` when `‖θ‖ ≤ 1`. -/
theorem minpolyModP_natDegree [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    [IsNonarchimedeanLocalField K] {θ : K} (hθ : ‖θ‖ ≤ 1) :
    (minpolyModP (p := p) θ).natDegree = (minpoly ℚ_[p] θ).natDegree := by
  simp only [minpolyModP, hθ, ↓reduceDIte]
  have hintO : IsIntegral 𝒪[ℚ_[p]]
      (⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩ : 𝒪[K]) :=
    IsIntegral.of_finite 𝒪[ℚ_[p]] _
  have h1 := (minpoly.monic hintO).natDegree_map
    ((padicResidueEquivZMod p).toRingHom.comp (IsLocalRing.residue 𝒪[ℚ_[p]]))
  have h2 := (minpoly.monic hintO).natDegree_map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])
  rw [h1, ← h2, minpoly_integerRing_map (p := p) hθ]

/-- The residue `IsLocalRing.residue 𝒪[K] ⟨θ, _⟩` is a root of `minpolyModP θ` over `ZMod p`. -/
theorem aeval_residue_minpolyModP [ValuativeRel K] [ValuativeExtension ℚ_[p] K]
    {θ : K} (hθ : ‖θ‖ ≤ 1) :
    let _ := residueFieldAlgebraZMod p K
    Polynomial.aeval
      (IsLocalRing.residue 𝒪[K] ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩)
      (minpolyModP (p := p) θ) = 0 := by
  dsimp only
  let _ := residueFieldAlgebraZMod p K
  simp only [minpolyModP, hθ, ↓reduceDIte]
  set θO : 𝒪[K] := ⟨θ, (mem_integerRing_iff_norm_le_one (p := p) θ).mpr hθ⟩
  have h0 : Polynomial.aeval θO (minpoly 𝒪[ℚ_[p]] θO) = 0 := minpoly.aeval 𝒪[ℚ_[p]] θO
  have h1 := congrArg (IsLocalRing.residue 𝒪[K]) h0
  rw [map_zero] at h1
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (ZMod p) 𝓀[K]).comp
      ((padicResidueEquivZMod p).toRingHom.comp (IsLocalRing.residue 𝒪[ℚ_[p]])) =
      (IsLocalRing.residue 𝒪[K]).comp (algebraMap 𝒪[ℚ_[p]] 𝒪[K]) := by
    ext x
    change algebraMap 𝓀[ℚ_[p]] 𝓀[K]
      ((padicResidueEquivZMod p).symm (padicResidueEquivZMod p (IsLocalRing.residue 𝒪[ℚ_[p]] x))) =
      IsLocalRing.residue 𝒪[K] (algebraMap 𝒪[ℚ_[p]] 𝒪[K] x)
    rw [RingEquiv.symm_apply_apply]
    rfl
  rw [hcomp, ← Polynomial.hom_eval₂]
  exact h1

end LocalFieldBridges

/-! ### Section 2.3: Lattices in $p$-adic Fields -/

section PadicLattice

variable (p : ℕ) [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K]

/-- Section 2.3: the $p$-adic lattice `ℒ(α_1, ..., α_m)` generated by `α : Fin m → K` is the
`ℤ_[p]`-linear span (as an additive subgroup of `K`) of all `ℤ_[p]`-linear combinations of
`α_1, ..., α_m`. -/
def padicLattice {m : ℕ} (α : Fin m → K) : AddSubgroup K where
  carrier := { x | ∃ a : Fin m → ℤ_[p], ∑ i, (a i : ℚ_[p]) • α i = x }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    simp only [Pi.add_apply, PadicInt.coe_add, add_smul, Finset.sum_add_distrib]
  neg_mem' := by
    rintro x ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    simp only [Pi.neg_apply, PadicInt.coe_neg, neg_smul, Finset.sum_neg_distrib]

theorem mem_padicLattice_iff {m : ℕ} (α : Fin m → K) (x : K) :
    x ∈ padicLattice p α ↔ ∃ a : Fin m → ℤ_[p], ∑ i, (a i : ℚ_[p]) • α i = x :=
  Iff.rfl

/-- A `p`-adic lattice is closed under `ℤ_[p]`-scalar multiplication. -/
theorem padicLattice_smul_mem {m : ℕ} (α : Fin m → K) (c : ℤ_[p]) {x : K}
    (hx : x ∈ padicLattice p α) : (c : ℚ_[p]) • x ∈ padicLattice p α := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨fun i => c * a i, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PadicInt.coe_mul, mul_smul]

/-- A lattice generated by `m` vectors in `K` is of full rank when its generators form a
`ℚ_[p]`-basis of `K` (equivalently, for finite-dimensional `K/ℚ_[p]`, are `ℚ_[p]`-linearly
independent with `m = [K : ℚ_[p]]`; see `isFullRankLattice_iff_finrank`). -/
def IsFullRankLattice {m : ℕ} (α : Fin m → K) : Prop :=
  LinearIndependent ℚ_[p] α ∧ Submodule.span ℚ_[p] (Set.range α) = ⊤

theorem isFullRankLattice_def {m : ℕ} (α : Fin m → K) :
    IsFullRankLattice p α ↔ LinearIndependent ℚ_[p] α ∧ Submodule.span ℚ_[p] (Set.range α) = ⊤ :=
  Iff.rfl

/-- Section 2.3 characterization: in a finite extension `K/ℚ_[p]`, `α : Fin m → K` generates a
full-rank lattice iff `α` is `ℚ_[p]`-linearly independent and `m = [K : ℚ_[p]]`. -/
theorem isFullRankLattice_iff_finrank [FiniteDimensional ℚ_[p] K] {m : ℕ} (α : Fin m → K) :
    IsFullRankLattice p α ↔ LinearIndependent ℚ_[p] α ∧ m = Module.finrank ℚ_[p] K := by
  constructor
  · rintro ⟨hli, hspan⟩
    refine ⟨hli, ?_⟩
    let b : Module.Basis (Fin m) ℚ_[p] K := Module.Basis.mk hli (le_of_eq hspan.symm)
    simpa using (Module.finrank_eq_card_basis b).symm
  · rintro ⟨hli, hm⟩
    refine ⟨hli, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin, hm]

/-- Every generator `α i` belongs to `padicLattice p α`. -/
theorem mem_padicLattice_self {m : ℕ} (α : Fin m → K) (i : Fin m) :
    α i ∈ padicLattice p α := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- Any `ℚ_[p]`-basis of `K` indexed by `Fin m` generates a full-rank `p`-adic lattice. -/
theorem isFullRankLattice_of_basis {m : ℕ}
    (b : Module.Basis (Fin m) ℚ_[p] K) :
    IsFullRankLattice p b :=
  ⟨b.linearIndependent, b.span_eq⟩

end PadicLattice

section FullRankOrthogonal

variable (p : ℕ) [Fact p.Prime]
variable {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- Every orthogonal basis of `K` over `ℚ_[p]` indexed by `Fin m` generates a full-rank lattice. -/
theorem IsOrthogonalBasis.isFullRankLattice {m : ℕ} {α : Fin m → K}
    (hα : IsOrthogonalBasis p α) :
    IsFullRankLattice p α :=
  ⟨hα.1, hα.2.1⟩

end FullRankOrthogonal

end Papers.arxiv_2410_17982
