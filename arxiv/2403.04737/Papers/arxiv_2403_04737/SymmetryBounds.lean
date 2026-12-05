module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian L. Cortes, Dario Rocca, Jerome
   Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias
   Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif, "Assessing the query complexity
   limits of quantum phase estimation using symmetry aware spectral bounds", arXiv:2403.04737,
   https://arxiv.org/abs/2403.04737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.arxiv_2403_04737.SpectralBounds

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Symmetry-Aware Spectral Bounds, Symmetry-Shifted and Block-Invariant Hamiltonians

This module formalizes the symmetry-sector block-diagonal framework and the main theorems of
`arXiv:2403.04737` (Section II Definitions 2.1–2.2, Section III Corollary 2 and Theorems 3–4,
and Appendix A.1 sector-wise incoherent bounds and fermionic semi-norm identities).

## Main definitions

- `Papers.arxiv_2403_04737.SymmetryDecomposition`: orthogonal decomposition of a complex Hilbert
  space `E` into finitely many closed, pairwise orthogonal, nontrivial symmetry sectors spanning
  `E`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.IsBlockDiagonal`: sector-invariance predicate
  for a bounded operator `H = ⨁ μ, H_μ`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.symmetryFunction`: symmetry operator
  `f̂(S) = ∑ μ, f μ • P_μ` acting as scalar multiplication by `f μ` on sector `μ`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.symmetryShifted`: Definition 2.1
  (`main.tex:160-166`), the symmetry-shifted Hamiltonian `H_S = H - f̂(S)`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.blockInvariant`: Definition 2.2
  (`block_invariant_Hamiltonian`, `main.tex:167-174`), the block-invariant Hamiltonian
  `H_BI = H_S - B (f̂(S) - f_μ)`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.sectorFermionicSeminorm`: the fermionic
  semi-norm `‖X‖_μ` (`main.tex:463`).

## Main results

- `Papers.arxiv_2403_04737.SymmetryDecomposition.symmetry_aware_spectral_bounds`: Corollary 2
  (`thm:SymmetryBound`, `main.tex:182-206`), proving `(1 / 2) * Δ_μ ≤ (1 / 2) * Δ_s ≤ (1 / 2) * Δ`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.symmetry_shifted_one_norm_bound`: Theorem 3
  (`thm:SymmetrySpectralBound`, `main.tex:210-229`), proving `(1 / 2) * Δ_s ≤ λ_S` for every LCU
  decomposition of `H_S`, plus exact saturation `exists_optimal_symmetryShifted_two_unitary_lcu`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.block_invariant_one_norm_bound`: Theorem 4
  (`thm:SymmetrySectorBound`, `main.tex:231-240`), proving `(1 / 2) * Δ_μ ≤ λ_BI` for every LCU
  decomposition of `H_BI`, plus exact saturation and strict separation below `(1 / 2) * Δ_s`
  (`exists_blockInvariant_saturating_sector_bound`).
- `Papers.arxiv_2403_04737.SymmetryDecomposition.incoherent_symmetry_sector_bound`: Appendix A.1
  (`incoherent_symmetry_sector_bound`, `main.tex:422`), proving
  `(1 / 2) * Δ_μ(∑ i, A_i) ≤ ∑ i, (1 / 2) * Δ_μ(A_i)`.
- `Papers.arxiv_2403_04737.SymmetryDecomposition.sectorSpectralRange_sq_le_sq_seminorm`:
  Appendix A.2.2 (`main.tex:493-495`), proving `Δ_μ(X²) ≤ ‖X²‖_μ = ‖X‖_μ²`.
-/

public section

namespace Papers.arxiv_2403_04737

open scoped InnerProductSpace

/-- An orthogonal decomposition of a complex Hilbert space `E` into finitely many closed, pairwise
orthogonal, nontrivial symmetry sectors spanning `E`. -/
structure SymmetryDecomposition (ι : Type*) [Fintype ι] [Nonempty ι]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  /-- The closed subspace corresponding to symmetry sector `μ`. -/
  sector : ι → Submodule ℂ E
  /-- Completeness (closedness) of each symmetry sector. -/
  complete : ∀ μ, CompleteSpace (sector μ)
  /-- Each symmetry sector contains at least one nonzero state. -/
  nontrivial : ∀ μ, Nontrivial (sector μ)
  /-- Distinct symmetry sectors are pairwise orthogonal. -/
  pairwise_orthogonal : ∀ ⦃μ ν⦄, μ ≠ ν → sector μ ≤ (sector ν)ᗮ
  /-- The symmetry sectors span the entire Hilbert space `E`. -/
  iSup_eq_top : ⨆ μ, sector μ = ⊤

namespace SymmetryDecomposition

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The ambient Hilbert space of a `SymmetryDecomposition` is nontrivial. -/
theorem nontrivial_ambient (D : SymmetryDecomposition ι E) : Nontrivial E := by
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have := D.nontrivial μ
  obtain ⟨x, hx⟩ := exists_ne (0 : D.sector μ)
  exact ⟨⟨(x : E), 0, fun h ↦ hx (Subtype.ext h)⟩⟩

/-- The orthogonal projection onto symmetry sector `μ`. -/
noncomputable def sectorProjection (D : SymmetryDecomposition ι E) (μ : ι) : E →L[ℂ] E :=
  have := D.complete μ
  (D.sector μ).starProjection

lemma sectorProjection_apply_mem (D : SymmetryDecomposition ι E) (μ : ι) (x : E) :
    D.sectorProjection μ x ∈ D.sector μ := by
  have := D.complete μ
  exact (D.sector μ).starProjection_apply_mem x

lemma sectorProjection_apply_of_mem (D : SymmetryDecomposition ι E) (μ : ι) {x : E}
    (hx : x ∈ D.sector μ) : D.sectorProjection μ x = x := by
  have := D.complete μ
  exact (D.sector μ).starProjection_eq_self_iff.mpr hx

lemma sectorProjection_apply_of_mem_ne (D : SymmetryDecomposition ι E) {μ ν : ι}
    (hμν : μ ≠ ν) {x : E} (hx : x ∈ D.sector ν) : D.sectorProjection μ x = 0 := by
  have := D.complete μ
  have horth : x ∈ (D.sector μ)ᗮ := D.pairwise_orthogonal hμν.symm hx
  have hker : x ∈ (D.sector μ).starProjection.ker := by
    rwa [Submodule.ker_starProjection]
  exact hker

lemma isSelfAdjoint_sectorProjection (D : SymmetryDecomposition ι E) (μ : ι) :
    IsSelfAdjoint (D.sectorProjection μ) := by
  have := D.complete μ
  exact isSelfAdjoint_starProjection (D.sector μ)

lemma sectorProjection_comp_self (D : SymmetryDecomposition ι E) (μ : ι) :
    D.sectorProjection μ ∘L D.sectorProjection μ = D.sectorProjection μ := by
  ext x
  exact D.sectorProjection_apply_of_mem μ (D.sectorProjection_apply_mem μ x)

lemma sectorProjection_comp_ne (D : SymmetryDecomposition ι E) {μ ν : ι} (hμν : μ ≠ ν) :
    D.sectorProjection μ ∘L D.sectorProjection ν = 0 := by
  ext x
  exact D.sectorProjection_apply_of_mem_ne hμν (D.sectorProjection_apply_mem ν x)

lemma inner_sectorProjection_ne (D : SymmetryDecomposition ι E) {μ ν : ι} (hμν : μ ≠ ν)
    (x y : E) : ⟪D.sectorProjection μ x, D.sectorProjection ν y⟫_ℂ = 0 := by
  have hmem : D.sectorProjection μ x ∈ (D.sector ν)ᗮ :=
    D.pairwise_orthogonal hμν (D.sectorProjection_apply_mem μ x)
  rw [Submodule.mem_orthogonal] at hmem
  exact inner_eq_zero_symm.mp (hmem _ (D.sectorProjection_apply_mem ν y))

/-- The sector projections form a resolution of the identity: `∑ μ, P_μ = 1`. -/
theorem sum_sectorProjection (D : SymmetryDecomposition ι E) :
    ∑ μ, D.sectorProjection μ = (1 : E →L[ℂ] E) := by
  classical
  ext x
  let y : E := x - ∑ μ, D.sectorProjection μ x
  let K : Submodule ℂ E :=
    { carrier := {z | ⟪y, z⟫_ℂ = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change ⟪y, a + b⟫_ℂ = 0
        rw [inner_add_right, ha, hb, add_zero]
      zero_mem' := inner_zero_right y
      smul_mem' := fun c {z} hz ↦ by
        change ⟪y, c • z⟫_ℂ = 0
        rw [inner_smul_right, hz, mul_zero] }
  have hle : ⨆ ν, D.sector ν ≤ K := by
    refine iSup_le fun ν z hz ↦ ?_
    change ⟪x - ∑ μ, D.sectorProjection μ x, z⟫_ℂ = 0
    rw [inner_sub_left, sum_inner]
    have hsum : ∑ μ, ⟪D.sectorProjection μ x, z⟫_ℂ = ⟪D.sectorProjection ν x, z⟫_ℂ := by
      refine Finset.sum_eq_single ν ?_ ?_
      · intro μ _ hμν
        have hmem : D.sectorProjection μ x ∈ (D.sector ν)ᗮ :=
          D.pairwise_orthogonal hμν (D.sectorProjection_apply_mem μ x)
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hmem z hz)
      · intro h; exact absurd (Finset.mem_univ ν) h
    rw [hsum]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (D.isSelfAdjoint_sectorProjection ν)
    have hsym' : ⟪D.sectorProjection ν x, z⟫_ℂ = ⟪x, D.sectorProjection ν z⟫_ℂ := hsym x z
    rw [hsym', D.sectorProjection_apply_of_mem ν hz, sub_self]
  rw [D.iSup_eq_top] at hle
  have hy0 : ⟪y, y⟫_ℂ = 0 := hle (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ E))
  have hsub : y = 0 := inner_self_eq_zero.mp hy0
  have heq : ∑ μ, D.sectorProjection μ x = x := (sub_eq_zero.mp hsub).symm
  simpa [FunLike.coe_sum, Finset.sum_apply] using heq

lemma sum_sectorProjection_apply (D : SymmetryDecomposition ι E) (x : E) :
    ∑ μ, D.sectorProjection μ x = x := by
  have h := congrArg (fun T : E →L[ℂ] E ↦ T x) D.sum_sectorProjection
  simpa [FunLike.coe_sum, Finset.sum_apply] using h

/-- Pythagorean identity for the orthogonal sector decomposition: `‖x‖² = ∑ μ, ‖P_μ x‖²`. -/
theorem norm_sq_eq_sum_sectorProjection (D : SymmetryDecomposition ι E) (x : E) :
    ‖x‖ ^ 2 = ∑ μ, ‖D.sectorProjection μ x‖ ^ 2 := by
  classical
  have hsum := D.sum_sectorProjection_apply x
  have hinner : ⟪x, x⟫_ℂ = ∑ μ, ⟪D.sectorProjection μ x, D.sectorProjection μ x⟫_ℂ := by
    conv_lhs => rw [← hsum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_single μ ?_ ?_
    · intro ν _ hνμ
      exact D.inner_sectorProjection_ne hνμ.symm x x
    · intro h; exact absurd (Finset.mem_univ μ) h
  have hre := congrArg (RCLike.re : ℂ → ℝ) hinner
  rw [inner_self_eq_norm_sq, map_sum] at hre
  exact hre.trans (Finset.sum_congr rfl fun μ _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- A bounded operator is block-diagonal with respect to `D` if every symmetry sector `D.sector μ`
is invariant under `A`. -/
def IsBlockDiagonal (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E) : Prop :=
  ∀ μ, ∀ x ∈ D.sector μ, A x ∈ D.sector μ

lemma isBlockDiagonal_iff (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E) :
    D.IsBlockDiagonal A ↔ ∀ μ, ∀ x ∈ D.sector μ, A x ∈ D.sector μ := by rfl

lemma isBlockDiagonal_zero (D : SymmetryDecomposition ι E) : D.IsBlockDiagonal 0 :=
  fun _ _ _ ↦ Submodule.zero_mem _

lemma isBlockDiagonal_one (D : SymmetryDecomposition ι E) : D.IsBlockDiagonal 1 :=
  fun _ _ hx ↦ hx

lemma isBlockDiagonal_add (D : SymmetryDecomposition ι E) {A B : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (hB : D.IsBlockDiagonal B) : D.IsBlockDiagonal (A + B) :=
  fun μ x hx ↦ Submodule.add_mem _ (hA μ x hx) (hB μ x hx)

lemma isBlockDiagonal_sub (D : SymmetryDecomposition ι E) {A B : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (hB : D.IsBlockDiagonal B) : D.IsBlockDiagonal (A - B) :=
  fun μ x hx ↦ Submodule.sub_mem _ (hA μ x hx) (hB μ x hx)

lemma isBlockDiagonal_neg (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) : D.IsBlockDiagonal (-A) :=
  fun μ x hx ↦ Submodule.neg_mem _ (hA μ x hx)

lemma isBlockDiagonal_smul (D : SymmetryDecomposition ι E) (c : ℂ) {A : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) : D.IsBlockDiagonal (c • A) :=
  fun μ x hx ↦ Submodule.smul_mem _ c (hA μ x hx)

lemma isBlockDiagonal_comp (D : SymmetryDecomposition ι E) {A B : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (hB : D.IsBlockDiagonal B) : D.IsBlockDiagonal (A ∘L B) :=
  fun μ x hx ↦ hA μ (B x) (hB μ x hx)

lemma isBlockDiagonal_sum (D : SymmetryDecomposition ι E) {κ : Type*} (s : Finset κ)
    {A : κ → E →L[ℂ] E} (hA : ∀ i ∈ s, D.IsBlockDiagonal (A i)) :
    D.IsBlockDiagonal (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.isBlockDiagonal_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact D.isBlockDiagonal_add (hA a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

lemma isBlockDiagonal_sectorProjection (D : SymmetryDecomposition ι E) (μ : ι) :
    D.IsBlockDiagonal (D.sectorProjection μ) := by
  intro ν x hx
  by_cases h : μ = ν
  · subst h
    rw [D.sectorProjection_apply_of_mem μ hx]
    exact hx
  · rw [D.sectorProjection_apply_of_mem_ne h hx]
    exact Submodule.zero_mem _

/-- A block-diagonal operator commutes with every sector projection `P_μ`. -/
theorem commute_sectorProjection_of_isBlockDiagonal (D : SymmetryDecomposition ι E)
    {A : E →L[ℂ] E} (hA : D.IsBlockDiagonal A) (μ : ι) :
    Commute A (D.sectorProjection μ) := by
  classical
  rw [Commute, SemiconjBy]
  ext x
  change A (D.sectorProjection μ x) = D.sectorProjection μ (A x)
  conv_rhs => rw [← D.sum_sectorProjection_apply x]
  rw [map_sum, map_sum]
  symm
  refine (Finset.sum_eq_single μ ?_ ?_).trans ?_
  · intro ν _ hνμ
    have hmem : A (D.sectorProjection ν x) ∈ D.sector ν :=
      hA ν _ (D.sectorProjection_apply_mem ν x)
    exact D.sectorProjection_apply_of_mem_ne hνμ.symm hmem
  · intro h; exact absurd (Finset.mem_univ μ) h
  · exact D.sectorProjection_apply_of_mem μ (hA μ _ (D.sectorProjection_apply_mem μ x))

/-- The restricted block `H_μ : sector μ →L[ℂ] sector μ` of a block-diagonal operator `H`. -/
noncomputable def sectorBlock (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) : D.sector μ →L[ℂ] D.sector μ :=
  A.restrict (p := D.sector μ) (q := D.sector μ) (hA μ)

@[simp]
lemma coe_sectorBlock_apply (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) (x : D.sector μ) :
    (D.sectorBlock A hA μ x : E) = A x := by rfl

lemma isSelfAdjoint_sectorBlock (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) (μ : ι) :
    have := D.complete μ
    IsSelfAdjoint (D.sectorBlock A hA μ) := by
  have := D.complete μ
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAsa
  exact hsym (x : E) (y : E)

lemma sectorBlock_add (D : SymmetryDecomposition ι E) {A B : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (hB : D.IsBlockDiagonal B) (μ : ι) :
    D.sectorBlock (A + B) (D.isBlockDiagonal_add hA hB) μ =
      D.sectorBlock A hA μ + D.sectorBlock B hB μ := by
  ext x; rfl

lemma sectorBlock_sub (D : SymmetryDecomposition ι E) {A B : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (hB : D.IsBlockDiagonal B) (μ : ι) :
    D.sectorBlock (A - B) (D.isBlockDiagonal_sub hA hB) μ =
      D.sectorBlock A hA μ - D.sectorBlock B hB μ := by
  ext x; rfl

lemma sectorBlock_smul (D : SymmetryDecomposition ι E) (c : ℂ) {A : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorBlock (c • A) (D.isBlockDiagonal_smul c hA) μ =
      c • D.sectorBlock A hA μ := by
  ext x; rfl

lemma sectorBlock_comp (D : SymmetryDecomposition ι E) {A B : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (hB : D.IsBlockDiagonal B) (μ : ι) :
    D.sectorBlock (A ∘L B) (D.isBlockDiagonal_comp hA hB) μ =
      D.sectorBlock A hA μ ∘L D.sectorBlock B hB μ := by
  ext x; rfl

lemma sectorBlock_sum (D : SymmetryDecomposition ι E) {κ : Type*} (s : Finset κ)
    {A : κ → E →L[ℂ] E} (hA : ∀ i ∈ s, D.IsBlockDiagonal (A i)) (μ : ι) :
    D.sectorBlock (∑ i ∈ s, A i) (D.isBlockDiagonal_sum s hA) μ =
      ∑ i ∈ s.attach, D.sectorBlock (A i.1) (hA i.1 i.2) μ := by
  ext x
  simp only [coe_sectorBlock_apply, FunLike.coe_sum, Finset.sum_apply, Submodule.coe_sum]
  simpa using (Finset.sum_attach s (fun i ↦ A i (x : E))).symm

/-- Maximal spectral point `E_max^μ` within symmetry sector `μ`. -/
noncomputable def sectorSpectralMax (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) : ℝ :=
  spectralMax (D.sectorBlock A hA μ)

lemma sectorSpectralMax_eq (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorSpectralMax A hA μ = spectralMax (D.sectorBlock A hA μ) := by rfl

/-- Minimal spectral point `E_min^μ` within symmetry sector `μ`. -/
noncomputable def sectorSpectralMin (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) : ℝ :=
  spectralMin (D.sectorBlock A hA μ)

lemma sectorSpectralMin_eq (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorSpectralMin A hA μ = spectralMin (D.sectorBlock A hA μ) := by rfl

/-- Spectral range `Δ_μ = E_max^μ - E_min^μ` within symmetry sector `μ`. -/
noncomputable def sectorSpectralRange (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) : ℝ :=
  D.sectorSpectralMax A hA μ - D.sectorSpectralMin A hA μ

lemma sectorSpectralRange_eq (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorSpectralRange A hA μ =
      D.sectorSpectralMax A hA μ - D.sectorSpectralMin A hA μ := by rfl

/-- Largest spectral range across all symmetry sectors: `Δ_s = max_μ Δ_μ`. -/
noncomputable def symmetrySpectralRange (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun μ ↦ D.sectorSpectralRange A hA μ

/-- The fermionic semi-norm `‖X‖_μ = ‖X|_{sector μ}‖` in symmetry sector `μ` (`main.tex:463`). -/
noncomputable def sectorFermionicSeminorm (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) : ℝ :=
  ‖D.sectorBlock A hA μ‖

lemma sectorFermionicSeminorm_eq (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorFermionicSeminorm A hA μ = ‖D.sectorBlock A hA μ‖ := by rfl

lemma sectorSpectralRange_eq_spectralRange (D : SymmetryDecomposition ι E) (A : E →L[ℂ] E)
    (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorSpectralRange A hA μ = spectralRange (D.sectorBlock A hA μ) := by
  rw [spectralRange_eq]
  rfl

lemma sectorSpectralRange_nonneg (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) (μ : ι) :
    0 ≤ D.sectorSpectralRange A hA μ := by
  have := D.complete μ
  have := D.nontrivial μ
  rw [D.sectorSpectralRange_eq_spectralRange]
  exact spectralRange_nonneg (D.isSelfAdjoint_sectorBlock hAsa hA μ)

lemma re_inner_eq_sum_sectorBlock (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hA : D.IsBlockDiagonal A) (x : E) :
    RCLike.re ⟪A x, x⟫_ℂ =
      ∑ μ, RCLike.re ⟪D.sectorBlock A hA μ ⟨D.sectorProjection μ x,
        D.sectorProjection_apply_mem μ x⟩,
        ⟨D.sectorProjection μ x, D.sectorProjection_apply_mem μ x⟩⟫_ℂ := by
  classical
  have hinner : ⟪A x, x⟫_ℂ = ∑ μ, ⟪A (D.sectorProjection μ x), D.sectorProjection μ x⟫_ℂ := by
    conv_lhs => rw [← D.sum_sectorProjection_apply x]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_single μ ?_ ?_
    · intro ν _ hνμ
      have hmem : A (D.sectorProjection μ x) ∈ D.sector μ :=
        hA μ _ (D.sectorProjection_apply_mem μ x)
      have horth : A (D.sectorProjection μ x) ∈ (D.sector ν)ᗮ :=
        D.pairwise_orthogonal hνμ.symm hmem
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp horth _
        (D.sectorProjection_apply_mem ν x))
    · intro h; exact absurd (Finset.mem_univ μ) h
  have hre := congrArg (RCLike.re : ℂ → ℝ) hinner
  simpa [map_sum] using hre

/-- For a block-diagonal self-adjoint operator `H = ⨁ μ, H_μ`, the global highest spectral point
equals `max_μ E_max^μ` (`main.tex:188, 193`). -/
theorem spectralMax_eq_sup_sectorSpectralMax (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) :
    spectralMax A =
      Finset.univ.sup' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralMax A hA μ) := by
  have := D.nontrivial_ambient
  apply le_antisymm
  · rw [spectralMax_eq_iSup_rayleighQuotient hAsa]
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
    refine ciSup_le fun x ↦ ?_
    set M := Finset.univ.sup' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralMax A hA μ)
    have hpos : 0 < ‖(x : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.2)
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      div_le_iff₀ hpos, D.re_inner_eq_sum_sectorBlock hA,
      D.norm_sq_eq_sum_sectorProjection, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    have := D.complete μ
    have := D.nontrivial μ
    have hle1 := re_inner_le_spectralMax_mul_sq (D.isSelfAdjoint_sectorBlock hAsa hA μ)
      ⟨D.sectorProjection μ x.1, D.sectorProjection_apply_mem μ x.1⟩
    have hle2 : D.sectorSpectralMax A hA μ ≤ M := Finset.le_sup' _ (Finset.mem_univ μ)
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (sq_nonneg _))
  · refine Finset.sup'_le _ _ fun μ _ ↦ ?_
    have := D.complete μ
    have := D.nontrivial μ
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector μ)
    have : Nonempty {x : D.sector μ // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    unfold sectorSpectralMax
    rw [spectralMax_eq_iSup_rayleighQuotient (D.isSelfAdjoint_sectorBlock hAsa hA μ)]
    refine ciSup_le fun x ↦ ?_
    have hx0 : (x.1 : E) ≠ 0 := fun h ↦ x.2 (Subtype.ext h)
    exact rayleighQuotient_le_spectralMax hAsa hx0

/-- For a block-diagonal self-adjoint operator `H = ⨁ μ, H_μ`, the global lowest spectral point
equals `min_μ E_min^μ` (`main.tex:188, 193`). -/
theorem spectralMin_eq_inf_sectorSpectralMin (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) :
    spectralMin A =
      Finset.univ.inf' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralMin A hA μ) := by
  have := D.nontrivial_ambient
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun μ _ ↦ ?_
    have := D.complete μ
    have := D.nontrivial μ
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector μ)
    have : Nonempty {x : D.sector μ // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    unfold sectorSpectralMin
    rw [spectralMin_eq_iInf_rayleighQuotient (D.isSelfAdjoint_sectorBlock hAsa hA μ)]
    refine le_ciInf fun x ↦ ?_
    have hx0 : (x.1 : E) ≠ 0 := fun h ↦ x.2 (Subtype.ext h)
    exact spectralMin_le_rayleighQuotient hAsa hx0
  · rw [spectralMin_eq_iInf_rayleighQuotient hAsa]
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
    refine le_ciInf fun x ↦ ?_
    set m := Finset.univ.inf' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralMin A hA μ)
    have hpos : 0 < ‖(x : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.2)
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      le_div_iff₀ hpos, D.re_inner_eq_sum_sectorBlock hA,
      D.norm_sq_eq_sum_sectorProjection, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    have := D.complete μ
    have := D.nontrivial μ
    have hle1 := spectralMin_mul_sq_le_re_inner (D.isSelfAdjoint_sectorBlock hAsa hA μ)
      ⟨D.sectorProjection μ x.1, D.sectorProjection_apply_mem μ x.1⟩
    have hle2 : m ≤ D.sectorSpectralMin A hA μ := Finset.inf'_le _ (Finset.mem_univ μ)
    exact (mul_le_mul_of_nonneg_right hle2 (sq_nonneg _)).trans hle1

/-- **Corollary 2 (Symmetry-aware spectral bounds, `thm:SymmetryBound`, `main.tex:182-206`)**:
For a bounded block-diagonal Hermitian operator `H = ⨁ μ, H_μ`, the spectral bounds obey
`(1 / 2) * Δ_μ ≤ (1 / 2) * Δ_s ≤ (1 / 2) * Δ`. -/
theorem symmetry_aware_spectral_bounds (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) (μ : ι) :
    (1 / 2 : ℝ) * D.sectorSpectralRange A hA μ ≤ (1 / 2 : ℝ) * D.symmetrySpectralRange A hA ∧
      (1 / 2 : ℝ) * D.symmetrySpectralRange A hA ≤ (1 / 2 : ℝ) * spectralRange A := by
  constructor
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ μ)) (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [symmetrySpectralRange, spectralRange_eq, D.spectralMax_eq_sup_sectorSpectralMax hAsa hA,
      D.spectralMin_eq_inf_sectorSpectralMin hAsa hA]
    refine Finset.sup'_le _ _ fun ν _ ↦ ?_
    unfold sectorSpectralRange
    have hhi : D.sectorSpectralMax A hA ν ≤
        Finset.univ.sup' Finset.univ_nonempty (fun κ ↦ D.sectorSpectralMax A hA κ) :=
      Finset.le_sup' _ (Finset.mem_univ ν)
    have hlo : Finset.univ.inf' Finset.univ_nonempty (fun κ ↦ D.sectorSpectralMin A hA κ) ≤
        D.sectorSpectralMin A hA ν :=
      Finset.inf'_le _ (Finset.mem_univ ν)
    linarith

/-- A symmetry function operator `f̂(S) = ∑ μ, f μ • P_μ` acting as scalar multiplication by
`f μ` on each symmetry sector `μ` (`main.tex:165, 173`). -/
noncomputable def symmetryFunction (D : SymmetryDecomposition ι E) (f : ι → ℝ) : E →L[ℂ] E :=
  ∑ μ, (f μ : ℂ) • D.sectorProjection μ

lemma symmetryFunction_apply_mem (D : SymmetryDecomposition ι E) (f : ι → ℝ) (μ : ι)
    {x : E} (hx : x ∈ D.sector μ) :
    D.symmetryFunction f x = (f μ : ℂ) • x := by
  classical
  unfold symmetryFunction
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single μ ?_ ?_).trans ?_
  · intro ν _ hνμ
    simp [D.sectorProjection_apply_of_mem_ne hνμ hx]
  · intro h; exact absurd (Finset.mem_univ μ) h
  · simp [D.sectorProjection_apply_of_mem μ hx]

lemma isSelfAdjoint_symmetryFunction (D : SymmetryDecomposition ι E) (f : ι → ℝ) :
    IsSelfAdjoint (D.symmetryFunction f) := by
  unfold symmetryFunction
  refine isSelfAdjoint_sum Finset.univ fun μ _ ↦ ?_
  rw [isSelfAdjoint_iff, star_smul, (D.isSelfAdjoint_sectorProjection μ).star_eq,
    Complex.star_def, Complex.conj_ofReal]

lemma isBlockDiagonal_symmetryFunction (D : SymmetryDecomposition ι E) (f : ι → ℝ) :
    D.IsBlockDiagonal (D.symmetryFunction f) := by
  intro μ x hx
  rw [D.symmetryFunction_apply_mem f μ hx]
  exact Submodule.smul_mem _ _ hx

lemma commute_symmetryFunction_of_isBlockDiagonal (D : SymmetryDecomposition ι E)
    {A : E →L[ℂ] E} (hA : D.IsBlockDiagonal A) (f : ι → ℝ) :
    Commute A (D.symmetryFunction f) := by
  unfold symmetryFunction
  refine Commute.sum_right _ _ _ fun μ _ ↦ ?_
  exact (D.commute_sectorProjection_of_isBlockDiagonal hA μ).smul_right (f μ : ℂ)

/-- **Definition 2.1 (Symmetry-shifted Hamiltonian, `main.tex:160-166`)**:
`H_S = H - f̂(S)`. -/
noncomputable def symmetryShifted (D : SymmetryDecomposition ι E) (H : E →L[ℂ] E)
    (f : ι → ℝ) : E →L[ℂ] E :=
  H - D.symmetryFunction f

lemma isSelfAdjoint_symmetryShifted (D : SymmetryDecomposition ι E) {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (f : ι → ℝ) :
    IsSelfAdjoint (D.symmetryShifted H f) :=
  hH.sub (D.isSelfAdjoint_symmetryFunction f)

lemma isBlockDiagonal_symmetryShifted (D : SymmetryDecomposition ι E) {H : E →L[ℂ] E}
    (hH : D.IsBlockDiagonal H) (f : ι → ℝ) :
    D.IsBlockDiagonal (D.symmetryShifted H f) :=
  D.isBlockDiagonal_sub hH (D.isBlockDiagonal_symmetryFunction f)

lemma sectorBlock_symmetryShifted (D : SymmetryDecomposition ι E) {H : E →L[ℂ] E}
    (hH : D.IsBlockDiagonal H) (f : ι → ℝ) (μ : ι) :
    D.sectorBlock (D.symmetryShifted H f) (D.isBlockDiagonal_symmetryShifted hH f) μ =
      D.sectorBlock H hH μ - (f μ : ℂ) • (1 : D.sector μ →L[ℂ] D.sector μ) := by
  ext x
  change H (x : E) - D.symmetryFunction f (x : E) = H (x : E) - (f μ : ℂ) • (x : E)
  rw [D.symmetryFunction_apply_mem f μ x.2]

lemma sectorSpectralMax_symmetryShifted (D : SymmetryDecomposition ι E) {H : E →L[ℂ] E}
    (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H) (f : ι → ℝ) (μ : ι) :
    D.sectorSpectralMax (D.symmetryShifted H f) (D.isBlockDiagonal_symmetryShifted hH f) μ =
      D.sectorSpectralMax H hH μ - f μ := by
  have := D.complete μ
  have := D.nontrivial μ
  unfold sectorSpectralMax
  rw [D.sectorBlock_symmetryShifted hH f μ]
  exact spectralMax_sub_smul_one (D.isSelfAdjoint_sectorBlock hHsa hH μ) (f μ)

lemma sectorSpectralMin_symmetryShifted (D : SymmetryDecomposition ι E) {H : E →L[ℂ] E}
    (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H) (f : ι → ℝ) (μ : ι) :
    D.sectorSpectralMin (D.symmetryShifted H f) (D.isBlockDiagonal_symmetryShifted hH f) μ =
      D.sectorSpectralMin H hH μ - f μ := by
  have := D.complete μ
  have := D.nontrivial μ
  unfold sectorSpectralMin
  rw [D.sectorBlock_symmetryShifted hH f μ]
  exact spectralMin_sub_smul_one (D.isSelfAdjoint_sectorBlock hHsa hH μ) (f μ)

lemma sectorSpectralRange_symmetryShifted (D : SymmetryDecomposition ι E) {H : E →L[ℂ] E}
    (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H) (f : ι → ℝ) (μ : ι) :
    D.sectorSpectralRange (D.symmetryShifted H f) (D.isBlockDiagonal_symmetryShifted hH f) μ =
      D.sectorSpectralRange H hH μ := by
  unfold sectorSpectralRange
  rw [D.sectorSpectralMax_symmetryShifted hHsa hH f μ,
    D.sectorSpectralMin_symmetryShifted hHsa hH f μ]
  ring

/-- **Theorem 3 (Symmetry-shifted 1-norm bound, `thm:SymmetrySpectralBound`, `main.tex:210-229`)**:
For any bounded symmetry-shifted Hermitian operator `H_S = H - f̂(S)`, every LCU decomposition
has 1-norm `λ_S` lower bounded by `(1 / 2) * Δ_s`. -/
theorem symmetry_shifted_one_norm_bound (D : SymmetryDecomposition ι E) {κ : Type*} [Fintype κ]
    {H : E →L[ℂ] E} (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H) (f : ι → ℝ)
    {c : κ → ℂ} {U : κ → unitary (E →L[ℂ] E)}
    (hLCU : ∑ k, c k • (U k : E →L[ℂ] E) = D.symmetryShifted H f) :
    (1 / 2 : ℝ) * D.symmetrySpectralRange H hH ≤ lcuOneNorm c := by
  have := D.nontrivial_ambient
  have hSsa := D.isSelfAdjoint_symmetryShifted hHsa f
  have hSbd := D.isBlockDiagonal_symmetryShifted hH f
  have hstep1 : (1 / 2 : ℝ) * spectralRange (D.symmetryShifted H f) ≤ lcuOneNorm c :=
    general_spectral_bound hSsa hLCU
  have hstep2 : (1 / 2 : ℝ) * D.symmetrySpectralRange H hH ≤
      (1 / 2 : ℝ) * spectralRange (D.symmetryShifted H f) := by
    have hsym_eq : D.symmetrySpectralRange (D.symmetryShifted H f) hSbd =
        D.symmetrySpectralRange H hH := by
      unfold symmetrySpectralRange
      congr 1
      ext μ
      exact D.sectorSpectralRange_symmetryShifted hHsa hH f μ
    rw [← hsym_eq]
    obtain ⟨μ₀⟩ := ‹Nonempty ι›
    exact (D.symmetry_aware_spectral_bounds hSsa hSbd μ₀).2
  exact hstep2.trans hstep1

/-- The optimal midpoint symmetry shift `f_opt μ = (E_max^μ + E_min^μ) / 2` saturates Theorem 3:
the resulting symmetry-shifted Hamiltonian has operator norm `(1 / 2) * Δ_s` and admits a
2-unitary LCU decomposition with 1-norm exactly `(1 / 2) * Δ_s`. -/
theorem exists_optimal_symmetryShifted_two_unitary_lcu (D : SymmetryDecomposition ι E)
    {H : E →L[ℂ] E} (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H) :
    let fOpt : ι → ℝ := fun μ ↦ (D.sectorSpectralMax H hH μ + D.sectorSpectralMin H hH μ) / 2
    ‖D.symmetryShifted H fOpt‖ = (1 / 2 : ℝ) * D.symmetrySpectralRange H hH ∧
      ∃ (c : Fin 2 → ℂ) (U : Fin 2 → unitary (E →L[ℂ] E)),
        (∑ k, c k • (U k : E →L[ℂ] E) = D.symmetryShifted H fOpt) ∧
          lcuOneNorm c = (1 / 2 : ℝ) * D.symmetrySpectralRange H hH := by
  intro fOpt
  have := D.nontrivial_ambient
  have hSsa := D.isSelfAdjoint_symmetryShifted hHsa fOpt
  have hSbd := D.isBlockDiagonal_symmetryShifted hH fOpt
  have hmax : spectralMax (D.symmetryShifted H fOpt) =
      (1 / 2 : ℝ) * D.symmetrySpectralRange H hH := by
    rw [D.spectralMax_eq_sup_sectorSpectralMax hSsa hSbd]
    unfold symmetrySpectralRange
    have hfun : (fun μ ↦ D.sectorSpectralMax (D.symmetryShifted H fOpt) hSbd μ) =
        fun μ ↦ (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ := by
      ext μ
      rw [D.sectorSpectralMax_symmetryShifted hHsa hH fOpt μ]
      unfold sectorSpectralRange
      dsimp [fOpt]
      ring
    rw [hfun]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun μ _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ μ)) (by norm_num)
    · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      rw [← le_div_iff₀' hhalf]
      refine Finset.sup'_le _ _ fun μ _ ↦ ?_
      rw [le_div_iff₀' hhalf]
      exact Finset.le_sup' (f := fun ν ↦ (1 / 2 : ℝ) * D.sectorSpectralRange H hH ν)
        (Finset.mem_univ μ)
  have hmin : spectralMin (D.symmetryShifted H fOpt) =
      -((1 / 2 : ℝ) * D.symmetrySpectralRange H hH) := by
    rw [D.spectralMin_eq_inf_sectorSpectralMin hSsa hSbd]
    unfold symmetrySpectralRange
    have hfun : (fun μ ↦ D.sectorSpectralMin (D.symmetryShifted H fOpt) hSbd μ) =
        fun μ ↦ -((1 / 2 : ℝ) * D.sectorSpectralRange H hH μ) := by
      ext μ
      rw [D.sectorSpectralMin_symmetryShifted hHsa hH fOpt μ]
      unfold sectorSpectralRange
      dsimp [fOpt]
      ring
    rw [hfun]
    apply le_antisymm
    · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hle_neg : (1 / 2 : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralRange H hH μ) ≤
          -(Finset.univ.inf' Finset.univ_nonempty
            (fun μ ↦ -((1 / 2 : ℝ) * D.sectorSpectralRange H hH μ))) := by
        rw [← le_div_iff₀' hhalf]
        refine Finset.sup'_le _ _ fun μ _ ↦ ?_
        rw [le_div_iff₀' hhalf]
        have h1 := Finset.inf'_le
          (f := fun ν ↦ -((1 / 2 : ℝ) * D.sectorSpectralRange H hH ν)) (Finset.mem_univ μ)
        linarith
      linarith
    · refine Finset.le_inf' _ _ fun μ _ ↦ ?_
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ μ))
        (by norm_num))
  have hnn : 0 ≤ (1 / 2 : ℝ) * D.symmetrySpectralRange H hH := by
    obtain ⟨μ₀⟩ := ‹Nonempty ι›
    have h1 := D.sectorSpectralRange_nonneg hHsa hH μ₀
    have h2 : D.sectorSpectralRange H hH μ₀ ≤ D.symmetrySpectralRange H hH :=
      Finset.le_sup' _ (Finset.mem_univ μ₀)
    linarith
  have hnorm : ‖D.symmetryShifted H fOpt‖ = (1 / 2 : ℝ) * D.symmetrySpectralRange H hH := by
    rw [norm_eq_max_abs_spectralMax_spectralMin hSsa, hmax, hmin, abs_neg, max_self,
      abs_of_nonneg hnn]
  exact ⟨hnorm, exists_two_unitary_lcu_of_norm_le hSsa (le_of_eq hnorm)⟩

/-- **Definition 2.2 (Block-invariant Hamiltonian, `block_invariant_Hamiltonian`,
`main.tex:167-174`)**:
`H_BI = H_S - B ∘ (ĝ(S) - g_μ • 1)`. -/
noncomputable def blockInvariant (D : SymmetryDecomposition ι E) (H_S B : E →L[ℂ] E)
    (g : ι → ℝ) (μ : ι) : E →L[ℂ] E :=
  H_S - B ∘L (D.symmetryFunction g - (g μ : ℂ) • (1 : E →L[ℂ] E))

/-- When `H_S` and `B` are Hermitian and `B` commutes with `ĝ(S)`, the block-invariant
Hamiltonian `H_BI` is Hermitian. -/
theorem isSelfAdjoint_blockInvariant (D : SymmetryDecomposition ι E) {H_S B : E →L[ℂ] E}
    (hHS : IsSelfAdjoint H_S) (hB : IsSelfAdjoint B) (g : ι → ℝ) (μ : ι)
    (hcomm : Commute B (D.symmetryFunction g)) :
    IsSelfAdjoint (D.blockInvariant H_S B g μ) := by
  unfold blockInvariant
  refine hHS.sub ?_
  have hg : IsSelfAdjoint (D.symmetryFunction g - (g μ : ℂ) • (1 : E →L[ℂ] E)) :=
    isSelfAdjoint_sub_real_smul_one (D.isSelfAdjoint_symmetryFunction g) (g μ)
  have hcomm' : Commute B (D.symmetryFunction g - (g μ : ℂ) • (1 : E →L[ℂ] E)) :=
    hcomm.sub_right ((Commute.one_right B).smul_right (g μ : ℂ))
  change IsSelfAdjoint (B * (D.symmetryFunction g - (g μ : ℂ) • (1 : E →L[ℂ] E)))
  rw [isSelfAdjoint_iff, star_mul, hg.star_eq, hB.star_eq, hcomm'.eq]

/-- On the target symmetry sector `μ`, the block-invariant Hamiltonian `H_BI` acts identically to
`H_S` (`main.tex:176`). -/
theorem blockInvariant_apply_mem (D : SymmetryDecomposition ι E) (H_S B : E →L[ℂ] E)
    (g : ι → ℝ) (μ : ι) {x : E} (hx : x ∈ D.sector μ) :
    D.blockInvariant H_S B g μ x = H_S x := by
  unfold blockInvariant
  simp [D.symmetryFunction_apply_mem g μ hx]

/-- **Theorem 4 (Block-invariant 1-norm bound, `thm:SymmetrySectorBound`, `main.tex:231-240`)**:
For any block-invariant Hermitian operator `H_BI = H_S - B (ĝ(S) - g_μ)` built from a
symmetry-shifted Hamiltonian `H_S = H - f̂(S)` (whether or not `H_S` is optimal), every LCU
decomposition of `H_BI` has 1-norm `λ_BI` lower bounded by `(1 / 2) * Δ_μ`. -/
theorem block_invariant_one_norm_bound (D : SymmetryDecomposition ι E) {κ : Type*} [Fintype κ]
    {H B : E →L[ℂ] E} (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H)
    (hBsa : IsSelfAdjoint B) (f g : ι → ℝ) (μ : ι)
    (hcomm : Commute B (D.symmetryFunction g))
    {c : κ → ℂ} {U : κ → unitary (E →L[ℂ] E)}
    (hLCU : ∑ k, c k • (U k : E →L[ℂ] E) = D.blockInvariant (D.symmetryShifted H f) B g μ) :
    (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ ≤ lcuOneNorm c := by
  have := D.nontrivial_ambient
  have := D.complete μ
  have := D.nontrivial μ
  set H_S := D.symmetryShifted H f
  set H_BI := D.blockInvariant H_S B g μ
  have hSsa := D.isSelfAdjoint_symmetryShifted hHsa f
  have hSbd := D.isBlockDiagonal_symmetryShifted hH f
  have hBIsa := D.isSelfAdjoint_blockInvariant hSsa hBsa g μ hcomm
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector μ)
  have : Nonempty {x : D.sector μ // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
  have hray_eq : ∀ x : D.sector μ,
      (D.sectorBlock H_S hSbd μ).rayleighQuotient x = H_BI.rayleighQuotient (x : E) := by
    intro x
    unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
    have hact : H_BI (x : E) = H_S (x : E) := D.blockInvariant_apply_mem H_S B g μ x.2
    change RCLike.re ⟪H_S (x : E), (x : E)⟫_ℂ / ‖(x : E)‖ ^ 2 =
      RCLike.re ⟪H_BI (x : E), (x : E)⟫_ℂ / ‖(x : E)‖ ^ 2
    rw [hact]
  have hmax_ge : D.sectorSpectralMax H_S hSbd μ ≤ spectralMax H_BI := by
    unfold sectorSpectralMax
    rw [spectralMax_eq_iSup_rayleighQuotient (D.isSelfAdjoint_sectorBlock hSsa hSbd μ)]
    refine ciSup_le fun x ↦ ?_
    have hx0 : (x.1 : E) ≠ 0 := fun h ↦ x.2 (Subtype.ext h)
    rw [hray_eq x.1]
    exact rayleighQuotient_le_spectralMax hBIsa hx0
  have hmin_le : spectralMin H_BI ≤ D.sectorSpectralMin H_S hSbd μ := by
    unfold sectorSpectralMin
    rw [spectralMin_eq_iInf_rayleighQuotient (D.isSelfAdjoint_sectorBlock hSsa hSbd μ)]
    refine le_ciInf fun x ↦ ?_
    have hx0 : (x.1 : E) ≠ 0 := fun h ↦ x.2 (Subtype.ext h)
    rw [hray_eq x.1]
    exact spectralMin_le_rayleighQuotient hBIsa hx0
  have hrange_le : D.sectorSpectralRange H hH μ ≤ spectralRange H_BI := by
    rw [← D.sectorSpectralRange_symmetryShifted hHsa hH f μ, spectralRange_eq]
    unfold sectorSpectralRange
    linarith
  exact (mul_le_mul_of_nonneg_left hrange_le (by norm_num)).trans
    (general_spectral_bound hBIsa hLCU)

/-- Exact saturation and strict separation for Theorem 4 (`main.tex:239`): starting from the
optimal symmetry-shifted Hamiltonian `H_S` (whose 1-norm saturates `(1 / 2) * Δ_s`), there exist
a block-diagonal Hermitian operator `B` and symmetry function `g` with `[B, ĝ(S)] = 0` such that
`H_BI` has operator norm `(1 / 2) * Δ_μ` and admits a 2-unitary LCU with `λ_BI = (1 / 2) * Δ_μ`
(strictly below `(1 / 2) * Δ_s` whenever `Δ_μ < Δ_s`). -/
theorem exists_blockInvariant_saturating_sector_bound (D : SymmetryDecomposition ι E)
    {H : E →L[ℂ] E} (hHsa : IsSelfAdjoint H) (hH : D.IsBlockDiagonal H) (μ : ι) :
    let fOpt : ι → ℝ := fun ν ↦ (D.sectorSpectralMax H hH ν + D.sectorSpectralMin H hH ν) / 2
    let H_S : E →L[ℂ] E := D.symmetryShifted H fOpt
    ∃ (B : E →L[ℂ] E) (g : ι → ℝ),
      IsSelfAdjoint B ∧ D.IsBlockDiagonal B ∧ Commute B (D.symmetryFunction g) ∧
      ‖D.blockInvariant H_S B g μ‖ = (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ ∧
      ∃ (c : Fin 2 → ℂ) (U : Fin 2 → unitary (E →L[ℂ] E)),
        (∑ k, c k • (U k : E →L[ℂ] E) = D.blockInvariant H_S B g μ) ∧
          lcuOneNorm c = (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ := by
  classical
  intro fOpt H_S
  have := D.nontrivial_ambient
  have hSsa := D.isSelfAdjoint_symmetryShifted hHsa fOpt
  have hSbd := D.isBlockDiagonal_symmetryShifted hH fOpt
  let g : ι → ℝ := fun ν ↦ if ν = μ then 0 else 1
  refine ⟨H_S, g, hSsa, hSbd, D.commute_symmetryFunction_of_isBlockDiagonal hSbd g, ?_⟩
  set H_BI := D.blockInvariant H_S H_S g μ
  have hBIsa := D.isSelfAdjoint_blockInvariant hSsa hSsa g μ
    (D.commute_symmetryFunction_of_isBlockDiagonal hSbd g)
  have hBI_eq : H_BI = H_S ∘L D.sectorProjection μ := by
    ext x
    conv_lhs => rw [← D.sum_sectorProjection_apply x]
    rw [map_sum]
    change ∑ ν, H_BI (D.sectorProjection ν x) = H_S (D.sectorProjection μ x)
    refine (Finset.sum_eq_single μ ?_ ?_).trans ?_
    · intro ν _ hνμ
      have hmem := D.sectorProjection_apply_mem ν x
      have hgν : D.symmetryFunction g (D.sectorProjection ν x) =
          (1 : ℂ) • D.sectorProjection ν x := by
        rw [D.symmetryFunction_apply_mem g ν hmem]
        simp [g, hνμ]
      have hgμ : g μ = 0 := by simp [g]
      simp [H_BI, blockInvariant, hgν, hgμ]
    · intro h; exact absurd (Finset.mem_univ μ) h
    · exact D.blockInvariant_apply_mem H_S H_S g μ (D.sectorProjection_apply_mem μ x)
  have hnorm : ‖H_BI‖ = (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ := by
    have := D.complete μ
    have := D.nontrivial μ
    have hblock_norm :
        ‖D.sectorBlock H_S hSbd μ‖ = (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ := by
      rw [norm_eq_max_abs_spectralMax_spectralMin (D.isSelfAdjoint_sectorBlock hSsa hSbd μ)]
      change max |D.sectorSpectralMax H_S hSbd μ| |D.sectorSpectralMin H_S hSbd μ| = _
      rw [D.sectorSpectralMax_symmetryShifted hHsa hH fOpt μ,
        D.sectorSpectralMin_symmetryShifted hHsa hH fOpt μ]
      have h1 : D.sectorSpectralMax H hH μ - fOpt μ =
          (1 / 2 : ℝ) * D.sectorSpectralRange H hH μ := by
        unfold sectorSpectralRange; dsimp [fOpt]; ring
      have h2 : D.sectorSpectralMin H hH μ - fOpt μ =
          -((1 / 2 : ℝ) * D.sectorSpectralRange H hH μ) := by
        unfold sectorSpectralRange; dsimp [fOpt]; ring
      rw [h1, h2, abs_neg, max_self, abs_of_nonneg]
      exact mul_nonneg (by norm_num) (D.sectorSpectralRange_nonneg hHsa hH μ)
    rw [← hblock_norm]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      rw [hBI_eq, ContinuousLinearMap.comp_apply]
      let y : D.sector μ := ⟨D.sectorProjection μ x, D.sectorProjection_apply_mem μ x⟩
      calc ‖H_S (D.sectorProjection μ x)‖
          = ‖D.sectorBlock H_S hSbd μ y‖ := rfl
        _ ≤ ‖D.sectorBlock H_S hSbd μ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
        _ ≤ ‖D.sectorBlock H_S hSbd μ‖ * ‖x‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (D.sector μ).norm_starProjection_apply_le x
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hx : H_BI (x : E) = H_S (x : E) := D.blockInvariant_apply_mem H_S H_S g μ x.2
      calc ‖D.sectorBlock H_S hSbd μ x‖ = ‖H_S (x : E)‖ := rfl
        _ = ‖H_BI (x : E)‖ := by rw [hx]
        _ ≤ ‖H_BI‖ * ‖(x : E)‖ := ContinuousLinearMap.le_opNorm _ (x : E)
        _ = ‖H_BI‖ * ‖x‖ := rfl
  exact ⟨hnorm, exists_two_unitary_lcu_of_norm_le hBIsa (le_of_eq hnorm)⟩

/-- **Appendix A.1 (Incoherent symmetry-sector spectral bound,
`incoherent_symmetry_sector_bound`, `main.tex:422`, Eq. (A.2))**:
If `H = ∑ i ∈ s, A i` where every `A i` is Hermitian and preserves every symmetry sector, then
`(1 / 2) * Δ_μ(∑ i ∈ s, A i) ≤ ∑ i ∈ s, (1 / 2) * Δ_μ(A i)`. -/
theorem incoherent_symmetry_sector_bound (D : SymmetryDecomposition ι E) {κ : Type*}
    (s : Finset κ) (A : κ → E →L[ℂ] E)
    (hAsa : ∀ i ∈ s, IsSelfAdjoint (A i))
    (hAbd : ∀ i ∈ s, D.IsBlockDiagonal (A i)) (μ : ι) :
    (1 / 2 : ℝ) * D.sectorSpectralRange (∑ i ∈ s, A i) (D.isBlockDiagonal_sum s hAbd) μ ≤
      ∑ i ∈ s.attach, (1 / 2 : ℝ) * D.sectorSpectralRange (A i.1) (hAbd i.1 i.2) μ := by
  have := D.complete μ
  have := D.nontrivial μ
  rw [D.sectorSpectralRange_eq_spectralRange, D.sectorBlock_sum s hAbd μ]
  have hfun :
      (fun i : {i // i ∈ s} ↦ (1 / 2 : ℝ) * D.sectorSpectralRange (A i.1) (hAbd i.1 i.2) μ) =
      fun i : {i // i ∈ s} ↦
        (1 / 2 : ℝ) * spectralRange (D.sectorBlock (A i.1) (hAbd i.1 i.2) μ) := by
    ext i
    rw [D.sectorSpectralRange_eq_spectralRange]
  rw [hfun]
  exact incoherent_spectral_bound s.attach
    (fun i ↦ D.sectorBlock (A i.1) (hAbd i.1 i.2) μ)
    (fun i _ ↦ D.isSelfAdjoint_sectorBlock (hAsa i.1 i.2) (hAbd i.1 i.2) μ)

/-- The fermionic semi-norm equals `max |E_max^μ| |E_min^μ|`. -/
theorem sectorFermionicSeminorm_eq_max_abs (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorFermionicSeminorm A hA μ =
      max |D.sectorSpectralMax A hA μ| |D.sectorSpectralMin A hA μ| := by
  have := D.complete μ
  have := D.nontrivial μ
  exact norm_eq_max_abs_spectralMax_spectralMin (D.isSelfAdjoint_sectorBlock hAsa hA μ)

/-- The fermionic semi-norm equals `⨆ x : sector μ, |rayleighQuotient (A|_μ) x|`
(`main.tex:463`). -/
theorem sectorFermionicSeminorm_eq_iSup_rayleigh (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) (μ : ι) :
    D.sectorFermionicSeminorm A hA μ =
      ⨆ x : D.sector μ, |(D.sectorBlock A hA μ).rayleighQuotient x| := by
  have := D.complete μ
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (D.isSelfAdjoint_sectorBlock hAsa hA μ)
  exact ContinuousLinearMap.norm_eq_iSup_rayleighQuotient (D.sectorBlock A hA μ) hsym

/-- Half the symmetry-sector spectral range is bounded above by the fermionic semi-norm
(`main.tex:468`): `(1 / 2) * Δ_μ ≤ ‖X‖_μ`. -/
theorem half_sectorSpectralRange_le_seminorm (D : SymmetryDecomposition ι E) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : D.IsBlockDiagonal A) (μ : ι) :
    (1 / 2 : ℝ) * D.sectorSpectralRange A hA μ ≤ D.sectorFermionicSeminorm A hA μ := by
  have := D.complete μ
  have := D.nontrivial μ
  rw [D.sectorSpectralRange_eq_spectralRange]
  exact half_spectralRange_le_norm (D.isSelfAdjoint_sectorBlock hAsa hA μ)

/-- **Appendix A.2.2 (`main.tex:493-495`, Eq. (A.18))**:
For any bounded block-diagonal Hermitian operator `X`, its square `X ∘L X` has nonneg spectrum on
sector `μ`, so `Δ_μ(X²) ≤ ‖X²‖_μ = ‖X‖_μ²`. -/
theorem sectorSpectralRange_sq_le_sq_seminorm (D : SymmetryDecomposition ι E) {X : E →L[ℂ] E}
    (hXsa : IsSelfAdjoint X) (hX : D.IsBlockDiagonal X) (μ : ι) :
    D.sectorSpectralRange (X ∘L X) (D.isBlockDiagonal_comp hX hX) μ ≤
        D.sectorFermionicSeminorm (X ∘L X) (D.isBlockDiagonal_comp hX hX) μ ∧
      D.sectorFermionicSeminorm (X ∘L X) (D.isBlockDiagonal_comp hX hX) μ =
        (D.sectorFermionicSeminorm X hX μ) ^ 2 := by
  have := D.complete μ
  have := D.nontrivial μ
  set B := D.sectorBlock X hX μ
  have hBsa : IsSelfAdjoint B := D.isSelfAdjoint_sectorBlock hXsa hX μ
  have hBsq_eq : D.sectorBlock (X ∘L X) (D.isBlockDiagonal_comp hX hX) μ = B ∘L B :=
    D.sectorBlock_comp hX hX μ
  have hBsq_sa : IsSelfAdjoint (B ∘L B) := by
    change IsSelfAdjoint (B * B)
    rw [isSelfAdjoint_iff, star_mul, hBsa.star_eq]
  have hmin_nn : 0 ≤ spectralMin (B ∘L B) := by
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector μ)
    have : Nonempty {x : D.sector μ // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    rw [spectralMin_eq_iInf_rayleighQuotient hBsq_sa]
    refine le_ciInf fun x ↦ ?_
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    refine div_nonneg ?_ (sq_nonneg _)
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hBsa
    have hinner : ⟪(B ∘L B) x.1, x.1⟫_ℂ = ⟪B x.1, B x.1⟫_ℂ := by
      simpa [ContinuousLinearMap.comp_apply] using hsym (B x.1) x.1
    rw [hinner, inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hle : spectralRange (B ∘L B) ≤ ‖B ∘L B‖ := by
    rw [spectralRange_eq]
    linarith [spectralMax_le_norm hBsq_sa]
  have hsq : ‖B ∘L B‖ = ‖B‖ ^ 2 := by
    have hstar : star B * B = B ∘L B := by
      rw [hBsa.star_eq]
      rfl
    rw [← hstar, CStarRing.norm_star_mul_self, sq]
  refine ⟨?_, ?_⟩
  · rw [D.sectorSpectralRange_eq_spectralRange]
    unfold sectorFermionicSeminorm
    rw [hBsq_eq]
    exact hle
  · unfold sectorFermionicSeminorm
    rw [hBsq_eq]
    exact hsq

/-- Construction of a `SymmetryDecomposition` on an explicit orthogonal direct sum `PiLp 2 V`
(`H = ⨁ μ, H_μ`, `main.tex:124, 180`). -/
noncomputable def ofPiLp {V : ι → Type*}
    [∀ μ, NormedAddCommGroup (V μ)] [∀ μ, InnerProductSpace ℂ (V μ)]
    [∀ μ, CompleteSpace (V μ)] [∀ μ, Nontrivial (V μ)] :
    SymmetryDecomposition ι (PiLp 2 V) where
  sector μ :=
    { carrier := {x | ∀ ν, ν ≠ μ → x.ofLp ν = 0}
      add_mem' := fun {a b} ha hb ν hν ↦ by simp [ha ν hν, hb ν hν]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {x} hx ν hν ↦ by simp [hx ν hν] }
  complete μ := by
    have hclosed : IsClosed {x : PiLp 2 V | ∀ ν, ν ≠ μ → x.ofLp ν = 0} := by
      have heq : {x : PiLp 2 V | ∀ ν, ν ≠ μ → x.ofLp ν = 0} =
          ⋂ (ν : ι) (_ : ν ≠ μ), {x : PiLp 2 V | x.ofLp ν = 0} := by
        ext x; simp
      rw [heq]
      refine isClosed_iInter fun ν ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_eq (PiLp.continuous_apply 2 V ν) continuous_const
    exact hclosed.completeSpace_coe
  nontrivial μ := by
    classical
    obtain ⟨v, hv⟩ := exists_ne (0 : V μ)
    refine ⟨⟨⟨PiLp.single 2 μ v, fun ν hν ↦ by simp [hν]⟩, 0, fun h ↦ hv ?_⟩⟩
    have h0 := congrArg (fun x : PiLp 2 V ↦ x.ofLp μ) (congrArg Subtype.val h)
    simpa [PiLp.single_apply] using h0
  pairwise_orthogonal := by
    intro μ ν hμν x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    by_cases h1 : κ = μ
    · subst h1
      have hy0 : y.ofLp κ = 0 := hy κ hμν
      simp [hy0]
    · have hx0 : x.ofLp κ = 0 := hx κ h1
      simp [hx0]
  iSup_eq_top := by
    classical
    rw [eq_top_iff]
    intro x _
    have hdecomp : x = ∑ μ, PiLp.single 2 μ (x.ofLp μ) := by
      ext κ
      simp
    rw [hdecomp]
    refine Submodule.sum_mem _ fun μ _ ↦ ?_
    refine Submodule.mem_iSup_of_mem μ ?_
    intro ν hν
    simp [hν]

end SymmetryDecomposition

section ConcreteWitness

/-- Non-degenerate intended-domain witness on `ℂ⁴ = ℂ² ⊕ ℂ²` with two nontrivial 2D symmetry
sectors exhibiting strict separation `(1 / 2) * Δ_0 = 1 < (1 / 2) * Δ_s = 2 < (1 / 2) * Δ = 5`
between all three bounds of Corollary 2, Theorem 3, and Theorem 4. -/
theorem strict_hierarchy_witness_four_dim :
    ∃ (D : SymmetryDecomposition (Fin 2) (EuclideanSpace ℂ (Fin 4)))
      (H : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))
      (hH : D.IsBlockDiagonal H),
      IsSelfAdjoint H ∧
      D.sectorSpectralRange H hH 0 = 2 ∧
      D.sectorSpectralRange H hH 1 = 4 ∧
      D.symmetrySpectralRange H hH = 4 ∧
      spectralRange H = 10 ∧
      (1 / 2 : ℝ) * D.sectorSpectralRange H hH 0 < (1 / 2 : ℝ) * D.symmetrySpectralRange H hH ∧
      (1 / 2 : ℝ) * D.symmetrySpectralRange H hH < (1 / 2 : ℝ) * spectralRange H := by
  let S0 : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
    { carrier := {x | x.ofLp 2 = 0 ∧ x.ofLp 3 = 0}
      add_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c {x} hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  let S1 : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
    { carrier := {x | x.ofLp 0 = 0 ∧ x.ofLp 1 = 0}
      add_mem' := fun {a b} ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c {x} hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  let sec : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := ![S0, S1]
  have hcomp : ∀ μ, CompleteSpace (sec μ) := fun _ ↦ inferInstance
  have hnontriv : ∀ μ, Nontrivial (sec μ) := by
    intro μ
    fin_cases μ
    · refine ⟨⟨⟨EuclideanSpace.single 0 1, ?_⟩, 0, fun h ↦ ?_⟩⟩
      · exact ⟨by simp, by simp⟩
      · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 0) (congrArg Subtype.val h)
        simp at h0
    · refine ⟨⟨⟨EuclideanSpace.single 2 1, ?_⟩, 0, fun h ↦ ?_⟩⟩
      · exact ⟨by simp, by simp⟩
      · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 2) (congrArg Subtype.val h)
        simp at h0
  have horth : ∀ ⦃μ ν : Fin 2⦄, μ ≠ ν → sec μ ≤ (sec ν)ᗮ := by
    intro μ ν hμν x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν
    · exact absurd rfl hμν
    · have hx' : x.ofLp 2 = 0 ∧ x.ofLp 3 = 0 := hx
      have hy' : y.ofLp 0 = 0 ∧ y.ofLp 1 = 0 := hy
      simp [hx'.1, hx'.2, hy'.1, hy'.2]
    · have hx' : x.ofLp 0 = 0 ∧ x.ofLp 1 = 0 := hx
      have hy' : y.ofLp 2 = 0 ∧ y.ofLp 3 = 0 := hy
      simp [hx'.1, hx'.2, hy'.1, hy'.2]
    · exact absurd rfl hμν
  have htop : ⨆ μ, sec μ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let x0 : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, 0, 0]
    let x1 : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![0, 0, x.ofLp 2, x.ofLp 3]
    have hx_eq : x = x0 + x1 := by
      ext i
      fin_cases i <;> simp [x0, x1]
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem (0 : Fin 2) ?_)
      (Submodule.mem_iSup_of_mem (1 : Fin 2) ?_)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  let D : SymmetryDecomposition (Fin 2) (EuclideanSpace ℂ (Fin 4)) :=
    ⟨sec, hcomp, hnontriv, horth, htop⟩
  let d : Fin 4 → ℝ := ![0, 2, 6, 10]
  let Hlin : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (d i : ℂ) * x.ofLp i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring }
  let H : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := Hlin.toContinuousLinearMap
  have hHsa : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [H, Hlin, RCLike.inner_apply]
    ring
  have hH : D.IsBlockDiagonal H := by
    intro μ x hx
    fin_cases μ
    · exact ⟨by simp [H, Hlin, hx.1], by simp [H, Hlin, hx.2]⟩
    · exact ⟨by simp [H, Hlin, hx.1], by simp [H, Hlin, hx.2]⟩
  have hray_val : ∀ x : EuclideanSpace ℂ (Fin 4),
      RCLike.re ⟪H x, x⟫_ℂ = ∑ i : Fin 4, d i * ‖x.ofLp i‖ ^ 2 := by
    intro x
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ⟪(H x).ofLp i, x.ofLp i⟫_ℂ = (d i : ℂ) * (star (x.ofLp i) * x.ofLp i) := by
      simp [H, Hlin, RCLike.inner_apply]
      ring
    rw [h1, RCLike.re_to_complex, Complex.re_ofReal_mul]
    have h2 : (star (x.ofLp i) * x.ofLp i).re = ‖x.ofLp i‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [h2]
  have hmax0 : D.sectorSpectralMax H hH 0 = 2 := by
    have := D.complete 0
    have := D.nontrivial 0
    unfold SymmetryDecomposition.sectorSpectralMax
    rw [spectralMax_eq_iSup_rayleighQuotient (D.isSelfAdjoint_sectorBlock hHsa hH 0)]
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector 0)
    have : Nonempty {x : D.sector 0 // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      have hpos : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.2)
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        div_le_iff₀ hpos]
      change RCLike.re ⟪H x.1, x.1⟫_ℂ ≤ 2 * ‖(x.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2
      rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      have hx : x.1.1.ofLp 2 = 0 ∧ x.1.1.ofLp 3 = 0 := x.1.2
      simp [d, hx.1, hx.2]
    · let e1 : D.sector 0 := ⟨EuclideanSpace.single 1 1, ⟨by simp, by simp⟩⟩
      have he1 : e1 ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 1) (congrArg Subtype.val h)
        simp [e1] at h0
      have hle := le_ciSup (bddAbove_rayleighQuotient_subtype (D.sectorBlock H hH 0)) ⟨e1, he1⟩
      have hval : (D.sectorBlock H hH 0).rayleighQuotient e1 = 2 := by
        rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
        change RCLike.re ⟪H e1.1, e1.1⟫_ℂ / ‖(e1.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = 2
        rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [e1, d]
      linarith
  have hmin0 : D.sectorSpectralMin H hH 0 = 0 := by
    have := D.complete 0
    have := D.nontrivial 0
    unfold SymmetryDecomposition.sectorSpectralMin
    rw [spectralMin_eq_iInf_rayleighQuotient (D.isSelfAdjoint_sectorBlock hHsa hH 0)]
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector 0)
    have : Nonempty {x : D.sector 0 // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    apply le_antisymm
    · let e0 : D.sector 0 := ⟨EuclideanSpace.single 0 1, ⟨by simp, by simp⟩⟩
      have he0 : e0 ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 0) (congrArg Subtype.val h)
        simp [e0] at h0
      have hle := ciInf_le (bddBelow_rayleighQuotient_subtype (D.sectorBlock H hH 0)) ⟨e0, he0⟩
      have hval : (D.sectorBlock H hH 0).rayleighQuotient e0 = 0 := by
        rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
        change RCLike.re ⟪H e0.1, e0.1⟫_ℂ / ‖(e0.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = 0
        rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [e0, d]
      linarith
    · refine le_ciInf fun x ↦ ?_
      have hpos : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.2)
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        le_div_iff₀ hpos]
      change 0 * ‖(x.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2 ≤ RCLike.re ⟪H x.1, x.1⟫_ℂ
      rw [hray_val, Fin.sum_univ_four]
      have hx : x.1.1.ofLp 2 = 0 ∧ x.1.1.ofLp 3 = 0 := x.1.2
      simp [d, hx.1, hx.2]
  have hmax1 : D.sectorSpectralMax H hH 1 = 10 := by
    have := D.complete 1
    have := D.nontrivial 1
    unfold SymmetryDecomposition.sectorSpectralMax
    rw [spectralMax_eq_iSup_rayleighQuotient (D.isSelfAdjoint_sectorBlock hHsa hH 1)]
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector 1)
    have : Nonempty {x : D.sector 1 // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      have hpos : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.2)
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        div_le_iff₀ hpos]
      change RCLike.re ⟪H x.1, x.1⟫_ℂ ≤ 10 * ‖(x.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2
      rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      have hx : x.1.1.ofLp 0 = 0 ∧ x.1.1.ofLp 1 = 0 := x.1.2
      simp [d, hx.1, hx.2]
      nlinarith [sq_nonneg ‖x.1.1.ofLp 2‖]
    · let e3 : D.sector 1 := ⟨EuclideanSpace.single 3 1, ⟨by simp, by simp⟩⟩
      have he3 : e3 ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 3) (congrArg Subtype.val h)
        simp [e3] at h0
      have hle := le_ciSup (bddAbove_rayleighQuotient_subtype (D.sectorBlock H hH 1)) ⟨e3, he3⟩
      have hval : (D.sectorBlock H hH 1).rayleighQuotient e3 = 10 := by
        rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
        change RCLike.re ⟪H e3.1, e3.1⟫_ℂ / ‖(e3.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = 10
        rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [e3, d]
      linarith
  have hmin1 : D.sectorSpectralMin H hH 1 = 6 := by
    have := D.complete 1
    have := D.nontrivial 1
    unfold SymmetryDecomposition.sectorSpectralMin
    rw [spectralMin_eq_iInf_rayleighQuotient (D.isSelfAdjoint_sectorBlock hHsa hH 1)]
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : D.sector 1)
    have : Nonempty {x : D.sector 1 // x ≠ 0} := ⟨⟨y₀, hy₀⟩⟩
    apply le_antisymm
    · let e2 : D.sector 1 := ⟨EuclideanSpace.single 2 1, ⟨by simp, by simp⟩⟩
      have he2 : e2 ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v.ofLp 2) (congrArg Subtype.val h)
        simp [e2] at h0
      have hle := ciInf_le (bddBelow_rayleighQuotient_subtype (D.sectorBlock H hH 1)) ⟨e2, he2⟩
      have hval : (D.sectorBlock H hH 1).rayleighQuotient e2 = 6 := by
        rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
        change RCLike.re ⟪H e2.1, e2.1⟫_ℂ / ‖(e2.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = 6
        rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [e2, d]
      linarith
    · refine le_ciInf fun x ↦ ?_
      have hpos : 0 < ‖x.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr x.2)
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        le_div_iff₀ hpos]
      change 6 * ‖(x.1 : EuclideanSpace ℂ (Fin 4))‖ ^ 2 ≤ RCLike.re ⟪H x.1, x.1⟫_ℂ
      rw [hray_val, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      have hx : x.1.1.ofLp 0 = 0 ∧ x.1.1.ofLp 1 = 0 := x.1.2
      simp [d, hx.1, hx.2]
      nlinarith [sq_nonneg ‖x.1.1.ofLp 3‖]
  have hΔ0 : D.sectorSpectralRange H hH 0 = 2 := by
    unfold SymmetryDecomposition.sectorSpectralRange; linarith
  have hΔ1 : D.sectorSpectralRange H hH 1 = 4 := by
    unfold SymmetryDecomposition.sectorSpectralRange; linarith
  have hΔs : D.symmetrySpectralRange H hH = 4 := by
    unfold SymmetryDecomposition.symmetrySpectralRange
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun μ _ ↦ ?_
      fin_cases μ
      · exact le_of_eq_of_le hΔ0 (by norm_num)
      · exact le_of_eq hΔ1
    · rw [← hΔ1]; exact Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2))
  have hΔ : spectralRange H = 10 := by
    rw [spectralRange_eq, D.spectralMax_eq_sup_sectorSpectralMax hHsa hH,
      D.spectralMin_eq_inf_sectorSpectralMin hHsa hH]
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralMax H hH μ) = 10 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun μ _ ↦ ?_
        fin_cases μ
        · exact le_of_eq_of_le hmax0 (by norm_num)
        · exact le_of_eq hmax1
      · rw [← hmax1]; exact Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2))
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty (fun μ ↦ D.sectorSpectralMin H hH μ) = 0 := by
      apply le_antisymm
      · rw [← hmin0]; exact Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))
      · refine Finset.le_inf' _ _ fun μ _ ↦ ?_
        fin_cases μ
        · exact le_of_eq hmin0.symm
        · exact le_of_le_of_eq (by norm_num) hmin1.symm
    linarith
  exact ⟨D, H, hH, hHsa, hΔ0, hΔ1, hΔs, hΔ, by linarith, by linarith⟩

end ConcreteWitness

end Papers.arxiv_2403_04737

end
