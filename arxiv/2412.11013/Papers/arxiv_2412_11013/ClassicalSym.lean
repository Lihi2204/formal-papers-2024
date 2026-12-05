module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import PaperLib.Algebra.HopfAlgebra.ConnectedFiltered
public import Papers.arxiv_2412_11013.HopfDuality
public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Classical Symmetric Functions

This module formalizes the classical Hopf algebra of symmetric functions
`Sym = TauCeti.SymmetricFunction ℚ` over `ℚ` (reusing
`PaperLib.Algebra.HopfAlgebra.ConnectedFiltered` and
`PaperLib.Combinatorics.SymmetricFunction.Omega`) for Spencer Daugherty's paper *A Hopf
algebra generalization of the symmetric functions in partially commutative variables*
(`arXiv:2412.11013v1`).

## Main declarations

* `Papers.arxiv_2412_11013.Sym`, `Papers.arxiv_2412_11013.symGrade`,
  `Papers.arxiv_2412_11013.symGradeEquiv`, and
  `Papers.arxiv_2412_11013.instDecompositionSymGrade`: `Sym` and its homogeneous grading.
* `Papers.arxiv_2412_11013.symM`, `symH`, `symE`, `symS`, `symF`, and bases `symBasisM`,
  `symBasisH`, `symBasisE`, `symBasisS`, `symBasisF`.
* `Papers.arxiv_2412_11013.isBialgPairing_symHallPairing` and
  `Papers.arxiv_2412_11013.isHopfPairing_symHallPairing`: the Hall inner product as a Hopf
  algebra pairing on `Sym`.
* `Papers.arxiv_2412_11013.symH_mul_symH`, `comul_symHGen`, `comul_symM`, `coeffRPartition`,
  `symM_mul_symM`, `symS_eq_sum_kostka_symM`, and `symH_eq_sum_kostka_symS`.

## Source correspondence

* Source: `arXiv:2412.11013v1`, Section 2:
  * Section 2.1: `Sym`, classical bases `symBasisM`, `symBasisH`, `symBasisE`, `symBasisS`,
    `symBasisF`, `symHallPairing`, `areDualBases_symH_symM`, `areDualBases_symS_symS`,
    `symOmega`, `symHallPairing_symOmega`, `symS_eq_sum_kostka_symM`, `symH_eq_sum_kostka_symS`.
  * Section 2.2:
    * `\label{bi_to_hopf}` & `\eqref{anti_comult}`: upstream `Bialgebra.IsConnectedGraded`,
      `Bialgebra.hopfAlgebraOfConnectedGraded`, and
      `HopfAlgebra.antipode_eq_neg_sub_sum_antipode_mul_of_comul_sub` /
      `HopfAlgebra.antipode_eq_neg_sub_sum_mul_antipode_of_comul_sub` from
      `PaperLib.Algebra.HopfAlgebra.ConnectedFiltered`, alongside
      `TauCeti.SymmetricFunction.instHopfAlgebra`.
    * `\label{hopf_morph}`: `bialgHom_map_antipode`, `BialgHomClass.map_antipode`, and
      `BialgHomClass.coe_comp_antipode` (yielding `symOmega_antipode`).
    * `\eqref{mon_mult}`: `coeffRPartition` and `symM_mul_symM`.
    * `\eqref{mon_comult}`: `sigmaPartitionSplits` and `comul_symM`.
    * `\eqref{h_mult}`: `symH_mul_symH`.
    * `\eqref{h_comult}`: `comul_symHGen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Bialgebra Finset
open scoped Coalgebra

/-! ### Classical Symmetric Functions `Sym` -/

section SymGrading

/-- The classical algebra of symmetric functions over `ℚ`. -/
abbrev Sym : Type := TauCeti.SymmetricFunction ℚ

/-- The degree-`n` homogeneous component submodule of `Sym`. -/
noncomputable def symGrade (n : ℕ) : Submodule ℚ Sym :=
  LinearMap.range (DirectSum.lof ℚ ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule ℚ m) n)

theorem mem_symGrade_iff {n : ℕ} {x : Sym} :
    x ∈ symGrade n ↔ ∃ f : TauCeti.stableSymmetricSubmodule ℚ n, DirectSum.of _ n f = x :=
  Iff.rfl

theorem of_mem_symGrade (n : ℕ) (f : TauCeti.stableSymmetricSubmodule ℚ n) :
    (DirectSum.of _ n f : Sym) ∈ symGrade n :=
  ⟨f, rfl⟩

/-- Linear isomorphism identifying `TauCeti.stableSymmetricSubmodule ℚ n` with `symGrade n`. -/
noncomputable def symGradeEquiv (n : ℕ) :
    TauCeti.stableSymmetricSubmodule ℚ n ≃ₗ[ℚ] symGrade n :=
  LinearEquiv.ofInjective (DirectSum.lof ℚ ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule ℚ m) n)
    fun _ _ h ↦ by simpa [DirectSum.lof_eq_of] using congrArg (fun z : Sym ↦ z n) h

@[simp]
theorem coe_symGradeEquiv_apply (n : ℕ) (f : TauCeti.stableSymmetricSubmodule ℚ n) :
    ((symGradeEquiv n f : symGrade n) : Sym) = DirectSum.of _ n f := rfl

/-- Decomposition linear map sending `Sym` to `DirectSum ℕ (fun n ↦ symGrade n)`. -/
noncomputable def symDecompose : Sym →ₗ[ℚ] DirectSum ℕ (fun n ↦ symGrade n) :=
  DirectSum.toModule ℚ ℕ (DirectSum ℕ (fun n ↦ symGrade n)) fun n ↦
    DirectSum.lof ℚ ℕ (fun m ↦ symGrade m) n ∘ₗ (symGradeEquiv n).toLinearMap

noncomputable instance instDecompositionSymGrade : DirectSum.Decomposition symGrade :=
  DirectSum.Decomposition.ofLinearMap symGrade symDecompose
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [symDecompose, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
        DirectSum.coeLinearMap_lof, coe_symGradeEquiv_apply, DirectSum.lof_eq_of])
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun x ↦ by
      obtain ⟨f, hf⟩ := x.2
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      rw [← hf, symDecompose, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe]
      congr 1; apply Subtype.ext
      rw [coe_symGradeEquiv_apply, ← DirectSum.lof_eq_of (R := ℚ), hf])

end SymGrading

section SymBases

/-- Monomial symmetric function `m_λ` in `Sym`. -/
noncomputable def symM (lam : Σ n : ℕ, n.Partition) : Sym :=
  DirectSum.of _ lam.1 (TauCeti.stableMsymm ℚ lam.2)

/-- Complete homogeneous symmetric function `h_λ` in `Sym`. -/
noncomputable def symH (lam : Σ n : ℕ, n.Partition) : Sym :=
  DirectSum.of _ lam.1 (TauCeti.stableHsymmPart ℚ lam.2)

/-- Elementary symmetric function `e_λ` in `Sym`. -/
noncomputable def symE (lam : Σ n : ℕ, n.Partition) : Sym :=
  DirectSum.of _ lam.1 (TauCeti.stableEsymmPart ℚ lam.2)

/-- Schur symmetric function `s_λ` in `Sym`. -/
noncomputable def symS (lam : Σ n : ℕ, n.Partition) : Sym :=
  DirectSum.of _ lam.1 (TauCeti.stableSchur ℚ lam.2)

/-- Forgotten symmetric function `f_λ` in `Sym`. -/
noncomputable def symF (lam : Σ n : ℕ, n.Partition) : Sym :=
  DirectSum.of _ lam.1 (TauCeti.stableForgotten ℚ lam.2)

/-- Complete homogeneous generator `h_n` in `Sym`. -/
noncomputable def symHGen (n : ℕ) : Sym :=
  DirectSum.of _ n (TauCeti.stableHsymm ℚ n)

/-- Elementary generator `e_n` in `Sym`. -/
noncomputable def symEGen (n : ℕ) : Sym :=
  DirectSum.of _ n (TauCeti.stableEsymm ℚ n)

@[simp] theorem symHGen_zero : symHGen 0 = 1 := by
  rw [symHGen, TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
@[simp] theorem symEGen_zero : symEGen 0 = 1 := by
  rw [symEGen, TauCeti.stableEsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
@[simp] theorem symM_zero (μ : (0 : ℕ).Partition) : symM ⟨0, μ⟩ = 1 := by
  rw [symM, TauCeti.stableMsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
@[simp] theorem symH_zero (μ : (0 : ℕ).Partition) : symH ⟨0, μ⟩ = 1 := by
  rw [symH, TauCeti.stableHsymmPart_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
@[simp] theorem symE_zero (μ : (0 : ℕ).Partition) : symE ⟨0, μ⟩ = 1 := by
  rw [symE, TauCeti.stableEsymmPart_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
@[simp] theorem symS_zero (μ : (0 : ℕ).Partition) : symS ⟨0, μ⟩ = 1 := by
  rw [symS, TauCeti.stableSchur_partition_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]

theorem symH_eq_multiset_prod (lam : Σ n : ℕ, n.Partition) :
    symH lam = (lam.2.parts.map symHGen).prod :=
  TauCeti.SymmetricFunction.of_stableHsymmPart ℚ lam.2

theorem symE_eq_multiset_prod (lam : Σ n : ℕ, n.Partition) :
    symE lam = (lam.2.parts.map symEGen).prod :=
  TauCeti.SymmetricFunction.of_stableEsymmPart ℚ lam.2

/-- Collect degreewise partition bases on `TauCeti.stableSymmetricSubmodule ℚ n` into a basis of
`Sym` indexed by `Σ n : ℕ, n.Partition`. -/
noncomputable def symCollectedBasis
    (v : ∀ n : ℕ, Module.Basis n.Partition ℚ (TauCeti.stableSymmetricSubmodule ℚ n)) :
    Module.Basis (Σ n : ℕ, n.Partition) ℚ Sym :=
  (DirectSum.Decomposition.isInternal symGrade).collectedBasis fun n ↦
    (v n).map (symGradeEquiv n)

@[simp]
theorem symCollectedBasis_apply
    (v : ∀ n : ℕ, Module.Basis n.Partition ℚ (TauCeti.stableSymmetricSubmodule ℚ n))
    (lam : Σ n : ℕ, n.Partition) :
    symCollectedBasis v lam = DirectSum.of _ lam.1 (v lam.1 lam.2) := by
  simp [symCollectedBasis]

/-- Monomial basis `{m_λ}` of `Sym`. -/
noncomputable def symBasisM : Module.Basis (Σ n : ℕ, n.Partition) ℚ Sym :=
  symCollectedBasis (TauCeti.stableMsymmBasis ℚ)
/-- Complete homogeneous basis `{h_λ}` of `Sym`. -/
noncomputable def symBasisH : Module.Basis (Σ n : ℕ, n.Partition) ℚ Sym :=
  symCollectedBasis (TauCeti.stableHsymmBasis ℚ)
/-- Elementary basis `{e_λ}` of `Sym`. -/
noncomputable def symBasisE : Module.Basis (Σ n : ℕ, n.Partition) ℚ Sym :=
  symCollectedBasis (TauCeti.stableEsymmBasis ℚ)
/-- Schur basis `{s_λ}` of `Sym`. -/
noncomputable def symBasisS : Module.Basis (Σ n : ℕ, n.Partition) ℚ Sym :=
  symCollectedBasis (TauCeti.stableSchurBasis ℚ)
/-- Forgotten basis `{f_λ}` of `Sym`. -/
noncomputable def symBasisF : Module.Basis (Σ n : ℕ, n.Partition) ℚ Sym :=
  symCollectedBasis (TauCeti.stableForgottenBasis ℚ)

@[simp] theorem symBasisM_apply (lam : Σ n : ℕ, n.Partition) : symBasisM lam = symM lam := by
  simp [symBasisM, symM]
@[simp] theorem symBasisH_apply (lam : Σ n : ℕ, n.Partition) : symBasisH lam = symH lam := by
  simp [symBasisH, symH]
@[simp] theorem symBasisE_apply (lam : Σ n : ℕ, n.Partition) : symBasisE lam = symE lam := by
  simp [symBasisE, symE]
@[simp] theorem symBasisS_apply (lam : Σ n : ℕ, n.Partition) : symBasisS lam = symS lam := by
  simp [symBasisS, symS]
@[simp] theorem symBasisF_apply (lam : Σ n : ℕ, n.Partition) : symBasisF lam = symF lam := by
  simp [symBasisF, symF]

/-- Multiset union of two partitions `μ ⊢ n` and `ν ⊢ m` as a partition of `n + m`. -/
def partitionUnion {n m : ℕ} (μ : n.Partition) (ν : m.Partition) : (n + m).Partition where
  parts := μ.parts + ν.parts
  parts_pos hi := by
    rcases Multiset.mem_add.mp hi with h | h
    · exact μ.parts_pos h
    · exact ν.parts_pos h
  parts_sum := by simp [μ.parts_sum, ν.parts_sum]

@[simp]
theorem partitionUnion_parts {n m : ℕ} (μ : n.Partition) (ν : m.Partition) :
    (partitionUnion μ ν).parts = μ.parts + ν.parts := rfl

/-- Sigma-level multiset union of two graded partitions. -/
def sigmaPartitionUnion (μ ν : Σ n : ℕ, n.Partition) : Σ n : ℕ, n.Partition :=
  ⟨μ.1 + ν.1, partitionUnion μ.2 ν.2⟩

/-- Finite set of all graded partitions of size `n`. -/
def sigmaPartitionsOfSize (n : ℕ) : Finset (Σ m : ℕ, m.Partition) :=
  (Finset.univ : Finset n.Partition).map
    ⟨fun μ ↦ ⟨n, μ⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩

@[simp]
theorem mem_sigmaPartitionsOfSize_iff {n : ℕ} {μ : Σ m : ℕ, m.Partition} :
    μ ∈ sigmaPartitionsOfSize n ↔ μ.1 = n := by
  simp only [sigmaPartitionsOfSize, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ν, rfl⟩; rfl
  · rintro rfl; exact ⟨μ.2, rfl⟩

/-- Finite set of all graded partitions of size at most `N`. -/
def sigmaPartitionsUpTo (N : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (Finset.range (N + 1)).sigma fun n ↦ (Finset.univ : Finset n.Partition)

@[simp]
theorem mem_sigmaPartitionsUpTo_iff {N : ℕ} {μ : Σ n : ℕ, n.Partition} :
    μ ∈ sigmaPartitionsUpTo N ↔ μ.1 ≤ N := by
  simp [sigmaPartitionsUpTo]

/-- Finite set of all pairs `(μ, ν)` of graded partitions whose union is `lam`. -/
def sigmaPartitionSplits (lam : Σ n : ℕ, n.Partition) :
    Finset ((Σ n : ℕ, n.Partition) × (Σ n : ℕ, n.Partition)) :=
  (sigmaPartitionsUpTo lam.1 ×ˢ sigmaPartitionsUpTo lam.1).filter
    fun uv ↦ sigmaPartitionUnion uv.1 uv.2 = lam

@[simp]
theorem mem_sigmaPartitionSplits_iff {lam : Σ n : ℕ, n.Partition}
    {uv : (Σ n : ℕ, n.Partition) × (Σ n : ℕ, n.Partition)} :
    uv ∈ sigmaPartitionSplits lam ↔ sigmaPartitionUnion uv.1 uv.2 = lam := by
  simp only [sigmaPartitionSplits, Finset.mem_filter, Finset.mem_product,
    mem_sigmaPartitionsUpTo_iff]
  constructor
  · exact And.right
  · intro h
    have hsum : uv.1.1 + uv.2.1 = lam.1 := congrArg Sigma.fst h
    exact ⟨⟨by omega, by omega⟩, h⟩

end SymBases

section HallHopfPairing

/-- The Hall inner product on `Sym`. -/
noncomputable abbrev symHallPairing : LinearMap.BilinForm ℚ Sym :=
  TauCeti.SymmetricFunction.hallInner ℚ

theorem symHallPairing_comm (x y : Sym) : symHallPairing x y = symHallPairing y x :=
  TauCeti.SymmetricFunction.hallInner_comm x y

private lemma symS_shapePartition_ofPartition (μ : Σ n : ℕ, n.Partition) :
    symS ⟨(YoungDiagram.ofPartition μ.2).card,
      TauCeti.shapePartition (YoungDiagram.ofPartition μ.2)⟩ = symS μ := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  simp only [symS, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_eq_rename,
    TauCeti.ofPartition_shapePartition, TauCeti.rename_diagramSchurPoly]

theorem symHallPairing_symS_symS (μ ν : Σ n : ℕ, n.Partition) :
    symHallPairing (symS μ) (symS ν) = if μ = ν then 1 else 0 := by
  rcases μ with ⟨n, μp⟩
  rcases ν with ⟨m, νp⟩
  obtain rfl | hne := eq_or_ne n m
  · rw [symHallPairing, symS, symS, TauCeti.SymmetricFunction.hallInner_of_same,
      TauCeti.stableHallInner_stableSchur]
    by_cases hp : μp = νp <;> simp [hp]
  · rw [symHallPairing, symS, symS, TauCeti.SymmetricFunction.hallInner_of_ne hne]
    simp [hne]

private lemma sum_partition_cast {a b : ℕ} (h : a = b) {M : Type*} [AddCommMonoid M]
    (f : YoungDiagram → M) :
    ∑ p : a.Partition, f (YoungDiagram.ofPartition p) =
      ∑ q : b.Partition, f (YoungDiagram.ofPartition q) := by
  subst h; rfl

theorem symS_mul_symS (μ ν : Σ n : ℕ, n.Partition) :
    symS μ * symS ν =
      ∑ κ : (μ.1 + ν.1).Partition,
        (Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition μ.2)
          (YoungDiagram.ofPartition κ) (YoungDiagram.ofPartition ν.2)) : ℚ) •
          symS ⟨μ.1 + ν.1, κ⟩ := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  simp only [map_mul, map_sum, map_smul, symS, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_eq_rename,
    TauCeti.rename_diagramSchurPoly]
  rw [TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau]
  simp only [Nat.cast_smul_eq_nsmul]
  exact sum_partition_cast (by simp)
    (fun D ↦ Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition μ.2) D
      (YoungDiagram.ofPartition ν.2)) • TauCeti.diagramSchurPoly d ℚ D)

private lemma symHallPairing_symS_mul_symS (μ ν lam : Σ n : ℕ, n.Partition) :
    symHallPairing (symS μ * symS ν) (symS lam) =
      tensorPairing symHallPairing (symS μ ⊗ₜ[ℚ] symS ν) (Coalgebra.comul (R := ℚ) (symS lam)) := by
  have hrhs : tensorPairing symHallPairing (symS μ ⊗ₜ[ℚ] symS ν)
        (Coalgebra.comul (R := ℚ) (symS lam)) =
      ∑ κ ∈ (YoungDiagram.ofPartition lam.2).subdiagrams,
        symHallPairing (symS μ) (symS ⟨κ.card, TauCeti.shapePartition κ⟩) *
          symHallPairing (symS ν)
            (DirectSum.of _ ((YoungDiagram.ofPartition lam.2).card - κ.card)
              (TauCeti.stableSkewSchur ℚ κ (YoungDiagram.ofPartition lam.2))) := by
    have hcomul := TauCeti.SymmetricFunction.comul_of_stableSchur (R := ℚ) lam.2
    change Coalgebra.comul (R := ℚ) (symS lam) = _ at hcomul
    rw [hcomul, map_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [tensorPairing_tmul]
    rfl
  rw [hrhs]
  by_cases hle : YoungDiagram.ofPartition μ.2 ≤ YoungDiagram.ofPartition lam.2
  · rw [Finset.sum_eq_single (YoungDiagram.ofPartition μ.2)]
    · have h1 : symHallPairing (symS μ)
          (symS ⟨(YoungDiagram.ofPartition μ.2).card,
            TauCeti.shapePartition (YoungDiagram.ofPartition μ.2)⟩) = 1 := by
        rw [symS_shapePartition_ofPartition, symHallPairing_symS_symS, ite_eq_left rfl]
      have hlam : DirectSum.of _ (YoungDiagram.ofPartition lam.2).card
            (TauCeti.stableSchur ℚ (TauCeti.shapePartition (YoungDiagram.ofPartition lam.2))) =
          symS lam := symS_shapePartition_ofPartition lam
      have hμ : DirectSum.of _ (YoungDiagram.ofPartition μ.2).card
            (TauCeti.stableSchur ℚ (TauCeti.shapePartition (YoungDiagram.ofPartition μ.2))) =
          symS μ := symS_shapePartition_ofPartition μ
      rw [h1, one_mul, symHallPairing_comm (symS ν),
        TauCeti.SymmetricFunction.hallInner_of_stableSkewSchur_left hle,
        hlam, hμ, symHallPairing_comm]
    · intro κ _ hne
      have hneq : μ ≠ ⟨κ.card, TauCeti.shapePartition κ⟩ := by
        intro heq
        apply hne
        have h2 := congrArg (fun x : Σ n : ℕ, n.Partition ↦ YoungDiagram.ofPartition x.2) heq
        simpa [TauCeti.ofPartition_shapePartition] using h2.symm
      rw [symHallPairing_symS_symS, ite_eq_right hneq, zero_mul]
    · intro hnot
      exact absurd (YoungDiagram.mem_subdiagrams.mpr hle) hnot
  · have hzero : (∑ κ ∈ (YoungDiagram.ofPartition lam.2).subdiagrams,
        symHallPairing (symS μ) (symS ⟨κ.card, TauCeti.shapePartition κ⟩) *
          symHallPairing (symS ν)
            (DirectSum.of _ ((YoungDiagram.ofPartition lam.2).card - κ.card)
              (TauCeti.stableSkewSchur ℚ κ (YoungDiagram.ofPartition lam.2)))) = 0 := by
      refine Finset.sum_eq_zero fun κ hκ ↦ ?_
      have hneq : μ ≠ ⟨κ.card, TauCeti.shapePartition κ⟩ := by
        intro heq
        apply hle
        have h2 := congrArg (fun x : Σ n : ℕ, n.Partition ↦ YoungDiagram.ofPartition x.2) heq
        simp only [TauCeti.ofPartition_shapePartition] at h2
        rw [h2]
        exact YoungDiagram.mem_subdiagrams.mp hκ
      rw [symHallPairing_symS_symS, ite_eq_right hneq, zero_mul]
    rw [hzero, symS_mul_symS, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hlam : (⟨μ.1 + ν.1, κ⟩ : Σ n : ℕ, n.Partition) = lam
    · have hk_eq : YoungDiagram.ofPartition κ = YoungDiagram.ofPartition lam.2 :=
        congrArg (fun x : Σ n : ℕ, n.Partition ↦ YoungDiagram.ofPartition x.2) hlam
      have hempty : IsEmpty (TauCeti.LRTableau (YoungDiagram.ofPartition μ.2)
          (YoungDiagram.ofPartition κ) (YoungDiagram.ofPartition ν.2)) :=
        ⟨fun T ↦ hle (hk_eq ▸ T.1.le)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
    · rw [symHallPairing_symS_symS, ite_eq_right hlam, mul_zero]

private lemma symHallPairing_one_symS (i : Σ n : ℕ, n.Partition) :
    symHallPairing 1 (symS i) = Coalgebra.counit (R := ℚ) (symS i) := by
  have h1 : (1 : Sym) = symS ⟨0, default⟩ := (symS_zero default).symm
  rcases eq_or_ne i.1 0 with hi | hi
  · rcases i with ⟨n, ip⟩
    dsimp at hi
    subst hi
    have hip : ip = default := Subsingleton.elim ip default
    subst hip
    rw [h1, symHallPairing_symS_symS, ite_eq_left rfl, symS_zero, Bialgebra.counit_one]
  · rw [h1, symHallPairing_symS_symS,
      ite_eq_right (fun h ↦ hi (congrArg Sigma.fst h).symm), symS,
      TauCeti.SymmetricFunction.counit_of_ne_zero ℚ hi]

theorem isBialgPairing_symHallPairing : IsBialgPairing symHallPairing := by
  refine IsBialgPairing.of_basis symBasisS symBasisS ?_ ?_ ?_ ?_
  · intro μ ν lam
    simp only [symBasisS_apply]
    exact symHallPairing_symS_mul_symS μ ν lam
  · intro i
    simp only [symBasisS_apply]
    exact symHallPairing_one_symS i
  · intro j i₁ i₂
    simp only [symBasisS_apply]
    have hflip : LinearMap.flip symHallPairing = symHallPairing :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ symHallPairing_comm y x
    rw [symHallPairing_comm, symHallPairing_symS_mul_symS, ← tensorPairing_flip, hflip]
  · intro j
    simp only [symBasisS_apply]
    rw [symHallPairing_comm]
    exact symHallPairing_one_symS j

theorem isHopfPairing_symHallPairing : IsHopfPairing symHallPairing :=
  isBialgPairing_symHallPairing.toIsHopfPairing

theorem areDualBases_symH_symM : AreDualBases symHallPairing symH symM := by
  rintro ⟨n, μp⟩ ⟨m, νp⟩
  obtain rfl | hne := eq_or_ne n m
  · rw [symHallPairing, symH, symM, TauCeti.SymmetricFunction.hallInner_of_same,
      TauCeti.stableHallInner_stableHsymmPart_stableMsymm]
    by_cases hp : μp = νp <;> simp [hp]
  · rw [symHallPairing, symH, symM, TauCeti.SymmetricFunction.hallInner_of_ne hne]
    simp [hne]

theorem areDualBases_symBasisH_symBasisM :
    AreDualBases symHallPairing symBasisH symBasisM := by
  intro μ ν
  simp only [symBasisH_apply, symBasisM_apply]
  exact areDualBases_symH_symM μ ν

theorem areDualBases_symBasisM_symBasisH :
    AreDualBases symHallPairing symBasisM symBasisH := by
  intro μ ν
  rw [symHallPairing_comm]
  simpa only [eq_comm] using areDualBases_symBasisH_symBasisM ν μ

theorem areDualBases_symS_symS : AreDualBases symHallPairing symS symS :=
  symHallPairing_symS_symS

theorem areDualBases_symE_symF : AreDualBases symHallPairing symE symF := by
  rintro ⟨n, μp⟩ ⟨m, νp⟩
  obtain rfl | hne := eq_or_ne n m
  · rw [symHallPairing, symE, symF, TauCeti.SymmetricFunction.hallInner_of_same,
      TauCeti.stableHallInner_stableEsymmPart_stableForgotten]
    by_cases hp : μp = νp <;> simp [hp]
  · rw [symHallPairing, symE, symF, TauCeti.SymmetricFunction.hallInner_of_ne hne]
    simp [hne]

end HallHopfPairing

section OmegaAndFormulas

/-- The fundamental bialgebra involution `ω` on `Sym`. -/
noncomputable def symOmega : Sym ≃ₐc[ℚ] Sym :=
  TauCeti.SymmetricFunction.omegaBialgEquiv ℚ

theorem symOmega_def : symOmega = TauCeti.SymmetricFunction.omegaBialgEquiv ℚ := rfl

@[simp]
theorem symOmega_symE (lam : Σ n : ℕ, n.Partition) : symOmega (symE lam) = symH lam := by
  simp [symOmega, symE, symH]

@[simp]
theorem symOmega_symH (lam : Σ n : ℕ, n.Partition) : symOmega (symH lam) = symE lam := by
  simp [symOmega, symE, symH]

@[simp]
theorem symOmega_symS (lam : Σ n : ℕ, n.Partition) :
    symOmega (symS lam) = symS ⟨lam.1, lam.2.conjugate⟩ := by
  simp [symOmega, symS]

@[simp]
theorem symOmega_symM (lam : Σ n : ℕ, n.Partition) : symOmega (symM lam) = symF lam := by
  simp [symOmega, symM, symF]

theorem symHallPairing_symOmega (x y : Sym) :
    symHallPairing (symOmega x) (symOmega y) = symHallPairing x y := by
  simp_rw [symOmega, TauCeti.SymmetricFunction.omegaBialgEquiv_apply]
  exact TauCeti.SymmetricFunction.hallInner_omega x y

theorem isAdjoint_symOmega :
    IsAdjoint symHallPairing symHallPairing
      (symOmega : Sym →ₐc[ℚ] Sym).toLinearMap (symOmega : Sym →ₐc[ℚ] Sym).toLinearMap := by
  intro x y
  calc symHallPairing (symOmega x) y
      = symHallPairing (symOmega (symOmega x)) (symOmega y) := (symHallPairing_symOmega _ _).symm
    _ = symHallPairing x (symOmega y) := by simp [symOmega]

theorem symOmega_antipode (x : Sym) :
    symOmega (HopfAlgebra.antipode ℚ x) = HopfAlgebra.antipode ℚ (symOmega x) :=
  BialgHomClass.map_antipode symOmega x

/-- Multiplication formula for the complete homogeneous basis: `h_μ * h_ν = h_{μ ⊔ ν}`. -/
theorem symH_mul_symH (μ ν : Σ n : ℕ, n.Partition) :
    symH μ * symH ν = symH (sigmaPartitionUnion μ ν) := by
  rw [symH_eq_multiset_prod, symH_eq_multiset_prod, symH_eq_multiset_prod, sigmaPartitionUnion,
    partitionUnion_parts, Multiset.map_add, Multiset.prod_add]

/-- Comultiplication of the complete homogeneous generators:
`Δ(h_n) = ∑_{i + j = n} h_i ⊗ h_j`. -/
theorem comul_symHGen (n : ℕ) :
    Coalgebra.comul (R := ℚ) (symHGen n) =
      ∑ p ∈ Finset.antidiagonal n, symHGen p.1 ⊗ₜ[ℚ] symHGen p.2 :=
  TauCeti.SymmetricFunction.comul_of_stableHsymm ℚ n

/-- Comultiplication of the monomial basis: `Δ(m_λ) = ∑_{μ ⊔ ν = λ} m_μ ⊗ m_ν`. -/
theorem comul_symM (lam : Σ n : ℕ, n.Partition) :
    Coalgebra.comul (R := ℚ) (symM lam) =
      ∑ p ∈ sigmaPartitionSplits lam, symM p.1 ⊗ₜ[ℚ] symM p.2 := by
  have hmul : ∀ μ ν : Σ n : ℕ, n.Partition,
      symBasisH μ * symBasisH ν =
        ∑ xi ∈ ({sigmaPartitionUnion μ ν} : Finset (Σ n : ℕ, n.Partition)),
          (if sigmaPartitionUnion μ ν = xi then (1 : ℚ) else 0) • symBasisH xi := by
    intro μ ν; simp [symH_mul_symH]
  have hres := (hopf_dual_coproduct isBialgPairing_symHallPairing symBasisH symBasisM
    areDualBases_symBasisM_symBasisH (fun μ ν ↦ {sigmaPartitionUnion μ ν}) sigmaPartitionSplits
    (fun xi μ ν ↦ if sigmaPartitionUnion μ ν = xi then (1 : ℚ) else 0)
    (fun xi μ ν hnot ↦ by simp only [Finset.mem_singleton] at hnot; simp [Ne.symm hnot])
    (fun xi μ ν hnot ↦ by
      simp only [mem_sigmaPartitionSplits_iff] at hnot; simp [hnot])).mp hmul lam
  simpa only [symBasisM_apply] using hres.trans (Finset.sum_congr rfl fun p hp ↦ by
    rw [mem_sigmaPartitionSplits_iff] at hp; simp [hp])

private def partOfList (l : List ℕ) : Σ n : ℕ, n.Partition :=
  ⟨l.sum, Nat.Partition.ofMultiset (l : Multiset ℕ)⟩

private lemma prod_symHGen_list (l : List ℕ) :
    (l.map symHGen).prod = symH (partOfList l) := by
  rw [symH_eq_multiset_prod, partOfList]
  dsimp only
  rw [Nat.Partition.ofMultiset_parts]
  have hzero : (((l : Multiset ℕ).filter (· = 0)).map symHGen).prod = 1 := by
    refine Multiset.prod_eq_one fun y hy ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hy
    obtain rfl := (Multiset.mem_filter.mp hk).2
    exact symHGen_zero
  have hsplit : (l : Multiset ℕ) =
      (l : Multiset ℕ).filter (· ≠ 0) + (l : Multiset ℕ).filter (· = 0) := by
    simpa [not_ne_iff] using (Multiset.filter_add_not (· ≠ 0) (l : Multiset ℕ)).symm
  calc (l.map symHGen).prod
      = ((l : Multiset ℕ).map symHGen).prod := by rw [← Multiset.prod_coe, ← Multiset.map_coe]
    _ = (((l : Multiset ℕ).filter (· ≠ 0) + (l : Multiset ℕ).filter (· = 0)).map symHGen).prod := by
        conv_lhs => rw [hsplit]
    _ = (((l : Multiset ℕ).filter (· ≠ 0)).map symHGen).prod := by
        rw [Multiset.map_add, Multiset.prod_add, hzero, mul_one]

private lemma prod_ofFn_symHGen {n : ℕ} (g : Fin n → ℕ) :
    (∏ i : Fin n, symHGen (g i)) = symH (partOfList (List.ofFn g)) := by
  rw [← prod_symHGen_list (List.ofFn g), List.map_ofFn, List.prod_ofFn]
  rfl

/-- Finite set of pairs `(α, β)` of nonnegative integer sequences of length `ℓ(ξ)` satisfying
`sort(α) = μ`, `sort(β) = ν`, and `αᵢ + βᵢ = ξᵢ`. -/
def coeffRPartitionPairs (μ ν ξ : Σ n : ℕ, n.Partition) : Finset (List ℕ × List ℕ) :=
  let L := ξ.2.parts.sort (· ≥ ·)
  ((Finset.univ : Finset (∀ i : Fin L.length, Fin (L[i] + 1))).image
    fun f ↦ (List.ofFn fun i ↦ (f i).1, List.ofFn fun i ↦ L[i] - (f i).1)).filter
    fun ab ↦
      (⟨ab.1.sum, Nat.Partition.ofMultiset (ab.1 : Multiset ℕ)⟩ : Σ n, n.Partition) = μ ∧
      (⟨ab.2.sum, Nat.Partition.ofMultiset (ab.2 : Multiset ℕ)⟩ : Σ n, n.Partition) = ν

private lemma zipWith_add_eq_of_fn (L : List ℕ) (f : ∀ i : Fin L.length, Fin (L[i] + 1)) :
    List.zipWith (· + ·) (List.ofFn fun i ↦ (f i).1) (List.ofFn fun i ↦ L[i] - (f i).1) = L := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_zipWith, List.getElem_ofFn]
  exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (f ⟨i, hi2⟩).2)

theorem mem_coeffRPartitionPairs_iff {μ ν ξ : Σ n : ℕ, n.Partition} {ab : List ℕ × List ℕ} :
    ab ∈ coeffRPartitionPairs μ ν ξ ↔
      ab.1.length = (ξ.2.parts.sort (· ≥ ·)).length ∧
      ab.2.length = (ξ.2.parts.sort (· ≥ ·)).length ∧
      List.zipWith (· + ·) ab.1 ab.2 = ξ.2.parts.sort (· ≥ ·) ∧
      (⟨ab.1.sum, Nat.Partition.ofMultiset (ab.1 : Multiset ℕ)⟩ : Σ n, n.Partition) = μ ∧
      (⟨ab.2.sum, Nat.Partition.ofMultiset (ab.2 : Multiset ℕ)⟩ : Σ n, n.Partition) = ν := by
  dsimp only [coeffRPartitionPairs]
  set L := ξ.2.parts.sort (· ≥ ·)
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hμ, hν⟩
    exact ⟨List.length_ofFn, List.length_ofFn, zipWith_add_eq_of_fn L f, hμ, hν⟩
  · rintro ⟨h1, h2, hzip, hμ, hν⟩
    refine ⟨⟨fun i ↦ ⟨ab.1[i.1]'(h1.symm ▸ i.2), ?_⟩, ?_⟩, hμ, hν⟩
    · have hz := congrArg (fun l : List ℕ ↦ l[i.1]?) hzip
      have hi1 : i.1 < ab.1.length := h1.symm ▸ i.2
      have hi2 : i.1 < ab.2.length := h2.symm ▸ i.2
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        List.getElem?_eq_getElem i.2] at hz
      dsimp only at hz
      injection hz with hz
      have hLi : L[i] = (ξ.2.parts.sort (· ≥ ·))[i.1] := rfl
      rw [hLi]
      omega
    · refine Prod.ext
        (List.ext_getElem (by simp only [List.length_ofFn, h1]) fun k hk1 hk2 ↦ by simp)
        (List.ext_getElem (by simp only [List.length_ofFn, h2]) fun k hk1 hk2 ↦ ?_)
      have hkl : k < L.length := by simpa only [List.length_ofFn] using hk1
      have hz := congrArg (fun l : List ℕ ↦ l[k]?) hzip
      have hk1' : k < ab.1.length := h1.symm ▸ hkl
      have hk2' : k < ab.2.length := h2.symm ▸ hkl
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem hk1', List.getElem?_eq_getElem hk2',
        List.getElem?_eq_getElem hkl] at hz
      dsimp only at hz
      injection hz with hz
      have hLk : ∀ i : Fin (ξ.2.parts.sort (· ≥ ·)).length,
          (ξ.2.parts.sort (· ≥ ·))[i] = L[i.1] := fun _ ↦ rfl
      simp only [List.getElem_ofFn, hLk]
      omega

/-- The monomial multiplication coefficient `r^ξ_{μ, ν}`. -/
def coeffRPartition (μ ν ξ : Σ n : ℕ, n.Partition) : ℕ :=
  (coeffRPartitionPairs μ ν ξ).card

theorem size_eq_of_coeffRPartition_ne_zero {μ ν ξ : Σ n : ℕ, n.Partition}
    (h : coeffRPartition μ ν ξ ≠ 0) : ξ.1 = μ.1 + ν.1 := by
  obtain ⟨⟨α, β⟩, hab⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  rw [mem_coeffRPartitionPairs_iff] at hab
  obtain ⟨h1, h2, hzip, hμ, hν⟩ := hab
  dsimp only at h1 h2 hzip hμ hν
  have hsumL : (ξ.2.parts.sort (· ≥ ·)).sum = ξ.1 := ξ.2.sum_sort_parts
  have hzip_sum : (List.zipWith (· + ·) α β).sum = α.sum + β.sum := by
    have hlen : α.length = β.length := h1.trans h2.symm
    clear h1 h2 hzip hμ hν hsumL h
    induction α generalizing β with
    | nil => cases β with | nil => rfl | cons _ _ => simp at hlen
    | cons a α ih =>
      cases β with
      | nil => simp at hlen
      | cons b β =>
        have hlen' : α.length = β.length := by simpa using hlen
        simp only [List.zipWith_cons_cons, List.sum_cons, ih β hlen']; omega
  have hα : α.sum = μ.1 := congrArg Sigma.fst hμ
  have hβ : β.sum = ν.1 := congrArg Sigma.fst hν
  rw [← hsumL, ← hzip, hzip_sum, hα, hβ]

private lemma prod_tmul {ι : Type*} (s : Finset ι) (a b : ι → Sym) :
    ∏ i ∈ s, (a i ⊗ₜ[ℚ] b i) = (∏ i ∈ s, a i) ⊗ₜ[ℚ] (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih,
      Algebra.TensorProduct.tmul_mul_tmul]

theorem comul_symH (ξ : Σ n : ℕ, n.Partition) :
    Coalgebra.comul (R := ℚ) (symH ξ) =
      ∑ uv ∈ sigmaPartitionsUpTo ξ.1 ×ˢ sigmaPartitionsUpTo ξ.1,
        (coeffRPartition uv.1 uv.2 ξ : ℚ) • (symH uv.1 ⊗ₜ[ℚ] symH uv.2) := by
  let L := ξ.2.parts.sort (· ≥ ·)
  let F := ∀ i : Fin L.length, Fin (L[i] + 1)
  have hH : symH ξ = ∏ i : Fin L.length, symHGen L[i] := by
    have hL : ξ.2.parts = (L : Multiset ℕ) := (Multiset.sort_eq ξ.2.parts (· ≥ ·)).symm
    rw [symH_eq_multiset_prod]
    conv_lhs => rw [hL, Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_getElem (xs := L),
      List.map_ofFn, List.prod_ofFn]
    rfl
  have hcomul : Coalgebra.comul (R := ℚ) (symH ξ) =
      ∑ f : F, symH (partOfList (List.ofFn fun i ↦ (f i).1)) ⊗ₜ[ℚ]
        symH (partOfList (List.ofFn fun i ↦ L[i] - (f i).1)) := by
    change (Bialgebra.comulAlgHom ℚ Sym) (symH ξ) = _
    rw [hH, map_prod]
    have hstep : ∀ i : Fin L.length,
        (Bialgebra.comulAlgHom ℚ Sym) (symHGen L[i]) =
          ∑ a : Fin (L[i] + 1), symHGen a.1 ⊗ₜ[ℚ] symHGen (L[i] - a.1) := fun i ↦ by
      rw [Bialgebra.comulAlgHom_apply, comul_symHGen,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Fin.sum_univ_eq_sum_range (fun a ↦ symHGen a ⊗ₜ[ℚ] symHGen (L[i] - a))]
    simp_rw [hstep, Fintype.prod_sum, prod_tmul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [prod_ofFn_symHGen, prod_ofFn_symHGen]
  let φ : F → (Σ n : ℕ, n.Partition) × (Σ n : ℕ, n.Partition) :=
    fun f ↦ (partOfList (List.ofFn fun i ↦ (f i).1), partOfList (List.ofFn fun i ↦ L[i] - (f i).1))
  have hmaps : ∀ f ∈ (Finset.univ : Finset F),
      φ f ∈ sigmaPartitionsUpTo ξ.1 ×ˢ sigmaPartitionsUpTo ξ.1 := by
    intro f _
    have hsum : (φ f).1.1 + (φ f).2.1 = ξ.1 := by
      dsimp only [φ, partOfList]
      rw [List.sum_ofFn, List.sum_ofFn]
      have hadd : (∑ i : Fin L.length, (f i).1) + ∑ i : Fin L.length, (L[i] - (f i).1) =
          ∑ i : Fin L.length, L[i] := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle : (f i).1 ≤ L[i] := Nat.lt_succ_iff.mp (f i).2
        omega
      have hLsum : (∑ i : Fin L.length, L[i]) = ξ.1 := by
        have hlist : (List.ofFn fun i : Fin L.length ↦ L[i]) = L :=
          List.ext_getElem (by simp) fun k hk1 hk2 ↦ by simp
        rw [← List.sum_ofFn, hlist, ξ.2.sum_sort_parts]
      rw [hadd, hLsum]
    rw [Finset.mem_product, mem_sigmaPartitionsUpTo_iff, mem_sigmaPartitionsUpTo_iff]
    omega
  rw [hcomul]
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun f : F ↦ symH (φ f).1 ⊗ₜ[ℚ] symH (φ f).2)
  rw [← hfib]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  have hconst : (∑ f ∈ (Finset.univ : Finset F) with φ f = uv,
      symH (φ f).1 ⊗ₜ[ℚ] symH (φ f).2) =
      ∑ f ∈ (Finset.univ : Finset F) with φ f = uv, symH uv.1 ⊗ₜ[ℚ] symH uv.2 :=
    Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
  congr 1
  congr 1
  have hinj : Function.Injective (fun f : F ↦
      (List.ofFn fun i ↦ (f i).1, List.ofFn fun i ↦ L[i] - (f i).1)) := fun f₁ f₂ h ↦
    funext fun i ↦ Fin.ext (congrFun (List.ofFn_injective (Prod.mk.inj h).1) i)
  rw [coeffRPartition, coeffRPartitionPairs, Finset.filter_image,
    Finset.card_image_of_injective _ hinj]
  refine congrArg Finset.card (Finset.ext fun f ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, partOfList, Prod.ext_iff]
  exact Iff.rfl

/-- Multiplication formula for the monomial symmetric basis:
`m_μ * m_ν = ∑_{ξ ⊢ |μ| + |ν|} r^ξ_{μ, ν} m_ξ`. -/
theorem symM_mul_symM (μ ν : Σ n : ℕ, n.Partition) :
    symM μ * symM ν =
      ∑ ξ : (μ.1 + ν.1).Partition,
        (coeffRPartition μ ν ⟨μ.1 + ν.1, ξ⟩ : ℚ) • symM ⟨μ.1 + ν.1, ξ⟩ := by
  have hcomul : ∀ xi : Σ n : ℕ, n.Partition,
      Coalgebra.comul (R := ℚ) (symBasisH xi) =
        ∑ p ∈ sigmaPartitionsUpTo xi.1 ×ˢ sigmaPartitionsUpTo xi.1,
          (coeffRPartition p.1 p.2 xi : ℚ) • (symBasisH p.1 ⊗ₜ[ℚ] symBasisH p.2) := by
    intro xi
    simpa only [symBasisH_apply] using comul_symH xi
  have hmul := (hopf_dual_coproduct isBialgPairing_symHallPairing symBasisM symBasisH
    areDualBases_symBasisH_symBasisM
    (fun μ' ν' ↦ sigmaPartitionsOfSize (μ'.1 + ν'.1))
    (fun xi ↦ sigmaPartitionsUpTo xi.1 ×ˢ sigmaPartitionsUpTo xi.1)
    (fun xi μ' ν' ↦ (coeffRPartition μ' ν' xi : ℚ))
    (fun xi μ' ν' hnot ↦ by
      rw [mem_sigmaPartitionsOfSize_iff] at hnot
      have h0 : coeffRPartition μ' ν' xi = 0 := by
        by_contra hne
        exact hnot (size_eq_of_coeffRPartition_ne_zero hne)
      rw [h0, Nat.cast_zero])
    (fun xi μ' ν' hnot ↦ by
      rw [Finset.mem_product, mem_sigmaPartitionsUpTo_iff, mem_sigmaPartitionsUpTo_iff] at hnot
      dsimp only at hnot
      have h0 : coeffRPartition μ' ν' xi = 0 := by
        by_contra hne
        have hsum := size_eq_of_coeffRPartition_ne_zero hne
        omega
      rw [h0, Nat.cast_zero])).mpr hcomul μ ν
  simp only [symBasisM_apply, sigmaPartitionsOfSize, Finset.sum_map] at hmul
  exact hmul

/-- Kostka expansion of Schur functions in the monomial basis. -/
theorem symS_eq_sum_kostka_symM (lam : Σ n : ℕ, n.Partition) :
    symS lam = ∑ μ : lam.1.Partition, (TauCeti.kostkaNumber lam.2 μ : ℚ) • symM ⟨lam.1, μ⟩ := by
  rw [symS, TauCeti.stableSchur_eq_sum_kostkaNumber_smul_stableMsymm, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [DirectSum.of_smul, symM]

/-- Young rule expanding complete homogeneous functions in the Schur basis. -/
theorem symH_eq_sum_kostka_symS (μ : Σ n : ℕ, n.Partition) :
    symH μ = ∑ lam : μ.1.Partition, (TauCeti.kostkaNumber lam μ.2 : ℚ) • symS ⟨μ.1, lam⟩ := by
  rw [symH, TauCeti.stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [DirectSum.of_smul, symS]

end OmegaAndFormulas

section Witnesses

/-- Concrete antipode calculation on `h₂`: `S(h₂) = h₁² - h₂ = e₂`. -/
theorem symAntipode_symHGen_two :
    HopfAlgebra.antipode ℚ (symHGen 2) = symEGen 2 := by
  rw [symHGen, TauCeti.SymmetricFunction.antipode_of_stableHsymm, symEGen]
  norm_num

/-- Non-degeneracy witness: `e₂ ≠ h₂` in `Sym`. -/
theorem symEGen_two_ne_symHGen_two : symEGen 2 ≠ symHGen 2 := by
  intro h
  have h2 := congrArg (fun x : Sym ↦ x 2) h
  rw [symEGen, symHGen, DirectSum.of_eq_same, DirectSum.of_eq_same] at h2
  exact TauCeti.stableEsymm_two_ne_stableHsymm_two ℚ h2

end Witnesses

end Papers.arxiv_2412_11013
